import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2695527 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (lf 26940786663433) (lf 127007083520135) (lf 62129722466349)) (node (node (lf 9731907717) (lf 15302156388) (lf 9731907717) (lf 9731907717)) (lf 16040452239) (lf 14027448463) (lf 17181909224)) (node (node (lf 954862087049461892) (lf 15772155968) (lf 954862087049461892) (lf 954862087049461892)) (lf 1396146124410372118) (lf 120960574849172) (lf 3326223)) (node (node (lf 15100813457) (lf 15435915366) (lf 15100813457) (lf 15100813457)) (lf 141300197744829) (lf 1603340847750594628) (lf 3408201))) (node (node (node (lf 4630585349) (lf 109960827043856) (lf 4630585349) (lf 4630585349)) (lf 8560081976655523119240) (lf 1477224663142154248) (lf 62129856897071)) (node (node (lf 112161729912964) (lf 13087604776) (lf 112161729912964) (lf 112161729912964)) (lf 106114751783081) (lf 53331750395921) (lf 141304224653501)) (node (node (lf 118209782145171) (lf 876611) (lf 118209782145171) (lf 118209782145171)) (lf 12819325083) (lf 14832853147) (lf 3227941)) (node (lf 55528357437477) (lf 680003) (lf 1612349146651181094) (lf 3539285))) (node (node (node (lf 1105927) (lf 13422362654) (lf 1105927) (lf 1105927)) (lf 4094009381) (lf 1794253) (lf 62129856716849)) (node (node (lf 114910844690577) (lf 109963242962996) (lf 114910844690577) (lf 114910844690577)) (lf 8855301943827497320592) (lf 132506252353737) (lf 141304224751809)) (node (node (lf 3959644179) (lf 16644636744) (lf 3959644179) (lf 3959644179)) (lf 139101174472877) (lf 123709890928845) (lf 3457325)) (node (lf 125906229436549) (lf 97926090784102505085681668) (lf 132506789404873) (lf 3514795))) (node (node (node (lf 11208417415) (lf 12215148598) (lf 11208417415) (lf 11208417415)) (lf 3288719399) (lf 15906513101) (lf 9445818464106941382832)) (node (node (lf 7748434236364146507923) (lf 123157516910646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11363464594523139899412) (lf 14295916691) (lf 3293443)) (node (node (lf 34636696870935) (lf 131955757547606) (lf 34636696870935) (lf 34636696870935)) (lf 4228243487) (lf 1585320401323032608) (lf 3473723)) (node (lf 100617059377319) (lf 1630279) (lf 9150666052579048063144) (lf 3211631)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (lf 10920688686960707141640) (lf 127008023044231) (lf 132507057823949)) (node (node (lf 11342585993) (lf 1335403) (lf 11342585993) (lf 11342585993)) (lf 26941189333009) (lf 16040845519) (lf 17181909224)) (node (node (lf 47832446984211) (lf 13422362691) (lf 47832446984211) (lf 47832446984211)) (lf 104465887019174) (lf 1540278906820018198) (lf 3293463)) (node (node (lf 1335331) (lf 16913317990) (lf 1335331) (lf 1335331)) (lf 106115557105825) (lf 130307766132933) (lf 3539273))) (node (node (node (lf 4630814725) (lf 125353990062096) (lf 4630814725) (lf 4630814725)) (lf 10994736881380318609442) (lf 114912455614601) (lf 7449927727)) (node (node (lf 9961593097067841052678) (lf 123156577386536) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 132504104607919) (lf 62128917192721) (lf 1153060609606910140)) (node (node (lf 10134659209) (lf 2031683) (lf 10134659209) (lf 10134659209)) (lf 35738222026805) (lf 9224371956933029675162) (lf 3326247)) (node (lf 55528894341157) (lf 1728707) (lf 128108608413863) (lf 3473751))) (node (node (node (lf 1543626759) (lf 15301640222) (lf 1543626759) (lf 1543626759)) (lf 90673421238059478307602444) (lf 1925339) (lf 13577312605488510795824)) (node (node (lf 7674638256168252850312) (lf 125356405981236) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3557187603) (lf 8855446076609906966728) (lf 141303956250849)) (node (node (lf 14631256219) (lf 125358553464916) (lf 14631256219) (lf 14631256219)) (lf 1564735) (lf 1008927827197329612) (lf 3424565)) (node (lf 8412526040113556504708) (lf 112713432342661) (lf 128108608430249) (lf 3457381))) (node (node (node (lf 1122313) (lf 1597475) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 13758931085) (lf 1007667)) (node (node (lf 46732801122323) (lf 131953610063926) (lf 46732801122323) (lf 46732801122323)) (lf 11363464594523139899412) (lf 1744981) (lf 3391749)) (node (node (lf 1318945) (lf 126458870415456) (lf 1318945) (lf 1318945)) (lf 105565935583406) (lf 141302345474209) (lf 3440961)) (node (lf 127005875314855) (lf 47833655336967) (lf 9150666052578913616040) (lf 3408241)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (lf 92919941079177) (lf 1646665) (lf 139104127590605)) (node (node (lf 7379454313395251101828) (lf 2031651) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 26941055115281) (lf 1712209) (lf 8255135803)) (node (node (lf 47832446984199) (lf 14362001475) (lf 47832446984199) (lf 47832446984199)) (lf 855784546461073558) (lf 122060220809366) (lf 3440925)) (node (node (lf 811043) (lf 2031851) (lf 811043) (lf 811043)) (lf 1153027620231151792) (lf 1062977070778040484) (lf 3293515))) (node (node (node (lf 13221568645) (lf 286750) (lf 13221568645) (lf 13221568645)) (lf 1433763) (lf 936859236700815496) (lf 132507191861423)) (node (node (lf 95667176464518) (lf 15771959336) (lf 95667176464518) (lf 95667176464518)) (lf 106114751766673) (lf 132506252353743) (lf 8255299647)) (node (node (lf 87970997764232) (lf 116561655005256) (lf 87970997764232) (lf 87970997764232)) (lf 4362575925) (lf 6241869909) (lf 3457321)) (node (lf 95119098552453) (lf 55530505183301) (lf 1044962122311188646) (lf 3391835))) (node (node (node (lf 4764917767) (lf 16107044894) (lf 4764917767) (lf 4764917767)) (lf 12684992677) (lf 6241787981) (lf 132507192107217)) (node (node (lf 82814444134824463330082835) (lf 16644472884) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12550840499) (lf 5839167571) (lf 1157563658807279808)) (node (node (lf 4093911061) (lf 131955623329876) (lf 4093911061) (lf 4093911061)) (lf 35738356211743) (lf 123160269373646) (lf 3359031)) (node (lf 30239321546759) (lf 125908377247941) (lf 136904835899593) (lf 3408231))) (node (node (node (lf 40134926016521) (lf 13423108168) (lf 40134926016521) (lf 40134926016521)) (lf 11879702695) (lf 7449747535) (lf 1666398938913718322)) (node (node (lf 46732801122309) (lf 13087801408) (lf 46732801122309) (lf 46732801122309)) (lf 103366241173652) (lf 12544200348022960848916) (lf 3514795)) (node (node (lf 35736342749201) (lf 16644833376) (lf 35736342749201) (lf 35736342749201)) (lf 35738356260913) (lf 1153045214564941984) (lf 3547567)) (node (lf 127005338427527) (lf 98530627489893313900199942) (lf 1007723) (lf 3506545)))) (node (node (node (node (lf 873787397950718084) (lf 92368640737296) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104984289445) (lf 44535120437257) (lf 9298226494919463764140)) (node (node (lf 3020005381) (lf 98967321215016) (lf 3020005381) (lf 3020005381)) (lf 35737416572945) (lf 53331750412305) (lf 141304224768221)) (node (node (lf 14429642899) (lf 15301640259) (lf 14429642899) (lf 14429642899)) (lf 12819341499) (lf 12765696388745191374874) (lf 3440927)) (node (node (lf 1859747) (lf 16913399920) (lf 1859747) (lf 1859747)) (lf 1153027620096835744) (lf 1892455) (lf 3391829))) (node (node (node (lf 11074183301) (lf 12214255646) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 1044949476249731208) (lf 1076488969238724782)) (node (node (lf 113261375774854) (lf 100067638165556) (lf 113261375774854) (lf 113261375774854)) (lf 132504104607913) (lf 132505178579145) (lf 25636487230)) (node (node (lf 10738630792) (lf 126457259802696) (lf 10738630792) (lf 10738630792)) (lf 139101174472891) (lf 6241820749) (lf 3195179)) (node (lf 125905424130181) (lf 55530236715013) (lf 136904835916005) (lf 3408225))) (node (node (node (lf 13355786375) (lf 11275624488) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 5167947789) (lf 9445818464107210014928)) (node (node (lf 14161191059) (lf 13087719478) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 5839151123) (lf 3187075)) (node (node (lf 10478164982626674442252) (lf 125358687682646) (lf 10478164982626674442252) (lf 10478164982626674442252)) (lf 4228341815) (lf 1585320401323032608) (lf 3506487)) (node (lf 56628540137479) (lf 7822338331541218279556) (lf 136905372803241) (lf 3539303))) (node (node (node (lf 110510650499207) (lf 14362632278) (lf 110510650499207) (lf 110510650499207)) (lf 11745419407) (lf 12322920481182758518798) (lf 1859795)) (node (node (lf 12147925125) (lf 123158187999296) (lf 12147925125) (lf 12147925125)) (lf 1499191) (lf 120960574963908) (lf 3293449)) (node (node (lf 6509830161) (lf 15772450916) (lf 6509830161) (lf 6509830161)) (lf 11806208975238779502624) (lf 6913040483) (lf 3227975)) (node (lf 8486285992611741450374) (lf 127007486189767) (lf 2056427) (lf 3539315))))) (node (node (node (node (node (lf 548871) (lf 3416479) (lf 548871) (lf 548871)) (lf 26940786647049) (lf 127008023109831) (lf 13429734148749316948012)) (node (node (lf 11342520453) (lf 15435874339) (lf 11342520453) (lf 11342520453)) (lf 8781505959783715618958) (lf 14966972615) (lf 17181909224)) (node (node (lf 1237015) (lf 131954281152576) (lf 1237015) (lf 1237015)) (lf 1396149973036613654) (lf 1761367) (lf 3522833)) (node (node (lf 15101075617) (lf 15772467302) (lf 15101075617) (lf 15101075617)) (lf 106115691323553) (lf 1603340847750594596) (lf 3424585))) (node (node (node (lf 4630618117) (lf 116557896908816) (lf 4630618117) (lf 4630618117)) (lf 1044928033423917192) (lf 1477224663142137864) (lf 7584211023)) (node (node (lf 17043571204103) (lf 109962437656616) (lf 17043571204103) (lf 17043571204103)) (lf 97318524493969) (lf 62128917192777) (lf 141304224522429)) (node (node (lf 118209782145159) (lf 1925187) (lf 118209782145159) (lf 118209782145159)) (lf 16845889723) (lf 14967070931) (lf 3211559)) (node (lf 29139809902597) (lf 811075) (lf 1612345298024710182) (lf 3359063))) (node (node (node (lf 1543577607) (lf 14227767326) (lf 1543577607) (lf 1543577607)) (lf 3020201997) (lf 1695939) (lf 62129722499121)) (node (node (lf 6493974569610265067656) (lf 116560312827956) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1466419) (lf 123709085524113) (lf 141304224686305)) (node (node (lf 6107127827) (lf 16913072200) (lf 6107127827) (lf 6107127827)) (lf 139100905971885) (lf 139103322218709) (lf 3457327)) (node (lf 6641602578041397330052) (lf 97926681079912863791333380) (lf 132506789404841) (lf 3539297))) (node (node (node (lf 13355901063) (lf 12885426211) (lf 13355901063) (lf 13355901063)) (lf 4228259887) (lf 14027432077) (lf 9445818463007429755056)) (node (node (lf 1220629) (lf 125356540198966) (lf 1220629) (lf 1220629)) (lf 1387141674136125476) (lf 14698602707) (lf 3318163)) (node (node (lf 10551816850933027127318) (lf 16644751446) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 106115691405495) (lf 123710025212065) (lf 3350935)) (node (lf 96218610196615) (lf 47834058006599) (lf 8855486620552901755048) (lf 3244399)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (lf 1333088032240467976) (lf 7896134315035445444742) (lf 132507057823917)) (node (node (lf 13490069641) (lf 1925283) (lf 13490069641) (lf 13490069641)) (lf 62125695688745) (lf 14966972559) (lf 2056315)) (node (node (lf 30238650327047) (lf 13423370312) (lf 30238650327047) (lf 30238650327047)) (lf 104465887019158) (lf 188022327394326) (lf 3326231)) (node (node (lf 303139) (lf 16107044971) (lf 303139) (lf 303139)) (lf 141300197728417) (lf 128108474179749) (lf 3162443))) (node (node (node (lf 78582687194285503361908741) (lf 131951059927056) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1433773) (lf 128106595147913) (lf 110620845065368920025317422)) (node (node (lf 9961593105863934074886) (lf 125355600674856) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 132503030849681) (lf 123709085573321) (lf 1153060609606779068)) (node (node (lf 10805764233) (lf 2031811) (lf 10805764233) (lf 10805764233)) (lf 4362575931) (lf 1810525) (lf 3375401)) (node (lf 55528894275589) (lf 1859779) (lf 131407143297191) (lf 3490135))) (node (node (node (lf 2617368583) (lf 15435874334) (lf 2617368583) (lf 2617368583)) (lf 11879686309) (lf 1053962173398220994) (lf 1657386792661942320)) (node (node (lf 7674638256168252833928) (lf 126455917625396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959873587) (lf 8855378520966094717072) (lf 141303956250817)) (node (node (lf 4093861909) (lf 126458065109076) (lf 4093861909) (lf 4093861909)) (lf 35738356244535) (lf 1135030266232520908) (lf 3473717)) (node (lf 1368103) (lf 125908377215173) (lf 136905372803301) (lf 3506533))) (node (node (node (lf 40134925950983) (lf 1335363) (lf 40134925950983) (lf 40134925950983)) (lf 7449600047) (lf 8707854109071898083468) (lf 811091)) (node (node (lf 3556941829) (lf 16644489270) (lf 3556941829) (lf 3556941829)) (lf 1387141674136010772) (lf 1531274456545771588) (lf 3416479)) (node (node (lf 2214846481) (lf 15033262176) (lf 2214846481) (lf 2214846481)) (lf 105565935550638) (lf 141302345375905) (lf 3473729)) (node (lf 127004935774343) (lf 56629748359175) (lf 893035) (lf 3441009)))) (node (node (node (node (lf 1597575) (lf 9663922192) (lf 1597575) (lf 1597575)) (lf 128104447402149) (lf 44535120453701) (lf 139104127590573)) (node (node (lf 1140957189) (lf 2031779) (lf 1140957189) (lf 1140957189)) (lf 62125695672361) (lf 53331750412361) (lf 16980599003)) (node (node (lf 10256632915856606773254) (lf 14362894422) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1531963) (lf 118211594469526) (lf 3490077)) (node (node (lf 1351843) (lf 2064491) (lf 1351843) (lf 1351843)) (lf 1153027620231151776) (lf 1044961022799544484) (lf 3342667))) (node (node (node (lf 10000375941) (lf 1335326) (lf 10000375941) (lf 10000375941)) (lf 1532079) (lf 8560226109437932765320) (lf 131407143362735)) (node (node (lf 113259362508934) (lf 131952670539816) (lf 113259362508934) (lf 113259362508934)) (lf 132504104607917) (lf 123709085573265) (lf 25636585582)) (node (node (lf 10738647188) (lf 117661166649416) (lf 10738647188) (lf 10738647188)) (lf 4362575917) (lf 53332555767885) (lf 3506473)) (node (lf 125905692598437) (lf 42336097181701) (lf 1071984270166769830) (lf 3440987))) (node (node (node (lf 4765048839) (lf 2031646) (lf 4765048839) (lf 4765048839)) (lf 11611185293) (lf 7315529805) (lf 132507191877809)) (node (node (lf 10134659219) (lf 16912908340) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 6107603027) (lf 1157561459784024256)) (node (node (lf 6241394709) (lf 16644735060) (lf 6241394709) (lf 6241394709)) (lf 4362592311) (lf 122610177982670) (lf 3408183)) (node (lf 56628540153895) (lf 117111747289221) (lf 136904835899561) (lf 3424615))) (node (node (node (lf 9740061023700435124228) (lf 14227767331) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819243183) (lf 7449731143) (lf 2056419)) (node (node (lf 12147925139) (lf 109964048269376) (lf 12147925139) (lf 12147925139)) (lf 99517749035156) (lf 1531274456545656852) (lf 3547567)) (node (node (lf 53328528793617) (lf 16913268832) (lf 53328528793617) (lf 53328528793617)) (lf 11806208975238779502624) (lf 1153045214564843680) (lf 3178821)) (node (lf 127005875298439) (lf 98531217785703672605851654) (lf 1941739) (lf 3539313)))) (node (node (node (node (lf 1089541) (lf 100065222246416) (lf 1089541) (lf 1089541)) (lf 128104447385737) (lf 1477224663142154308) (lf 1957999)) (node (node (lf 112711552868493) (lf 100066832859176) (lf 112711552868493) (lf 112711552868493)) (lf 62126769446953) (lf 53331750395977) (lf 141304224768189)) (node (node (lf 12282159239) (lf 15302418532) (lf 12282159239) (lf 12282159239)) (lf 12685107379) (lf 14967087323) (lf 3490079)) (node (node (lf 1351717) (lf 2064632) (lf 1351717) (lf 1351717)) (lf 1597507) (lf 56631493189671) (lf 3424597))) (node (node (node (lf 13221666949) (lf 12885426206) (lf 13221666949) (lf 13221666949)) (lf 3288703013) (lf 12175328519692063703106) (lf 1974385)) (node (node (lf 1187857) (lf 105565196386356) (lf 1187857) (lf 1187857)) (lf 7084346957107568115856) (lf 114912724066449) (lf 210014909087806)) (node (node (lf 2080595987) (lf 13422649416) (lf 2080595987) (lf 2080595987)) (lf 139100906021045) (lf 123709890978005) (lf 3244331)) (node (lf 99517413499013) (lf 55531042086981) (lf 128108608659657) (lf 3440993))) (node (node (node (lf 10134610055) (lf 12080021539) (lf 10134610055) (lf 10134610055)) (lf 15906218125) (lf 7315628109) (lf 9445818464107210014896)) (node (node (lf 10403111059) (lf 109963377180726) (lf 10403111059) (lf 10403111059)) (lf 33538661834789) (lf 6107586579) (lf 3195139)) (node (node (lf 10478164998020239933460) (lf 126458199326806) (lf 10478164998020239933460) (lf 10478164998020239933460)) (lf 4228341791) (lf 193520556802080) (lf 3522871)) (node (lf 88858040197222780681601030) (lf 8412634141899923931268) (lf 132506789159081) (lf 3178861))) (node (node (node (lf 11342520455) (lf 15033172003) (lf 11342520455) (lf 11342520455)) (lf 16040452263) (lf 14027448519) (lf 1859763)) (node (node (lf 14295408773) (lf 125357211287616) (lf 14295408773) (lf 14295408773)) (lf 34638307581975) (lf 120960574963860) (lf 3326217)) (node (node (lf 6510092321) (lf 131956697071716) (lf 6510092321) (lf 6510092321)) (lf 1441187619047604256) (lf 15504023779) (lf 3293511)) (node (lf 8486322024707295297670) (lf 113812943986823) (lf 1941613) (lf 3252619))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359103) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920688686960707141640) (lf 118211393151111) (lf 13429720636300764741676)) (node (node (lf 13490004101) (lf 15436374118) (lf 13490004101) (lf 13490004101)) (lf 1450033) (lf 16040714439) (lf 2097401)) (node (node (lf 30238650327059) (lf 16644571200) (lf 30238650327059) (lf 30238650327059)) (lf 11437260579116744491030) (lf 188022327492678) (lf 3522835)) (node (node (lf 123708011454609) (lf 131956831289446) (lf 123708011454609) (lf 123708011454609)) (lf 141300197744817) (lf 1603336999258325028) (lf 3457353))) (node (node (node (lf 2483200005) (lf 117657408552976) (lf 2483200005) (lf 2483200005)) (lf 1044931881915957384) (lf 114912455614661) (lf 7584210991)) (node (node (lf 25840603766799) (lf 116559507521576) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849705) (lf 53331750363153) (lf 139104127525053)) (node (node (lf 963870385950048390) (lf 16107044931) (lf 963870385950048390) (lf 963870385950048390)) (lf 9224227824150620029082) (lf 16846151899) (lf 3227943)) (node (lf 55528894308389) (lf 1614019) (lf 1612349146650951718) (lf 3408215))) (node (node (node (lf 2617319431) (lf 14362001438) (lf 2617319431) (lf 2617319431)) (lf 7315234853) (lf 1794255) (lf 1657386792662171728)) (node (node (lf 7674638247921714299016) (lf 117659824472116) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691421747) (lf 132505178546321) (lf 141304224686273)) (node (node (lf 12483518610) (lf 117661971955796) (lf 12483518610) (lf 12483518610)) (lf 864795044787683500) (lf 139103322218701) (lf 3375413)) (node (lf 8412490009117514285188) (lf 117111747322053) (lf 136904835915977) (lf 3375461))) (node (node (node (lf 13356032135) (lf 12886237248) (lf 13356032135) (lf 13356032135)) (lf 7449485359) (lf 14832738501) (lf 1007715)) (node (node (lf 3556941843) (lf 126456051843126) (lf 3556941843) (lf 3556941843)) (lf 1387141674136125460) (lf 14430134419) (lf 3326211)) (node (node (lf 10551816850933027127310) (lf 16913186902) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 106115691372719) (lf 123710025113761) (lf 3375425)) (node (lf 127005338443943) (lf 56630151028807) (lf 9150634525732254580904) (lf 3342703)))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (lf 1333091880732508168) (lf 8486430125394151096454) (lf 139104396091597)) (node (node (lf 110512261177481) (lf 16107044899) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446959) (lf 16040714383) (lf 1007707)) (node (node (lf 47830836371463) (lf 14227767363) (lf 47830836371463) (lf 47830836371463)) (lf 100617260679318) (lf 1540278906820018198) (lf 3375389)) (node (node (lf 319523) (lf 16108052592) (lf 319523) (lf 319523)) (lf 141300197630113) (lf 130307497435301) (lf 3195211))) (node (node (node (lf 10000343173) (lf 16644177936) (lf 10000343173) (lf 10000343173)) (lf 1417379) (lf 128106595131529) (lf 132507192058063)) (node (node (lf 96216999387271) (lf 126455112319016) (lf 96216999387271) (lf 96216999387271)) (lf 106114751766697) (lf 132505178595529) (lf 1139548160517701820)) (node (node (lf 10805747849) (lf 2064451) (lf 10805747849) (lf 10805747849)) (lf 4094124085) (lf 53332555817045) (lf 3408169)) (node (lf 88255274378863047984037892) (lf 1613893) (lf 1071984270166999238) (lf 3539287))) (node (node (node (lf 4764852231) (lf 876574) (lf 4764852231) (lf 4764852231)) (lf 12685025453) (lf 1679437) (lf 1657386792527724592)) (node (node (lf 1204243) (lf 12080472116) (lf 1204243) (lf 1204243)) (lf 3691405331) (lf 8855446076609906966672) (lf 141303956119745)) (node (node (lf 6241345557) (lf 14227955796) (lf 6241345557) (lf 6241345557)) (lf 4362592315) (lf 123710025195735) (lf 3506485)) (node (lf 30239724216359) (lf 117111478853765) (lf 132506789388489) (lf 3539301))) (node (node (node (lf 40133315338245) (lf 1597603) (lf 40133315338245) (lf 40133315338245)) (lf 7449468943) (lf 1695823) (lf 811059)) (node (node (lf 5704425477) (lf 16912924726) (lf 5704425477) (lf 5704425477)) (lf 103915996881045) (lf 1531274456545771540) (lf 3449251)) (node (node (lf 4362346527) (lf 15772418144) (lf 4362346527) (lf 4362346527)) (lf 105015844192430) (lf 1153045214564942032) (lf 3506497)) (node (lf 100617059360903) (lf 56630687948871) (lf 909419) (lf 3457393)))) (node (node (node (node (lf 1335443) (lf 9663963152) (lf 1335443) (lf 1335443)) (lf 128104447402121) (lf 40136939708425) (lf 8855504637150434525356)) (node (node (lf 3020038157) (lf 2064419) (lf 3020038157) (lf 3020038157)) (lf 35737416605713) (lf 62127843434569) (lf 16980598971)) (node (node (lf 10256777031044682629126) (lf 15033172035) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 4228358203) (lf 122060220711062) (lf 3522845)) (node (node (lf 1368227) (lf 2064619) (lf 1368227) (lf 1368227)) (lf 9445602264933595480224) (lf 1062975421309026468) (lf 3359055))) (node (node (node (lf 11074117765) (lf 11274616862) (lf 11074117765) (lf 11074117765)) (lf 1532067) (lf 1044945627757707400) (lf 1080995317913796814)) (node (node (lf 927837190414786694) (lf 16644374568) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030833297) (lf 132505178595473) (lf 210014909087806)) (node (node (lf 10067542152) (lf 123158724870216) (lf 10067542152) (lf 10067542152)) (lf 4094074925) (lf 6510321749) (lf 3522857)) (node (lf 99517145063557) (lf 55531042054213) (lf 1071983720075411622) (lf 3318163))) (node (node (node (lf 10134560903) (lf 2064414) (lf 10134560903) (lf 10134560903)) (lf 15906218149) (lf 6241755205) (lf 132507057856721)) (node (node (lf 10403094675) (lf 105565330604086) (lf 10403094675) (lf 10403094675)) (lf 12550856883) (lf 5704933395) (lf 9482761497348356702400)) (node (node (lf 6241624097) (lf 16913170516) (lf 6241624097) (lf 6241624097)) (lf 4362592303) (lf 1843297) (lf 3424567)) (node (lf 56627600613383) (lf 125907840311429) (lf 128108474212521) (lf 3457383))) (node (node (node (lf 9740205138888510980100) (lf 14228414548) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16040468655) (lf 5302181903) (lf 2056403)) (node (node (lf 14295408787) (lf 116561118134336) (lf 14295408787) (lf 14295408787)) (lf 846776247694688404) (lf 121510330785941) (lf 3383707)) (node (node (lf 53330676293663) (lf 126459138850916) (lf 53330676293663) (lf 53330676293663)) (lf 1441187619047702576) (lf 1153045214430625952) (lf 3342661)) (node (lf 6715398561535624495238) (lf 98531217821735768159698950) (lf 1958123) (lf 3359091)))) (node (node (node (node (lf 1409359877) (lf 105562780467216) (lf 1409359877) (lf 1409359877)) (lf 792726454291169416) (lf 12101424440460528091144) (lf 7584211047)) (node (node (lf 94567664820356) (lf 105564391079976) (lf 94567664820356) (lf 94567664820356)) (lf 62125695639569) (lf 62127843418185) (lf 139105067180221)) (node (node (lf 14429642887) (lf 15435874371) (lf 14429642887) (lf 14429642887)) (lf 12685107355) (lf 14832853203) (lf 3522847)) (node (lf 29140078370853) (lf 565315) (lf 61029808136231) (lf 3473749))) (node (node (node (lf 13221798021) (lf 548894) (lf 13221798021) (lf 13221798021)) (lf 4094042157) (lf 1695949) (lf 62129856946257)) (node (node (lf 18143082831881) (lf 12080144436) (lf 18143082831881) (lf 18143082831881)) (lf 8855301943827497320616) (lf 132506252353741) (lf 141304224751857)) (node (node (lf 3959676955) (lf 15772221512) (lf 3959676955) (lf 3959676955)) (lf 106115557138605) (lf 139103322218715) (lf 3309867)) (node (lf 125906229502117) (lf 55530505150469) (lf 128108608659625) (lf 3473761))) (node (node (node (lf 11208351879) (lf 12080930868) (lf 11208351879) (lf 11208351879)) (lf 8707709976289488437388) (lf 14027432133) (lf 8892402629997261095088)) (node (node (lf 12013723795) (lf 116560447045686) (lf 12013723795) (lf 12013723795)) (lf 29140480991253) (lf 14430150867) (lf 3227907)) (node (node (lf 10478164998020239884300) (lf 14362173526) (lf 10478164998020239884300) (lf 10478164998020239884300)) (lf 4228309039) (lf 1585320401323032608) (lf 3359035)) (node (lf 88859811084653856798556166) (lf 8412670170696942895236) (lf 136904835670185) (lf 3309933))) (node (node (node (lf 13490004103) (lf 15033720928) (lf 13490004103) (lf 13490004103)) (lf 12819226767) (lf 14966989007) (lf 1728691)) (node (node (lf 14295670933) (lf 126456722931776) (lf 14295670933) (lf 14295670933)) (lf 1396149973036711974) (lf 117112082825364) (lf 3211535)) (node (node (lf 53330676293649) (lf 16644866148) (lf 53330676293649) (lf 53330676293649)) (lf 1441187618913386528) (lf 8634112179769926238370) (lf 3342663)) (node (lf 1384489) (lf 127008023060679) (lf 62129722662989) (lf 3449251))))) (node (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (lf 1333091880732508196) (lf 127007486173319) (lf 139104396091621)) (node (node (lf 110512261111941) (lf 1925155) (lf 110512261111941) (lf 110512261111941)) (lf 35737416622121) (lf 13893165199) (lf 2040040)) (node (node (lf 47830836371475) (lf 16913006656) (lf 47830836371475) (lf 47830836371475)) (lf 105015642841255) (lf 188022327492630) (lf 3211543)) (node (node (lf 123158188531856) (lf 16644882534) (lf 123158188531856) (lf 123158188531856)) (lf 141300197744801) (lf 1603340847750348836) (lf 3490121))) (node (node (node (lf 4630683653) (lf 123154966773776) (lf 4630683653) (lf 4630683653)) (lf 1044931881915941000) (lf 128106595147973) (lf 7449927759)) (node (node (lf 43432789811215) (lf 117659019165736) (lf 43432789811215) (lf 43432789811215)) (lf 106114751783057) (lf 62127843385361) (lf 1153060609606910172)) (node (node (lf 10805764245) (lf 16107724912) (lf 10805764245) (lf 10805764245)) (lf 1548349) (lf 14967070875) (lf 3309863)) (node (lf 55528088969221) (lf 1630403) (lf 13208364209366475784230) (lf 3424599))) (node (node (node (lf 4764803079) (lf 15033171998) (lf 4764803079) (lf 4764803079)) (lf 7315365933) (lf 1794243) (lf 1657386792662171696)) (node (node (lf 7674638256168252850316) (lf 123157382692916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3959857203) (lf 132506252353681) (lf 141304224555201)) (node (node (lf 14631002258) (lf 123159530176596) (lf 14631002258) (lf 14631002258)) (lf 1135012671898730668) (lf 139103053717709) (lf 3391797)) (node (lf 8412526037914533249156) (lf 125907840344261) (lf 136904835915945) (lf 3391845))) (node (node (node (lf 7305658333200028598407) (lf 548899) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228243495) (lf 15906480325) (lf 1007699)) (node (node (lf 5704425491) (lf 12214689846) (lf 5704425491) (lf 5704425491)) (lf 1387137825643986964) (lf 8043744303020015894674) (lf 3350935)) (node (node (lf 10551816850933027094542) (lf 125359358771296) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 105565935583414) (lf 141302345490593) (lf 3408193)) (node (lf 100616656707719) (lf 56630687899719) (lf 9150666052579047833768) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (lf 1333091880732491784) (lf 8486466157489704943750) (lf 139104396091565)) (node (node (lf 13490266249) (lf 16107462768) (lf 13490266249) (lf 13490266249)) (lf 35737416605737) (lf 8781650092566125265038) (lf 1007675)) (node (node (lf 47832447049751) (lf 14228676692) (lf 47832447049751) (lf 47832447049751)) (lf 104465886920854) (lf 122060220809414) (lf 3391773)) (node (node (lf 417827) (lf 2031723) (lf 417827) (lf 417827)) (lf 869299194305052832) (lf 1062977070778040516) (lf 3244363))) (node (node (node (lf 11074084997) (lf 16912613392) (lf 11074084997) (lf 11074084997)) (lf 1532077) (lf 1044949476249747652) (lf 132507192058031)) (node (node (lf 113809185431687) (lf 11275165736) (lf 113809185431687) (lf 113809185431687)) (lf 132503030833321) (lf 114912858284177) (lf 1153060608667254972)) (node (node (lf 87970997764232) (lf 2064579) (lf 87970997764232) (lf 87970997764232)) (lf 35738221977645) (lf 6510321755) (lf 3424553)) (node (lf 99517413531813) (lf 46734412161093) (lf 1071984270166999206) (lf 3359067))) (node (node (node (lf 2617434119) (lf 1925150) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 5436448837) (lf 141303419363565)) (node (node (lf 1543675923) (lf 131953475846196) (lf 1543675923) (lf 1543675923)) (lf 12282405043) (lf 1728595) (lf 141303419248833)) (node (node (lf 6241624091) (lf 15772319828) (lf 6241624091) (lf 6241624091)) (lf 35738356211759) (lf 123710025162959) (lf 3522869)) (node (lf 56628003282983) (lf 125907571875973) (lf 132506789388457) (lf 3359079))) (node (node (node (lf 40134925950981) (lf 13422362659) (lf 40134925950981) (lf 40134925950981)) (lf 91277957943850287122137102) (lf 5436465223) (lf 679987)) (node (node (lf 5704687637) (lf 12885450816) (lf 5704687637) (lf 5704687637)) (lf 103366241173668) (lf 1531270608053633044) (lf 3482023)) (node (node (lf 6509830175) (lf 131956428636256) (lf 6509830175) (lf 6509830175)) (lf 1581121) (lf 1013431976714698912) (lf 3522881)) (node (lf 127005875364007) (lf 56630687883271) (lf 876643) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 10939924496) (lf 1597587) (lf 1597587)) (lf 97318121808009) (lf 44535120453641) (lf 9298240007368015970476)) (node (node (lf 5167521805) (lf 2064547) (lf 5167521805) (lf 5167521805)) (lf 62126769446957) (lf 62128917192783) (lf 16846119099)) (node (node (lf 12282159251) (lf 15033983072) (lf 12282159251) (lf 12282159251)) (lf 94905178124558541550665754) (lf 1794139) (lf 3359007)) (node (node (lf 1466531) (lf 16644964464) (lf 1466531) (lf 1466531)) (lf 1153027620231053472) (lf 1062977070777794724) (lf 3375445))) (node (node (node (lf 13221601413) (lf 12080021534) (lf 13221601413) (lf 13221601413)) (lf 1053944579064430754) (lf 1044949476249747592) (lf 1080995317913600174)) (node (node (lf 113261375783055) (lf 16912810024) (lf 113261375783055) (lf 113261375783055)) (lf 106114751733905) (lf 123709085556937) (lf 25636585534)) (node (node (lf 10738647176) (lf 125357748158536) (lf 10738647176) (lf 10738647176)) (lf 106115557187765) (lf 6510321741) (lf 3162411)) (node (lf 125906229469349) (lf 46734143692805) (lf 132506789404901) (lf 3375457))) (node (node (node (lf 11208302727) (lf 11274616867) (lf 11208302727) (lf 11208302727)) (lf 12684992653) (lf 7315497029) (lf 141303419314385)) (node (node (lf 12013707411) (lf 12214362166) (lf 12013707411) (lf 12013707411)) (lf 12282388627) (lf 6107619411) (lf 3162371)) (node (node (lf 6241624085) (lf 123159664394326) (lf 6241624085) (lf 6241624085)) (lf 4362592287) (lf 193520556802128) (lf 3473719)) (node (lf 56628540203047) (lf 125908377182341) (lf 136905372803273) (lf 3506535))) (node (node (node (lf 9731907719) (lf 14362001443) (lf 9731907719) (lf 9731907719)) (lf 12819226791) (lf 7449731087) (lf 2056371)) (node (node (lf 117110136283283) (lf 117660629778496) (lf 117110136283283) (lf 117110136283283)) (lf 103366241058964) (lf 121510330671253) (lf 3178761)) (node (node (lf 4362346513) (lf 15301697636) (lf 4362346513) (lf 4362346513)) (lf 1441187619047702560) (lf 1859683) (lf 3211591)) (node (lf 8486322024707362447522) (lf 118211393167559) (lf 1925347) (lf 3391859)))) (node (node (node (node (lf 2483101701) (lf 13087408144) (lf 2483101701) (lf 2483101701)) (lf 1044931881915957412) (lf 1477220814650114056) (lf 62129856897103)) (node (node (lf 112159850864772) (lf 11274838056) (lf 112159850864772) (lf 112159850864772)) (lf 62126769446929) (lf 62128917192781) (lf 139105067049149)) (node (node (lf 14429905047) (lf 15436636262) (lf 14429905047) (lf 14429905047)) (lf 16845873339) (lf 16846135515) (lf 3178789)) (node (lf 24741763391493) (lf 581699) (lf 1612349146651181126) (lf 3490133))) (node (node (node (lf 7231862348606289805445) (lf 1597470) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315267629) (lf 1679555) (lf 62129856946225)) (node (node (lf 82209907429036952849072136) (lf 13087703092) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8855234388183685070992) (lf 123709085556881) (lf 141304224751841)) (node (node (lf 6107160603) (lf 131954818023496) (lf 6107160603) (lf 6107160603)) (lf 139101174472885) (lf 139103053766869) (lf 3326251)) (node (lf 125905692565637) (lf 55531042021381) (lf 136905372803303) (lf 3490145))) (node (node (node (lf 13355835527) (lf 12214255651) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 14832771277) (lf 9445818464107209818288)) (node (node (lf 14161207443) (lf 117659958689846) (lf 14161207443) (lf 14161207443)) (lf 33538661720085) (lf 14698586323) (lf 3252619)) (node (node (lf 34636831121431) (lf 15772336214) (lf 34636831121431) (lf 34636831121431)) (lf 4228309023) (lf 193520556703776) (lf 3391803)) (node (lf 88859811120685952352403462) (lf 8412670172895966150788) (lf 9150666052579048063176) (lf 3342701))) (node (node (node (lf 110512261111943) (lf 15301640227) (lf 110512261111943) (lf 110512261111943)) (lf 16040583343) (lf 16040730831) (lf 137454121795762)) (node (node (lf 117110136283269) (lf 12885778496) (lf 117110136283269) (lf 117110136283269)) (lf 1396149973036711958) (lf 990909030104334484) (lf 3244303)) (node (node (lf 12953329809) (lf 16913301604) (lf 12953329809) (lf 12953329809)) (lf 106115691421857) (lf 1876069) (lf 3375433)) (node (lf 22542605918217) (lf 118210990497927) (lf 62129722662957) (lf 3187075))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26760b6835106ed 0x14124cfc3e70a09 0x1ff43dd49a187da 0x2696167830a9347) (w 0x141a4d3c1b505ed 0x199c35b49a989a2 0x1f1e40187c69357 0x201c3d149ad8fd2)) (q (w 0xc024d8c77f135f 0x1f543ac85a30cda 0x1ea43d586ef0de2 0x1bbe1f381d30a16) (w 0xbf24d9c8070ea1 0x6b4114835d039a 0x1b6436f871f0e76 0x1c7e00286d70dba))) (q (q (w 0x1ad24dac67b0b5d 0x2bc06249b78c3a 0xf6a057c44b0142 0x13e427d86070076) (w 0x26e626f86930d4e 0xbfa06ac0d50289 0x26f635b89bb8cd2 0x1bb4378880b0eb2)) (q (w 0x22d24dfc7a70f56 0x1dc03d882d0532 0x270e33785069383 0x1a9c4e2c67509f5) (w 0x43c16282fe938f 0x272e40388049393 0x134408789bf0a0d 0x153c1fb8514939b)))) (q (q (q (w 0x3fc1e684fc939f 0x274e33286ba93a3 0x275637a88050d71 0x275e36086bf11f1) (w 0x275c4b986cd120d 0x276e2bc859e93b3 0x1ee4387c8030e1d 0x277e07e84fa93bb)) (q (w 0x1d924f0c5dd0d11 0x1e5a4f1c37313aa 0x167a4f2c7a3100e 0x1ff438849d393a6) (w 0xb86170815d0e92 0x1e324f3c8030ecd 0x10ec37e878d9002 0x27a640387b68dfb))) (q (q (w 0x27b62af89eb900a 0x27be28289e509dd 0x1fd637a87f50ce1 0x1d9437a88050d6d) (w 0x1d263fe874893e3 0x27ce37587b90ab9 0x19a4fac7b70abd 0x1fbc3d449f787fe)) (q (w 0x26cc3a249f98faa 0x27f6335858493f7 0x1ee44ffc8030f31 0x280e3db85589403) (w 0x1e8a502c5d50b1d 0x281e28289e993d2 0x15644eac9d50f6d 0x282e1fe85b09413))))) (q (q (q (q (w 0x1db4506c7c10f7d 0xde4508c55f141f 0x279e4f387469427 0x28342ae4a1586e6) (w 0x1bac3a382e6942f 0x286e1fe85129433 0xb9a4f9c9f30f31 0x1ff43cd4a1d803a)) (q (w 0x1c460ae84f10e22 0x1e7c378874d05cd 0x287e33386b28f37 0x27b435b4a218a0a) (w 0x28961e284f89447 0xdf2513c76706f9 0xffc28a4a299422 0x28b61a986b69457))) (q (q (w 0xdea517c8070ec9 0x28c640286f50eca 0x1d92089c7070225 0x1d2417547079366) (w 0x1a223a4c3730ed2 0xab411b4a338bae 0x28de1e28500946b 0xbf251cc2b90731)) (q (w 0x13042ba4a3b8ea2 0x5644ee8560947b 0x27763dc855e82b3 0x1f3c51fc8070fcd) (w 0x290e2ee86869483 0x291646880fd12a5 0x1c22523c6070d5d 0x1c1c1bd46e38dc6)))) (q (q (q (w 0x1c4e37887128e13 0x29264aa80fd11a5 0x292e46780fd12a1 0x10ec39e87b50f21) (w 0x79c1864a4d8452 0x3dc16982f0949f 0x11d423b8a2094a3 0x288615c839088ef)) (q (w 0x1aaa529c3ff0031 0xc9c3554a55867e 0x8a4373873e94af 0x29664d584f08e7f) (w 0x141252dc4dd09f5 0x79c1874a5d9356 0x2986336858494bf 0x8da531c3e10a09))) (q (q (w 0x28441bd4a658d2a 0x299e30e86b89423 0x1efc378876d06f5 0x10d422e84368f7f) (w 0x1c2e373870a94d3 0x1d1a535c24b046d 0x24ac00c4a6d9006 0x1834357492b9126)) (q (w 0x1e7c3e0874c94df 0x1e6e3cd84ee94e3 0x29ce3e487ef0f39 0xc3a53ac58509de) (w 0x28bc4024a7783c2 0x28c651886b894f3 0x279c1be4a7b8c3a 0x29fe4f984f294fb)))))) (q (q (q (q (q (w 0x294a3cfc7c10f3d 0x60c47b4a53874e 0xae41134a8192ae 0x1bd44028a669507) (w 0x15e42c287c5150b 0x2a262b386aa950f 0x2a2e0c981950445 0x28aa546c5fb0d5d)) (q (w 0x201c3e74a8f8a9a 0x2a4e34686b69523 0xc3254ac6070cb1 0x19a435b4a978cfa) (w 0x2a6e34985289533 0x13ba54ec5450ad9 0x1cf41144a9f8cde 0x28fe51f88048e7b))) (q (q (w 0x892550c6b90c96 0x112a551c5c903d6 0x15d4241851b08ca 0x19a41734aa58ae6) (w 0x1bac40287470d6e 0x1f3c2cf4aa78dea 0x2aa62bc861d0dea 0x2aae15681af044d)) (q (w 0x2ab630782af0cc5 0x2014557c9ab0a0d 0x892402c6f50f46 0x49411b80610542) (w 0x2aac54580dd05a2 0x20cc41f80189557 0x65c18688609067 0xae4112483f832a)))) (q (q (q (w 0x1c1c1bb4ab18bb6 0xa6c53e82ea9567 0xd4c1bb4ab5834a 0x1d1c3758767156f) (w 0x157255cc2c505ca 0x22c09b4abb82f2 0x1a6634c867e957b 0xdda55fc35305f9)) (q (w 0x2acc17e4ac18eca 0x200c3964ab386a6 0xb8c10387478e8e 0x4d2561c1a50536) (w 0x1da2562c10301c6 0x164a563c72f0ffa 0x1a5c33f4ac98796 0x1bd43d185048d2f))) (q (q (w 0x2b3633782e49597 0x1f82567c5a90d0d 0x1e36315843b0f1a 0x1eac52e4ad186aa) (w 0x1d6437686f11016 0x1bb61a982fd0eaa 0x202c378c7fd0f4d 0x28b456ac50515a7)) (q (w 0x1bb637686690cde 0x2b5e0ba835706f5 0x1eec56cc7fd0f05 0x157c56ec42115b7) (w 0x202c3fe875495bf 0x2b8635b82fd0eab 0x1cec571c7fb0db9 0xd0c11b4ae5800a))))) (q (q (q (q (w 0x2ba63fe872e95cf 0x1e3a573c33b15cd 0x2b8e21d800515c6 0xb8a575c0290415) (w 0xb3c1794aed858a 0x2bc6565879695df 0x2bce3cc88030f01 0x158237ac6f51475)) (q (w 0x1bd43db4a3b8a6a 0x2bde308858e95eb 0xbf257cc6110b21 0x5ec1bd4afb858a) (w 0x2bfe0d2858495fb 0x288a580c9eb0d6d 0x1b9c3724a2386ae 0x1b9e16980e08dcb))) (q (q (w 0x1eaa581c36f0da1 0x2c163ac87ab8f82 0x8da583c1a5040d 0xd4c57d4b0985aa) (w 0x2c3633584ee9617 0x2c3e29a80ef09d9 0x6942c34b118f2e 0x2c56251855e9627)) (q (w 0x2c5e2ad8a0f06ed 0x23ca58cca070ab5 0x156a58dc8fb076a 0x13442824b1d9402) (w 0x2c864f38376963f 0x2c141804b2385ca 0x1e1e3e08786964b 0x83421087338e66)))) (q (q (q (w 0x157a593c29b0946 0xed42754b298952 0x1b7c36e80049657 0x134457884ec8dbb) (w 0x9dc13883908dbf 0x1984230861895e3 0x138c34b46198cb6 0x23041da88c88d2f)) (q (w 0x2cbe39f87e4965b 0x2cc647183b511b5 0x6540f78b090615 0x2cce07184f29613) (w 0x1cba59ac2cf05dd 0xc8c33f472f9346 0x1cd637987349347 0xbf43adc6f30eb5))) (q (q (w 0x2ce60f28236966f 0x8a23a7c6f30e9d 0x6f459a4ae595ca 0x2cf656d85609677) (w 0x8a259fc4a30835 0x1e3c21d473b8e76 0x2d0619b82368f1f 0x1ef43f6c7ef0fd9)) (q (w 0x2d162b0864d1687 0xed42b08adb0835 0xed420d4b478946 0x2d2e29a8a7e9693) (w 0x1e025a6c4a314fd 0xa6c5834b4f8f8e 0x2d4e3e3872c96a3 0x1dbc32686f30fe5))))))) (q (q (q (q (q (q (w 0x2d5601c82f08de7 0x1e125abc25105e1 0x128c51d47858fde 0x2d6657984ee9477) (w 0x20825adc6691459 0x13ca410c4a30952 0x1bae1d686eb0f32 0x2ad25aec6130b21)) (q (w 0xeb42774b5f8662 0x14d42ad4b618b26 0x2d9629984ea96c7 0x1b5e36c86d70009) (w 0x13b236cc5350dbd 0x2da60718b678a6a 0x1cc25b5c3e10dbd 0x2c9428447318fde))) (q (q (w 0x2dbe081850a96db 0x2cba5b8c3510605 0x1adc135862b069a 0x28bc3d14b2f8d66) (w 0x2dce1eb8592945f 0x82a5bac54b09fd 0x27a42af4b77834a 0xf5c2804b798a16)) (q (w 0x14d40bd8b1896f7 0x1b6607786d896fb 0x1caa5bfc77f1691 0x1d463a88b81900e) (w 0x27325c1c3571425 0x27cc5874b8586be 0xb8a5c3c4d10a6a 0x5bc2ad4b219642)))) (q (q (q (w 0x2e2e26e85109713 0x4e205ac2790169 0x40c2844b8d811e 0x2d0619e8b40971f) (w 0xd1a5c8c251068d 0xb925c9c22b0466 0x1c1c1814b9593f6 0x119c2c84b9786f6)) (q (w 0xeb42804b998b26 0x2e7626e84fc9737 0x1ada5cfc8070f89 0x19b42c14ba186ae) (w 0x167a5d2c2e71747 0x92c1774ba78cd6 0x2ea612786a90cee 0x29325d5c61d0d65))) (q (q (w 0x202a5d6c13d027e 0x8bc1b44baf8ffa 0x15ec2d84bb18456 0x2bcc2114bb38b72) (w 0xb3c5aa8b3495e7 0x138c2a6850e96ab 0x4842728512976b 0xed44fe84ee976f)) (q (w 0x26a44f284ec9773 0xcfc4ca8b4093cb 0x2c6e58d84ee9777 0x8bc16881c505dd) (w 0x2efe40187d0977b 0x2f0603180650619 0x2cd406980391255 0x18da5e1c2cf05e2))))) (q (q (q (q (w 0x18a45264bc5890a 0x19ac2d14bc78c4e 0x2f2e4d8841e9793 0x1a1a5e6c57b0b5d) (w 0x1ff43f54bcf8b8a 0x2f4613b81f88fd7 0x2f4e33e8a970616 0x4da5eac7e70c95)) (q (w 0x2f045e84bd780ae 0x47c289830d0616 0x4e401782f297a3 0x19bc2864bd981f2) (w 0x2f6e3ab87a9060a 0x1d5c35d86690609 0x1f543fe87ef1016 0x26b43234bdd8fa6))) (q (q (w 0x2f8630e859e97bf 0x167a5f1c61d0c8d 0x43c5ed4be58cca 0x12dc2ba4bdb86be) (w 0x2f742d04be78a8a 0x2fa609f851897bb 0x1aa25f5ca730b01 0x201c3864bed8bf6)) (q (w 0x4fc5f4815b0f5e 0x2ebc3e9470d89ae 0x2fa61768594975f 0x1e623eac7ef0fa9) (w 0x2cb42774799977e 0x20fa5dfc41109a2 0x2f465e8883f823e 0x2fbe258854f0ae5)))) (q (q (q (w 0x25423e7cb810f9d 0x2eb25c0c9310bae 0x2945724bf1814a 0x59c09e813b0146) (w 0x16d2051c16b02c6 0x72c30d8bf387c2 0x144c2d4830c97eb 0x72c081830c97ef)) (q (w 0x1f263f787c897f3 0x2fee09b802d0265 0x1a225fec5b90d0d 0x30063648bff8b7e) (w 0xbcc17883191721 0x1e0e3f587829723 0xbc23f5c271072d 0x38c3558c038cee))) (q (q (w 0x301627584ef0a56 0x66c33b8bed0b0d 0x8da5f6c2f705e2 0xe641b183650566) (w 0x7bc1844c078726 0x302e5e485089813 0x26a2606c363046d 0xbc17b4c0f95a6)) (q (w 0x181c3544c11805a 0x254430e894a9827 0x25841f3893e982b 0x306630e85a0982f) (w 0x14242c28b9f0f45 0x2e7e2bc83e7076a 0x16c2535c27314d5 0xb445354c1b80b2)))))) (q (q (q (q (q (w 0x30761cc82f105ee 0xbba60fc0fd09f9 0x129c2114c218cf6 0x309633d82f29847) (w 0x307a613c275072d 0x11842ba4c2989ba 0x1b9637280049857 0x56c0ae80951759)) (q (w 0x74c4c34c2d82d6 0x30c62a68514985f 0xc22619c0710845 0xc3261ac3650fd6) (w 0xc641b44c3783e6 0x30ee0e082f29873 0x13bc275814d02c5 0x201c3fe87970e32))) (q (q (w 0xed428387a30f4e 0x9ec184471989a2 0x269413b830c8f47 0x18744f147a7859e) (w 0x1a543d3823693c7 0x192c3c18420987b 0x16823c1c4a70c3a 0x1e9c61c4c3f8af2)) (q (w 0x100421b4c41934a 0x2d5e5ab82f29887 0x311600480070249 0x107a623c29b13c5) (w 0xd5c4f14c4996b2 0x72c1a4830e9897 0x313e2b38136989b 0x314614d82991055)))) (q (q (q (w 0x4e2629c31f0cfd 0x1dc43b74c558ad2 0x315e1ab83788edf 0x168a62cc271061d) (w 0x1ab262dc3e70af2 0x2b4c2834c5d8d16 0xb3c62082f095a7 0x13f41e581c498bf)) (q (w 0x1b343424c6185e6 0x20bc14e899898c7 0x208c14e895098cb 0x13042e0843698cf) (w 0x31ae06c867e98d3 0x1ae2636c0610611 0x18742d28c6f975e 0x1ff43e945a587ce))) (q (q (w 0x1ff617c883e8fa7 0x8da638c54309f5 0x16b2639c3410672 0x31641cb4c758af6) (w 0x13444f24c5986ca 0x31de30d85b493cb 0x13f263cc9b10841 0xa744814c7b8062)) (q (w 0x1dc438e4c7d903a 0x31a62008c688e3b 0x31fe42a810f11d9 0x1a9c640c6730b29) (w 0x19dc2f986a89907 0xcfc1c982f1183a 0x250c1da897e983b 0xb3c1698124990b))))) (q (q (q (q (w 0xd412981c4990f 0x17602e80b49913 0x7da05ac1931911 0x17d431c41f7832a) (w 0x18d62fa86348c73 0x1032207c3a7081d 0xeac2be440d874e 0x102e1d3840a8afb)) (q (w 0xf7a273c3a909cd 0xe941ec43df874a 0xf6e1d283da87b3 0x7d21eec3a507b9) (w 0x6540fd41f5832a 0x7e60ca81f883f7 0x185231bc5f50c6d 0x17cc30b46158be6))) (q (q (w 0x7160c981c48c2f 0x71a0e1c1930385 0x64c0e441c78326 0x29ae0c98a6a8393) (w 0x28ca5e2c5f51789 0x17ac3024c898d92 0x180e2f586028c0b 0x77a0edc18d03b5)) (q (w 0x6340ee41df831a 0xf0e1ce83c283bb 0xfd21f8c39f07e1 0xe7c1f943f5873e) (w 0xf061ce83c087e7 0x6b2315c5ed0c55 0x1fc55141ad8316 0x2dc60878b709547)))) (q (q (q (w 0x2a925d4c3431751 0x8d45de4aa5874a 0x26e622389b8977b 0x2f425e3c5ed178d) (w 0x4c0574bd185f2 0x1c7e0c5871e815f 0x12370c6e10009 0x1ba401540058db6)) (q (w 0x34638280d08057 0x8a236dc7370451 0x1d0412442298e72 0x9be3a1826e8493) (w 0xc5a374c75d062d 0x1d8418b47058ebe 0x1cde3c5843a862f 0x10ea39cc7910875))) (q (q (w 0x1e5423c443b8f26 0x1d063d7851888f3 0x14623a1c7b10a31 0x1fdc33845198f66) (w 0x19c63fc86708ebb 0x1ba238bc8070e2d 0x201c23c46e9900e 0x1d06403874088f3)) (q (w 0x1c12015c8030055 0x200c3a147059006 0x1d76401875c8e87 0x9ba124c7ef0491) (w 0x1f0438d426f8fde 0x1c563b887148e37 0x342381c7710e05 0x1ffc36d40d18ee2)))))))) (q (q (q (q (q (q (q (w 0x1cde3ff87368db7 0x8a2002c8010009 0x1fec39042299002 0x1c963fd87248e43) (w 0x1be23afc7fb0ef1 0x1ed43bd46f98f6a 0x1b863da86e08ec3 0x1c0239cc7b50e71)) (q (w 0x1d8c39447018ec6 0x1bee3b186fa8e53 0x62221c4430031 0xe9400c43a98752) (w 0x1d8e4348018874b 0x621cdc39b0031 0xeac00c43a7874e 0x10fe21f80188757))) (q (q (w 0x62223c4470031 0x246c00c47719142 0x1dee48580188ef3 0x623c5c90f0031) (w 0x24bc00c479191e2 0x1e5649380188f27 0x623d7c9130031 0x247c00c47b191b2)) (q (w 0x1ed648b80188f67 0x623e0c8bf0031 0x5c2254019903e 0x1fbe436844a802f) (w 0x112a006c00d0895 0x222c3f740138026 0x15f60cc857c8897 0xe6a3b1c1890ec5)))) (q (q (q (w 0x6641d5439b90d6 0x1dc642c87708757 0x1dea3bcc8810ef1 0x21d43c5477b90e2) (w 0x1e4643287908f17 0x1e523c9c8970f25 0x21e43d74795911e 0x1ec643087b08f5f)) (q (w 0x1ed23d9c8850f65 0x21743e047b590fa 0x6640b80188f83 0x26e23f7cb09061d) (w 0x5d451147f78882 0x2be00380ae8ff3 0x2e923fdc2cf1555 0x45c3c847ff834a))) (q (q (w 0x1c1c1b948018236 0xb8a401c3511392 0x31a2403c1a514c2 0xf341d4481780fa) (w 0x150c27d850109c2 0xb241638ae4903f 0xbac17281a310b3 0x2d5c01781c490c3)) (q (w 0x1f1c403486985e6 0x5c495480794da 0x21b64c8800d0026 0x173426083cf0871) (w 0x46c08b83a49117 0x46c08b892a9143 0x23665d182e2917f 0x23c61a8810f05fd))))) (q (q (q (q (w 0xbfa485c1e90b61 0x244e408890f8eb6 0x1aaa48bcb910611 0x19d448dc61504b2) (w 0x271c27d850108ce 0xeb427e491f8a86 0x3d407d8770924f 0x13042ed8436925f)) (q (w 0x23041f388ca9373 0x13641f486dc9447 0x232a555c5070a16 0xbca584c8cf0c3a) (w 0x2e961678ba3836a 0x15b248dc91b0d4d 0x13841d24c698962 0x59a645c50113be))) (q (q (w 0x59c053816317e2 0x200e198880297e3 0x2e561628b951391 0x26fc4d44c8d86a2) (w 0x46c08b87c0991f 0x29f653e82e29923 0xe4c15382b11819 0xd941cb4c0d8732)) (q (w 0x303463982a71927 0x3256295855a981b 0xdf264bc3ad09fd 0x9f40614c99864e) (w 0xe41774c9b84e6 0x2ef65de82d1193b 0xe4c5d48273046e 0xf0264fcc1d0732)))) (q (q (q (w 0x134c5714ca18ee6 0x128c2114ae389aa 0x2cf659e84229947 0x19ac17b819b0b09) (w 0x329627984eb01c6 0x3292653c2550c29 0xb92652c9ff0f8e 0x2a7e53689ff153e)) (q (w 0x1abc355824f14c9 0x73c0ea8ae494cb 0x327e19f8c9e9953 0xbc401c82550389) (w 0x1abc355867705de 0x32b61b786d29957 0x32be1688bbd05e1 0xac615882a7046d))) (q (q (w 0x15e430e81d30b41 0x125c24f843a9963 0x32d62fe86449967 0x1ae265bc6750a25) (w 0x74c61f46418c82 0x32ee14d837c9973 0x32f62f585ed0c8d 0x32fe0c6818b040d)) (q (w 0x224c4c882b11059 0x330e3e1855e9983 0x1f7639c87dd0c09 0x14b454989eb0ab5) (w 0x331e29684ea998b 0x13b2664c52b1519 0x1edc4ff89cb1356 0x83a665c55b0f72)))))) (q (q (q (q (q (w 0x1a543554ccd80d2 0x3346297855a999f 0x11a40504cd39966 0x335601e83da88d3) (w 0x1ae266bc1d30b45 0xfec2184cd986be 0x33762a38a2499b7 0x2f8266fc0ff09f5)) (q (w 0x5c3c84be18af2 0x2932670c00d0026 0x155c311868f0a66 0x338e54986b90d6e) (w 0x1912672c1d10601 0xd6c35b4ce78bf6 0x6442c1887e99d3 0x272c4de4ceb8316))) (q (q (w 0x26f63e187b70eb6 0x38c27d4ced8aba 0xe561a4839499df 0x33c613182650d69) (w 0x33ce1d0839d09d5 0x1cde39b87db0c05 0x33d62f5823f08a6 0x8fc39bc5eb0e6d)) (q (w 0x33e6013858699ef 0x180a67dc35905f9 0xb2c67d4cfd847e 0xf04372877499f7) (w 0xbc21e0c39d004e 0x17bc2c14775859e 0x17d413d8ae699ff 0x19b42d145f5832a)))) (q (q (q (w 0x340e13182fc9a03 0x30fa682c0510b45 0x1dd2683c26504c2 0x13c6824d09867e) (w 0x342e01385849a0b 0x1602686c45319f9 0x69c67c4d0f8af2 0x3446249878e99f3)) (q (w 0x1f7a689c33f1669 0x34562f58cfd0e7e 0x17c62f885ed0d65 0xd3468bc68f0d6d) (w 0x116e22d85809a33 0x341268dc3fd0b59 0x17ec3534d1d8af2 0x157c23886b29a3f))) (q (q (w 0x33fe2f58cfe9a43 0x82a691c03d0749 0x28342ad4d25804a 0x5c00987789a4f) (w 0x137450d4d29801a 0x34b61a486b69a57 0x3382691c1931a45 0x1f8c3154ce19202)) (q (w 0x17ac2f785808fc7 0x34c634786b49a5f 0x34ce27e84650a95 0x18aa69ac017074d) (w 0x1d7c3c747e58fca 0xa1c147873c8ebf 0x18bc0f785ae9a6f 0x3400987ae9a73))))) (q (q (q (q (w 0xe424afc95f002e 0x2b6c2114d3b86ca 0x83269ec55f15b7 0x318269fc37b158e) (w 0x274416980f716ae 0xffc091851298c3 0x350e3b783769a83 0x15826a2c53512a5)) (q (w 0x27c41bb4d4795ba 0x346668c8a4c93e3 0x32e26a4c6950d59 0x2d6c17f4d4b98de) (w 0x1d945adc9b31396 0x16d46174d4d86f6 0x353e3e7820c985f 0x82a6a8c4030b69))) (q (q (w 0x15e40e9858516a6 0x32e423985a296a7 0x1aca6a9c1d30af2 0x1c040554d558c36) (w 0x12442ac4d5782ce 0x356e21e85509ab3 0x17046aec3fd086d 0x12b425c886c9abf)) (q (w 0x13f423283da9ac3 0x2407b8d6389f6 0x359e222854a9acb 0x7126b4c6950d51) (w 0x1aa26b5cb3516aa 0x35b611b8ae70c1e 0x26946208bb11ad5 0x35ae0098d229883)))) (q (q (q (w 0x11946b7c00d07b5 0x1f626b8c4fb09fa 0xb2c5704d738eb6 0x134c6634ae18d1e) (w 0x1bd637a872a998f 0x34ba6bacac706e5 0x283c2ad4d2f8f8e 0x74c6a785a29aef)) (q (w 0x11ec2644d4f8af2 0xacc15482368993 0x35ee2528d3c9af3 0x35f60cb819305dd) (w 0x34d256dcadb0aad 0xbfa69ac3f707fe 0x15726bfc7651366 0x13744e84d819686))) (q (q (w 0x36161fe85149b07 0x10d26c3c079086d 0x2d6a6c4ca6907be 0x9ec0fa4b5b86a6) (w 0x13ca6c5c5b10b5a 0x29a42664d8d9402 0x17dc2be4d8f886e 0x10dc018842e8afb)) (q (w 0x35361a98d4c8bef 0x36461a981d31a7d 0x13b26c9c3571461 0x365e2ad8d959402) (w 0x145264ecc9d05e1 0xea26ccc3ff0246 0x27ac3594d9b89ca 0xf7c2184d9d8ab6))))))) (q (q (q (q (q (q (w 0x3686249855e9b3f 0x772679ccf31219 0xf6a6d1c73b0e4a 0x1e7c2754da588ce) (w 0x76418047cb8f96 0x11c4237859e9b4f 0x36ae0cd82f29b53 0xe7c1ce841b1211)) (q (w 0x36be0f083089b5b 0x1a226d8c3cb0389 0x36d62eb8db38d96 0x2d8a6dbc4a50abd) (w 0x40c1874b6382f6 0x12ac2b94db98396 0x36f63ae88089b77 0xdaa6dfc6bf0d09))) (q (q (w 0x4e21b3c3670466 0x30721b5c08501f2 0x158c5444dc18d8e 0x370e36186a69513) (w 0x37160b683570e31 0x1a9a6e3c5430a01 0x3c0484dc98c0e 0x2fec09981370202)) (q (w 0x31cc6bc8c929b97 0x1ae26e6cc070672 0xf9c3c14dcf901e 0x374602c840c8f07) (w 0x374e28885130a9e 0x2b7a60dc0571835 0x31dc35c4dd587ce 0x375e4d7850698ef)))) (q (q (q (w 0x15c09a4dd98f6e 0x199c2834ddb861a 0x377e6ec855e9bbb 0x2f826eccdd90ab5) (w 0x2c626f0c7a90faa 0x195c2644de387ce 0x11040508273018a 0x15445d8818706d2)) (q (w 0x19402f82d5061e 0x14446a08bc1080a 0x160202fc4dd0a26 0x7b418746578bf6) (w 0x37363628dcc9bcb 0x1a126f3c0810271 0x1af43424de98d82 0x315e14f8c569bd7))) (q (q (w 0x37b608f8a970a25 0x1a1a6f7c07d0751 0x120c2064df18ba2 0x144c6fac5111be7) (w 0xf942cf4df789ca 0xd5c5334df98c3e 0x37f63db89cb1bf7 0x15826c0cd810c95)) (q (w 0x20409a4dfd9bfa 0x380608789a89bff 0x712701c52b1bb1 0x4e2702c03d0b16) (w 0xbda703c13300aa 0xc401e81390716 0x36c61e68db09c13 0xf0e36b87730785))))) (q (q (q (q (w 0xbcc3b9cb570389 0x383630986ac9c17 0x11cc312868f1499 0x272c28286b90d6e) (w 0x2f244cf4e0f935e 0x182c0de85909793 0x384e08789e49c23 0x14d470ac0ef13c9)) (q (w 0x14d40bd8cca9c2f 0x2e1e0bd8b869c33 0x386e2d68acf0b5d 0x267c30e87ab1b9d) (w 0x38760ba855e9b9f 0x1a0a70fc57b0b21 0x15ec2c74e218b96 0x9fc3d14e238b72))) (q (q (w 0x389626e85128f47 0x389e34286a314b5 0x38a607f80f70ee1 0x31b61678c6d1349) (w 0x375a715c6bd1c41 0x157c3fc87b70cce 0x38be5488c5a9c5b 0x142a718c4910cbd)) (q (w 0x1840fc4e3387ce 0x38de580855a9c6b 0x38e6354852b0d16 0x38ee2dc857b1c35) (w 0x1aca71ec5b90d05 0x91439b4e3f8c46 0xf8c23b84789c83 0x11de4e589af0c46)))) (q (q (q (w 0x142c23cc9f90b3d 0x28fe51f86449c87 0x29d2722c4dd09f1 0x13e2723c579076a) (w 0xd8c5354e498796 0x1dfc2104e4b966a 0x393e2a186ae9c9b 0x13ba0a7c14f02c5)) (q (w 0x6146064e5197d6 0x30361da84f2830b 0xbf2729c5790b05 0xb9272ac18d031e) (w 0xd4c17f4e57858a 0x13e401d84fa9cb3 0x39766df892c9cb7 0x103272fc2c317b1))) (q (q (w 0x348a730c5dd0b8e 0x398e17b82f105a6 0x1b62732c353137d 0x186c71d4e67873e) (w 0x39ae53882e49cd3 0xe6a736c1731651 0x5bc6ec4e6f81f2 0x2cfa739c10f1ce3)) (q (w 0x33ca59fc39d073e 0x2ada679c9ff0a6a 0x39d61988ab782f6 0xbda73bc3f90b59) (w 0x341cd4e79836e 0x3bc1724e7b802e 0xe8c1ce8afe9cfb 0x3a0612a81c29cff)))))) (q (q (q (q (q (w 0x13ba741c08f0269 0x3a161ce83a101de 0x1aa2743c3cb09f9 0x243c3d64e898682) (w 0x36b425189249d17 0x24642e885cb1212 0x1e743c287c91cfe 0x3a361ce83a109d6)) (q (w 0x15ca747c76f06f9 0x1d3c3e64e918966 0x144424185129d27 0x3a5e0c181329d2b) (w 0x296a74cc9bd0ab5 0x17143404e9b8a8e 0x3a7e396820e9d3b 0x3a8627d846509f9))) (q (q (w 0xdda699cd3309f5 0x5d42ad4ea39afe 0x3a9e14c837a9d4b 0x167a754c6cd0d11) (w 0xe7c30e89b7175e 0x15042804eab8746 0x143c03185109d5b 0x2aa655487c49d5f)) (q (w 0x1452758c4670c29 0x13747574405880a 0x3ad638d87589d67 0x18da75bcc6f0b3d) (w 0x16c42d681f10912 0x11f427180129d73 0x10dc53485130a2a 0x144a534c05700c2)))) (q (q (q (w 0x1af44964ebb823a 0x3afe30385909d7b 0x2be4760c3d90b25 0x3b0e030851295f3) (w 0x26b62c089ad0c89 0x246459f8b4f15fd 0x171c2dc8925113e 0x3b161d1839d0b7e)) (q (w 0x512763c0fd123d 0x16243404145863a 0x2afa764c9c71b8e 0x3b363ec8ecb8eb6) (w 0x187475585a70cd2 0xd4c0e983a3073e 0x1bb60e986ec9d57 0x156a767c07b0449))) (q (q (w 0x100421a4ed182d2 0x3b5633a86aa9da7 0xbfa76bc6751d5d 0x1aba75ac1631d6a) (w 0xf1c2184c2b9856 0xf2c2804ed9896e 0xea276ec0fd1db7 0x13940704edf89c2)) (q (w 0x3b8608c80f305a6 0x2a3e4e78a8f0025 0x35a273dc0131cf5 0x248c73d4d698c0e) (w 0x101608e84049247 0x2144454e7b8a9e 0xffc76c8a8e9117 0x3a1a547c07d023a))))) (q (q (q (q (w 0x15ec2c94ed989c2 0x2a6e2a68a9a9dc7 0xd44772c16d06f5 0x3ba603481309dcf) (w 0x1a9a735ce6b09dd 0x117423084f90cea 0x3bb604284309dd7 0x368a777c3311645)) (q (w 0x248443382970536 0xb1472c40038006 0xa7c253864a90cf 0x368e72e89289243) (w 0x1a1a778c0f50735 0x1e1c6d64ef38b8e 0x1a2277ac59f0fae 0x92c5ae4ef78bb2))) (q (q (w 0x3bee14d864a9df3 0x128c4cf89b11b59 0x168a77ec3a11212 0x139450d4eff9522) (w 0x362c53485b09e03 0x227a534c5c507fa 0x2f3c48e8eab1486 0x24b434286c111de)) (q (w 0x187477a4d8b91ae 0x2afa755c3a3073e 0x192c334828d0006 0x235c1a986b51a62) (w 0xe7431f85808007 0xd4c57e4ef58746 0x38ec48c8ef50ede 0x1e1c3f880030c36)))) (q (q (q (w 0x1e243ad877f1396 0x24746d687810f8e 0x245448484a31d56 0x23bc46b8d8b1b46) (w 0xe342892d0d82 0x3bc23c3c9ed0d71 0x15ec53448d781f6 0x368e04788689b17)) (q (w 0x1a126d6c6bd1465 0x3af43424ef18d96 0xc77ac9251d7b 0x198c23f865a8007) (w 0xe00189289e07 0x10da782c1fd0bc9 0x5ec1bb4f0787f2 0x1f423e84309e13))) (q (q (w 0x4e2785c11d0a2a 0x10342874f0d8062 0x152c222851b1e1f 0x7ac1114f119d42) (w 0x3c5607e8a5a9e27 0x356a78bc3cb1c89 0x138c2884f198882 0x3c76167830c9e37)) (q (w 0x3a062c98e810b1d 0x130421c4f1f8cf2 0x3c8e0f482229e43 0x4da76cc0f51db1) (w 0x3c9e08d8f2580fa 0x2452794c6871251 0x376a77ecdbf1dfa 0x3bf44964ddb8236))))))))) (q (q (q (q (q (q (q (q (w 0x23bc14d8a7a9dfb 0xc3c0b48349070e 0x103402c8065026e 0x227c28985110906) (w 0x3cae001811f123a 0xc2c1a4861d1d6d 0x244408f8f2b0cfa 0x1744492891d1dfa)) (q (w 0x172c2e98bfd0d0a 0x3ca400183a3073e 0x26c459f4eb79252 0x1b0c52349b18a0a) (w 0xe841cf89b09e53 0x14146f0891c9363 0xe841cf86870b8a 0x26c64d889091232))) (q (q (w 0x347a6f0c9291d6e 0x1a0a796c5810a56 0x3af44944f2f8d7a 0x15426f0cde1124a) (w 0x120c27c8f318a36 0x155426e85110a26 0x37844888003023e 0x33ce679890c9e67)) (q (w 0x398444f85351d19 0x1444289848300ca 0x269433e88bd0d0e 0xc08f830f0616) (w 0x10c423e85509cc3 0x138c03e8d9907fe 0x17145218bd103f2 0x3a363438277060e)))) (q (q (q (w 0x24247628ebd0bc5 0x5a40718b4a9d7b 0x249409b81350946 0x242475e85d9042a) (w 0x15541ce86871d1a 0x24a47308003023e 0x3cd66f089111d6e 0x84c6fb8e6f15dd)) (q (w 0xc08f81e903ce 0x178c3658c409cdf 0x33cc3c04f37823e 0x3cdc2df8925167e) (w 0x3cd448488bd1cde 0x155434286871d1a 0x24a44868e610006 0x33ce6f089111d6e))) (q (q (w 0x247449284a31d55 0x242475e8ec50bb2 0x24945548e7e9cc3 0x290c2eb891d113e) (w 0x1a1c45e8e610b8a 0xe7c679830d059e 0x3adc48c8003023e 0x3ccc6f089111252)) (q (w 0x33ce72e89149553 0x19446b4aa99552 0x39862a184f89bc3 0xc32554caa91251) (w 0x3f41794e6f83d2 0xc401d81349d1b 0x15c02c8dec9d57 0x2edc21386869d6f))))) (q (q (q (q (w 0x235c2708ea0884f 0x17140f983db0736 0xe7c0e585a3123a 0x3af655480030746) (w 0x3b161d0839f0a09 0x3422799c5d90d0d 0x14fc4914f3581fa 0x144c27d8ea10906)) (q (w 0x248e49684dd0a22 0x168c75e8bfd1239 0xe7c28287a90faa 0x72c34383a30742) (w 0x144c6f089228747 0x3aac1d1891109ba 0x4da1d1c9291552 0x387202fceb700be))) (q (q (w 0x1edc40783790c82 0x1eb44d787ab0ede 0x20f402f89110a0a 0x22f41cd833102f6) (w 0xc341a482cf05ae 0x23bc49283a3061e 0x1a146f58eab122a 0x24a43438dbf1bd2)) (q (w 0x2aa400183a1073e 0x3bf448e405f925a 0x244479985c7124a 0x17c45083cd023e) (w 0xc3438aa910d6 0x26bc28543a39252 0xe8c44f8e7f0f8a 0xf5c48c8aef117a)))) (q (q (q (w 0x22844888d2311ae 0x40c08f811b022e 0xc435839f00be 0x3bf4492405f9552) (w 0x2ff4343891d0b96 0x17c5548eab07ba 0xe8e1d0839f171e 0x3bd2320c5bf1e5d)) (q (w 0x1ea43c28cf3167e 0x15421d1c9090746 0x15c28a81370ace 0x19f454b8bd31782) (w 0x172c2e989251e56 0x11045fe86870d0a 0x3aac1ec83dd087a 0x21ac1d18911023e))) (q (q (w 0xe8e001805f1552 0x17442718d5b07bd 0xe6c3438d411b32 0x47c755805f084e) (w 0xe8c72e8aa90006 0x24444d88ef480bf 0x37c472e891500be 0xdca02fc9290746)) (q (w 0x3cc179439b8532 0x23c09b43a3836e 0x109e6d1813487bb 0x2bba41ec2530385) (w 0x119c1ef48d7836e 0xc02484c42f0bee 0x5c3c549199386 0x24764a78013001a)))))) (q (q (q (q (q (w 0x248e07980f90f15 0x145428884091b35 0x253e2e58686924b 0x26c60db82d105dd) (w 0x89251ac2a11469 0xf7a554c1e5054a 0x2c7227bc03b09ee 0x2cfe29a8b0f02de)) (q (w 0x316c1f381ff083d 0xd641ae8a4c971f 0x356e01e81c299e7 0x1b926cdc57b1215) (w 0x2a6a6d1c0e901e2 0x4a54dc53d09c6 0x1ab26f0c4ab096e 0x2fa633c867517d2))) (q (q (w 0x1a9c12c8319046d 0x16c0594e5d8d56 0x87202ec05d061e 0xb92059c039005a) (w 0x5cc2af485990b2 0x47c28a4e7f894a 0x366e2de8d9a9d7b 0x6b2512c5411449)) (q (w 0x1b84390811119ca 0x1d8a0d6c73d0e76 0xdac434807d05a6 0x1eac4d447218272) (w 0x3bd64e4810f0eb2 0x216a77ec6c11129 0xcc41a4885f134a 0x1d6c1be837b157e)))) (q (q (q (w 0x3cae0c7818d0ede 0x2054251808b10dd 0x3cac3e18b290abe 0x3cae09a813302d2) (w 0xa6c40a808910ad 0x4d47958f37853e 0x1af4446886301c6 0x2252795cefd112a)) (q (w 0x3cae795887b0d7e 0x1c265b883510e11 0x12a4102872f1c39 0x204041881510ae) (w 0x1c2442f81170ec6 0x154034818b031a 0x217a384c83102ea 0x1c246a68877023e))) (q (q (w 0x1af443d888d02ea 0x40c41888950d7e 0x2dc635e88948e13 0x218c3848f37111a) (w 0xcc41bb47099dfa 0xd4418189b30eca 0x220a79bc169031a 0x290c2e3886f0b4a)) (q (w 0x2b1c65f45a5831a 0x215c563c29b06f6 0x1a1c44683570b4a 0x21dc44a85a58d7a) (w 0x5a479b885f023e 0x40c41887090272 0x1d32384cefd10c6 0x269c42b4f379a4e))))) (q (q (q (q (w 0x3534559829b064e 0x47408c885f0ec6 0x5d42d28877023e 0x1afc35e887b111a) (w 0x3bf4431818f031a 0x1c2442d88310206 0x16960718f2b112a 0x142a384c4d1173d)) (q (w 0x269e1f38c5b13f2 0x26a44d787b716c5 0xbc40698762973f 0xc240f08ae716aa) (w 0x221c0c489a518da 0x2cc5d24efd859e 0x21bc4d388829e57 0x174c2ee85c710fe))) (q (q (w 0x154091822510ee 0x1d8a79cc103031a 0x3cae7958f39022e 0x1d8c79cc0f91875) (w 0x3cee167811b022e 0x61c252872110dd 0x21a401a80c5102a 0x38b407c849115de)) (q (w 0x46c08b88770ec6 0x5b46df887b023e 0x40c4188f2b1e76 0x9dc13e827310c6) (w 0x1c8616783650f4e 0xbc4069811b0ec5 0x1c845738b55059e 0x31aa40ac189110e)))) (q (q (q (w 0x8dc3b1857d0646 0x6240d781e703d2 0xda2635c2cf110e 0xc346358bbd1bd2) (w 0xbc45aa82ef102a 0x624443872115ce 0x5b45634815859e 0x215c1b1883110c6)) (q (w 0x6f40db888d046e 0x2b9c17788151c56 0x221c0c483490e42 0x3cec4d24721859e) (w 0x124406248158e42 0x61c13c8271006a 0x2b9c57788691c5a 0x5d45aa80f917b2))) (q (q (w 0x45c41888770ec6 0x1b0443d8863023e 0xb3c1848c6d0d7e 0x62440a89a50206) (w 0x1a143908efd110e 0x1c861b28dae8313 0x6440c683e70b45 0x6260c488948ec7)) (q (w 0x220a40ac11f0a25 0x3fc5d148319832 0x2b1e0918a4e910f 0x62c5dec3b50b09) (w 0x3e45d24c198322 0x6d4016822298d7 0x2f360f78bcc805b 0x332a77ec5fb0b05))))))) (q (q (q (q (q (q (w 0x322795c53502de 0x224279dc4c70302 0x287c28341898312 0x3cf675b8136943f) (w 0x32fa79fcdbf1121 0x150c78a4f418536 0x21bc2eb888c9e87 0x6342d087630c3a)) (q (w 0x19f417947638322 0x151430a86a89e8b 0x2c9659285069e8f 0x3a1a7a4c1bd16b9) (w 0x1a144484f4b89ba 0x3d3e2bd8d1a9e9b 0x22327a8c6c11121 0x168430e88910d7a))) (q (q (w 0x63455f87570faa 0x3d444318191031e 0xd4c3ab8e549ea3 0xa6c77988569ea7) (w 0x2f3c43784a30c96 0x3cfc43d8f530fda 0x1b0443186bd111a 0x3d4e0c4885f1e9a)) (q (w 0x2afc4d9876515f9 0x3cfc43d818f031a 0x18fc0c4885f06a6 0x2234360886319d6) (w 0x186c71d8f4d0d7a 0x1d6c72a487b9ea6 0x218c1a9887b0f9a 0x3d340c4885f0d82)))) (q (q (q (w 0x217c7a888831122 0x16820c4cf4d0312 0x119c1ec485f98de 0x6260c4889490f7) (w 0x26c2630c4e118c1 0x1a409a4ceb866e 0x16bc242840a9cab 0x3d362df86869e7f)) (q (w 0x2a327a8c74f05c5 0x306443f4a8d864e 0x37a444a486f90de 0x3d4e1f386d89833) (w 0xb9a7a0cf411119 0x216c0c5818f0b4a 0x38c5cd4f558312 0xb9c3a787d89737))) (q (q (w 0x63c2e388830ec6 0x1a1c0c4885b0316 0x32fc50c872c8ec7 0x16943b188570536) (w 0x37a4342888d10c6 0x216c0c5818f1bd6 0xe5a2d2c8950312 0x3b54638476382fe)) (q (w 0x11f42ba4a198a86 0x3d5e346875c9dab 0x14122d2c5a51121 0x3d66690846f0cce) (w 0x13b27adc24f0c29 0x2dc43424f5d94e2 0x3d7e3658ef696e3 0xba42c280e3124d))))) (q (q (q (q (w 0x1f643e8874f0f8e 0x218c30e83310b42 0x171c360887f1106 0x63c0c686850ba6) (w 0x62442d81910316 0x21dc26e8b71111a 0x16e4418418b8b4a 0x2b0c395887f1522)) (q (w 0x218c14d8331197e 0x6340c588571bd2 0x62442d8191031e 0x62644a8b71111a) (w 0x1a1a0c5c33105d5 0x2dc47a041898312 0x21ba0c6c74b0e62 0x62443985d30bba))) (q (q (w 0x1f240c688570d0e 0x306443141898e96 0x6263428f550312 0x4e20c6c17f0731) (w 0x464780418f8106 0x198c23f86388323 0xf41ec45a58cb6 0x183425e86629063)) (q (w 0x216e2a28c2a90af 0x218e0c084c70ae5 0x2eaa437c4dd18e1 0xe1c1874873975e) (w 0x6244484877826e 0x13de23284f68313 0x248a43fc6431a19 0x117c775488381fa)))) (q (q (q (w 0x22462e18aa8911b 0x200a3fbc53f0fed 0x54630480382da 0x190e3218cf4912b) (w 0x322a491c00f1bed 0x17ac3ee492781fa 0x2aa60ba8d928fbb 0x612561c03b1c11)) (q (w 0x10f46b341858d8e 0xe8e16983a296e3 0x11da60cc4e11ac9 0xec6c44477892a) (w 0x1fc4954c2b886a 0x14cc21d4c61916a 0x15e457f4c8b8a5a 0x32fe00b8d6a95ff))) (q (q (w 0xc540678d0515c9 0x81c17382e304c6 0x1cd43a78afb0602 0x6240e982c50eb6) (w 0x81c11e82e295cb 0xb1439a874f15ca 0x1bd41034ae583a6 0x32e40e98d0704d6)) (q (w 0x341406786e08deb 0xb9c2c28301004e 0x1cac53687c71366 0xbe400182c50e5a) (w 0x6240e981a50af2 0x1d3c50e8ae499eb 0x287617c8003058a 0x160c22b863f19f9)))))) (q (q (q (q (q (w 0x81c50e87cd0b0a 0x1b6c3ed8cf50416 0x1bd42bc81d30e7a 0x32e42f681a5058a) (w 0x136c33846db8312 0x115c39b44db8d22 0x1b5c2698ca08deb 0x1bd434884db0ce2)) (q (w 0x115c31f823f0db6 0x1f342c28583082a 0x354c17c8003143a 0x11c1038cb90bda) (w 0x15e40e985a30416 0x6ac17344db8312 0x1a4657984ea8ce3 0xf0a37ac4d1076a))) (q (q (w 0x29c417543c38312 0x1aa4295832709da 0x17647974a1d8d4e 0x2b963cc8c5a94e3) (w 0x1f24579cb8f0b09 0x1e5c3ce8a910f0a 0x2e3e2bc84d11656 0x2462650c4670d5d)) (q (w 0x20c248cc9b3135e 0x368c645483188ca 0x33d60c48b2b09de 0x33f61738e930b09) (w 0xf6a683c0f91001 0x3a84686c03d0b16 0xea26a9c0fd183e 0x19f4017886900f6)))) (q (q (q (w 0xf9c2cf4d658326 0x34a26b3c5790b3f 0xd0c357497992f2 0x1c0804d298c1e) (w 0xf9c2844d6b801e 0x37de2fe85809b47 0xc02704c66b0762 0x379a775c109059a)) (q (w 0x3cc0994de781f2 0x1dcc7464f018232 0x60c09c477381fa 0x2d040f28f109e83) (w 0xe242248c45043a 0x4e472d81351a66 0xb3c04180070016 0x3f40da82f7067e))) (q (q (w 0x221e443867d13a2 0x10fc22383a516e9 0x64c07e8d651683 0x27a64f4850a96eb) (w 0x3596087835f155d 0x3062788c1e30439 0xcfc4b94f558746 0x3f416982f11ec3)) (q (w 0x25a4543896e9ec7 0x28d41d68aa31562 0x1fec0cd84fd1aa6 0xbdc4b3867d05a2) (w 0x21f44b68e7905e2 0x211c1af811d00c2 0x1ec09a811b11c2 0x221c7b187b501fa))))) (q (q (q (q (w 0xe2c34247fb9ec2 0x186c4e58cd8950f 0xe1c2ae82830f6e 0x1aa44cd4aa382d2) (w 0x265c2548aa31aa7 0x20b44298ab10c2a 0x16c0308a35046e 0x4d44c888eb02fe)) (q (w 0x14ac0478a43171a 0x13f44ef83db074a 0xb4c16881af1d42 0x1dd417b86770cfa) (w 0x3f473c82f11afa 0x4e4543899a9547 0x2a8c19f80fd0436 0x2dd2543c8870ff6))) (q (q (w 0xcfc44382251d9e 0x85c09c4b75836e 0x23c60c42178712 0x85c0db822516ea) (w 0x103c6c74b7581fa 0x7946998619088a 0x138460c811904f6 0x1a244c8892b046e)) (q (w 0x4d40bf838b00c2 0x85c5ba82110272 0x3f40c981b7150e 0x2a8c19b833f067a) (w 0x8da108c8870ff6 0x112403d8a351e22 0x19f41698d331682 0xcdc10882f3032e)))) (q (q (q (w 0x3f4551833d067e 0x2822108c7fb110e 0x186c141421786be 0x5bc0bc88128893) (w 0x180e12286028c33 0x192a3fdced50ae1 0x38fa443c26104d2 0x1f1c3ff4a098cce)) (q (w 0x192c11f87dc950f 0x27b45d54aa38c8a 0xb146bf837493db 0x1b443424b4186a6) (w 0xbf4027811496eb 0x19428a411585fe 0x16428a4d7f80c2 0x17fc5264d8f80aa))) (q (q (w 0x6242c2858308ae 0x2ed61fe8bb49c7f 0x39e61af810f0605 0x367e00380791b3d) (w 0xfca76ac68d0d65 0x12cc00643f38efa 0x184c353477d897e 0x11442ad4f119236)) (q (w 0x62459744518abe 0x28e0c480a2965f 0x30b25d6c1891759 0x6245e34c2d8312) (w 0x338e0c48ce2978f 0x32a2430c18910c1 0x62436b4ca98312 0x160c480048daf)))))))) (q (q (q (q (q (q (q (w 0x1b92571c18915c5 0x62436e46e58312 0x1b860c486e08dbb 0x2fc239ec1890e79) (w 0x62439f4bf18312 0x1cee0c4873a8e7f 0x2aaa114c1890451 0x62468c4aab8312)) (q (w 0x29360c48a4c9a33 0xf0269bc1891a6d 0x62468a43c18312 0x383e0c48e0e9a2b) (w 0x2162679c18919e5 0x6240d648598312 0x171c2e989748313 0x29341d88580835b))) (q (q (w 0x255435e89509ec3 0x3d9608185069ec7 0xd5c54c81751645 0x1b8439381dc9ecf) (w 0x59402486e49ed3 0x3ac0a680e502c6 0x157c22884710876 0x1d9438b85ed0ab6)) (q (w 0x3d3a024c76d141a 0x1b8439e414d8b76 0x11c6086850682cb 0x171c2ee8c171309) (w 0x14ac52d4c178bb2 0x3a142ad8911121a 0x26bc4ff8a0d1d8a 0x1d943b3876d0092)))) (q (q (q (w 0x2a4c7b380e306ee 0x1261ab86b902ea 0x15ec0f485bd0b5d 0x3d3e044821c9d0b) (w 0x3d9e4a184a5105d 0x173c4a084a3132d 0x350c4084f6b8baa 0x1260ba83570092)) (q (w 0x1a5418681e1046d 0x187442f4d438cee 0x1b5c37b4f6d8af2 0x1cec39281da8def) (w 0x3dbe2518aa083b7 0x1ed27b8c4a30c95 0x25b400b800d0026 0x3dd6372843a9ee7))) (q (q (w 0xeec067805108de 0x14144d48557004e 0x1bc450684ed09d6 0x2024405880f13fe) (w 0xd2c69b4f7789a2 0x106a1a5c37706fa 0x16827bcc49307c6 0x181c3314f7b8cda)) (q (w 0x32862328ca09efb 0x1aa435786930a91 0x3e060d282e69eff 0xbc10f4f83858a) (w 0x19dc3534f85844a 0x3e260c185749f0f 0x3e2e33d85c90b5d 0xc2a59cc1951671))))) (q (q (q (q (w 0x2e2a7c6c67d023e 0x140894f8f823e 0x8ac11983448227 0x996132862a9f23) (w 0xd4417f87071339 0x39f61988e7c8e0f 0x4e27c9c3af1ee9 0x3e561ec80310076)) (q (w 0x3e5e1e680fb0a01 0x16d27cccde91329 0x1642054f9b8396 0x3e7e0d2820e9f3b) (w 0x398c7d0c67d183d 0x3e8e07e8e0705e2 0x4e27d2c11f0619 0x2bea7d3c13701a6))) (q (q (w 0x18747b84fa983a6 0x4240888f749f57 0x3acc26e8f0e9f5b 0x3ebe2e886889e1f) (w 0xb8c1ac82470db5 0x26cc53682c51f52 0x1f1c2c1872b1522 0x1b6e2bc81a50e5a)) (q (w 0x38d61848e350615 0x2e3a7d8c11f061d 0x3ec7a04fb3876a 0x3ed636d82069e83) (w 0x83a7dbc0fb0271 0x1d1c1714fb98e8e 0x6941628fbb841e 0xfce37283f29f7b)))) (q (q (q (w 0x2dbe18883e116dd 0x163a7dfcdbf1329 0x141a7e0c5911ab6 0x3d40994fc38212) (w 0x243e081890e9f8b 0x1ab27e3c06103e9 0x1845eb4fc98a92 0x46407a813497af)) (q (w 0x3f3608f81369f97 0x353608781751a99 0x1e3a7e7c2cf0ee5 0x3f4636e85310a72) (w 0x396a7e9c4dd1cc1 0x14427eac54309ba 0xd5c4274fd7952e 0x3f6608386e4909f))) (q (q (w 0x90612082470b05 0x267a7edca9f0fa1 0x3f764d789cb1356 0x279c1ba4fdf8eca) (w 0x3f861a382ee93cf 0x3ed60e981a51f69 0xb8a7f1c08b086d 0xed457f4fe58346)) (q (w 0x2f261f38bc89fcf 0xbf237bc6f700e9 0x1947614d019a02 0x26bc5488bc89d87) (w 0x3fa6032840c9793 0x3fae58387cf187d 0x2d8a7f6c0fd05e1 0x3fc64078fef941a)))))) (q (q (q (q (q (w 0x2a442cf4ff38d72 0x157c4f687b70cca 0x2c827fac61d0946 0xf6c27c4ff7858a) (w 0x3fee1f38be09ff3 0x106a7fec4a30aad 0x1ae27ffc581169e 0x1edc800c9cb109e)) (q (w 0x5ec251861d0abe 0x1afc4b68f991202 0x24f42ec898d0d0a 0x22c42e389830bba) (w 0x2652458c9950d0e 0x26364c686850d7a 0x375a4cacd7706f9 0xcc453e4d778206))) (q (q (w 0x32643564a7d834a 0x1d943db855b0a56 0x1b442f985f92002 0x5ec2aa863b0d0a) (w 0xa6c2e289830c3a 0x240434388b1131a 0x66c10745f39f32 0x3e6442789008bf3)) (q (w 0x17cc49e84a31422 0x24044c688b10536 0x17f452645f39f32 0x5ec2f9484f8bfe) (w 0x244a2f9cf991202 0x2b545d548b19386 0x17cc7df896c9203 0x244e19383748be7)))) (q (q (q (w 0x202c33587d30b3d 0xf9c30e8bab1202 0x25b603b8136927b 0x13ba4c1c1a505c5) (w 0xe40e1498d876a 0x326665485a295ab 0x3e660d0828f041d 0x16122cec59d0419)) (q (w 0x34c27dfc1a7077e 0x74436e5001869a 0xa6c1ba50038e76 0x401e312873aa00b) (w 0x1cf2391c2290e45 0x2642804c355069a 0x19942d045f38be6 0x402e30e8bab1323))) (q (q (w 0x157a669ccd30abd 0x5ec2b0500d82de 0x43c4e188f0a01f 0x404608886dc91e3) (w 0x3ba2809c0fb0269 0x7443704ee981c6 0x91e123864ca02b 0x27f280bc3b51949)) (q (w 0x5f475349fd876a 0x39f43378b0ea033 0x1cf280dc74f13fe 0xdd280ec7390342) (w 0x444372415182a2 0xeec22d84eaa03f 0x83c13081de88b7 0x14c10550218416))))) (q (q (q (q (w 0x4096322898aa047 0xf0a813c3530d69 0x193220ac021082a 0x6940c55029853e) (w 0x40ae4e585f08317 0x40b619781a905d5 0x20da817c6c31479 0x1f43c9503186ae)) (q (w 0x181c2e68662a067 0x74c57583c2a06b 0xe6220ac41507ce 0x299a575c33f0d8e) (w 0x30f2626d00b189a 0x7cc2d84c3d8be6 0x1a2c696830aa06f 0xd940ca82369a5b))) (q (q (w 0x17cc185830d06c6 0x3f460768fd0a073 0x83a692c01d1a49 0x204a81dc01d004a) (w 0xebc21d503d8302 0xa26144873aa07f 0xbaa820c18315d5 0x20da821c19d065e)) (q (w 0x1a3c6744e019c02 0x11cc346843a99d3 0x40e2822c6b90d6e 0x189435c50478cee) (w 0x345e1ac8d16a093 0x694162819d0e3d 0x57e0af855ea097 0xc5634783150d6d)))) (q (q (q (w 0x4136149828b0e75 0x165a144c2910511 0x82a148c6070b9a 0x1cec14482610dee) (w 0x32a4103805f0dba 0x1ca40ef426180be 0x413e1f183e70876 0x13b427784550785)) (q (w 0x40fe81f84ea8787 0x82a811c0472045 0x408c284804f0086 0x165401a883ca047) (w 0xb6e16d87f4907b 0x1fd60cb81950611 0x41460ce833505d5 0x107e1f4806b083d))) (q (q (w 0x1e4a829d00906e9 0x19cc2c750558236 0x41660738fd0a0af 0x70a82dc5b70b1d) (w 0x15ec82d505d8c26 0x8de2f98236a0b7 0x2a92057c5f3015d 0x17cc3f74aa58be6)) (q (w 0x29ae2f98a6a8fdf 0x31ca603c5f3180d 0x17cc5734c738be6 0x362f9800c95cf) (w 0x299264fc5f3193d 0x17cc1584a658be6 0x4e2f980128563 0x35b200bc5f3002d))))))) (q (q (q (q (q (q (w 0x17cc6b84d6d8be6 0x35be2f98d6e9ae3 0x37326bcc5f31af1 0x17cc69a4dcd8be6) (w 0x2a3e2f98a8e9a6b 0x392a0c2c5f30309 0x17cc72e4e4b8be6 0x29a62f98a689cbb)) (q (w 0x362a51ac5f31469 0x17cc6f04d8b8be6 0x1df62f9877c9bc3 0x2ce265fc5f3197d) (w 0x17cc6a14b398be6 0x80467d82888be7 0x80602f86dd0dee 0x1bde02f80cf0225))) (q (q (w 0x193267dc00d0f81 0x35f464f4d438536 0x1e4a830c33f20bf 0x4ec0685063802e) (w 0x41964ff8b2a81a3 0x419e04785db1e41 0x33ee00b801319f5 0x41a600680170ee1)) (q (w 0x299467586951e8d 0x28e41508ba9146a 0x28d2575c33f15d6 0x3d1e1cc839306c6) (w 0xce46398a351925 0x16f47714c939e8e 0x3400990629dc7 0xca4197873ca0c7)))) (q (q (q (w 0x26e604789b8a0d7 0x1612284c3e90a11 0x444284506d8af2 0x41be04481388a13) (w 0x288a838c7991acd 0x297a839c3e11b36 0xabc11b4a5f8236 0x6dc59a5075854a)) (q (w 0x415682a88eca0ef 0x10d421885db0999 0x34616480d0a0f3 0x41ee19781a905c5) (w 0x41a283ec2d71cdd 0xd8c11b50698026 0x42062508f74a0ff 0x31ca841c3bf1ee9))) (q (q (w 0x39ba7a3cf4718b2 0x19ec4855085859e 0x42262e490879cde 0x2baa133c26703b9) (w 0x300c52a4aeb8d8e 0x1b9481f4c03867e 0x28d4113503fa0b2 0x422e0db8ceb0baa)) (q (w 0x40fe07680e7207d 0x2baa83fc36520fd 0x1ec10e508d9afa 0x173c0e4508f83c6) (w 0x3e4a848c21d044a 0x40fc2774f93876e 0x77639481dca127 0x26da394c6250d69))))) (q (q (q (q (w 0x411284ac59f0cca 0x15e422d50978dca 0x3a1284cc7c713fe 0x2cb26cdcd9b178a) (w 0x33c41ba5073a0e6 0xf9c5e5850499e3 0x421e2e19086a137 0x37242e7860720ad)) (q (w 0x427e2568638a13b 0x217248bc2cf122d 0x316a850c19315de 0x16c2851cda313f2) (w 0x16ba79fc5c71e7e 0x36fc46950a5978a 0x368a854c8d1214f 0x232c51189db13f2))) (q (q (w 0x2d0c32550ab8822 0x31ae63588bea15b 0x25041da8e552135 0x31ac84289871d06) (w 0x38c46b897d09a2 0x42c66df8792a15f 0x6d4859c11b022e 0xdbc0718c5f15de)) (q (w 0x45c5b187b4a16b 0x26bc3db90b50236 0x317c0da81031352 0xdbc07190af15de) (w 0xc3c13f8bc4a15f 0x7a48448e6f1f16 0x290c83984ea9f17 0x5ec3dc8b1913fe)))) (q (q (q (w 0x42a44638b630a6a 0x41ce26890af11a2 0xf2625b83c90861 0x1a1c1098c63122d) (w 0x214a109caef1b7e 0x34244cd491782de 0x45c684879298c7 0x317a844c8010236)) (q (w 0x42a61678b572072 0x42a457781b52111 0x63c648508981c6 0x20da648ce970306) (w 0x42be0818dd902de 0x5a42e38ff51195 0x29c47a38683119e 0x290c46088d30d82))) (q (q (w 0x32444638535215e 0x134484488d11176 0x2eea648c0e32142 0x41cc64847218e42) (w 0x41ce1ab88529923 0x3a0c4a08dab1c8d 0x261c46b897d059e 0x36ae2688c6b210a)) (q (w 0x36565b185351b29 0x293c495508989a2 0xb3c63580f901e6 0xeec04b871098d7) (w 0x31ac6d547118a72 0xd5c7954c6b9922 0x46c10988330f6a 0x84e57781b5022e)))))) (q (q (q (q (q (w 0x31aa607cc0f1741 0x418a109cc910426 0x1a148448f730d7e 0x36ae223843f0886) (w 0x84c069811b01f2 0x1fd2109cc6b1922 0x8c411a90a186d2 0x36aa109c36f0426)) (q (w 0x3bda6d5c0f901e6 0x36ac8544ef78d92 0x84c186819503ce 0x84e63582cf1922) (w 0x31ae1788ae71721 0x34c08d80f91255 0x29da631c90518c6 0x36ae19e8bbb20fe))) (q (q (w 0x36ac59a81af2071 0x224c4828c631b57 0x290c58d4c63859e 0x235c4d487a513fe) (w 0x318c683810309a2 0x2eec83f8dae9637 0x341e16782f116ae 0x1e4a390c2cf0e41)) (q (w 0x46c3908b551bd2 0x318c58d8d0701a6 0x35f41c086849637 0x318c58d88650fea) (w 0x1fd657389068703 0x15f406c89a3046d 0x2cd483b8791035e 0x421463587f516aa)))) (q (q (q (w 0x79c0ca87a7134a 0x6546d582cf061a 0xb3c1098381061a 0x203c80542139922) (w 0xe063d487ab0faa 0x2f823facf9d0449 0x23245df87998f32 0x171c2e988cb1446)) (q (w 0x290c34188cf1182 0x231c46986bf1dee 0x84c4688c912112 0x230483884ee90cb) (w 0x174c2ee88c9165a 0x1b0453886831612 0x234426888cb11a6 0x2c6e29a89e49347))) (q (q (w 0x22ec4688ef31345 0x84e648821310ca 0x9cc63080d3061d 0x1754016821f0446) (w 0x7840db88d703fa 0x21962e38680805b 0x250483b802d15cd 0xb6449899b12fa)) (q (w 0x2eac3598e691195 0x268e0d98b5c91af 0xbc40cd80e314e9 0x18bc2d74c6385de) (w 0x12cc25f886c98d7 0x341e73988529923 0x1b0c6d5c4c70ae9 0x27fc28490929b5f))))) (q (q (q (q (w 0x1d943b389af08ee 0x3e761a9837909a2 0x27ca838c6310cbd 0x24aa83bcb2b0946) (w 0x116c822508580f6 0x199437289ff0f8e 0x2c6435b80ed0f72 0x42245b18cc51eee)) (q (w 0x5ec29a84d106a6 0x26a2849c11108b7 0xd444e650af9cca 0x2baa4e6c8eb10a6) (w 0x241444989710306 0x5a429a8dd895d7 0x13443628a39216b 0x7746454a39867e))) (q (q (w 0x299c3118625060a 0x20b20eec6b91532 0x28d403d805b0192 0xb4464384910952) (w 0x1edc17881330aae 0x37644d780e302d2 0x134428189a913ca 0x28e44cb833f1126)) (q (w 0x266c57589050a6a 0x2bae08788529473 0x84c47589cd1472 0x11dc1f18e4c9473) (w 0x39363618dc8990f 0x16425f2c61d17c9 0x8da85bc6070b9e 0xf8428650b996ba)))) (q (q (q (w 0x26c461090b8a177 0x88c113827115ce 0x18746378be09363 0xd4c85cc3e718df) (w 0x171c4ec8989217b 0x250c4cc86870d0a 0x84c4768ef70aaa 0x1ec3c950bf9472)) (q (w 0x36cc48350c18106 0x3ff45b18c171332 0x14d426885030a0a 0x1e5c4ff89af0f72) (w 0x250c4b985351656 0x305e51c84d1217e 0x36ce2c9887b0b21 0x25fc85fc5d30d0d))) (q (q (w 0x28e45218a39182e 0x430e0bd8ff4982f 0x239447088d511d2 0x42f44b750c591b6) (w 0x42f649a896911f2 0x41de29a817b20ed 0x3902863c98511fa 0x16142c08f7917c2)) (q (w 0x42643c287d5198e 0x1e943d489ff0f8e 0x431c2bc83e7133e 0x299a663c4d1076a) (w 0x5ec1a98cc51eee 0x23cc49f89390a6a 0xc86290bd198e 0x235483b88e8998f)))))))))) (q (q (q (q (q (q (w 0x3cfa720c8db11c2 0x3dde0f2822300f6 0x15b23ccc79909dd 0x10f422084610aa6) (w 0x331a85ec91b0d4e 0x43165388de91de6 0x4312863d0c712d1 0x13444cf50c59b7e)) (q (w 0x6b47bb8974a193 0x15843db89af2192 0x25ec29a817b0946 0x23ec6df8a7112ce) (w 0xbdc612833f15ce 0x3dde44089370a06 0x25d2865c76f0fe5 0x4322789c1ad1e26))) (q (q (w 0x5ec2b087b7135e 0x37a44bd88fb0946 0x36fc4b3853514e2 0x3e43bc807b1e26) (w 0x431449b8f7701e6 0x16145a78b489e27 0x3b3a5a7c57907ce 0x1b047204f7784ea)) (q (w 0x2d3c47285c70d06 0x2cc447088e90946 0x29c46df84d111b6 0x2fb45398c049663) (w 0x2d3e2ff858694e7 0x2c7a5f6c4d1218d 0xf9c2c287c5135e 0x29ca862c3b50af2)))) (q (q (q (w 0x43145f6833f0d82 0x305c51c84d1076a 0x1f2c2c24a738336 0x29c46df8cc68f97) (w 0x331e739884097db 0x2fb43608c030a56 0x36fc2688a73126a 0x3c4c0cd8b3114e2)) (q (w 0x29ce1098a39182e 0x26bc23b85091fa1 0x33453a85850f8a 0x140c79f87b50aee) (w 0x209a5f6c3b509a2 0xa141518f9d02ee 0x14c45f6807b044a 0x16ba5f6c3b50b8e))) (q (q (w 0x15dc4e586b50c36 0x2cac3e587970cca 0xcec5738b3917da 0x66c0c984d1064e) (w 0x25bc1da81b5035e 0x1b0447c835314e2 0x2fb66df85c70d06 0x2ce43da8f771369)) (q (w 0xbc416882d3046e 0x6d40d7819317da 0x2caa5f6c5c71b7e 0x14d45b18f779402) (w 0x3ff27cec4d11206 0x431e5958fd19402 0x2fb42688f9d0a6a 0x171c34186c114e2))))) (q (q (q (q (w 0x3764073909297db 0x23cc29a817b2112 0x1a0c3608bed126a 0x36fc5988a730b8e) (w 0x3c4c0cd800309a2 0x29ce1098a39182e 0x25a44c285351ff9 0x171c6aa8e1a97db)) (q (w 0x27fc4e587b917da 0x13bc33285770f2e 0x13441da8e4714ea 0x14d46634d5594e2) (w 0x13445988d55126a 0x66c53980e31b7e 0x84c51c8c171e26 0x25ec5038ffc94e7))) (q (q (w 0x3e4c81f84f2940f 0x1ee4662810913fe 0x3ff41a9817b1bb2 0x6b434186c111f6) (w 0x281c1f183e707d2 0x29c44bd84d10a6a 0x6b649b8dbf12ce 0x238a503cb7d12cd)) (q (w 0x84c0018a73035a 0x26c20d6cc171472 0x2be24d8c1b71516 0x26c4041807b0756) (w 0x6b42e981b70746 0x290c60b8a3909d2 0xa7c62541ad9472 0x27e64fc8d669473)))) (q (q (q (w 0x185a11dc23b0c8d 0x164412c84671dee 0x174c61282f70b26 0xec43d4a73836e) (w 0x34c243dc5930b22 0x2be634782cb1b7a 0x5ec22d81111bb1 0x2cc6268853501ce)) (q (w 0x2df624b83ed16f1 0x232c5118bcb1b45 0x6b44694c179182 0x2fae5f584ea998f) (w 0x233a6aad0cb06f5 0x1a431e82230bb2 0x106c2c0819b0396 0x1c2485590a3182e))) (q (q (w 0x13444648b2d0af2 0x288c46588c111a2 0x23446df8cc68c7b 0xfa40ee4709835a) (w 0x22ec25183531692 0x219453886c1119e 0x1e144078b2b0c7a 0x1eac3ad89ff0f8e)) (q (w 0x26a43d687a50f52 0x22e400181fd09a2 0x23244688cc70426 0x6b438488c71182) (w 0x2cac7bc8c8a83bb 0x1ea437289ff0f0a 0x267c84d801f0f4a 0x38fa31ec4d1218a)))))) (q (q (q (q (q (w 0x43c41b4b498cca 0x84c0d688b903ba 0x11dc3bf8f7883bb 0x40c6158134982f) (w 0x1bc458f89a907c2 0x22ec1a98a671016 0x29c446586c1119e 0x17740478bcf0d12)) (q (w 0x22e446884e903ba 0x7760d68cc70426 0x2a8a6dece2b119d 0x14cc2968e3b0c36) (w 0x1edc20d8ffd1446 0x1ea44d787850fda 0x305c251857f11a2 0x380445c4a239182))) (q (q (w 0x232c584859e9547 0x388c30d8ce69c03 0x235c3328e011c76 0x1f543f6880f075a) (w 0x2a8c3d487ab1446 0x36f4251863b0006 0x299a46bc8c111a2 0x233c45d83531fe2)) (q (w 0x1a2453888cb0d82 0x7742e988d7179e 0x331c10988b911a2 0x6b60d68709118e) (w 0x20b20eecf2d09d5 0x16cc4c342138952 0x235e01084ee8e13 0x2f2a511cb8510a5)))) (q (q (q (w 0x274a284c50907d2 0x1ea43d587d5101e 0x2a8e1f686270a0a 0x2a925e5c5d30d05) (w 0x419c4dc81830982 0x18241e38596998f 0x36f628d854899cf 0x1612602c3b51809)) (q (w 0x1f1c3ae84ef05ba 0x41d43fa42dd93fe 0x421c16a89b5090a 0x33c23aec1e91cde) (w 0x40b40d5885906aa 0x20243d0874f05d6 0x1fd62778a9f0ece 0x240242ccc0f10a9))) (q (q (w 0x23c7418c2b07c2 0x359a480c9430bba 0x187448083b51fb6 0x21640818ef31312) (w 0x216626884e901de 0x17740478a630869 0x1e7c27783ad190a 0xb943a2874d135e)) (q (w 0x216433484d101de 0x21660d68331035a 0x10d421c847b081d 0x303e30d85b29203) (w 0x13bc53a82db0f2d 0x1b2442c899885b7 0x3dd242cc97f1336 0x29b473e4cf187d2))))) (q (q (q (w 0xb141a982ff0ea6 0x216485f899a9c03 0xf3c791890090b3 0x175445f811b0372) (w 0x316c4c34e1b811e 0x267a711c1cb03d2 0x2f041d349f993f2 0x3cb607790889e27)) (q (w 0x6b25b5cb6b1855 0x3cb44b94f799e5a 0x7ea42cc1ad10b2 0x89c1118fdb84e2) (w 0x40fe2de8f229fe3 0x266a843c6231499 0xfca42cc85913b2 0x11c67a50938c46))) (q (q (w 0x305e60b8ca30836 0xf9c4cf866508f1 0x215223cc61d127a 0x6b484dc4d1167e) (w 0x203c626485990b2 0x428e3d487ab0faa 0x13044dc8aa520cd 0x2c3c25289f2a157)) (w 0x27ce0b4817f105a 0x331e4a08cc712e1 0x28062768a010aad 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(21,126033025614159698469126149),(22,9150409318808890933320),(36,436884902009806879),(46,927845989125062799),(47,67),(81,5801031609882269859949141360254980),(87,539804728798110070748749037703),(89,792726454291046533),(90,125355601207437),(104,130869245478019520685834259),(106,12483518613),(137,19949268407121976427069444),(138,767606847874518221259964399634),(162,12684845202),(166,1071983720276877513),(167,86441627476100410117447702),(168,11806208975237974073365),(172,29319845686869884164800524),(175,12986944721040072499223),(178,262463237744553761983627837444),(194,9335065917328345809041),(196,28317776298909169624835092882556359134184931999748),(197,11363649248705133223956),(198,1153027620096835729),(199,92919471177861),(200,127008023060627),(214,761166616981053492),(225,810742502202318980),(226,1026915284316102788),(227,1026919682362613892),(228,1026919682631049348),(237,262460819745340580137078677510),(238,59157542465595771808195836590479261764),(239,10847144912193109417990),(250,819750800968704134),(251,1035927981531660455),(252,1035923583082487942),(253,1035927981531652230),(256,51509734950363467347167499435592695812),(264,1008923427472842921),(265,1116971880009179217),(267,33249039122127751831879711),(276,1769972931565568044),(283,102266259734690),(285,13577312605488510509093),(288,1603336999258267693),(291,13577312588992682000429),(292,128452353101016640017170444),(304,402911936794601760948778541626901246558212),(306,13503521126143398363185),(307,10847144917140509089798),(311,128452426897000134244352014),(324,14610298719827592028177),(328,9335137994714801275044),(344,869296994543485073),(365,2474704065155258334920596617863188),(366,1032478868728189097843257540661),(368,227799103071384261606997393420),(394,25636085819),(395,128150638163960843855085594),(421,1000352269719158943043713048608),(435,12886466742),(437,110513066606725),(448,188573828309030),(458,9445602263833278414911),(461,96716463925156081215733777),(465,125906229469331),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(469,124804368744580),(480,25390246441303524251942918),(481,56494218272293882079899336603882012676),(484,8301958181607116439685),(492,954875284611965060),(493,1026932878649892996),(494,110512261300374),(495,1026937276964839556),(504,12027664488512367419398),(505,252563344724350999821138575364),(506,12027736550504854511622),(514,122060220784775),(517,963883583378350214),(518,1035941177416278150),(519,1035945575865442438),(522,3300650502334818356729546271938602494918279174),(527,12101455965657785245703),(531,8412620620654405927060),(541,15053020595190753755202),(543,923326993851793540),(545,932334193106534532),(547,986377388634980484),(548,7010555477762455486575),(549,119860593524899),(552,193520556679200),(557,17614319707706769028872419579923677190),(564,108313439215748),(568,1540278906819698695),(571,1860048774350102601),(572,508963388580839497),(612,8855446076609772716231),(621,59488956659663841706005026728650768388),(627,981902380739747986),(635,125359158239381),(644,26297162171446432800768007),(652,15495814511654205014042),(702,15436906723),(718,89464606292576719952224264),(719,13208364209366475923529),(722,77380144848956866029813934),(760,3129451),(761,76473819180403598646591638),(762,1139542110049312935),(763,1044949476249747589),(764,1333156202632519688),(769,1639371844329504805),(770,1639370194458083372),(778,1080994217999302828),(779,1135039063399170220),(780,9664471073),(789,13503521126143398363182),(794,131957436235982),(795,131957436039342),(796,131407076245678),(798,144296839433687195934047398569849437437958),(800,139104932995303),(801,4021795576570601553969),(811,1603411766250586180),(824,11363649242107861958661),(840,27808430166968156451012616),(843,1017933926738911410),(844,9482765988852080984242),(875,1751936540138848260),(876,436896998315573301),(877,10957829906074121445417),(878,1787965337157812228),(879,414379000178720788),(880,1823994134176776196),(881,3318039),(882,1842008532686258180),(883,7748447747163028619411),(884,124826092160020613624643610),(885,1878109352683544596),(886,3800421130839018364969),(887,3800421132487614603286),(888,3449175),(889,1445717610041311280),(890,30528771538038851413549064),(891,1992383480595245744132),(892,3318025),(893,3350793),(894,9998612718994336612418),(896,3350799),(897,3547409),(898,126035017979635242799349786),(899,2398346975799809400854),(900,9150657044827889516646),(901,3350807),(902,302085178237183191116620750868),(903,3416349),(904,250089580634926464646756073489),(905,3514653),(906,3547421),(907,3383583),(908,250090185208498723104602972182),(909,3514655),(910,3547423),(911,3456759802112509794809503356636015011421011972),(912,7121294493398921978018),(913,1328620168083259436),(914,3252519),(916,1720442135448633391),(919,2892073),(920,3481897),(921,2695465),(922,3547433),(923,33853944744784538091667500),(924,14942340130748496445506),(925,1783483730447679532),(926,1819512527466643500),(927,1842030525603495980),(928,15237560094622271291418),(929,15385134047211947704346),(931,2531625),(932,160950945671151468505186172948),(935,3547445),(936,2548009),(938,3137847),(941,3547447),(942,4888635188481643178647765411709078),(943,12064648055249806393410),(944,3318087),(945,1153027620231053457),(951,3547457),(952,756685010740740136),(953,8412674663849934520452),(954,103366375415956),(956,1026900988382969956),(957,900800198816596040),(958,1013429776952729733),(961,34155954825245761330094088),(962,3481929),(963,495449290693918752),(965,954843394345042004),(966,2271904730338006202848682145497134),(967,14610298737421724516418),(968,864771401797632064),(969,138548264091780),(970,1080944183911415920),(972,279805582444976172770781593620),(973,25692699239112873404039188),(975,3514709),(977,131403921899695),(979,100617462079638),(981,3514711),(983,963850593599782998),(984,819735405523927094),(985,1035908187637710950),(986,1008886589873487968),(991,1589806406750830624),(992,810728206269186100),(995,3416421),(996,3481957),(997,30528992921485734199197732),(999,2941225),(1001,3449191),(1002,3481959),(1006,32946918338680239438708780),(1009,14610325770565971460142),(1010,15053047628335000698926),(1013,9445602264932722991264),(1014,3481969),(1015,1040435979809554582),(1018,1360489753617170144185781189860499247757164550),(1019,9445872508950864896200),(1020,549492486222389279),(1021,1153045214430617760),(1022,14429905059),(1023,107605761626495690282967060),(1024,864791743903596608),(1025,3210026233041367990303),(1026,227054990114838),(1027,15385039458423552778281),(1034,118211594469559),(1035,1085494518890438791),(1039,76472860084835697019748486),(1040,900799097895395409),(1048,995412079304810661),(1049,80273342496798),(1054,71335072983970160288530573),(1055,118209782243382),(1063,2292182188181463838263381710028846),(1067,77380587593332632860598448),(1068,9482761453908653695061),(1069,9445872500153832145056),(1071,495452590436761638),(1072,51177427936563469212387987541813526534),(1073,1153054010859307153),(1074,140754200354985),(1075,1396151622304178198),(1076,8412530547011919970441),(1078,136354073264332),(1079,1139534415213011092),(1081,197370525392999),(1083,9482495749231247278216),(1085,70126147164364328548991125),(1087,200118431785009),(1089,99515802632276),(1091,1657386790648406055),(1093,1085493419378811013),(1094,1153060607123661005),(1096,1085494515534733448),(1098,959377233696587923),(1104,887309742778802308),(1112,14131746239366994255894),(1119,136351724003460),(1131,12544168821172140580869),(1132,107605761626495690752827428),(1144,12618969110134936494111),(1152,70126184003803232857030790),(1156,71637415128354257066598598),(1157,8560329705973257527465),(1159,1950141655940522034),(1161,1441255788969967664),(1163,16643792929),(1164,1860034478551121942),(1165,77380587633869427754893516),(1166,981901280825409620),(1167,77380587588826834210037908),(1168,13577312605486161862673),(1169,1035946125218201747),(1170,8523395679379461947524),(1171,8117526758669507674244),(1173,136349240836228),(1175,959359089606967336),(1182,549501283859095625),(1191,16712081637),(1199,981902380337037398),(1206,87970997739655),(1212,1026940575633997924),(1217,11363649245956354228265),(1222,12544240880419607224340),(1224,1612356293946564646),(1226,3579082717203525926944),(1230,1441187618913443871),(1231,1540287703248683081),(1232,1540287703248683087),(1233,9335097462319832473769),(1234,104465887043734),(1235,3800484190580187119638),(1236,188022327517206),(1237,25636266046),(1238,34156213174253781957345348),(1239,3383639),(1240,9335097462316812542088),(1241,3383607),(1242,1071984270166614182),(1243,1720442135448969278),(1244,1085491218744918185),(1245,1396183508611162134),(1246,194067963502614),(1247,188570405363734),(1248,1116968033194614833),(1249,188022327238678),(1250,138003474981012),(1251,9445872506202152935572),(1252,11437373172956055117855),(1253,3383679),(1254,1116992768985178177),(1255,1013428127551529110),(1256,959382182841196677),(1257,14094924821460748386366),(1258,23690330174),(1259,1157564209166024768),(1260,141303955062848),(1261,1612349146651205702),(1262,228704928792608),(1263,120960574963893),(1264,140754200109225),(1265,34155954726160523019550752),(1266,414379000178327572),(1267,1391648023146627120),(1268,194069641347094),(1269,3137889),(1270,4501514517374382506016),(1271,3210116319878463389716),(1272,549474892828344352),(1273,5030515475223621744142053781610549),(1274,226505905537056),(1275,64987179143083960426365063),(1276,4058747622508896862281),(1277,2548021),(1278,13134536690778379984932),(1279,3416405),(1280,3579082728200118861844),(1281,1855536378965262368),(1282,8707894651363880632489),(1283,564568361449772499232023429185),(1284,210014304886863),(1285,8560329705974398525606),(1286,3514721),(1287,2892097),(1288,3579028674008131698720),(1289,29319402897474615681351712),(1290,11400380605617169367072),(1291,1932097572630560800),(1292,9445872500154369015956),(1293,1040449725517078678),(1294,5192923331761277002917761473871892),(1295,1720563081526566934),(1296,9445818439365111021737),(1297,136345281011767),(1298,1013427028241260745),(1299,1873533183140954144),(1300,3579028674007997480992),(1301,999917328266346631),(1302,210014908719159),(1303,2810177),(1304,495431697299800096),(1305,140754200436937),(1306,869296994543542434),(1307,990909029768831124),(1308,34155954726159421628735505),(1309,12987016787981436002336),(1310,9445818456959310438560),(1311,1724940787072729168),(1312,3023207),(1313,16711753897),(1314,136349441753140),(1315,9445872508951536042172),(1316,138548465008692),(1317,1080945831702069300),(1318,262470492037476332793191841836),(1319,824256599686299783),(1320,117110606307475),(1321,7933005284632488460420),(1322,9445872513898734166197),(1323,1153060609606778941),(1324,115464959973545108205715476),(1325,120960709206164),(1326,1720563079982923838),(1327,104465886945415),(1328,1603336997244919844),(1329,188029843726418),(1330,77380587498732848208527522),(1331,210014305050686),(1332,75264155684704446714396840),(1333,105015844151461),(1334,3416373),(1335,9445872508950931939516),(1336,139104932995241),(1337,76171514145718367237251220),(1338,30528992889958886600376340),(1339,855784546259771542),(1340,3137857),(1341,4169428067158266871840),(1342,30527775260717240165933088),(1343,29319845709414273399390228),(1344,963858837386477632),(1345,8892375584755768656008),(1346,227056735281214),(1347,126041880375618785197236244),(1348,9335178524913900683425),(1349,127554691555464),(1350,1153060607592603709),(1351,1031448024156020871),(1352,3383655),(1353,25636331582),(1354,77380587593335931865440464),(1355,116010759012502),(1356,25636094003),(1357,1139534415481462938),(1358,9445872500154973159629),(1359,15384967400829514850324),(1360,508967236401610800),(1361,463918595878543422),(1362,9445746390018014355616),(1363,15386444578208287588372),(1364,495449289687171103),(1365,119998505561551667107905540),(1366,77380587593332631719485609),(1367,1720563079982858262),(1368,8892235973167320187016),(1369,2398346975799809458208),(1370,279804976653788186213557207060),(1371,1441205211435073591),(1372,2398346975800010735636),(1373,1585320401323032593),(1374,110511657238673),(1375,1396151622304153638),(1376,1855518784765788192),(1377,1157533419083047045),(1378,9126993941),(1379,968374537145360519),(1380,8560320698775009566884),(1381,227054990278726),(1382,1387154318989631508),(1383,136904701436071),(1384,18611443550928946813736404135912677439),(1385,210562315862038),(1386,810742502202318997),(1387,1441205211434975263),(1388,3449161),(1389,3579082725450735714312),(1390,1589814653826416648),(1391,3579028678406714949640),(1392,34088820334630),(1393,262468981064678267941168398340),(1394,12581143384562709635110),(1395,1139514621721690274),(1396,3449129),(1397,136345280765975),(1398,1387141674270367780),(1399,100617461989524),(1400,1153027620096827559),(1401,59490174161313684644864531690544463913),(1402,1589804757013643302),(1403,9335097462319832735940),(1404,4058725094063721635895),(1405,1396149973036736550),(1406,1441205211435089968),(1407,13134545706772720951337),(1408,23690428478),(1409,1157563658807279681),(1410,2810167),(1411,10920927384338698674214),(1412,1080990366486618164),(1413,1396151622304178214),(1414,1531278304836354068),(1415,1531277205324841013),(1416,1855536378495516725),(1417,13134568224770857803817),(1418,1585329197751541792),(1419,3579082717203660242976),(1420,3579082729299630407712),(1421,436896998315180052),(1422,187473242849312),(1423,188022327517254),(1424,19647332235247982129479712),(1425,19647332235247982129446932),(1426,3210102794234831880214),(1427,279803768023161519357078847496),(1428,1585329197751205905),(1429,12544240884268099321929),(1430,8412616116498780954676),(1431,945823066384076886364528320556),(1432,2150185511194673953719777780752405),(1433,1531305793096949828),(1434,103366375415972),(1435,1950092727203282982),(1436,1040433780048076967),(1437,1031427681043259565),(1438,29319845686892426971840520),(1439,436895898602479647),(1440,2398346975800010866710),(1441,3023201),(1442,34156139337732942207516704),(1443,279804977834523939713378205728),(1444,484582529668026324083056306060420844994596),(1445,3579051200253008281620),(1446,279803768724205352552310767636),(1447,13134590742768994590756),(1448,89464680070542517336350758),(1449,31133566403654604560826376),(1450,103366375415941),(1451,99517749108884),(1452,1481731012152557588),(1453,227053513662486),(1454,9335097462319832473764),(1455,34155880939179279103819796),(1456,841869352861222924863956205588),(1457,193520556744769),(1458,12544222866021097775172),(1459,1531277205324840980),(1460,1531305793432494162),(1461,38552236792099523572246210492823674900),(1462,26297162157928486757777430),(1463,103370500236976677299994711),(1464,138553499295951),(1465,8560320698775009263749),(1466,1135044011402985664),(1467,10920927384338228887560),(1468,3579060207452397240342),(1469,1031445275242299525),(1470,34155954870289456265691158),(1471,15200572027033648439366),(1472,9187528003976283455560),(1473,29319402897473515364286495),(1474,47834460512287),(1475,3579060210201847668789),(1476,193520556802079),(1477,122060220833942),(1478,110512261300372),(1479,255046176864326375480163336233),(1480,9298023809293577765012),(1481,138551351550127),(1482,26296424243129542303277076),(1483,19647332212727234408218646),(1484,1044961022799618212),(1485,120960573808661),(1486,118211795779732),(1487,436896998315532310),(1488,210014908719135),(1489,815249400431542405),(1490,824258248953725061),(1491,1612349146651058246),(1492,1153060604975915181),(1493,210014909112423),(1494,262466865186185465618499887131),(1495,3137895),(1496,12886466733),(1497,1121523316177813670),(1498,1040455223679312073),(1499,118210789040275),(1500,107606942186582415551791124),(1501,869298644079460514),(1502,13134536697925339783204),(1503,841868142126996347231526092820),(1504,109413689344135),(1505,9150431837907345137798),(1506,131957435981998),(1507,33551491928950896100589612),(1508,1860043276791914534),(1509,140754200338601),(1510,8781695141208258961583),(1511,16711999689),(1512,8486470663287281696936),(1513,69521019978091384634785926),(1514,1855545176266244144),(1515,11208491143),(1516,99517749002373),(1517,15643230826159879274527),(1518,33249260510068338506121238),(1519,1607847196761096240),(1520,1612350795918647366),(1521,1657386792527913008),(1522,1612356294147891270),(1523,9445872500153832251552),(1524,626468994951359375908892221589),(1525,32644723813301223768604740),(1526,106394327599193814402244681),(1527,9445818456958974943392),(1528,47522050972915565068371925097563471889),(1529,1071983720075149383),(1530,1040455766186188839),(1531,70428452356703584127434902),(1532,100617259638807),(1533,10738647173),(1534,16711999717),(1535,140754200436967),(1536,136905372786913),(1537,9445872497404247711892),(1538,6896653167013176940446887476609097),(1539,77380144655277889642840224),(1540,1040435979809603759),(1541,108211478892374323542409238),(1542,12544240884268099248148),(1543,1044962120431878255),(1544,103366240837765),(1545,9445872513900143747260),(1546,1080990368634101844),(1547,254448167070265263734746372566974427492813095626620981),(1548,1026937826452086931),(1549,1044962122310688903),(1550,77380587377131808972079252),(1551,117112082825397),(1552,124807187701924),(1553,12101573059248096681992),(1554,124806717800596),(1555,9445809432165856174240),(1556,118211795779765),(1557,70126110207819738898407560),(1558,386578382959305069783817540949021254909969),(1559,614090198910635812091953750055),(1560,1013430327111630998),(1561,12101424440460393652241),(1562,9445602261084633686176),(1563,1040432131183132807),(1564,105565935607982),(1565,1031423832416747653),(1566,76473819180408546650243222),(1567,1612349146651205670),(1568,8412580089357472694422),(1569,8560329696077853819015),(1570,117659959222405),(1571,34155954726160523019493408),(1572,25692699261640218597556232),(1573,34155954726159422702485535),(1574,14094924861596077269095),(1575,1157548814258847880),(1576,1080943079768596521),(1577,1017928977191755954),(1578,1157548814124613768),(1579,96718234826097955610812433),(1580,9445602261084432236694),(1581,13208332683068834390054),(1582,1139540462862303355),(1583,864791745917010068),(1584,9150490364358582894632),(1585,465520165232136353016965644356),(1586,1135039057156775977),(1587,8855391997672062066729),(1588,9445818456959444811983),(1589,8892375605650314879142),(1590,104465887043719),(1591,508963389520265278),(1592,1139534415078768788),(1593,1139516821281816738),(1594,1071984270167023814),(1595,14094352928086122872894),(1596,1544778657552711688),(1597,959382179284066437),(1598,8855301925678172479529),(1599,138550679625751),(1600,1130533264211607716),(1601,77380587570812985120686244),(1602,1135032463845400645),(1603,4169356017811707207688),(1604,136905372737737),(1605,123314344747336099095494722),(1606,26296534923593984560586772),(1607,391859900986613782),(1608,1117016417277452433),(1609,77380587377132908953485472),(1610,193528878342176),(1611,990909030103941189),(1612,487301963791058876397327476192998517260292),(1613,7047444454062500708488),(1614,103366241173637),(1615,633901773084789917900367741088),(1616,1153060606586691772),(1617,12101573072442572177416),(1618,126037453485803870320500804),(1619,1080994217999302821),(1620,2150190453584585897409895756611588),(1621,77380587534779238151790760),(1622,1157561459784024129),(1623,1026924081684324520),(1624,13208377720165559099433),(1625,123314603042287727034376258),(1626,13577312605488041033805),(1627,138003139313814),(1628,13208364209366676987945),(1629,11806425149670160670752),(1630,202317723689008),(1631,981897982156251301),(1632,1116998822943662096),(1633,237501021814816),(1634,436899197338763296),(1635,77380403125870451529351240),(1636,1153060605445120093),(1637,3579082728198776291348),(1638,1333140809469730852),(1639,1153060607593251003),(1640,193520556793888),(1641,123323420617485105863606304),(1642,1026932878649893029),(1643,13208332681418425950249),(1644,210014103330847),(1645,7674777890300112208007),(1646,1139527817807634633),(1647,990909030104211589),(1648,981897982156210240),(1649,520009944979183266290998858662258516803628),(1650,11437229051169969717255),(1651,8892375604549394178212),(1652,25636069407),(1653,1031430430090764457),(1654,29319845686886378785472534),(1655,120960574963733),(1656,17614096576439607659686152916426702852),(1657,262470492037476332793527459884),(1658,3791270980257251462960290220463081835398078470),(1659,33853944744784538091667505),(1660,13134568224769045602309),(1661,981897982156111924),(1662,30528992813381748808515604),(1663,195720251220004),(1664,108210298300744259745538086),(1665,11437229051170506792998),(1666,1612345298024325127),(1667,9150021960307166560311),(1668,1139516820879220884),(1669,13134536697922051022853),(1670,1049450876786745509),(1671,1603340847884836932),(1672,980480551227314684194674253890),(1673,1139516820879220900),(1674,33853944681723146380099628),(1675,25636069431),(1676,7748142939086975578280643652861996),(1677,8781695141208057897161),(1678,1612345298225651719),(1679,1153060609606778989),(1680,14094897806459651350560),(1681,108312969494662),(1682,1333088032240345093),(1683,235851754471456),(1684,9445872508950931742893),(1685,1040449725718405270),(1686,1720513058647195798),(1687,229255355867204),(1688,210014103388219),(1689,9298167939327208341652),(1690,65894390187793823386845316),(1691,14905446628855839596585),(1692,8892375605650314944687),(1693,9445602263833748308143),(1694,3579028678406580731912),(1695,19647332181198188725927944),(1696,968389382095954055),(1697,13577312604387119996969),(1698,136353669718109),(1699,29319845686892427106058248),(1700,1139540462862303419),(1701,4058747622507218919465),(1702,3579060199205053530143),(1703,31133566412661804285370376),(1704,8781690634858913194150),(1705,1153058960205250748),(1706,1661864000788758560),(1707,67962582246787854555916321520433102854),(1708,1585381974309830688),(1709,887308094182588581),(1710,8560329699926614810760),(1711,8892371093253386739848),(1712,1117025213370474697),(1713,8412674679794329354372),(1714,1720563079982800927),(1715,13208364209366677250121),(1716,9445872508951535780027),(1717,116560313360519),(1718,633901773896662832675353378978),(1719,8412697195593711812805),(1720,68916815457832183499653268),(1721,2941239),(1722,10957658747848140128288),(1723,227059285286994),(1724,1085473625552068770),(1725,3578997150457994027016),(1726,12617949347),(1727,122060220457095),(1728,34156213124709237045723168),(1729,968391031363379333),(1730,1040453574143320214),(1731,8560226109437932347527),(1732,70126110207819738898301060),(1733,75264155698215245596508328),(1734,1589821251701473300),(1735,122060220211335),(1736,31132238179530654026563592),(1737,495431696360144927),(1738,436895898602577940),(1739,3579082728200118468628),(1740,999917328266616967),(1741,8855477612800871088297),(1742,549499634189041696),(1743,564564738657337360201624461447),(1744,1585320400450560032),(1745,12618036865013211799574),(1746,1067478469435760772),(1747,11437445226701466550279),(1748,1612345298024800335),(1749,9445818456959310102673),(1750,139104932995273),(1751,9335137992517052792977),(1752,7859218307238809895077),(1753,70126147164364328548991108),(1754,136905372541121),(1755,1585320400047570961),(1756,104465885880343),(1757,9445746397715132653728),(1758,1008928926910283980),(1759,16980582625),(1760,76472859994752709356159124),(1761,9335178533710866424028),(1762,30528587061584316986548246),(1763,1139534415078654100),(1764,9445872513900143747292),(1765,64080447947945132722143376),(1766,9335137974922383736992),(1767,4169428079254237159486),(1768,1035941177416278153),(1769,69521536631063728872407177),(1770,31133418915284153847250952),(1771,227054990278678),(1772,3579082729299630096406),(1773,100617260531847),(1774,188024743452694),(1775,3579060208552579956758),(1776,1013429776953188487),(1777,31133418937806000879116320),(1778,855784546259615879),(1779,99516540919941),(1780,16980582593),(1781,16980582641),(1782,118210789040294),(1783,7785431311700773118084),(1784,16711983305),(1785,1035950523265114246),(1786,69521167673658758919274630),(1787,13134590742771008118852),(1788,13208377720165357969481),(1789,1720437186975244319),(1790,279805582297433744278649307167),(1791,82473305383045),(1792,382841706145816598),(1793,8153897777577735749654),(1794,1049447026616762533),(1795,10738630791),(1796,13134590742770001485897),(1797,8412530547011919970436),(1798,9335178527112722612397),(1799,68623687457151986946961698742191243308),(1800,8892375604550803300525),(1801,3394592769463074152468),(1802,414379000178581526),(1803,436896998315434006),(1804,436895897461702676),(1805,74961850388773601264607383),(1806,1585320400517603359),(1807,1062977070912282788),(1808,140754200436965),(1809,886440028281417914967325859913),(1810,118211795796118),(1811,9335174015816044093588),(1812,7859128219301800099880),(1813,139104932995301),(1814,29319661219447289413885974),(1815,15237474531176885067814),(1816,9445818464107209556049),(1817,1540287703248609302),(1818,8486358058452854882472),(1819,549492487027671072),(1820,633901773380063927712812089376),(1821,136905171460325),(1822,140754200355045),(1823,484580867991042345405566264820243863289892),(1824,4868332962467376102276921542983734),(1825,4058747620859629322262),(1826,120960709206212),(1827,31133566480230643780583444),(1828,1031445275242807497),(1829,7121303503347090104497),(1830,9335178533710396661980),(1831,9445872506202488479932),(1832,32644723813297375276466196),(1833,1603340847884836900),(1834,10067542025),(1835,1387141674270367764),(1836,1396151622304153622),(1837,120960574963845),(1838,77380587633858430155210914),(1839,99516540821555),(1840,1139534415078768836),(1841,887312492832915590),(1842,188570606690326),(1843,436896998315548725),(1844,136904701681775),(1845,25692699239116721896177684),(1846,1585329197751197713),(1847,1040432131183288470),(1848,3579082729299630088214),(1849,3579082729299630284831),(1850,1441205211435032629),(1851,8781695141208057831625),(1852,1396163716931960863),(1853,123709488226439),(1854,1387155418836803634),(1855,1585320400047562769),(1856,70126147164355531113824388),(1857,110512261218452),(1858,1071983720276615337),(1859,1031441426750709908),(1860,9445872513899807908013),(1861,1544768760739938326),(1862,117110136520868),(1863,1950094376806252576),(1864,9445746397715132317841),(1865,2924853),(1866,118211594543254),(1867,123708011364500),(1868,3579082715553922809878),(1869,1139528917520588948),(1870,140754200355017),(1871,1873523836016951304),(1872,117112082899092),(1873,19647332235249081641074710),(1874,1585320401322909727),(1875,11806208975237504303121),(1876,136904768757953),(1877,13221675141),(1878,1013427027905642644),(1879,122060220809351),(1880,1080994217999245484),(1881,122060220833927),(1882,18740379571072435893780502),(1883,118209782030471),(1884,72544109506583725417742471),(1885,118211594469511),(1886,122060220711095),(1887,9335137996365948010660),(1888,574473397570472581674774593668),(1889,118211594215559),(1890,22951944259),(1891,77380587588826834210037941),(1892,633901773859715322775500136596),(1893,1950094376470724646),(1894,1616828004045307942),(1895,1044931881915957383),(1896,193524851810396),(1897,8560329692229227577479),(1898,25636487259),(1899,138003609215111),(1900,125908377215123),(1901,1031445275242733716),(1902,1031445275242733749),(1903,959382729979379844),(1904,118209647952019),(1905,1040457421158686884),(1906,1441187619047604255),(1907,1441187618577842207),(1908,87970996723721),(1909,1396163716931960851),(1910,936859236700815493),(1911,2398355981899552522260),(1912,16712081601),(1913,16711999657),(1914,3210116308882340356127),(1915,136905372737705),(1916,9335097462319832506541),(1917,13577312605486631624745),(1918,1603411766250586148),(1919,1860043277530087462),(1920,118209648001171),(1921,9445818463007429746864),(1922,9150634525732254580777),(1923,8560329696078257004680),(1924,1441205211435089980),(1925,7933032307332180639879),(1926,108312633966725),(1927,8486502191235465855176),(1928,77380587633869427217891501),(1929,7342628397935618048132),(1930,120960709206197),(1931,1031445275377049801),(1932,15034212557),(1933,122060489285782),(1934,100617462005910),(1935,70126147096801536703266948),(1936,8892375602350102446216),(1937,8560329682331811217544),(1938,110511657238663),(1939,110513200824455),(1940,9335137994716412084412),(1941,436895897260122132),(1942,436896998315532341),(1943,139104932995304),(1944,123160269398222),(1945,16712081577),(1946,1139527816666603701),(1947,169881056804896),(1948,125906229543045),(1949,8892344050210917433480),(1950,968374535937245319),(1951,616563963369094323334083297414),(1952,1013427027099844741),(1953,1139534415213011125),(1954,116010624778388),(1955,633901771793472790146952986774),(1956,9335097462319832539309),(1957,1031442526463664276),(1958,16712081639),(1959,792726454291169425),(1960,1950091627557437476),(1961,3800466176182483230773),(1962,959376683940782227),(1963,1878054926790836274),(1964,945892588104166460805685567520),(1965,1080994217999302833),(1966,1391662868097286164),(1967,136905372475561),(1968,3969679664935280474793129573946818688950059052),(1969,1157562007659872340),(1970,188026622500946),(1971,1135017066924613713),(1972,252559716987521837668862312452),(1973,9150634525178538500177),(1974,508963389520199718),(1975,4169459609948582821936),(1976,13577312605487772540976),(1977,1008926177124515936),(1978,262470492037476332790507159556),(1979,13023856230184547663945),(1980,6235476931806482833473),(1981,1612349146650796070),(1982,77380587593332633129058480),(1983,77380587570810235804811452),(1984,11363649242107862130708),(1985,11363649243207575085076),(1986,1044931881915957381),(1987,1153060608667254963),(1988,1153045214430625985),(1989,8855477597407708258454),(1990,118211661512887),(1991,122060220833975),(1992,105565801316527),(1993,2150158272886700121074969509773318),(1994,954875284611965088),(1995,120960574890117),(1996,10920927390935567114248),(1997,1071983720075411495),(1998,594269251428849623557422620745),(1999,10920927384338698674184),(2000,117111143178419),(2001,117110606307488),(2002,118209782366374),(2003,10738622600),(2004,11437445230550093045801),(2005,13577312601639481843760),(2006,2150158273491163044391432973639684),(2007,140754200338633),(2008,118210252169382),(2009,31133566511758590756855849),(2010,3800484172986658979881),(2011,117108726890629),(2012,1391638675888308232),(2013,18135842874297623232413704),(2014,30527590802285351592599560),(2015,13134536697925339521029),(2016,71335183677961894102401192),(2017,1540278906819895315),(2018,117108727005331),(2019,819750800968704151),(2020,626473226450000462390811525308),(2021,118211795378312),(2022,118209782218888),(2023,8412674664949647474820),(2024,1535789601850622025),(2025,1139534415213011140),(2026,1139534415213011077),(2027,999917327058518166),(2028,123615875086319277955923972),(2029,1035927981732978822),(2030,1860043276791914558),(2031,1445712111073828926),(2032,76169411023214990914322596),(2033,1044949476249747601),(2034,11363464594523139940357),(2035,107598198429891477224464425),(2036,1035941177416278183),(2037,33249260523574189116170278),(2038,117110606307506),(2039,235851754414145),(2040,70126183859670450447646854),(2041,495449291029487678),(2042,4169428084752130842656),(2043,19647332235249081842434080),(2044,68916889244808478203641988),(2045,13208377720165559361609),(2046,1585329197751697481),(2047,32644723813294625893433412),(2048,210014103412795),(2049,17613609726801645310645872814238875652),(2050,11806425149670295044137),(2051,14610330274165867102252),(2052,1819512527936544812),(2053,1720571877821046822),(2054,193520556703775),(2055,1585320401323032641),(2056,119989097627488584571437060),(2057,117108055801989),(2058,122406174453919455710953476),(2059,126037453485803870320500809),(2060,11806353092076256960529),(2061,15976758422209103929397),(2062,17614319690372888063741565640026431525),(2063,123615875086332472095555588),(2064,732949363068065805943653335046),(2065,103374078441400680801665031),(2066,13577884562641187070032),(2067,1720442135247331383),(2068,13577312604387119996945),(2069,3383403),(2070,11363649248705133256724),(2071,9335137992517053128864),(2072,98960409092148),(2073,1135017616814973060),(2074,77380587593330982452273328),(2075,8560329705973257527431),(2076,869295345343234198),(2077,1333091880732368901),(2078,123705862897680),(2079,8523427186985137373320),(2080,1139534413736353968),(2081,11363487112520941248532),(2082,123324527390587836625862718),(2083,1130509621624406166),(2084,210014304714799),(2085,421967748591690496340153399992239440052228),(2086,14610330271413866733609),(2087,144294679154188313281223648958407906746374),(2088,1387137825308483604),(2089,122113314174702019414458412),(2090,1134990129024237622),(2091,1130533264413204676),(2092,32039965697034236815646726),(2093,1085497268072390852),(2094,76473302878739515617616004),(2095,633901773084789921749530902688),(2096,77380587534764394274947232),(2097,138553096519884),(2098,15385039471619370270793),(2099,1085491218744901801),(2100,981897982156013608),(2101,14905446628856040955950),(2102,1603338098971279396),(2103,92919471177873),(2104,77380144848943670346776751),(2105,16643530815),(2106,1085469776657326242),(2107,34155881083312062117519425),(2108,4543769844176793034921651578470536),(2109,11363649248705133297709),(2110,1040432130579153043),(2111,869299743725289634),(2112,17614238560735380225211535125561524228),(2113,17614319690375003757757909580850020358),(2114,1116985626119446660),(2115,2292187139941215088357867306467372),(2116,436896998315532308),(2117,69218419633349396719222920),(2118,76472859994756558921998496),(2119,792729753027379335),(2120,596741507091464576815783280772),(2121,2292187138731625163438583766368260),(2122,945894393044345652582124429374),(2123,7748142934855476910174211156262916),(2124,15385048483766427336781),(2125,1134960438250479669),(2126,77380587593330983257538729),(2127,8892407130296810021038),(2128,864793395318866083),(2129,1544835287569277031),(2130,72544109506583723806933158),(2131,136904298627124),(2132,100617461874836),(2133,9445818456958035108000),(2134,1589832798251384880),(2135,391859901187940374),(2136,1121520012072370308),(2137,1121520014555537540),(2138,5940288488732791291926),(2139,9335137994716478775460),(2140,4169428086951154098238),(2141,1540340479806816278),(2142,633901773896658352168423358678),(2143,16711983273),(2144,138549807693961),(2145,4169428084752130842689),(2147,34155881083315910609616969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695527,get4 s2695527 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695527 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c8a862c27d072d 0x3bdc4cd4f238336 0x432e08b830ca193 0x321426880ef0f31) (w 0x26244f0894307ce 0x1a242e9897f0b8e 0x266c42c81ad1332 0x3de44b94799a192)) (q (w 0x31223ccc9070f32 0x3a5c09b80e300d2 0x65410f50c98306 0x1eac6d150cd8326) (w 0x3fec86487d70206 0x26244bf8c8507ce 0x3aa44cc85c70ba6 0x368e4a184d11dee))) (q (q (w 0x250c4328f531311 0x27846d1897313c2 0x266c3cc8859035a 0xfbc1f68f748f33) (w 0x368e07781ac90b3 0x186c737867b0b69 0x141435c810307c2 0x272c42983571352)) (q (w 0x368c2778797135e 0x15fc26885df03d2 0x1b1c4828941076a 0x3aa63cc89710d86) (w 0x1ae4607c3e1181d 0x1e5c4d789cb0a0a 0x261c0f480ef09de 0x3aa442983572172)))) (q (q (q (w 0x1b1c3618905132e 0x1e640d684d112e2 0x214a754c941076a 0x3dd62688f53967e) (w 0x328a754c1ad1d52 0x288c4754b5996b2 0x1412754cea92173 0xc3a851c3e72146)) (q (w 0x7a47428d9b04fe 0x366e4cb90a3130e 0x40fc4078a67130d 0x26a404181b90f56) (w 0xd5c6cd8103117e 0x1b0c482899710a6 0x25c281fc4d10d8e 0x250481f90c99eea))) (q (q (w 0x433e7968970a07f 0x1e644be903f2171 0x38fa754cea9035a 0x188c31285c91e46) (w 0x1ae44c386650d1a 0x203c5338ba119d2 0x24a43d287ab0f8e 0xcc451c4f2386ae)) (q (w 0x5a40c08987105a 0x26a408183dd1f16 0x23c0d688531e46 0x24144e68a39932e) (w 0x27363cc86c70d86 0x25c2791c4a90c95 0x13444e68f539ea6 0x380447549cd835a))))) (q (q (q (q (w 0x140c0818e1b1c03 0xf841d689ee9c37 0x15ac21b843913df 0x241470d80ef07ba) (w 0x175404784d10d8e 0xf0c01484ee8ad7 0xf0e53689ff05ce 0x27344be856b1ea5)) (q (w 0x3aa43cc81ad09a2 0x273637983748ad7 0x202270dc3bb2105 0x3a2c4d44ea99eae) (w 0x19a416d87f49d17 0xb6e1648e1b0cda 0x1fd653a866d05d1 0x386e29e854510d9))) (q (q (w 0x23aa7abc47f10d9 0xfbc5b6503f95d6 0x419c51c4b6d83b2 0xeb41da89411473) (w 0x27fc43384ef11d6 0x26a43d687a50eb6 0x2502841c1ad09a2 0x420a85cc97117ce)) (q (w 0x42f2841c9711b46 0x42e43fd886d0d26 0x13bc29583b5198e 0x1e944ff80ef13ca) (w 0x420c48281831352 0x1e640d684d10a06 0x331e4b8857f0ad6 0xd24737867b18ed)))) (q (q (q (w 0xf841f3830f130e 0x2a444e585051c46 0xed42778797135e 0x6ac84b4c7789a2) (w 0x26bc4e587f50a0a 0x13bc3d087970e9e 0x1fd649481ad09a2 0x1c443fa83ad1471)) (q (w 0x434083882d0662 0x214c0b4818106ae 0x134463b894107ba 0x2c7a388c103035a) (w 0x26bc4e586e5208a 0x39ac3a283bb077e 0x44408483311cfa 0x1c4447582c506a6))) (q (q (w 0x25c449481ad09a2 0x40fa372cda3198e 0x1b9448281831e8e 0x1e644b88cc70206) (w 0x6b2372c56b1126 0x261a388c6e51c2e 0x72c0f4861b187e 0xae455885db0cc2)) (q (w 0x23c24884a9132e 0x2a443dc89410ab2 0x20b43cb89ff13e6 0x5a40bf8b0f0a6a) (w 0x224c26888eb1e8e 0x40c7bc890515d6 0x1e640d686e50e22 0x19cc85b46e58ad6)))))) (q (q (q (q (q (w 0x186c74247119c9a 0x265c6fd89870d72 0x13bc29583ad213a 0x27fc40780ef13ca) (w 0xd5c4d487a50f56 0x1fd642988eb09a2 0x370c38881b30be5 0xa7c4f145f38c0e)) (q (w 0x261c41683310e23 0xf747c581690302 0x28e64cb8d9b1282 0x261c28283e71281) (w 0x121431689af1372 0x12c427686590f2e 0x14f42a2886d01de 0x173c30385f30a56))) (q (q (w 0x224c26883571472 0x23ac3fa810310a6 0xd4c74545f392e2 0x17cc3facaeb058a) (w 0x15ac0d686e512fa 0x3d7473e45f38f32 0x53a51cc52b01de 0x21644e9414f82aa)) (q (w 0xa477189870c3a 0x265c0a782e90336 0x115429883ad213a 0x3bc06889e509de) (w 0x1b944be892909a2 0x1c741af81ad058a 0x1e944ff87ad0e9e 0x1eac40787a90faa)))) (q (q (q (w 0x324c475810f1352 0x224c0c188530ad6 0x1e644b885f3120a 0xa42958e148053) (w 0x214c64988eb021e 0x25c42f989050306 0x15ac4498799035a 0x3df20a7cf790053)) (q (w 0x3dac25489970572 0x27fc3dc85590922 0x5fc5878535105a 0x224c2688c9302d2) (w 0x14d4709885288ab 0x241422a88eb01de 0x1b944be8029029e 0xa62b58799035a))) (q (q (w 0x1a9a0a7d00906e5 0x115630883c720ae 0xae4307907f0721 0x373c77989688ad7) (w 0x290c423893506ae 0x1af44b789d909a2 0x17ce01487990d7e 0x106a372c17d1651)) (q (w 0x428c47949d387d2 0x23547798a4311fa 0x2c6c2f94ab19206 0x42b43724b1b9b46) (w 0x17ca58fc4a9053e 0x40c55885f39ef2 0x1af436084d11636 0x1912558c7990052))))) (q (q (q (q (w 0x17cc41d4b298fce 0xa43608b1b021e 0x25a22f9cab10f32 0x274c67a4ab19b7e) (w 0x1e943d489ff0f0a 0xa24e9c3b509a2 0x77258dc5f30d0a 0x27fc3e382dd0d16)) (q (w 0x19145a1855e83bb 0x2d0e6df896685bb 0x7762bc83b503b9 0x7760ee87a5133d) (w 0x33622f9c5f30d09 0x2d82569c10f15a6 0x2a4426d4b618336 0x33f43a283bf18ef))) (q (q (w 0x6942bc86db05ce 0x14cc2764cc7858a 0x39ac3a684150f3e 0x105616284d105ca) (w 0x81c67ac1a32095 0x10541938391050a 0x3ea4282834906b2 0xf0c3a9872d0f4a)) (q (w 0xb1426881090222 0x2db220accc703a6 0x36fc4544b6d8222 0x368e1398a649b37) (w 0x38560d283b50f35 0x1d1270bce3d12cd 0x14126ebc4d11bae 0x1e7c5874e238f56)))) (q (q (q (w 0x83a73ec2e70e9a 0x1e7c46b472f8e5e 0x81c105874d0402 0x3ea41ac8cf505ce) (w 0x17c1e187530e5a 0x80666381d3058a 0x272c28381031899 0x2c441e1c9af1522)) (q (w 0x2c46028909291af 0x1a42742cf770aad 0x308a7a3c595075a 0x12946194c2380e2) (w 0x13447e884ec9ebb 0x1a3409f87409ed7 0x3daa7bbc10710b2 0x1cd463b4f798a6a))) (q (q (w 0x6942c187cd0f8a 0x216263bc2c50af2 0x431a7bec5051daa 0x3f4629a8f8b89a2) (w 0x1f1c3c287d515e5 0x14142bc87a50f52 0x134444c88c9165a 0x233a579c3e70822)) (q (w 0x299281fc8cb08f2 0x4244d450458a56 0x3df630e84d11efa 0x39f2825cfd111f5) (w 0x3bc1004e7d81de 0x2c965b68b250212 0x3a41ac86dd2099 0x352c5b68fb501e2))))))) (q (q (q (q (q (q (w 0x187426882c5198e 0x3a446b88d481d3 0x1a1c47e85d111f6 0x240c02f84d1179e) (w 0x17cc360889d0d7a 0x23ca074c68513ae 0x3bc7bc504ba096 0x415e3f68f709ef3)) (q (w 0x22ec0748f7911e5 0x275c36086bd1206 0x2ff482540e98d0a 0x1b0435e8903179e) (w 0x3efc7be504b93ae 0x1f1c84c87ab101a 0x32c43e887d70faa 0x7e2658c57909a2))) (q (q (w 0x3c9c400830d0f4e 0x1edc76882cf06d6 0x32c446a85350786 0x23cc34385d111f6) (w 0x3a482588fd08f2 0x1af4481805f09a2 0x275c2f986c1113a 0x34c18640e98d0a)) (q (w 0x20063368a748be7 0x72c5d949d79c2a 0x1cc4282820b07c2 0x32c63a2874b135e) (w 0x275e0d283b513ad 0x3a2a1cec39d1f25 0x2bc471a4e1586be 0x17ec3ff4e8b8612)))) (q (q (q (w 0x1e94357874f0f8e 0x2794283852b0f5a 0x1d3c1754ed189a2 0x3b444d483270f5a) (w 0x2a343ff4ed1834a 0xed47284f7d85d6 0x3a46f488fe9ca3 0x3e4e31685b281d3)) (q (w 0x70a825c6930d55 0x18b4330508384a2 0x425e07789d6a127 0x328270ac10f1c29) (w 0xf46ad83d90682 0x181c2db858f0b22 0xb1473e4ca18af6 0x3dd26adc4d1034a))) (q (q (w 0x9fc3304e7d81d2 0x17046bc8d6d0722 0x19dc24884a9132e 0x38c3db82f10ab2) (w 0x43c4d489e5135e 0x24aa84cc33f1126 0x49c186909d83e6 0x342416780f901e6)) (q (w 0x214c416909911d6 0x32ac0b4817f0a56 0x234419f8c9f195e 0x224c01489411cfa) (w 0x42662bf80e9130e 0x3de44f98dcd132d 0x428e44984d10a6a 0x23aa4f9c53513e5))))) (q (q (q (q (w 0xa445a8d5b2146 0x20b43c28f5c9ab7 0x327c602817f0f3a 0xed46ad88d1067e) (w 0x22d444984d12132 0x30162bf80e90052 0x4da6adc2c51c29 0x1e840818735199a)) (q (w 0x14ac07784ed1da2 0xe6483f824f0d5e 0xa740d284d10726 0x37344cb8185105a) (w 0x3b42666c1831126 0x31cc62c80ef0206 0x214c6ad88eb199a 0x23444b881831126))) (q (q (w 0x30144b88183193e 0xa445a88930afe 0x3be483f4c0581d2 0x163c1e38f7e993f) (w 0x426645f90389df3 0x341c47582cf1e72 0xcfc29a8ef90c26 0x25042dd8e7d11a2)) (q (w 0x25f42bd84d109d2 0x15540748987180a 0x1edc6bb81329cfb 0x3de44cb4d7781c6) (w 0x13a420882d91942 0x14d42688d069df3 0x3ce40de90989a0f 0x341c47582cf1a26)))) (q (q (q (w 0xa473e8ef911a2 0x3a44c38c0512fa 0xe4c64f83989cfb 0x41fc6138bcc993f) (w 0x15ec64f834118e6 0x9cc82289e4984f 0x41046e0839301c6 0x43c6ad88d1067e)) (q (w 0x16ec4298c2711d6 0x25c40c188931282 0x327e6ad8852984f 0x184c125852b1e8d) (w 0xe64139907f14ca 0x375c1724ef98726 0x30d407781030586 0x3be41938c7318b2))) (q (q (w 0x6144168071094e 0x32844cb8c9f11d6 0x224c26884e905b2 0xa445a897d0af6) (w 0x384a61ac4110306 0x23ac53288530a56 0xe4c0718e4b04e6 0x234419f90411b82)) (q (w 0x25c40c18c27186a 0x224c602897d1cfa 0x2932602c0e9130e 0x188c5a44c278c4a) (w 0x33a435c86b70c4a 0x272c3e48b499526 0x432261ac7970f3a 0x32860748c050d8e)))))) (q (q (q (q (q (w 0x141c32580cf1621 0x1fb427683bf0a0a 0x1ef44ff8ca5135e 0x13442ab87b90f6e) (w 0xa146608b118952 0x2c4614e8b109c27 0x392e4298e7311d5 0x38c0cd8c3509d9)) (q (w 0x214c7258d091a26 0xcfc268838f0692 0x20b40bf89710a6a 0x32bc29a8e131622) (w 0x25c401488b50afe 0x40c4d24b11867e 0x30d67398e7111d6 0x1b1c4b8838510a6))) (q (q (w 0x134483f8e4a870b 0xe141c74e139126 0x26944754385867e 0x37644298103021e) (w 0x1344709838502d2 0x16ec7a486c712e2 0x2c444be85350af6 0x17c4a08ca111a2)) (q (w 0x25c43628997130e 0xe160748c050d8e 0x13447fe8d771ed5 0x14d461a4b118a6a) (w 0x2344588838710a6 0x265c4b883851942 0x134460286c50d8e 0x41742c9438581d2)))) (q (q (q (w 0x356c4754b118b1e 0x214c0c188931b9a 0x4b45b54c0592e2 0x2dae4758d0901c6) (w 0x164a61ac07d1255 0x198a650c3cf0382 0x35e41e38cbf095a 0x32fe2c8858f0d26)) (q (w 0x894047812b0eb9 0x32fa3aed0cd03d2 0x181c6098d690ce6 0x2a2e0478a8a997f) (w 0x268c51a8b39043d 0x268e2bd8ceb036e 0x33ae83f81170fdd 0xe16074898f0709))) (q (q (w 0xefc1dd8f7710a5 0x14d453a879713ca 0x30140778b0f0db2 0x22d402f84d1034a) (w 0x356e2bc898f0052 0x26bc33087b71ab1 0x43c1b689a904fe 0xf846c44d5985f2)) (q (w 0x214c6ac8b6a9aef 0x60c295839112e2 0x417c6558d7902d2 0x13a46ad88d1195e) (w 0x32fc4be898f0052 0x25f25b5c9411126 0x25045b585cd1ab6 0x356e2688e729ab3))))) (q (q (q (q (w 0x1a4c1f08d610861 0x4b427b8d6d0dbe 0x23ac6848d3b01c6 0x14ac4b888531ab6) (w 0x417c6558d790306 0x17346ac88d1195e 0xa44a0889316d6 0x204480546df931e)) (q (w 0x35662688b3e96d7 0x22d46ac8ccd12e1 0x23ac429898f0052 0xf3c4504ccd993e) (w 0x19cc33b8595061a 0x29ac30981f90d52 0xe641b1907f06ca 0x25c40c18f270726))) (q (q (w 0x1664666897d1eea 0x263c01489411126 0x2f72666cc9f11d6 0x3854087835f0cda) (w 0xa445a81d310a6 0x265c5eec61d131e 0x13dc21a4d598dbe 0x34242f08cab1782)) (q (w 0xafa6adc07d059e 0xe4c187817f15e2 0x356c0de907f0722 0x3e407988bf1256) (w 0x356e4498d091a26 0x23446ad8d5911d5 0x166401486df199a 0x3a41c28941131e)))) (q (q (q (w 0x74c1628b248dbf 0x263c01488b509a2 0xa140e58208964b 0x23aa666c38f061e) (w 0x25c42688b2511ae 0x235e36289970d8e 0x2c9654889cb2015 0xf0c071879716cd)) (q (w 0x23445ee88eb1a12 0x1b144cb84d111ae 0x3a436f86c712e2 0x128461646df870a) (w 0x5fc2ac882d10a6 0x1ee44758dcd02d2 0x27fc1f684150e2a 0x2c3c36c89e50f42))) (q (q (w 0x17c2688c050a6a 0xa445a80ef1126 0x26cc7754415931e 0x2db417282010e8a) (w 0x80626881d3058a 0xb1c65488590b4d 0xb9406887d50cda 0x1ea429c853120a2)) (q (w 0x27946eb801b0f5a 0x316408188bf1352 0x214c59f89710306 0x265c30e820111d6) (w 0x3bc02f84d1082a 0x263c01488b504be 0x224c6398327070a 0x3a436f833f11a2)))))))) (q (q (q (q (q (q (q (w 0x8043638f528403 0xcfc07484d111a2 0x25c61642018dbe 0x327c475441582ba) (w 0x25c22d3c893180e 0x1b66268818313e6 0x41fc4298ef511d5 0x25f236fc3491126)) (q (w 0x1a4437a83ad0b2e 0x1abc03884a70a56 0x8bc125824f1982 0x169c4cb85e70dbe) (w 0x134436c83930732 0x93e0fe84110b32 0x93c2d3c0291169 0x3a44c78201070a))) (q (q (w 0x32ac2958b8e849f 0x1a460fe857f076a 0x6f4683907f11d5 0xe4482082ef12e2) (w 0x35a46098d790cee 0x11e44cb46f59126 0x25f426886f511af 0x6b445a46918d22)) (q (w 0xe1412788d10d22 0x93e074898f0402 0x129c2108acb0efd 0xaa4660899700e2) (w 0xf9c26886df072e 0x31cc2d388d10db2 0x93c1a08339067e 0x224c4c78201070a)))) (q (q (q (w 0x1b1446b424f81d2 0xe1407484d1049e 0x33243ff42018402 0x29b44ff87c709da) (w 0xe1685285b0849f 0x40d22d3c5cd197d 0x4c3bd46918982 0x31ca36cc017001a)) (q (w 0x35e236fc65b0c5e 0xfe47c946f59ad2 0xc6c18c83088fff 0xf1c57b431ba0ea) (w 0x27ce256909291af 0x3a607482011209 0x198c28283e11211 0x1d2412782850f4a))) (q (q (w 0x5b41ab80ef0662 0x25c40d284c110a6 0x1344274868111a2 0x3cb4468420181d2) (w 0x80607482011d3a 0x1abc484c60f046d 0x1aac33986951a72 0x2cfe340894095ef)) (q (w 0x17044a042018402 0x3a744be4b678b7e 0x8065b3820116db 0x3cea5c7cb670d01) (w 0x27cc41680b90116 0x5b43a482850532 0x214c7c8835701de 0x2d9c1b78971102e))))) (q (q (q (q (w 0x69479688d1064e 0x2e3e0748b8f11a2 0x2db25eed08912cd 0x2d9c59f8201171e) (w 0x2b2e1f08aca8403 0x23425b6c0851869 0x80435e86c3219e 0x18b473b420181d2)) (q (w 0x301679680e8971f 0x433a603c2710cb5 0x36fc49a4c2d8d86 0x3cbc2eb8c05186b) (w 0x327c6d688c0993f 0x32fe3188658993f 0x2a62603c27b180d 0x33261bb8a7994f2))) (q (q (w 0x1c32559c3531566 0x41c42c85310d1a 0xcc40b68ed10a0a 0x1e941df83bb10a6) (w 0x263c268824f14ea 0x15e40d280e91252 0x5f403a424f81de 0x1c3661680e880eb)) (q (w 0xd5c41682990e91 0x40bc42981690302 0x1d343cf84ed0a56 0x3a44a084d105d6) (w 0x30144b88327034a 0x8044c3870d049e 0x3bc64f88d112fa 0x38ac100cc9f11a2)))) (q (q (q (w 0x1c3660288d0849f 0x21667e0824b0b21 0x9341a283191c69 0x19cc33d857b1826) (w 0x130432c827510b2 0x173430389710d22 0x3a41b7870d1282 0x214a100c201049e)) (q (w 0x23aa386c331191a 0x234407482010fea 0x93c4688c2d049e 0x301444c420181d2) (w 0x22d44518c891152 0x2bcc46542018402 0x80434185bf180a 0xf9c376424f8d7a))) (q (q (w 0x16fc0ee8ab08feb 0x2d0c35e84d11e5e 0x2166268909683bb 0x77612781dd0401) (w 0x774579cdbf118d 0x77635e8e21049e 0x77446890cf01d1 0x2184314859e849f)) (q (w 0xeb42db841f130e 0xbac0cd85950b22 0x1d3c548878520a2 0x13b43d087970f3a) (w 0x28e433680ef0662 0x304c52386730a56 0x3a4494898f09a2 0x1b0c42c897d0c0e)))))) (q (q (q (q (q (w 0x30b62db8e1e9687 0x30b44c383e71931 0x66c0ce81a31522 0xb241638a1d0f2e) (w 0x28e434f84ed0cda 0x24a44c784d10a56 0x21644be860701d2 0x32a234fcb430d86)) (q (w 0xb1c2d18c4900de 0xf9c3e8866d0592 0xeb44c38a9f1cd6 0x8e41288c83185a) (w 0x1a7c6e48695068a 0x24a44c7836f09a2 0x21644be860701d2 0x3bc5a183270d86))) (q (q (w 0x77445a824f11a2 0x2f7c72941dd8402 0xcbc70787648403 0x93e0248ad706ae) (w 0x2ad434fc16d108d 0x30144b789670662 0x1a1435f80e903ba 0x2d443a88afa90b3)) (q (w 0x421a3a8c34f039a 0x1d9c1ba4a1d8c4a 0x3bc42c4a39900e 0x2d0e79688a890b3) (w 0x3a434286bf10b2 0x11b412f8a4c90b3 0x1a9c3398fc097bf 0x21861aa88609913)))) (q (q (q (w 0x21646028faf1869 0x3ea43aa8a66986b 0x191c22987dc991b 0x37c449a4c999df6) (w 0x239264fc6bf180a 0x341e30d861d1c76 0x81405480bd06f5 0x26cc398826f0eca)) (q (w 0x18940e68b0b0eae 0x1b8436e906b0dfe 0xb7c054c3530536 0x216464f8c34817b) (w 0x9be5828506840b 0xb7e5848aa9106d 0x233c14d88c11d3a 0x22640ee8af301d2))) (q (q (w 0x422407446ff840a 0x23045e782de90b3 0x231c46780e90536 0x81444c86ff0d7e) (w 0xed460b420583ba 0x1ee44ff84a309a2 0x246a16fc7bb15b2 0xc641a246ff88c2)) (q (w 0x1bfe37f86a6868b 0x293252bc68b14ad 0x2c163a784772086 0x1d3c3f690431931) (w 0x305e14d87a10f3a 0x385c61ac47912d1 0x13444eb8c0512de 0x9442ca4c059b7e))))) (q (q (q (q (w 0x125423b8b7e84a3 0x3bc6024b7f87c6 0x1d3c3388072980b 0x10c3d086fb05b6) (w 0x13bc3728c8b1352 0xb7c5bf89d316b2 0x14b425184d1076a 0x38f445540439ed6)) (q (w 0x227c45788a90086 0x3a46028dbf1166 0x10c23c88ac8087 0x3bc60288b309a2) (w 0x3a4796896e8087 0x2c1216dc0430d7e 0x1fcc3f3834d06aa 0x128c14d8f711542))) (q (q (w 0x25dc127884885bf 0x3dac299852d0536 0x3a426889d71cce 0xb7c81587e68dcb) (w 0x1b9216fc29b1ee2 0x14b416f861b1c76 0x3a47338f6b0a66 0xb7c2f6824f1096)) (q (w 0x11e47b585330a5a 0x1344074829b1cce 0xb7e76a8a4c849f 0x272c23b9043075e) (w 0xd341aa874f153e 0x2a843f987e90fce 0xbaa372c29b0c96 0x10642c9819b1962)))) (q (q (q (w 0x274e2bd85b9075a 0x2a7c60b88091da9 0x1b9424a89d309de 0xcc426889d701d2) (w 0x93c4b3896b122a 0x1b9626880e913ae 0x1cd44ff8b61040d 0x72c28287ad0f4a)) (q (w 0x186c2d685af07c2 0xa6c2dc857b0dca 0x275c35f824f12ce 0x93c61a84d101d2) (w 0x2f52127c6bf09a2 0x1b9624a84770c46 0x10c16d80ef049d 0x3a402186bf1686))) (q (q (w 0x93e2bf8bbe8087 0x18942ff900919c5 0x1fb43dc8f711a86 0x1e744ff87391396) (w 0x93c299852d0f2e 0x1b9445e88cd1f16 0x1fc2127c4a30536 0x186c16dcf711fde)) (q (w 0xa6c12788c91c76 0x1344467903f01d2 0x2b5c5078e1c849f 0x40ec3998ca28a5b) (w 0xfa437b4533803a 0x26bc81d85051352 0x1fcc3f383530e6a 0x38ec30d8f711ede))))))) (q (q (q (q (q (q (w 0x93c2968fd11192 0x40fc25180e90536 0x226457984d1119e 0x10e0ee82050086) (w 0xdd4102ca791645 0x214c1ab833102da 0x22d407489970536 0x3bc02181dd11a2)) (q (w 0xb920eec04311a2 0x1d9c4e58a6d1532 0xb92127c3750eca 0x1cce162835313ce) (w 0x3ce2234c03708d1 0x173467348bd859e 0x1ffe2e087fe93a7 0x1a4242bc6c310ad))) (q (q (w 0x17045c746918d86 0x283e1d08ae293af 0x44a11fc23f1a29 0xe7c1f9411380be) (w 0x34607280d087e7 0x38b253cc01519d5 0x17ac4274ae382ea 0x15ae362856a909f)) (q (w 0x34b24d1c5bd1345 0x12546434af38cee 0x2be61ac8af8960b 0x413a26dc1a509b5) (w 0x17c45974b4387d2 0x2d660b58bf0965f 0x42325b0ccff1c7d 0xe7c5a14b8f867e)))) (q (q (q (w 0x1e5c0ff8e2e873f 0x7fe4c68e471892 0x2d0e1d683e1085d 0x2b962688ae51319) (w 0x1a1c6df85c51269 0x290461f4bbf90b2 0xc3424881cb1df6 0x2f0408d807d0862)) (q (w 0x318c07983ad0f6a 0x15e41678b5505e2 0x290634385d112ce 0xc9c423816d1895) (w 0xa6c30e8a4117ab 0x37ac6df893512de 0x13445df88591562 0x2382520c04301d2))) (q (q (w 0x25a25dfc8591b7e 0x3db44b74bf1a112 0x2f740e983532112 0x3a434286bf17e2) (w 0x20443368b3697bb 0x1874533885f90be 0x36b47d78bdc966f 0x2f765208bbf179e)) (q (w 0x1afc5c29089108d 0x29040748bbf17ba 0x2efc5c2884097bb 0x22a2520cbdd1482) (w 0x2f766df8bbfa112 0x2f72602cb851069 0x2f22520c0e91482 0x13445034bdd8396))))) (q (q (q (q (w 0x281c1da81fe940f 0x3a42688bf107ce 0x25ba0ffc6411c56 0x134483b4c179f3a) (w 0x40c6e24c3581d2 0x305c61a8c41108e 0x212261ac0e906de 0x25ec251829b0a5a)) (q (w 0x30d60748c3512ce 0x31262688d9512dd 0x30d2531ca630b59 0x14d46f14c3597fa) (w 0x13444b7898502f6 0x11e4296884a98c7 0x321e63184d10946 0xa6c64384791561))) (q (q (w 0x7fc2688c3518c6 0x365447041ff81d2 0x36fc07484d103fe 0xf9c5728a0683ff) (w 0x38ac3208bf103a6 0x305c4bd4a0781d2 0x5ec3df8b6295cb 0x305e14d835317e3)) (q (w 0x1994346884f1ca1 0x272c35c86b70c4a 0xdd4195898d0f2e 0x259c4c687a10ede) (w 0x2b9414d86e5182e 0xd4c02f836f09a2 0x1e8607481ff140e 0xa6c4238e691edd)))) (q (q (q (w 0x2e141a987a11892 0x1e8607481ff140e 0x1efa60bc7f51309 0xd4c3fa8bed02f6) (w 0x1efe0748c170536 0x305c3df8dcf12d1 0xd4c2688a070f42 0x7fe6df80e903fe)) (q (w 0x366a3d0cbbf01d1 0x29040ff87a10aaa 0x24ec58d41ff8086 0x1abc34a89088f43) (w 0x18c433049098d56 0x23340d64a07895a 0x7fc52187a09483 0x6b649d81ac8f43))) (q (q (w 0x26025dfce2b11d1 0x29c44c58ef308f2 0x7fc3d084d11636 0x1e8677f874483ff) (w 0x2fb6349853d2179 0x305e4e487551bf5 0x30d6548873109b5 0x31263548f5b0731)) (q (w 0x77260bc353182d 0x318e0ff898f0052 0x13444dc89ef20cd 0x7fc42c89709373) (w 0x27be03e843690b3 0x3e4282892b07c2 0x1e5c21389af01e6 0x13444f284ed0206)))))) (q (q (q (q (q (w 0x14145a184ee990f 0x1d943b389af13fe 0xc9c416829906e6 0x14ac8178cab0302) (w 0x318c07484d1190e 0x7fc45a84c10d86 0x11343014b439372 0xeb41ef8beb0f96)) (q (w 0x1b5c03e87db0862 0x14147df892b07c2 0x26bc3e480f301f2 0x4343cb879d084e) (w 0x27942768103020e 0x15fc49484d109d2 0x141c7df8fd88c07 0x1d9c4d787c708e2))) (q (q (w 0x20b414c83730eca 0x32ac21d8181064e 0x14ac29c8531205e 0x261c2bc8aa30c06) (w 0x26e445a8b430b82 0x15fc429835702da 0x3a4494898f09a2 0x318c0ff88eb059e)) (q (w 0x216426086c30c76 0x8dc3398f4888e3 0x9d45738d691826 0x1a4430385cd0cb2) (w 0x224c260847112fa 0x21643618c6303fe 0x3274079909c88e3 0x1e9c5738c5f061a)))) (q (q (q (w 0x141c4cf8103130e 0x26bc301c2cf1126 0xdbc268898d0f2e 0x25044758c6301d2) (w 0x30f2238c1ff08e2 0xb3c60982ef037a 0x1f2e3d38ae68daf 0x25f445e88bf0dae)) (q (w 0x318c44986c308e2 0x11c642c81ff11d6 0xfce311861d07e5 0x1ae419583331439) (w 0x14c43b7880f06f2 0x27943d687ab0a72 0xfca36bc4d10a0e 0x27fc28284ef077e))) (q (q (w 0x1d9c0868107135e 0x28c41bd86d70eca 0x263c26888b50536 0xa40b683571252) (w 0x11c44cb80e9131e 0xfce0ff88530822 0x26bc2bd85bb14c5 0x186c30e8765130e)) (q (w 0x22d414d8a3106f6 0x13441f9897d005a 0xd5c2088471132e 0x318c475885302da) (w 0xea2016c0e903fe 0xc3433f80f303e6 0x15ec45f8af318be 0x203c4c6897d117a))))) (q (q (q (q (w 0x1e943d5898713fe 0x224c268860308f2 0x11c44cb82cf06de 0x250463188eb01d2) (w 0x32016c1ff005a 0xb21f9c4b70956 0x1432016c1ff1446 0xa641f08373145e)) (q (w 0x60401e882d0862 0x32745ec82f3064e 0xb3c45a808501f2 0x3242458e1a83ff) (w 0x22c0c088631b5e 0x1b0c1428299105a 0x2a9c39544718982 0x13dc21844ef8e5a))) (q (q (w 0x228409b46d78272 0x2d742ca842d079e 0x29ac30986a90ce6 0xe641c9836320fe) (w 0x81610283768fb7 0x377a42cc68d1499 0xa6c5ea49b989a2 0x26e44548ab112de)) (q (w 0x111420784310922 0x4e433f816909ce 0x40c08b8e050d36 0x2d5c17888691bb6) (w 0x10c1678aef18be 0x38c274850301d2 0x37ac6f48687005a 0x1a146f88bcf0afa)))) (q (q (q (w 0x4e408190b49373 0x2c7c40d808b026a 0x134447288e90c3a 0x5a46288d9093cb) (w 0x4d409980690116 0x42bc5c281031096 0x2f3c07189e5180a 0x211a4f2c0e91b5a)) (q (w 0x279450ec8e1170a 0x1cb24dcc9b9005a 0x405483549e5900e 0x2e7a511c75116a2) (w 0x3a41b78c5f0206 0x1c644b34a6381c6 0x211c0b688bd06ae 0x46c53189350f6a))) (q (q (w 0xdbc62f8103022e 0xb407180e90086 0x14d47d940439372 0x298e46d88e511c6) (w 0x29ae49d8b31126d 0x1fd44c08b3112e9 0x3a402f8a6314d6 0x18f2535ce2b0c82)) (q (w 0x226c4558111076a 0x29ac45788a3115a 0x38ac320805f019e 0x3a48578a628c7b) (w 0x298c857889a94c7 0x3a43208e2b0c7a 0x134472088e28c7b 0x24da531c0e906de))))))))) (q (q (q (q (q (q (q (q (w 0x33c02f893b08b6 0x3a41a98c8f0222 0x2b9414d8bf088b7 0x116c074835306de) (w 0x22aa22dc63d14c6 0x116c45188b320ee 0x116e31e80e909a2 0x23a4683829b05b5)) (q (w 0x2cda16dc0e911b6 0x186c7f94a6383a6 0x2e1442087bf1c76 0xb6e07482db06a6) (w 0x116c16d8c051135 0x5441bd42db8c7a 0x10c16d8a1c82a3 0xde2021c02d1372))) (q (q (w 0x1b841ab8ce91a6e 0x1dbc4e580510226 0x1f0c3db8b191bb2 0x2d8c0bd8535064e) (w 0xb3c17880ed01ce 0xb407184d105f2 0xb6e0748929131e 0x1dbc1958d3702a1)) (q (w 0x14d437087c3162e 0x4440768b6302f6 0x23ac1a98c8f019e 0x25c407481dd05b6) (w 0x10c4c78929116a 0xcec6574043805a 0x116e517837a85b7 0x1d9a284c06b0a11)))) (q (q (q (w 0x5460a8905920ca 0x9be087826f1cf1 0x323231ecdbf0085 0x189451847bf86a6) (w 0x71408181fe9373 0xb3c1798b57084e 0x1cec199837283ff 0x7343d686dd0ede)) (q (w 0x9bc165850703a2 0x7fc4758e15021e 0x11c4429816d06ae 0x38c26889410982) (w 0x22d4494898f0086 0xb407380ed03ba 0x4d2021c63d01d2 0x43c47582cf10d2))) (q (q (w 0x5b41ab87190206 0x25f4071804310a6 0x18f4074802d03ba 0xd4c28481508087) (w 0x180a0a8c3b509a2 0x214c0b6835708b6 0x13445bf815111d6 0x7744be8929131e)) (q (w 0x22d414d836f005a 0x109a0a8c0e90c7a 0x1d9416789af1eca 0xd5c5c2837b11d6) (w 0x5444a0885302da 0x3a402189970536 0x77445a80e309a2 0x4182021c02d0c7a))))) (q (q (q (q (w 0x213c2c040e98306 0x1d6c3ea8d0082a3 0x1f2a0ffc7ad0f52 0xb3c45e82f1117e) (w 0xb40718b8511d6 0x18f442980431126 0x1fb43ab404383ba 0x9be4c889b683bb)) (q (w 0x17c2016c0ef0059 0x25ac4c584a3147e 0x116e58d85eb0bda 0xb6021802d1481) (w 0x10c16c8a430359 0x1af422d402d805a 0x6b6021802d0d06 0x128c1f383b51ffd))) (q (q (w 0x25ac4c5898112ee 0x176458d85eb0bde 0xb40d685c70ba6 0x34bc3e841ad8086) (w 0x26044bb8d67076a 0x21940168b1b0bda 0x10c0d686bf1796 0xa5c146873e805b)) (q (w 0x263c0148042835b 0x11741ec4029805a 0x19ec185402d884a 0xf6620083a68087) (w 0x186c18883490d71 0x40c2d885b30cf6 0x272c282850707c2 0x333c11b4425935e)))) (q (q (q (w 0x3484568445b95ce 0x11442f889ab0d66 0xe8433387c31022 0x29b43e38f7c88e3) (w 0x26e439e4509834a 0x29b454345efa012 0x77e02281de8c07 0x41a231ec6931235)) (q (w 0x157a38cc53f0a8e 0x180c4ee47cba15a 0x246e01c850090cb 0x26e60cb81950619) (w 0x31a4eecf590abd 0x7bc11b40c78562 0x14f42a2891c943b 0x15ec2dd8ac8945f))) (q (q (w 0xe4c6d18398947f 0x29ae6ee8ba09483 0x87c7c282550391 0x8161988204950f) (w 0x2a9e29f854710d9 0x21b2568c52b1e6d 0x2b9633a869319ba 0x2cc615c856b0cc5)) (q (w 0x2dca59bc2972011 0x2dba0dcc57b0372 0xd2430d85b3136a 0x109433389ab0d66) (w 0x242a212c9cb135e 0x1cf2359c3ab074e 0xdf2485c32b0666 0x146259bc377166e)))))) (q (q (q (q (q (w 0x1cf228cc4d70d1a 0x29825a1c32d066a 0x29860d586710772 0x2aac26b8e090f1d) (w 0x26bc23b8b5d8a0e 0x16d433d830896c7 0x26ac1f0861b0692 0x272c283850b143e)) (q (w 0x2fcc2824b6f935e 0x2dfe35c89ab0c36 0x23625cfd0a51765 0x5c1d248d9834a) (w 0xf5c1e8844b0026 0x10841d88cf09767 0x11cc3f14bcb8846 0x11ce2858a1f1556))) (q (q (w 0x1d9c4d787c716b9 0x9ac4d547e38eca 0x9ae2398a1f0a0e 0x6260d2819d0311) (w 0x16e410781a512cd 0x39943aa8aae88e7 0x9aa5eac35310ce 0x17ba135c9af1396)) (q (w 0x2cdc14d83330656 0xc16281888bdf 0x151c67d418985f2 0x18048034b378a7e) (w 0x413424e864d0c96 0x43455546018f1e 0x13647e14beb8dba 0x157c6688d1097e3)))) (q (q (q (w 0x13c5934bf388a2 0x2c9e1f4806b0a16 0x284a013c0270a65 0x44406780bd02f6) (w 0x2f546a680270dca 0x128c02f829b06a6 0xd740e68afa804f 0x14ce29b8a4c817b)) (q (w 0x28a6251829b1451 0x21868218861049d 0xd2409b81691645 0x39bc187807b0586) (w 0x30160f488bf1256 0x218261ec16d10a5 0x30f41be876714da 0x24ac45a80410536))) (q (q (w 0xcc4602805f131e 0x265c07180f501f6 0x2ecc244856e90c3 0x108c2f485b50922) (w 0x4c40348c1b00b2 0xeb4208811b03e6 0x20c419456f8a02 0x30160b4816d0272)) (q (w 0x30141bb8b6f0ec9 0xc246ed81030692 0x2062602c1e9061a 0x22ca40cc29b053e) (w 0x20b2631c81918a2 0x2b64611856f0302 0xc441a483750ed2 0xeb445f892b03e6))))) (q (q (q (q (w 0x265c45a829b0a02 0x308c81e81388adf 0x201c51c878106ae 0x15bc1eb803112fa) (w 0x30144cb88b50536 0x138426f83ad0662 0x13ec280867d0cf2 0x45c83e456f8a86)) (q (w 0x40c53588469473 0x21842b7897094d7 0x123624680668adf 0x46c0f985b50026) (w 0x207c20083c500fa 0x19e426f88931282 0x15bc4308c711b8e 0x31cc520456f92e2))) (q (q (w 0x16d2430c6c718b2 0x2182203c407091a 0x150c44989050306 0x12362b780fb117e) (w 0x3c32430ce971209 0x218448288bf0306 0x12362b7848d1b8e 0x15be07a80fb0f69)) (q (w 0x1236468848d12e1 0x23aa602c0832109 0x214a386c0e30e1a 0x23ac49589c11006) (w 0x371c09a84e11d56 0x1c36246870d18e2 0x2902056c0ad0185 0xc9c5ca40c38d8e)))) (q (q (q (w 0x1a4c1af86ab1007 0x1fec446886d10a6 0x23ac0c186c70aea 0x150c24680e3120a) (w 0x234438688610e1a 0xb1419887068e1b 0x123408188eb10a6 0xd7c40147078e1a)) (q (w 0x241447588530186 0x3d409381250022 0x30e2a1850301c6 0x23ac429835f137d) (w 0x30c63884cf0a0e 0x1c34081848d0e0e 0x44467240c391a2 0x30e0618970891b))) (q (q (w 0x112c009800d0d65 0x15d43fd87f7097a 0x170c36185432156 0xc6c3ae46b39472) (w 0x170c0f486b315ee 0x398218dc6c30a86 0x5c22583a9074a 0x1fdc25e8013001a)) (q (w 0x150c51e85750ff6 0x260c4be46b38d86 0x1a2c18d8e4d116a 0x27245d08a9911d6) (w 0x1d9c4d989cb14da 0xd5c19883770eca 0x140c449890510a6 0x1acc0c181690a86))))))) (q (q (q (q (q (q (w 0x38c64b40c38186 0xbaa18dc509100e 0x1f92383c8071736 0xae43ae470d8e7e) (w 0x41fc3f7475d8b86 0x39407586e08fcb 0x234406189708fdf 0x200e1ed8e608187)) (q (w 0x38c107874705d5 0x1d1e09b813300d2 0xd5c00d87e306e9 0x46c08b88470f6a) (w 0x1b9419887470206 0x366c4b3829b034a 0x2f3c2e385b9126a 0x25bc4b5805f0d0e))) (q (q (w 0x1d1e6f488f90c82 0x1f8e6f4833111f1 0x23845a0810f108d 0x22a414d87e30e8e) (w 0x25bc6f488f91de6 0x395423947478c82 0x26bc4e58ae914d6 0x2ad43b2876901c6)) (q (w 0x16e44b3833106fa 0x3bcc454829b0d0e 0x19044b78de911f2 0x36fc463874702d2) (w 0x1fbc5a140c38186 0x1d1e05e848d08e7 0x1f8e01480c312a5 0x1f8a3f7c9e71305)))) (q (q (q (w 0xa406189471b7e 0x218616289828fc7 0x1d4c0a58a6d1f01 0x31cc35549c19d6a) (w 0x27cc4488aa715ca 0x224c45a82b9011e 0x17241134891920a 0x31ca4f3c8b5011e)) (q (w 0x28e61cb839904ee 0x4d427d80611dbd 0x281e5038aa694d7 0x31140308a6b03f6) (w 0x722535c893026a 0x169c1c8836d045e 0x1054495832703c6 0x29ac07180f501f6))) (q (q (w 0x1c6c0b380a5014e 0xc143a987590e1e 0x23ac162835f021e 0x89c4c782d90a06) (w 0x5fc41681cb10a6 0x23c2ed82251472 0x3582052c8930572 0x15ac59886a90d26)) (q (w 0x89405281e118e6 0x22d42ed82b9011e 0x296482889300be 0x181c2d383411911) (w 0xce46bc8c73140e 0x1c3e2e688930b4e 0x2f4c503c0f509f5 0x29ae45f88931256))))) (q (q (q (q (w 0x2bde639837f1bc9 0x1abc355860f208d 0x3e5c45f8a6b15ee 0x41c2535c8931b9a) (w 0x2cc663986a50712 0x3c08b81f9061d 0x1a5416a8325028e 0x37341548d790706)) (q (w 0x274411581c49683 0xb6c33b867d1ada 0xcfc2d382f705e2 0xb241e049d18422) (w 0x137c27c43c185d6 0x1e525e9c53f1737 0x3ac26d4c2381ea 0x29b439887d51f02))) (q (q (w 0x321e16287530eae 0x1562644c47d0cbd 0x322e29586a51c62 0x250464583e713d1) (w 0x14ac55380a50c62 0x33bc5ca40a5930e 0x1d643d58507099e 0x42424f4c10f1392)) (q (w 0x3d4096892b03c6 0x14025cace5b09f6 0x22fc052821d007a 0x29dc081812b024e) (w 0xdbc0fe8c9303c2 0x35e41a0907f18e6 0x214c0b788930672 0xa0c5ee8940814b)))) (q (q (q (w 0x322c24084ad0f6e 0x31cc55386311662 0x120644983391af2 0x1ea45e48db90a15) (w 0x129421087850efe 0x29ac4a083e700e2 0x37340bf882d0902 0x41fc0b780a5116a)) (q (w 0x214c4c388930682 0x202c3e98d66814b 0x173c35d894112fa 0x197c556861b0bb6) (w 0x2f245fc850a8903 0x25043db83e7135e 0x120424884ad0ab2 0x19dc345834920fe))) (q (q (w 0x5a41c8852b154e 0x15ac64986af0d52 0x2992240c8930572 0x15ae1548b410a7e) (w 0x2d6405183bd15fd 0x2044404871d0f8e 0x25f432f861b0d76 0x24a416c870f1ac2)) (q (w 0x142a1dec8b5131e 0xf9c03884a518f2 0xef645a83bd1282 0x25042528bc91405) (w 0x27c12e81c70e1e 0xc340e581f9000e 0x19dc34583bd0206 0x1aa4295853f0a8e)))))) (q (q (q (q (q (w 0x41fc11c860f0d5e 0x15ac1c8834906ca 0x5bc6e6817f105a 0xb6442980a50902) (w 0x322a052c9871126 0x27244f48759141a 0x16d21dec32706be 0x5fc33d805d090e)) (q (w 0x7bc6e683090506 0x5bc1de88eb20fe 0xce46bc834110a6 0x1764498c730c5e) (w 0x181c18281cb150d 0x18b43e1865b0eb6 0x170c2958aa70ab2 0x183c5ca836c8507))) (q (q (w 0x1aac35786750d2a 0xb1408784a50506 0x1d740bf88eb105a 0x22441a483991282) (w 0x7f415c85c31442 0x140c0b7836f05b2 0x4142141c85300ba 0x1f84002822901d6)) (q (w 0x199c35d826d0c56 0x142c2838475009a 0x1c6c3d5881102ce 0x1d6c09d813d14da) (w 0x272475a87530eb2 0x136162835f021e 0x1f8405181070009 0x108413283b907d2)))) (q (q (q (w 0x2b6410486bb1eba 0x69439a871d1396 0x1f0c3db87bb0396 0x1c42ac85b512fa) (w 0x2504248847b0b6e 0x18b44eb865f0cb6 0x2a9c339868b08da 0x183c35786a90a56)) (q (w 0xe441a4907f0472 0x5bc02688eb1126 0x18ec494898f0b32 0x14fc0a38324800b) (w 0x29e4532869505aa 0xacc1548d790706 0x37340bf882d000a 0xa0c45a804d11d6))) (q (q (w 0x24a431d885302de 0x1742cc8893131e 0x13633e8308800b 0x2ce432d8607150d) (w 0x6bc177405d8b86 0x26cc4d788f0828f 0x2fc409f8bca8413 0x1c744d78ad902c6)) (q (w 0x1f0c3db87bb0036 0x25f43078559038a 0x1aa423684a500e2 0xd7c087882d1826) (w 0x19dc2958aa71282 0x274417b88eb02fe 0x3cd460e82f11806 0x263c494855501fa))))) (q (q (q (q (w 0x22d419f816f1126 0x8bc1b6426590a6 0x93432f426d8456 0x321c7d442838c1e) (w 0x1d3c6928f80864b 0x31dc72987cd0e6a 0xdb60e982c5034a 0x26bc4c1866f0a09)) (q (w 0xef63e687c50e9e 0xc2c0e58103134d 0x1f3c5bb44218612 0x329c354447598b6) (w 0x1aca240c2f70cee 0xeb458944878306 0x15ae33a85fb09fe 0x19d43368efd1b85))) (q (q (w 0x1f1c2a1831b1306 0x15ac355462b834a 0x38c31583271c9e 0x14263e385430a12) (w 0xbaa2b5c14b1f01 0x2b5427f462b9d26 0x35e483844ff8b2a 0x1422387c33918e6)) (q (w 0xd5c1cd450994da 0x6040b48853105a 0x74c62d439b8d66 0x1f3e01e8e8c8ebb) (w 0x1f3c6e347e19f9e 0x1f3e07e82cf1f9e 0x43c18181cb185d 0x22443f088ea9123)))) (q (q (q (w 0x18c44d9856d0906 0xe6c43687650962 0x137c193860d06ae 0x371c429867d0cf2) (w 0x3f44ef8a19138e 0x34a4449845b116a 0xee42c2439b8a86 0x31cc48447e1834e)) (q (w 0x142c5fc8c5a9123 0x23c61f389af1522 0x64c0cb833f05dd 0x150c72d88029213) (w 0x4c1d284f89007 0x3ec07a888d0896 0x247c2ba8bed0cea 0x247e2a18183217a))) (q (q (w 0x111c056c0770159 0x27460c187fa9393 0x274448f49e98a86 0x2b41d2491f8a86) (w 0x31cc23480f5054e 0x1aac78884fb1cb6 0x21b434984df17a6 0x27442ba888d0996)) (q (w 0x2b644985430306 0x1bfc44686751005 0x150c76444698a86 0x286622583a89407) (w 0x116a535c1831b99 0xaa46394a799a52 0x2ab60bf8dcc950f 0x116c1a5825f1215)))))))) (q (q (q (q (q (q (w 0x14ac29787391a52 0x157c2ad84510926 0x242c1a5445b82f6 0x126c29b85608697) (w 0x2cc6143837a95ab 0x83a1a5c34b069e 0x1bc2c384230c86 0xec420f86e1034e)) (q (w 0x5bc41d434f8e72 0x26fc4588aae883f 0x3a92321c35f021e 0x27ca458c2090f6e) (w 0xd5459849bf8b82 0x156c1a48b0093e7 0xaac11b4b018722 0x17bc66887388557))) (q (q (w 0x22c21c45ef88a2 0x1d8e15387629663 0x199c1e14b39a0fe 0x199c23c43c39756) (w 0x3e847f64479927a 0x2d060f98308927b 0x193435b82850729 0x1abc35585fb0d16)) (q (w 0xe562518ffd0a56 0x21725cac1d31649 0x72c5924bc99afa 0x236433a8d1e9797) (w 0xb7a18dc7c70636 0x260c2fe863f058e 0xb7e149828b11b2 0x120607e84811fd9)))) (q (q (q (w 0x2faa31fc69f06f5 0xbaa34fcaab020e 0x201a0a9c15502a6 0xf060d289830782) (w 0x236603783b91945 0x2aae7628bf1203d 0x14dc297843b16c6 0x3b147fe847711b2)) (q (w 0x2f764e585f1135e 0x276e30f83ed13b5 0x27764e589af13b9 0x2fae199828f06f9) (w 0x16542cb857b0bcd 0x83c1d685fb0336 0xa740388c330c9a 0x1a7c3004bf98822))) (q (q (w 0x3ac5304c0399d2 0x307630e8ed494c3 0x31ca617c3610d71 0x3241cc839704fa) (w 0x30ce15b808902fe 0x1bda611c0fb1845 0x40b40d4866d1a16 0x1414597805120f6)) (q (w 0x14626b868d0a0e 0x316e28088a10269 0x107a63bc3e316b9 0x175421c4c7982f6) (w 0x62645c3cb011e 0x440c981951e9e 0x404200cc0150016 0x17b48124c8f8212))))) (q (q (q (q (w 0x12bc7834c978bd6 0x327e33c88d69933 0xf0a4d8c5d51361 0x175456443c39396) (w 0x7c01085869593 0xf2c1ec8434803f 0x6e60dc808f1db2 0x163a1ecc4e1140d)) (q (w 0x6e22c3c46108ba 0x33720dcca3f0326 0x11ec2078013193e 0x23c6458bd3086a) (w 0x341d44a078796 0x2e84333899e947f 0x44a5d0c9cb135e 0x94427f4c9f89b2))) (q (q (w 0x13fe07d8f1e84a3 0x10ba48fc6c7123d 0x2172653c43900b2 0x114c39b485d9212) (w 0x32229cd0f0836 0x25ba39bc4ad0972 0x272c84a490988f2 0x142a658c61d1522)) (q (w 0x8cc53c4c7798ee 0x186c5504ccf846a 0x7041eb859499bb 0x261c1b688d099c7) (w 0x37a444e4ce592fa 0x1b144824ce7916a 0x1a246724ceb8d7a 0x22d2673cceb19ce)))) (q (q (q (w 0x11e44814ce599ca 0x1b0447e8ce719df 0x1b044798ce50d12 0x11ca672cce50d12) (w 0x2c1c7c0898304c6 0x1cd43a7806b1f52 0xb143ec84750eb6 0x261c468875d03a6)) (q (w 0x2cfc344897d116a 0x11e44cb447580be 0x33ac4a089870ebb 0x23f467788f299cf) (w 0x33ac67386c119df 0x33942f5847499cf 0x11cc4c1447599ce 0x2943ae4ce59f02))) (q (q (w 0x261c468890511d6 0x2cfc23a868912e2 0x5ec59040a599ce 0x1fd44c344758662) (w 0x1a043aec941116a 0x11e44594b3f814a 0x1bc0544cf1915a 0x4243728733041e)) (q (w 0xa6c32184ef0222 0x6941a98bd5004e 0x25a44c08975130a 0x232a013c05f0fea) (w 0x9e67880270fea 0x228c46087bf127d 0x1d7435e80271272 0x327a013c0a5167e)))))) (q (q (q (q (w 0x267c2858d1d00de 0x2e847ee8371041e 0xef439a89af1522 0xf9c0d287cd0f8a) (w 0x189c67b8e8e8153 0x14144fc852f0f5a 0x5ec23c83e71632 0xb8c56884f88223)) (q (w 0x5ec088866f099e 0xec40d2805f0662 0x2a42c28e53075a 0x261c4688579034a) (w 0x25c44a0897d116a 0x9e05280270d0e 0x178a052cde911f1 0x9e01385e51bd6))) (q (q (w 0x2a626b8ea91525 0x2412088cdbf1169 0x1c474f43719b7e 0x20b40d285090532) (w 0x36fc1dec6c312fa 0x1acc0c0811106e2 0x10f42a94111890e 0x42f42b686751006)) (q (w 0x13be2a1846917da 0x83c57f84191df5 0x2a4439a87c70fce 0xa6c7fd87d90fa2) (w 0x24144cb81a50c3a 0x13bc35f897d116a 0x9c0888503123e 0x10666df89868223)))) (q (q (w 0x2502088c0270222 0x44601381111b7e 0x9c0888dbf11a1 0x44634288b4804f) (w 0x108447883491581 0x3274210c32702f6 0x1bb44758fcf059e 0x25c44be8265120a)) (w 0x1a14013811107ce 0x223 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,42540427928838137595074617225113165877),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,96768365977616),(15,1603340847749865477),(19,626467181525704934571931664471),(20,16979255381),(21,126033025614159698469126149),(22,954878033323925636),(33,124807321936022),(36,436884902009806879),(38,116011228913830),(40,285878858461004604379923676558893036717174151996416030),(46,42540427911506070350592978073182109865),(47,67),(58,653661659850430338636724617220),(81,5801031609882269859949141360254980),(82,1139547609955565632),(84,441402797100351538),(86,633901773822871374223512240321),(87,539804728798110070748749037703),(89,792726454291046533),(90,125355601207437),(94,1396146124611772457),(97,9335092949921024442455),(99,515041393876433066745964642444),(104,15975249692141054771219),(106,12483518613),(116,77380587534781987266404520),(136,2854839791214902643639393048672019060353589321),(137,1992383480595044417540),(138,767606847874518221259964399634),(162,12684845202),(163,846776247694762153),(166,1071983720276877513),(167,1000352269719158943043243311136),(168,59152937974807478921969945592753242158),(169,1387159816077869089),(172,29319845686869884164800524),(175,12986944721040072499223),(178,262463237744553761983627837444),(194,9335065917328345809041),(196,421967749017621098016838501415330152333316),(197,11363649248705133223956),(198,1153027620096835729),(199,92919471177861),(200,127008023060627),(214,15089945617330784911409),(220,8560329707623531749545),(225,810742502202318980),(226,1026915284316102788),(227,1026919682362613892),(228,1026919682631049348),(237,262460819745340580137078677510),(238,3023159),(239,10847144912193109417993),(250,819750800968704134),(251,1035927981531660455),(252,1035923583082487942),(253,1035927981531652230),(255,12654930343813439741990),(256,34156213174254881670037540),(258,292768064196575252),(260,1860034479222349855),(264,1008923427472842921),(265,1116971880009179217),(267,33249039122127751831879711),(276,1769972931565568044),(283,102266259734690),(285,13577312605488510509093),(287,4132561606655657517102),(288,1603336999258267693),(291,13577312588992682000429),(292,128452353101016640017170444),(295,2398355985748044677140),(296,39216871107069651019518920144669016232),(304,402911936794601760948778541626901246558212),(306,42540427928838136930901751986716942423),(307,10847144917140509089798),(309,1022572326136200961024501923844),(310,12819284141),(311,115465624150921100168511526),(321,77380587593335930254500013),(324,14610298719827592028177),(328,9335137994714801275044),(341,8892168410377017901201),(344,869296994543485073),(365,1139536062601142440),(366,4169459615997507534880),(367,4259926946187414448883584364506531474042134569),(368,227799103071384261606997393420),(394,25636085819),(395,128150638163960843855085594),(397,69292256896348437379333559496357617705),(402,3800484176835083935785),(418,864796144500637868),(421,122113314174702019078856736),(423,36998230174083467554250780716282109027926814302226),(435,12886466742),(437,110513066606725),(438,3984960646211910934569),(440,139103321980992),(448,188573828309030),(450,8855482117502895767718),(458,520012608283042160559371459813141174296649),(461,348491185593042022272599711573101674946625),(462,262470492295739760873408970758),(463,2150158273491089243907087965470759),(465,125906229469331),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(469,124804368744580),(478,344406966280484340564898141173233905737769),(480,69292256512535942771689632878729437190),(481,1860087259002101847),(484,8301958181607116439685),(492,14765695123),(493,1026932878649892996),(494,110512261300374),(495,1026937276964839556),(504,12027664488512367419398),(505,1013429776953188485),(506,12027736550504854511622),(514,122060220784775),(515,69823804943402543954854023),(517,963883583378350214),(518,1035941177416278150),(519,1035945575865442438),(522,386578382959305066761281567925472438943761),(524,139103657795686),(527,105559626350625),(528,3833828554945543616353720532017217),(530,15238055567003514880087),(531,8412620620654405927060),(541,15053020595190753755202),(543,923326993851793540),(545,932334193106534532),(547,986377388634980484),(548,7010555477762455486575),(549,119860593524899),(552,193520556679200),(553,3969979114415132469726511787332345683778224172),(554,77380587552798586611278025),(557,263426903973911056802613611113175055850643372043067433),(564,633901773527669425848631042248),(568,1069614047629090456813932388384),(569,32038969464754120205443078),(570,3578961118363849736228),(571,1860048774350102601),(572,62129319895113),(576,633901773527669419250957123765),(579,1139543211977121985),(582,11437373169107428777991),(612,8855446076609772716231),(621,7261835529744121302002566739337220),(627,981902380739747986),(631,633901773527669425848698183880),(635,125359158239381),(639,574473397090852727759310225557),(652,1891562427138105370),(662,436893148682518559),(665,2150175606465544500002193808932908),(693,93091014627378053465317403),(695,1008923424519667808),(702,15436906723),(707,1044961022799651021),(718,89464606292576719952224264),(719,13208364209366475923529),(722,77380144848956866029813934),(723,633901773564567404400195633314),(759,58492522465415955934038570931912515616),(760,3129451),(761,824256599484965011),(762,1139542110049312935),(763,1044949476249747589),(764,1333156202632519688),(768,65804249997893968256935446047940362281),(769,15385071001762416369684),(770,1639370194458083372),(778,1080994217999302828),(779,1135039063399170220),(780,9664471073),(789,1607818055877165076),(794,131957436235982),(795,131957436039342),(796,131407076245678),(798,77380587588826833874542796),(799,11806925066271564742704),(800,139104932995303),(801,5838921759),(811,1603411766250586180),(824,11363649242107861958661),(840,9335137994716411928752),(843,1017933926738911410),(844,9482765988852080984242),(847,119998505561551667107979268),(857,1139543211977121952),(875,68916926115773679280586888),(876,981897982156275784),(877,10957829906074121445417),(878,1787965337157812228),(879,42540427911505465924779328036943560866),(880,1823994134176776196),(881,3318039),(882,508954591950872624),(883,7748447747163028619411),(884,124826092160020613624643610),(885,1878109352683544596),(886,3800421130839018364969),(887,3800421132487614603286),(888,3449175),(889,1445717610041311280),(890,633901773564567400001813487778),(891,1992383480595245744132),(892,3318025),(893,3350793),(894,9998612718994336612418),(895,77380587633869427754893521),(896,3350799),(897,3547409),(898,126035017979635242799349786),(899,8458527442285725207711897794977828),(900,9150657044827889516646),(901,3350807),(902,277332120402588641210264829996),(903,5192923329041194462796328870584482),(904,34155954726160523019419665),(905,3514653),(906,3547421),(907,3383583),(908,9335047913926496157736),(909,3514655),(910,3547423),(911,3456759802112509794809503356636015011421011972),(912,7121294493398921978018),(913,1328620168083259436),(914,3252519),(916,1720442135448633391),(919,1589797059492610056),(920,3481897),(922,3547433),(923,1085487370991116421),(924,14942340130748496445506),(925,1783483730447679532),(926,1819512527466643500),(927,1842030525603495980),(928,15237560094622271291418),(929,15385134047211947704346),(931,51509734987504993514517775320814526485),(932,160950945671151468505186172948),(935,3547445),(936,34155880939180379420876841),(938,3137847),(941,3547447),(943,12064648055249806393410),(944,3318087),(945,1153027620231045265),(951,3547457),(952,756685010740740136),(953,8412674663849934520452),(954,103366375415956),(956,1026900988382969956),(957,900800198816596040),(958,1013429776952729733),(961,34155954825245761330094088),(962,3481929),(963,495449290693918752),(965,954843394345042004),(966,2271904730338006202848682145497134),(967,14610298737421724516418),(968,864771401797632064),(969,138548264091780),(970,1080944183911415920),(972,1135000021944164437),(973,25692699239112873404039188),(975,3514709),(976,1391668916283555878),(977,131403921899695),(979,100617462079638),(981,3514711),(983,963850593599782998),(984,819735405523927094),(985,1035908187637710950),(986,1008886589873487968),(991,4169428067157797150761),(992,810728206269186100),(995,3416421),(996,3481957),(997,4169459609949052469280),(999,76472970819349933284827304),(1001,3449191),(1002,3481959),(1005,5192923325413125664302841235521696),(1006,32946918338680239438708780),(1008,13134536697924534214661),(1009,1139537711398125655),(1010,8523265057398753345686),(1013,9445602264932722991264),(1014,3481969),(1015,250083535267882063511752671273),(1018,3800421132488285806633),(1019,9445872508950864896200),(1020,549492486222389279),(1021,1153045214430617760),(1022,14429905059),(1023,1085494517682479270),(1024,30528513261094473547677716),(1026,227054990114838),(1027,15385039458423552778281),(1034,118211594469559),(1035,1085494518890438791),(1036,756683909819277361),(1039,76472860084835697019748486),(1040,900799097895395409),(1048,995412079304810661),(1049,80273342496798),(1054,71335072983970160288530573),(1055,118209782243382),(1063,279807395833728110513388732462),(1067,9335137996365679403184),(1068,304565289076457720656460890156),(1069,9445872500153832145056),(1070,139101174259764),(1071,14130701413049537323046),(1072,11363649245956488470569),(1073,1153054010859307153),(1074,267425577441616076174524678164),(1075,1396151622304178198),(1076,8412530547011919970441),(1078,136354073264332),(1079,1139534415213011092),(1081,197370525392999),(1083,9482495749231247278216),(1085,70126147164364328548991125),(1087,200118431785009),(1089,99515802632276),(1091,1657386790648406055),(1093,1085493419378811013),(1094,1153060607123661005),(1096,77380587593326033643094178),(1098,959377233696587923),(1104,887309742778802308),(1112,3579082729298489434143),(1118,125906363785349),(1119,136351724003460),(1131,9335097462319832735945),(1132,99136086627477144262221829),(1152,70126184003803232857030790),(1156,8855446018328407760969),(1157,1819512527936528430),(1159,1950141655940522034),(1161,1441255788969967664),(1163,16643792929),(1164,1860034478551121942),(1165,990909029164556421),(1166,981901280825409620),(1168,13577312605486161862673),(1169,1035946125218201747),(1170,8523395679379461947524),(1171,8117526758669507674244),(1173,136349240836228),(1175,959359089606967336),(1182,117111143235765),(1191,16712081637),(1199,981902380337037398),(1206,87970997739655),(1212,1026940575633997924),(1217,11363649245956354228265),(1222,12544240880419607224340),(1224,1612356293946564646),(1226,3579082717203525926944),(1230,1441187618913443871),(1232,1540287703248683087),(1233,76473081517817778801025186),(1234,104465887043734),(1235,3800484190580187119638),(1236,188022327517206),(1237,25636266046),(1238,34156213174253781957345348),(1239,3383639),(1240,9335083936124767641736),(1241,3383607),(1242,1071984270166614182),(1243,1720442135448969278),(1244,12282257558),(1245,1396183508611162134),(1246,194067963502614),(1247,9445818460256972906672),(1248,423328047210754673847215404663010836602902),(1249,188022327238678),(1250,138003474981012),(1251,9445872506202152935572),(1252,4442283510990026350577335271522436),(1253,3383679),(1254,34156139261156903927382064),(1255,1013428127551529110),(1256,1153045214430617793),(1257,1085493418036633764),(1258,23690330174),(1259,1085494518957596873),(1260,141303955062848),(1261,13208377720165559361615),(1262,15238595925285077114912),(1263,120960574963893),(1264,140754200109225),(1265,34155954726160523019550752),(1266,10957820880733260390441),(1267,9150625502586591281192),(1268,9445872500154369171649),(1269,3137889),(1270,4501514517374382506016),(1271,1044949476249747591),(1272,549474892828344352),(1273,1441187618040913952),(1274,226505905537056),(1275,64987179143083960426365063),(1277,2548021),(1278,13134536690778379984932),(1279,3416405),(1280,3579082728200118861844),(1281,77380587629359780612186260),(1282,8707894651363880632489),(1283,626467786062473783474191409321),(1284,210014304886863),(1285,8560329705974398525606),(1286,3514721),(1287,32039670540121858879045636),(1288,3579028674008131698720),(1289,29319402897474615681351712),(1290,11400380605617169367072),(1291,1932097572630560800),(1292,65894242622850078675615876),(1293,1040449725517078678),(1294,8523233532201361793186),(1295,1720563081526566934),(1296,9445818439365111021737),(1297,3300664114626700120080608365352217005864927236),(1298,1013427028241260745),(1299,1873533183140954144),(1300,34155733401262084791279648),(1301,999917328266346631),(1302,210014908719159),(1303,9335065932723455115348),(1304,495431697299800096),(1305,140754200436937),(1306,869296994543542434),(1307,990909029768831124),(1308,77380587377129060528570528),(1309,12987016787981436002336),(1310,9445818456959310438560),(1311,65894242622850079749456006),(1312,77380587498735597725696160),(1313,16711753897),(1314,136349441753140),(1315,9445872508951536042172),(1316,138548465008692),(1317,1080945831702069300),(1318,262470492037476332793191841836),(1319,824256599686299783),(1320,117110606307475),(1321,7933005284632488460420),(1322,9445872513898734166197),(1323,1153060607592718397),(1324,115464959973545108205715476),(1325,120960709206164),(1326,1720563079982923838),(1327,104465886945415),(1328,13135468944696667447301),(1329,508963386902896681),(1330,77380587498732848208527522),(1331,210014305050686),(1332,75264155684704446714396840),(1333,9335137992515241042082),(1334,3416373),(1335,9445872508950931939516),(1336,139104932995241),(1337,76171514145718367237251220),(1338,30528992889958886600376340),(1339,855784546259771542),(1340,77380587593326032837787810),(1341,4169428067158266871840),(1342,30527775260717240165933088),(1343,29319845709414273399390228),(1344,963858837386477632),(1345,8892375584755768656008),(1346,227056735281214),(1347,9335137974922786513058),(1348,9335178524913900683425),(1349,127556839088291),(1350,1153060607592603709),(1351,1031448024156020871),(1352,3383655),(1353,25636331582),(1354,77380587593335931865440464),(1355,116010759012502),(1356,25636094003),(1357,1139534415481462938),(1358,9445872500154973159629),(1359,15384967400829514850324),(1360,508967236401610800),(1361,463918595878543422),(1362,9445746390018014355616),(1363,1139547059999383758),(1364,495449289687171103),(1365,15090976931199420915716),(1366,9335137974922383736977),(1367,1720563079982858262),(1368,1139547610358268000),(1369,292766964819214368),(1370,279804976653788186213557207060),(1371,1441205211435073591),(1372,2398346975800010735636),(1373,1585320401323032593),(1374,110511657238673),(1375,1396151622304153638),(1376,1855518784765788192),(1377,1157533419083047045),(1378,9126993941),(1379,968374537145360519),(1380,8449626716386238996644),(1381,227062506512466),(1382,1387154318989631508),(1383,136904701436071),(1385,495443793269940255),(1386,1585320400316342304),(1387,1441205211434975263),(1388,3449161),(1389,3579082725450735714312),(1390,1589814653826416648),(1391,3579028678406714949640),(1392,34088820334630),(1393,3579060207452061687830),(1394,9335183041157240832201),(1395,1139514621721690274),(1396,3449129),(1397,136345280765975),(1398,1387141674270367780),(1399,100617461989524),(1400,1153027620096827559),(1401,210023566729366),(1402,1589804757013643302),(1403,626455997522892332621903347847),(1404,495449840583925815),(1405,1396149973036736550),(1406,1441205211435089968),(1407,13134545706772720951337),(1408,633883637721679578931959398432),(1409,1157563658807279681),(1410,508954591950872584),(1411,10920927384338698674214),(1412,1080990366486618164),(1413,1396151622304178214),(1414,1531278304836354068),(1415,1531277205324841013),(1416,626467786025566774630070681732),(1417,13134568224770857803817),(1418,1585329197751541792),(1419,3579082717203660242976),(1420,3579082729299630407712),(1421,92915846799445),(1422,187473242849312),(1423,508967237542486033),(1424,19647332235247982129479712),(1425,19647332235247982129446932),(1426,227056735281190),(1427,846785142604664424908957491207),(1428,1855545176266473552),(1429,12544240884268099321929),(1430,8412616116498780954676),(1431,115456917283210309908570156),(1432,1044949476249731217),(1433,1531305793096949828),(1434,103366375415972),(1435,9335047913926496256052),(1436,77378373722803669688402065),(1437,1031427681043259565),(1438,29319845686892426971840520),(1440,1040435979809603719),(1441,1819512527668027438),(1442,34156139337732942207516704),(1443,279804977834523939713378205728),(1444,7748761916058974861460329187278879),(1445,3579051200253008281620),(1446,279803768724205352552310767636),(1447,13134590742768994590756),(1448,89464680070542517336350758),(1449,31133566403654604560826376),(1450,103366375415941),(1451,99517749108884),(1452,5801031612904732064010244695703569),(1453,227053513662486),(1454,484618917284410936154966367318102589489156),(1455,34155880939179279103819796),(1456,59152937974807478921969944492704645156),(1457,68628616100021671072679850702276837380),(1458,12544222866021097775172),(1459,132506789404744),(1460,1531305793432494162),(1461,1945751859189571622),(1462,136352931922057),(1463,15238051037014466945046),(1464,138553499295951),(1465,8560320698775009263749),(1466,1135044011402985664),(1467,10920927384338228887560),(1468,3579060207452397240342),(1469,1031445275242299525),(1470,34155954870289456265691158),(1471,115465034386599273395052606),(1472,9187528003976283455560),(1473,29319402897473515364286495),(1474,47834460512287),(1475,3579060210201847668789),(1476,193520556802079),(1477,122060220833942),(1478,110512261300372),(1479,9335065917328211648672),(1480,9298023809293577765012),(1481,138551351550127),(1482,1860048775423647785),(1483,19647332212727234408218646),(1484,1044961022799618212),(1485,120960977641668),(1486,118211795779732),(1487,616566683673625962274650177702),(1488,15237474523479364083743),(1489,815249400431542405),(1490,824258248953725061),(1491,1612349146651058246),(1492,1153060604975915181),(1493,210014909112423),(1494,262466865186185465618499887131),(1495,3137895),(1496,12886466733),(1497,1031444175731146949),(1498,1040455223679312073),(1499,118210789040275),(1500,107606942186582415551791124),(1501,869298644079460514),(1502,13134536697925339783204),(1503,9335174023510544482358),(1504,109413689344135),(1505,9150431837907345137798),(1506,131957435981998),(1507,33551491928950896100589612),(1508,12617801780),(1509,227060359241831),(1510,8781695141208258961583),(1511,16711999689),(1512,8486470663287281696936),(1513,139102919499972),(1514,391848905400557590),(1515,11208491143),(1516,99517749002373),(1517,15643230826159879274527),(1518,562205627939423073704879352894390863847465),(1519,512560070679870683213390626860),(1520,1612350795918647366),(1521,1657386792527913008),(1522,1612356294147891270),(1523,9445872500153832251552),(1524,626468994951359375908892221589),(1525,1441187617906696224),(1527,9445818456958974943392),(1528,188022327271443),(1529,119696643127111071534956576),(1530,1040455766186188839),(1531,70428452356703584127434902),(1532,4103783616181501405210665080128678127183667217),(1533,10738647173),(1534,16711999717),(1535,140754200436967),(1536,136905372786913),(1537,34897455393916892250213571399027684514821015068676),(1538,136350784438409),(1539,9445818463007429484711),(1540,1040435979809603759),(1541,108211478892374323542409238),(1542,12544240884268099248148),(1543,1044962118283944007),(1544,103366240837765),(1545,9445872513900143747260),(1546,1080990368634101844),(1547,34155954825241363753639967),(1548,1026937826452086931),(1549,1044962122310688903),(1550,210014305050715),(1551,117112082825397),(1552,124807187701924),(1553,1080981018557595760),(1554,124806717800596),(1555,2292187139941215097370564656316460),(1556,118211795779765),(1557,70126110207819738898407560),(1558,1085497268072390820),(1559,210014103265311),(1560,1013430327111630998),(1561,77380587444692400922181777),(1562,8621046651157975999391358970568708),(1563,1040432131183132807),(1564,105565935607982),(1565,1031423832416747653),(1566,16643530785),(1567,1612349146651205670),(1568,8412580089357472694422),(1569,8560329696077853819015),(1570,117659959222405),(1571,34155954726160523019493408),(1572,5192923331761425220952177470046368),(1573,34155954726159422702485535),(1574,14094924861596077269095),(1575,1157548814258847880),(1576,1080943079768596521),(1577,1017928977191755954),(1578,1157548814124613768),(1579,96718234826097955610812433),(1580,9445602261084432236694),(1581,66498779216027807061704836),(1582,1139540462862303355),(1583,864791745917010068),(1584,9150490364358582894632),(1585,1080956279209861169),(1586,1135039057156775977),(1587,8855391997672062066729),(1588,9445818456959444811983),(1589,8892375605650314879142),(1590,104465887043719),(1591,508963389520265278),(1592,1139534415078768788),(1593,1139516821281816738),(1594,1071984270167023814),(1595,59157582676319694354854290136261378052),(1596,12885696545),(1597,959382179284066437),(1598,8855301925678172479529),(1599,138550679625751),(1600,1130533264211607716),(1601,77380587570812985120686244),(1602,1135032463845400645),(1603,11474338740137988890665),(1604,77380144857966263838302384),(1605,1031441426616492201),(1606,4169428065508529709097),(1607,14647106643980540108804),(1608,1117016417277452433),(1609,77380587377132908953485472),(1610,193528878342176),(1611,202326246514768),(1612,8560329695528098078856),(1613,7047444454062500708488),(1614,103366241173637),(1616,8560320698774204096645),(1617,12101573072442572177416),(1618,126037453485803870320500804),(1619,1044949476249731207),(1620,2150190453584585897409895756611588),(1621,77380587534779238151790760),(1622,1157561459784024129),(1623,1026924081684324520),(1624,15237519568272670400574),(1625,123314603042287727034376258),(1626,13577312605488041033805),(1627,138003139313814),(1628,13208364209366676987945),(1629,11806425149670160670752),(1630,202317723689008),(1631,77380144848956864553672879),(1632,1116998822943662096),(1633,237501021814816),(1634,436899197338763296),(1635,31133566480215799031472148),(1636,292768064666492960),(1637,3579082728198776291348),(1638,49185350819569433264028064466948358152),(1639,9445872508950931792053),(1640,193520556793888),(1641,123323420617485105863606304),(1642,1026932878649893029),(1643,13208332681418425950249),(1644,210014103330847),(1645,7674777890300112208007),(1646,1076422438717734960),(1647,990909030104211589),(1648,981897982156210240),(1649,8707894651364685815941),(1650,6247244631740855145399419461246982),(1651,9482765991049693945920),(1652,25636069407),(1653,141304224686144),(1654,29319845686886378785472534),(1655,8855473093258928382016),(1657,262470492037476332793527459884),(1658,51509734935509093791522631834990166022),(1660,13134568224769045602309),(1661,981897982156111924),(1662,30528992813381748808515604),(1663,195720251220004),(1665,11437229051170506792998),(1666,1612345298024325127),(1667,9187509973085166886966),(1668,1139516820879220884),(1670,1049450876786745509),(1671,1603340847884836932),(1673,1139516820879220900),(1675,25636069431),(1676,7748142939086975578280643652861996),(1677,8781695141208057897161),(1681,108312969494662),(1683,235851754471456),(1685,1040449725718405270),(1688,210014103388219),(1689,9298167939327208341652),(1690,65894390187793823386845316),(1691,14905446628855839596585),(1692,8892375605650314944687),(1693,9445602263833748308143),(1694,3579028678406580731912),(1695,19647332181198188725927944),(1696,968389382095954055),(1697,13577312604387119996969),(1698,136353669718109),(1699,29319845686892427106058248),(1700,1139540462862303419),(1701,4058747622507218919465),(1703,31133566412661804285370376),(1704,8781690634858913194150),(1705,1153058960205250748),(1706,1661864000788758560),(1707,67962582246787854555916321520433102854),(1710,8560329699926614810760),(1711,8892371093253386739848),(1712,1117025213370474697),(1713,8412674679794329354372),(1714,1720563079982800927),(1715,13208364209366677250121),(1716,9445872508951535780027),(1717,116560313360519),(1718,633901773896662832675353378978),(1719,8412697195593711812805),(1720,68916815457832183499653268),(1721,2941239),(1722,10957658747848140128288),(1723,70126110207819734737518663),(1724,1085473625552068770),(1725,3578997150457994027016),(1727,122060220457095),(1728,34156213124709237045723168),(1729,968391031363379333),(1730,1040453574143320214),(1731,8560226109437932347527),(1732,70126110207819738898301060),(1733,75264155698215245596508328),(1734,1589821251701473300),(1735,122060220211335),(1737,495431696360144927),(1739,3579082728200118468628),(1740,999917328266616967),(1742,549499634189041696),(1743,564564738657337360201624461447),(1744,1585320400450560032),(1746,1067478469435760772),(1747,11437445226701466550279),(1748,1612345298024800335),(1749,9445818456959310102673),(1750,139104932995273),(1752,7859218307238809895077),(1753,70126147164364328548991108),(1754,136905372541121),(1755,1585320400047570961),(1757,9445746397715132653728),(1758,1008928926910283980),(1759,16980582625),(1760,76472859994752709356159124),(1761,9335178533710866424028),(1763,1139534415078654100),(1764,9445872513900143747292),(1765,64080447947945132722143376),(1766,9335137974922383736992),(1768,1035941177416278153),(1769,69521536631063728872407177),(1770,31133418915284153847250952),(1772,3579082729299630096406),(1773,100617260531847),(1776,1013429776953188487),(1779,99516540919941),(1780,16980582593),(1781,16980582641),(1782,118210789040294),(1783,7785431311700773118084),(1784,16711983305),(1785,1035950523265114246),(1786,69521167673658758919274630),(1787,13134590742771008118852),(1788,13208377720165357969481),(1789,1720437186975244319),(1790,279805582297433744278649307167),(1791,82473305383045),(1792,9150404762425725722646),(1793,8153897777577735749654),(1794,1049447026616762533),(1795,10738630791),(1797,8412530547011919970436),(1798,9335178527112722612397),(1800,8892375604550803300525),(1804,436895897461702676),(1805,1139547060267884750),(1807,1062977070912282788),(1808,140754200436965),(1809,235851083300934),(1810,118211795796118),(1811,9335174015816044093588),(1812,7859128219301800099880),(1813,139104932995301),(1817,1540287703248609302),(1818,8486358058452854882472),(1819,549492487027671072),(1820,633901773380063927712812089376),(1821,136905171460325),(1825,4058747620859629322262),(1826,120960709206212),(1828,1031445275242807497),(1830,9335178533710396661980),(1833,1603340847884836900),(1835,1387141674270367764),(1836,1396151622304153622),(1837,120960574963845),(1838,77380587633858430155210914),(1839,99516540821555),(1840,1139534415078768836),(1841,887312492832915590),(1842,188570606690326),(1846,1585329197751197713),(1847,1040432131183288470),(1848,3579082729299630088214),(1850,1441205211435032629),(1853,123709488226439),(1855,1585320400047562769),(1856,70126147164355531113824388),(1857,110512261218452),(1858,30528956027997586780192841),(1859,1031441426750709908),(1860,9445872513899807908013),(1861,633894820470041541673359917224),(1862,117110136520868),(1864,9445746397715132317841),(1866,118211594543254),(1868,3579082715553922809878),(1869,1139528917520588948),(1872,117112082899092),(1873,19647332235249081641074710),(1875,11806208975237504303121),(1877,13221675141),(1878,1013427027905642644),(1879,122060220809351),(1880,1080994217999245484),(1881,122060220833927),(1882,18740379571072435893780502),(1883,118209782030471),(1884,72544109506583725417742471),(1885,118211594469511),(1886,122060220711095),(1887,9335137996365948010660),(1888,574473397570472581674774593668),(1889,118211594215559),(1890,22951944259),(1891,77380587588826834210037941),(1893,1950094376470724646),(1894,1616828004045307942),(1895,1044931881915957383),(1897,8560329692229227577479),(1898,25636487259),(1899,138003609215111),(1900,125908377215123),(1901,1031445275242733716),(1902,1031445275242733749),(1904,118209647952019),(1905,1040457421158686884),(1906,1441187619047604255),(1907,1441187618577842207),(1908,87970996723721),(1909,1396163716931960851),(1910,936859236700815493),(1911,2398355981899552522260),(1912,16712081601),(1913,16711999657),(1915,136905372737705),(1917,13577312605486631624745),(1920,118209648001171),(1921,9445818463007429746864),(1922,9150634525732254580777),(1923,8560329696078257004680),(1924,1441205211435089980),(1925,7933032307332180639879),(1926,108312633966725),(1927,8486502191235465855176),(1929,7342628397935618048132),(1930,120960709206197),(1931,1031445275377049801),(1932,15034212557),(1933,122060489285782),(1934,100617462005910),(1935,70126147096801536703266948),(1936,8892375602350102446216),(1937,13577312605487772336145),(1938,110511657238663),(1939,110513200824455),(1940,9335137994716412084412),(1941,436895897260122132),(1943,139104932995304),(1944,123160269398222),(1945,16712081577),(1946,1139527816666603701),(1950,968374535937245319),(1951,616563963369094323334083297414),(1952,1013427027099844741),(1953,1139534415213011125),(1954,116010624778388),(1957,1031442526463664276),(1958,16712081639),(1960,1950091627557437476),(1962,959376683940782227),(1963,1117024113858846924),(1966,12101501001654058950673),(1967,136905372475561),(1968,3969679664935280474793129573946818688950059052),(1969,1157562007659872340),(1971,1135017066924613713),(1972,252559716987521837668862312452),(1974,508963389520199718),(1975,4169459609948582821936),(1976,13577312605487772540976),(1977,1008926177124515936),(1981,1612349146650796070),(1983,77380587570810235804811452),(1984,11363649242107862130708),(1985,11363649243207575085076),(1987,1153060608667254963),(1988,1153045214430625985),(1990,118211661512887),(1991,122060220833975),(1992,105565801316527),(1994,954875284611965088),(1995,120960574890117),(1996,10920927390935567114248),(1997,1071983720075411495),(1999,10920927384338698674184),(2001,117110606307488),(2002,118209782366374),(2003,10738622600),(2004,11437445230550093045801),(2005,13577312601639481843760),(2006,2150158273491163044391432973639684),(2007,140754200338633),(2008,118210252169382),(2010,3800484172986658979881),(2011,117108726890629),(2012,1391638675888308232),(2013,18135842874297623232413704),(2014,30527590802285351592599560),(2015,13134536697925339521029),(2018,117108727005331),(2019,819750800968704151),(2020,626473226450000462390811525308),(2021,118211795378312),(2022,118209782218888),(2023,8412674664949647474820),(2025,1139534415213011140),(2026,1139534415213011077),(2027,999917327058518166),(2029,1035927981732978822),(2030,1860043276791914558),(2031,1445712111073828926),(2032,76169411023214990914322596),(2033,1044949476249747601),(2034,11363464594523139940357),(2035,107598198429891477224464425),(2036,1035941177416278183),(2037,33249260523574189116170278),(2038,117110606307506),(2040,70126183859670450447646854),(2042,4169428084752130842656),(2043,19647332235249081842434080),(2044,68916889244808478203641988),(2045,13208377720165559361609),(2046,1585329197751697481),(2048,210014103412795),(2049,17613609726801645310645872814238875652),(2050,11806425149670295044137),(2052,1819512527936544812),(2053,1720571877821046822),(2054,193520556703775),(2055,1585320401323032641),(2057,117108055801989),(2059,126037453485803870320500809),(2060,11806353092076256960529),(2061,15976758422209103929397),(2062,17614319690372888063741565640026431525),(2064,732949363068065805943653335046),(2065,103374078441400680801665031),(2067,1720442135247331383),(2068,13577312604387119996945),(2072,98960409092148),(2073,1135017616814973060),(2075,8560329705973257527431),(2076,869295345343234198),(2077,1333091880732368901),(2080,1139534413736353968),(2081,11363487112520941248532),(2084,210014304714799),(2085,1153060607593504956),(2088,1387137825308483604),(2089,122113314174702019414458412),(2090,1134990129024237622),(2091,15680241429890661425200),(2093,1085497268072390852),(2096,77380587534764394274947232),(2097,138553096519884),(2098,15385039471619370270793),(2100,981897982156013608),(2101,14905446628856040955950),(2102,1603338098971279396),(2103,92919471177873),(2104,77380144848943670346776751),(2105,16643530815),(2107,34155881083312062117519425),(2108,4543769844176793034921651578470536),(2109,11363649248705133297709),(2111,869299743725289634),(2112,17614238560735380225211535125561524228),(2113,851279296895164548),(2117,69218419633349396719222920),(2119,792729753027379335),(2120,596741507091464576815783280772),(2125,1134960438250479669),(2127,8892407130296810021038),(2128,864793395318866083),(2131,136904298627124),(2132,100617461874836),(2135,391859901187940374),(2136,1121520012072370308),(2137,1121520014555537540),(2141,1540340479806816278),(2143,16711983273),(2144,138549807693961),(2145,4169428084752130842689),(2146,9445602257236141539471),(2147,34155881083315910609616969),(2149,100617260679315)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695527 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcfc24085471955 0x120486189048903 0x4443428971132e 0x10841784111804e) (w 0x23ac167897d01fa 0x1af44b888b50dda 0x44467383e7004e 0x4446568ce68843)) (q (w 0x10842f186870842 0x10862498d188223 0x14260888685130d 0x142e35e85e30d0d) (w 0x44608889870a12 0x142c08886851281 0xdc2088c1111282 0x444013839b090e))) (q (q (w 0x36fc01381111d8e 0xc9c62e40278222 0x1ce480483750d6a 0x127424a85fb0bfe) (w 0x203477d86471daa 0x2a443ea876f0fce 0xa6c30e8ffb0fb2 0x22d44c38905132e)) (q (w 0x24a44c7894112fa 0x9c35f86c70d86 0x157a013c1110a86 0x2342088c0710e5e) (w 0xd4c23a4005800a 0x1d3c18d4509858a 0x142e3e187b90637 0xfa420989e52041)))) (q (q (q (w 0xc6c3d24585834a 0x3d44238431b8f5a 0x105c2c245e58cde 0x1c9418d85e50a0a) (w 0x142c668855f17e6 0x346218dc331034a 0x26bc4e583b100a2 0x1edc3a787c7100e)) (q (w 0xa1c14787c30f72 0x2a9c4ca855b08da 0xcc4024831b0a56 0x18ec2cc898f1252) (w 0x25f446881a50a12 0x14482817b1282 0x28b2002c8b5004e 0x1dbc4e5837714ae))) (q (q (w 0x1461a987c30f6e 0x141468c84171f31 0x124c4d789cb15d2 0x1d943b4876f08e2) (w 0x116c668855f08a2 0x18ec53c825f00a2 0x2a4c1a7405182f6 0x272c56c81090696)) (q (w 0x26f43b787350f8e 0x1f0c3dc87b70f76 0x14ac553855b08da 0x263c494835300a2) (w 0x2b02028c17b1126 0xc9c081835704d6 0x6c17890a910a6 0xb3c49480fd1f9e))))) (q (q (q (q (w 0x5ec02888eb0637 0x25f42cc8265120a 0x9c002863b116a 0x14bc3a040059282) (w 0x1ac442784d90286 0x2c9c46c8d430dba 0x2b643f6873b06f6 0xccc195876f135e)) (q (w 0x1edc3dd87bd0c4a 0x157c3e58a290f86 0xa6c37284a302f6 0x25f44c7892900a3) (w 0x54c2af4265932e 0x29720a9c4a31ffa 0x54c3db89af1396 0x2c1c0e585b307c2))) (q (q (w 0x186c0d287350e9e 0x1a3c5b0434f9ede 0x1adc5498665082f 0x18941a787cd1022) (w 0xd3e0d286e51ede 0xe54416876318e5 0x2044661816902f2 0x128c44987c30fe6)) (q (w 0xbec5b143958692 0x1edc21287c711d6 0x54c0e5806f0f72 0x1cd43a78b07041e) (w 0x23440d2834f072a 0x24121a7c98f1252 0xe5645a82650902 0x11dc16f83270319)))) (q (q (q (w 0x1edc3a787c71396 0x263c49487c30f72 0x63614e882d050a 0x63416fc9170abd) (w 0x25f41ca88d1069e 0x99448289970946 0x9c00285e9116a 0x214a002c94112e2)) (q (w 0x996475818d8c86 0x44a1a7c6d31e6a 0x2c6409f814307d2 0x135c346852f0e82) (w 0x50e60188528227 0x263c49481690226 0xe5623b89cb135e 0xe3c66680711981))) (q (q (w 0xd24549814288b7 0x1f94117839508b6 0x23646398b630206 0x109456c87ed03de) (w 0x1f1c4d789cb08ee 0x1edc3dd87bd0e6a 0x263c49487c30f72 0x128c16f82f91126)) (q (w 0x1f245068bdc8287 0x1d143a5874d0f0a 0x1f0c3ad8746872b 0xe540a989831f02) (w 0x50c4758153858a 0x263c49489710da6 0x25f446881a5132e 0x22d401385e9069e)))))) (q (q (q (q (q (w 0x4420a1c0051282 0x4460be8299094a 0xd340ef832f0e45 0xdec1078b0706fa) (w 0x1dbc4f98735034a 0x12437b82ea82fb 0x1bc035826b0662 0x1f0c3a787b7034a)) (q (w 0xe7c3468b2e83bf 0x2b7c5bb83b107c6 0x5f414781df1a7a 0x1f0c39a876f13e6) (w 0x77e2af87b71396 0xd3e597868d1a31 0x5f44e589f3051e 0xe563e187b70ede))) (q (q (w 0x34dc80482c71641 0x104c282428f851e 0x5f43b387ad100e 0x179439c828f06fa) (w 0x126c1ca833119a2 0xbe40bd81df0926 0x18ec4c789290b32 0x5f64a0897d034a)) (q (w 0x6940be850911d5 0x5f645a897d004e 0x1dbc4e589f3069d 0x1edc1d883e303bf) (w 0x157c69e8adf0f86 0x1f0c0ef87b6851f 0x27cc485837683bf 0x26bc34f8852869f)))) (q (q (q (w 0x1ce4804834f0eca 0x126c0ef8bf319a2 0x69c0d0828f0926 0x263c4be88b502f6) (w 0xa1c21043959252 0x3e6456a855f19a2 0x272c5748a0d041e 0x5ec3b287690eda)) (q (w 0x1ce4804834e850f 0x124c24d81df19a2 0xa1c5f5817b051e 0x25f44c78929072a) (w 0xc6a0efc17b116a 0x323c73242878b32 0x1b84195873b17e2 0x27cc5f5834f06ee))) (q (q (w 0x323c5f9428f82f6 0x1d943b6826b141a 0x41cc14388eb051e 0x16640ef806f00d6) (w 0x5ec45a898f1252 0x5f44688941004e 0x140a1863b19d6 0x26f464a400592e2)) (q (w 0x1af45ff80268287 0x5ec53e417d800a 0x5ec1988a2883bf 0xa3e1a98ff6850f) (w 0x335218dc6850009 0xbc433e8c1f1d42 0x3a321a7c0fd05ee 0x277c280867d1c0a))))) (q (q (q (q (w 0x3f41a783430d46 0x9c34380c3069f 0x1d921cac0050636 0xd4c44d439f8412) (w 0x1ce4485814e87c7 0x2d8c2ff85fd0226 0x2b643f688d91a86 0x1eec3de876f0f8e)) (q (w 0x157c3e187b90f6e 0x1b94251805f02f6 0x2fd47b8414f8536 0x1e043f48b070836) (w 0x289a209c4a30e5a 0x1a1a210c331100e 0x124428434f869e 0xa1e14384258662))) (q (q (w 0x23244668051119d 0x20d2028c05f050e 0x14444c83310092 0xc6c0be8395069e) (w 0x1244204051800a 0x144460817d8662 0x1418d8395069e 0x2ddc03586f680a3)) (q (w 0x300c16181cb1f02 0x40c089830b061e 0x11dc3f68a6116ba 0x1d3c3e389af1396) (w 0x1ee43db87bd0e6a 0x107c251855f0f86 0x44e46a88ff11de 0x26ac7c090230ded)))) (q (q (q (w 0x29845ae8a991692 0x1f1c4d789cb08ee 0x1ee43db87350e9e 0xd2420f855f0f86) (w 0x128c47f88ef0226 0x23fc4778153034a 0x22ec48188fb034a 0x1b04479889d069e)) (q (w 0x143428051000a 0x140288641014a 0x1466df8005804e 0x296002850309dd) (w 0x6041cd83bd11a1 0x22d424386b3120a 0x29400280511282 0x1d941048852814b))) (q (q (w 0x41cc4758c3d06f6 0x241414d87cf0227 0x29436189970d8e 0x30c0028051116a) (w 0x1601380050aaa 0x3ac049806d0055 0x114a013c1ab0772 0x1ae45518bc70762)) (q (w 0x11e41f38d171356 0x1b67ee87c50efe 0x114c1d883b91f59 0x202c3e98d670c4e) (w 0x1dfc3e2907b00da 0x2a423c8fdd0e8a 0xf9c162835317aa 0x47c50d406d8af2))))))) (q (q (q (q (q (q (w 0x262c2518c96814b 0x33f43378a748153 0xc3a061c1a5076a 0x21480941539fd2) (w 0xc6e26e850e850f 0xa6c49d85dd115d 0x2a64c58cbd0152 0x21321a7c5ed0d71)) (q (w 0x1f9c4e5834f06ae 0x25ac34388ff0152 0x264c6df8de91bd6 0x18b463a40a9931e) (w 0xe5614d8aa8869f 0x1221cdcacd09d9 0xef642a83b98662 0x107e39f8cb30ab9))) (q (q (w 0x2662229c1cd2005 0x13e222dc9730d92 0x20e2238c50109fe 0x77a240c3310092) (w 0x1940fa44ef8536 0x266a27fc5af0b5a 0x9dc3f545098052 0x1aac06d81448a17)) (q (w 0x11143fb84ca81b7 0x392437f41458882 0x14f434981450982 0x4d20a2c95309be) (w 0x10a4355831d01aa 0x1a4c54d80db0a2a 0xdf2214c53d0ada 0x1a9c19385fb0de6)))) (q (q (q (w 0x10a44b0829f0d56 0x12442b881690d26 0x14f42b684c10052 0x15542148a808b0b) (w 0xa42c2853d0ae2 0x161421488248b0b 0xa429e856d0986 0x1a9c32a86888853)) (q (w 0x36c78d44c392c6 0x10a426584c31536 0x110422280290302 0x14f42b685710d26) (w 0x14a418e80d481b7 0x14f434984df18e2 0x10a66df895281ab 0x14f434986ab01aa))) (q (q (w 0x66433f40d581b6 0x153406a40db832e 0x1aba261c6c701ab 0x2312294c60f0682) (w 0x258a2b6c8c30052 0x31ca261c4c31b7e 0x15d444981451672 0x1aac1a081830d0a)) (q (w 0x14f436384c30052 0x121c05641458d26 0x21d2056c6c712a6 0xe4a261c8790052) (w 0x344c19f81bd20fe 0x17961fb850e8b0b 0x343a2f4c7c71a1d 0x121432f4655876a))))) (q (q (q (q (w 0x17962a785e48d5f 0x15ec2da81951439 0x1bce2a78dba8ddb 0x10a237bc7fd10f1) (w 0x47c4b144298a86 0x1b1c3ed8c7318b2 0x1bdc01481831b7e 0x402214c4290052)) (q (w 0x4cc5fd86f7802e 0x1bfe0c1811f0de6 0x254c391c02912c5 0x2f9c37f8dbf0e4b) (w 0x10a48308543028a 0x402214c1830d8e 0x324c5c78fa70016 0x150c214808f171a))) (q (q (w 0x257a214c1830d8e 0x398448e8029102a 0x341d283a70752 0x10a43fd844b002e) (w 0x5143638f2717ce 0x47c2a944298306 0x132c42d8c7318b2 0x1b1c2b887fb0aea)) (q (w 0x29ac2148183028a 0xa448e4145830a 0x1ff4261455392be 0x2b20a2c1450987) (w 0x10a46df814509d2 0x5166df8722815b 0x130c649858501d1 0x60c36380ad0a86)))) (q (q (q (w 0x1f8c3c1894a8b0b 0x2294633882300e2 0x1bfe014893112a2 0x161437f81451289) (w 0x29ac3638c93030a 0x10a405685430986 0x372a37fc5550306 0x6142c286ff023e)) (q (w 0x2b42a184c31926 0x2b636381830852 0x61608080910271 0x16d2214c50b1f8d) (w 0x25f2261c50f0cf2 0x23444c388eb198e 0x143c33c8593116a 0x19e428745858bce))) (q (q (w 0x3ed446e46ff8b26 0x229463388c31296 0x1bfc2c287239292 0x1cb62f380e30072) (w 0x1c8c2c280ef11a1 0x1cb409c802f0dfe 0x11fc21484c30bce 0x2fbc2a7857308f6)) (q (w 0x47408c8185001a 0x1b1c6df8f951b96 0x14f42a28183015a 0x320c0cd8fba830b) (w 0xc9c6338fbd1292 0x118422e8071058a 0x230c46e885b097a 0x24c448e88a51046)))))) (q (q (q (q (q (w 0x15343fd8f89015a 0x10a636381830ae2 0x17e22c2c0ef1cad 0x25f43a58c830e62) (w 0xa740778fbd05ca 0x11740388327132e 0x250442d84bd08c2 0xb1445a886d105a)) (q (w 0x15343fd8f890d0a 0x10a436381830ae2 0x1b1c34280ad11d6 0x1a140c288d108bb) (w 0x33ec25f85e78d8e 0x15c42a687fb1f12 0x117237fc6c70306 0x15c42a686ff1922))) (q (q (w 0x1b1c34281831f12 0x12cc70d445d89d2 0x15cc2a78e1a8967 0x1bfe36386850306) (w 0x1b1c34284b30309 0x117437f845d09d2 0x153c74885e6830b 0x60c3638543145e)) (q (w 0xe947e9445d830a 0x247400980170896 0x132a225c4bf0efa 0x112c21486b3111a) (w 0x3e242b887fb0a9a 0x60c363818508ba 0x386c2a78e90830b 0xe4c5208273057e)))) (q (q (q (w 0xcfc5e48ba90dea 0x61416c904101d2 0x3a636386850306 0x326c25f80b30141) (w 0xd046398c331472 0xe641cb80190272 0x1b1c05d82b70112 0x30c400b40bb8306)) (q (w 0x35ac0808129081a 0x2e3c243909100ba 0x9fc28582330456 0x3a436382a1072e) (w 0x14f437b405d8306 0x1742658f890a86 0x3a405d8183171e 0xc5c0b2405d8d8e))) (q (q (w 0x188c0518bad0216 0x272c17486bb0352 0x1e1438e874f004e 0x10743c487810efe) (w 0x25044cb897d076a 0xb144a9898f10a6 0x23ac46884910692 0x1a2c2d785bd105a)) (q (w 0x2e3c05680030ce6 0xe64193850b04be 0x1b1c150839704fe 0x374c1f086a70306) (w 0x3e9c27280690a26 0x118408080cd0232 0x15147c4888d097a 0x1a14071805d089a))))) (q (q (q (q (w 0x3a436380bb171e 0x29b472b40278306 0xbfc3c5875301de 0xea43e08c71058a) (w 0x381c08181190f62 0x2e3c05680270266 0xd241cc83270462 0x3a436382a1072e)) (q (w 0x2cc0c740278306 0x1b1c150850b004e 0x31ca013c0e90306 0x1b1c342885b1126) (w 0x1a14013886d0306 0x342013c6c701aa 0x10545a186e109aa 0x17ec32487f30e2a))) (q (q (w 0x18740eb81d90d52 0x40c0e584c3130e 0x5ac4cb898f0a2a 0x17ec30e864880bb) (w 0x2ce77186a9130e 0x17405981dd0609 0x20b44298997058a 0x40c001895311d6)) (q (w 0x2b446883490a2a 0x11b405d8b8f0d0a 0x1fec2a18f950a56 0xa141c9847f0922) (w 0x10f40748c490732 0x60c2b9847b17de 0xc8c36380270a9e 0x63c01c8a3501c6)))) (q (q (q (w 0x110c1cc83930036 0x46408e80e918e6 0x1b1c2b9847b0a2a 0x176013854f0306) (w 0xe4150850b0439 0x110c02e8083031e 0x145408e81191126 0x9c2a7857308f6)) (q (w 0x1b1c342818301d2 0x3545f3886c804f 0x1a140c180270de6 0x32dc35340278d8e) (w 0x144c291855080bb 0x188c35c40b38a2a 0xc3c13983688177 0x33618682d5146a))) (q (q (w 0x152a068c48b016d 0x3a628084fd0a3a 0x143a080c67d0a1d 0x2fe2094c3a70752) (w 0x1f7c3024185894e 0x127c65a42738e7e 0x3fd46f58950857f 0x252c6df894702ea)) (q (w 0x10563648684862f 0x255218bc31712a9 0xaf405744299b7e 0x61c21e847d129e) (w 0xe1c2a88c411762 0x3adc0f38bd709c6 0x1a144418d7f1d86 0x47c18687a7134a)))))))) (q (q (q (q (q (q (q (w 0x251408f90a9059e 0xc5c5c0444b8852 0xc5e225863b0b7e 0x97c5e7814f1261) (w 0x1b446238ae71296 0x23d41ab831712a2 0x252445281690716 0x1e2c45e81b517b2)) (q (w 0xc9c85481171086 0x253417982f11bb6 0x251c16782f910ea 0x1a1c342844b0852) (w 0x25242e88930829f 0x5a47b18f6d1fea 0x72c0f98bd71296 0x46c636830d0692))) (q (q (w 0x1a14343814f1106 0x112c2148947059e 0x23d46f48954829f 0x251a225c3b9062f) (w 0x16d2214c44b0852 0x10a4461444b99ba 0x35d4107414f829e 0x35e2214c29900e2)) (q (w 0xa6c6c9444d85aa 0x53e0a7884288bb 0xb3c390814720fd 0x19ac4c64147934a) (w 0x6642d844878186 0x21e41fe84b3832a 0x14762e58e808a17 0x148e447861d0f65)))) (q (q (q (w 0x64c0cb822d1fc1 0x36b42914573846a 0x440058015179e 0x244c5e44523912e) (w 0xa6c3ec8feb0ede 0x223c1a98cb903a6 0x36b43d887790f66 0x1dc43fe8df1179e)) (q (w 0x543c888971486 0x148e29180110016 0x87c7f880890581 0x6540c98011045a) (w 0xa7c00c422d8462 0x947b44019850a 0x5441f87b08583 0x2fa22f3c0110016))) (q (q (w 0x158444087b90dd6 0x5ec25184cf20ee 0x21f444780db0a6a 0x1a8435180e31106) (w 0xbcc6df8deb0d36 0x440cb868505de 0x415c3ab40db8326 0x1ecc7d4829b0c3a)) (q (w 0x542e98bfd0ee2 0x18161a980110016 0x18742f180191edd 0x54447877b0b32) (w 0x1dc200cc0110016 0x6444285c709de 0x21f444786050ef2 0xd4c6df8deb0d0e))))) (q (q (q (q (w 0x1dec06d87c1058a 0x179c00a800b0022 0x543c88523112e 0x1b200cc0110016) (w 0x1ec206dc88910d6 0x4400580152142 0x225a11ac2350462 0x21c4291ca330d7a)) (q (w 0xa444140db81b6 0x440cb82f30ae6 0x15ce00c88790326 0x21e43c880db0469) (w 0x442b987c10032 0x102a06dc0150016 0x16c42d7862d0a46 0x65406d88850b7e))) (q (q (w 0x4444980190332 0x1644303889681b7 0x64c06d88810b96 0x1de206dc8930332) (w 0x17742e9877b00da 0x21e42cc8889045a 0x1e4411a82f90032 0x224c2b987c110d6)) (q (w 0x36c00a800b0022 0x1f54408826e80db 0x74c7d487570eb6 0x8d41a9806d0ee2) (w 0x15cc3e087910c3a 0x223c00a800b0022 0x2a2a036c89301b6 0x6540088f3f0b8e)))) (q (q (q (w 0x17141c2422d8332 0x8d61188199032a 0x8d402885b9173d 0x8b444b80290f16) (w 0x21e406d806d110a 0x6640ca88930032 0x4400580150462 0x1b63038c2c8033)) (q (w 0x3a3206dc06b141d 0x144a0cbc193032e 0x137408f8f8f1be6 0x36a41f2841a845b) (w 0x8d675083da8463 0x225a1c2c1791b6d 0x148e49580191bd2 0x15ce00880150016))) (q (q (w 0x6660cc81931731 0x1eca2dfcd551ee1 0x36342ab45e788f2 0x192630e8aa88c0b) (w 0xb143a28c350e95 0x1bae1af8c8c8d37 0x21b2379c16d1065 0x110c21f85512162)) (q (w 0x15cc0948573088e 0x16b413d86368253 0x1f545b546f78b62 0x154a37fc7570eb6) (w 0xea41d287931cc2 0x111c21f84430252 0x154c3c947238ae6 0x111c21f84430252)))))) (q (q (q (q (q (w 0x37a4670472d8ae6 0x1a6634c86848e5f 0x1cba399c3ab0586 0x111c221843f09de) (w 0x1744588472f8ae6 0x1e4c399872f12f2 0xe941d5872d09f2 0x3dcc0fe82d90752)) (q (w 0x111c21f84430e46 0x111c36c892b0ae6 0x1c8e2b9843f0886 0x21b42ee808f0869) (w 0xe9c1d287230ee2 0x10fc22184470db2 0xb3c34c46d98ae6 0x1e4c60f85528d33))) (q (q (w 0x111c09483a9074a 0x154e2b9843f0886 0x1bda36cc6d90f82 0xe9c1d5863b0b8e) (w 0x1b642f385730886 0x10fc221812912be 0x1e4a2e3c573088e 0x110c094895f0052)) (q (w 0x179e2b98447087e 0x1bdc2dc80050f25 0xeac31d84790f66 0x179c3c58411074e) (w 0x110c094895f0b8e 0x1b642b98447087e 0x167e30e859e8b8f 0x3aba2e3c5c71255)))) (q (q (q (w 0x3ec27e45e78a9e 0x3cc07c87ae8db3 0x45c08d87ae8e47 0x3a8468684fc8e5b) (w 0x13aa399c2f70e5f 0x1d064ff87c713fa 0xd3a11ac235183d 0x9542d2434f8806)) (q (w 0x1cca125c22b0496 0xbc4343867d0bae 0x1d1e2dc89228b4b 0x163a3aec03d1235) (w 0xa6c2df47638c12 0xbc62a875c8b7f 0xb5411b477181f6 0x120c5d94779a072))) (q (q (w 0x137449285130a36 0x121424485148ef7 0x1df62bc8cfc890b 0x1df2364c6c91c41) (w 0x153478d477d834a 0x1b661e686d88eff 0x174474386790b25 0x3dc27d47838796)) (q (w 0x406c3dc478589c2 0x35c1d347898f86 0x1f54605478b8072 0x22dc0e98bdb03fe) (w 0x25fa0ffc3e7021e 0x29243e98a731ff6 0x37ec60b880b11a6 0xd5c0ff8ef71332))))) (q (q (q (q (w 0x2d6c3b28ee483ff 0x3bcc4cc88b70536 0x43c0ff89891802 0x7fe6df894306ae) (w 0x396c27e85691e19 0x5c419884288f23 0x1e9645b8081105e 0x15a428083ad0841)) (q (w 0x6943d2813902d2 0x22dc3b88aef11a6 0x376c1d447a59b7e 0x1e946b1867d09c2) (w 0x1a144a1836f0032 0x93a3d2cdbf12fe 0x1e940718a490662 0x3bcc5fe88b70536))) (q (q (w 0x29223d2cdbf06ae 0xa6c09983750662 0x174c28688b70206 0x20bc4bf866b0302) (w 0x1f4c4908ffb0b3e 0x202c3b287e70de2 0xf9c533861d1962 0x1a1c22d87a51312)) (q (w 0x250c0ff88ed0d0a 0x22da0ffcdbf06ae 0x37c4521897f156a 0x2e2c75b8c4e8b3f) (w 0x1e960ff88548de3 0x13a42aa89d91e4e 0x1a1485986f112ca 0x36fc07d80f50f26)))) (q (q (q (w 0x5a42cf87a48f5f 0xcc437889650f5e 0x1a14859845b13b2 0x13a452480e30aaa) (w 0x36fc07d80f50f26 0x2ff47d489888b3f 0x1e963b2897f1366 0x15543d7c9d90d09)) (q (w 0x2c8c0b688548f67 0xcc40718353058a 0x36fc2748a490f66 0x155422d86848f67) (w 0x1e941ba47cf9b7e 0x1e96162829b0fde 0x26243e78c1710a9 0xf6a3edcdbf1de6))) (q (q (w 0x2e7475087911486 0x1f6c4b2868509ba 0x1ece3d98dbf217e 0x1f3c45b83310f49) (w 0x1e966df83530f66 0x13ec69f81cb152d 0x4cc09a856900d2 0x2f3c4c447b38d0a)) (q (w 0x47c4b281ff1896 0x116c45b829b0f66 0x13a41ab83310d0a 0x167c42a816d0aaa) (w 0x167e6df87a511da 0x259408f86f10459 0x167c7798a4303fe 0x1e94476868510aa))))))) (q (q (q (q (q (q (w 0x167e6df84e90aaa 0x215452d81ff12c9 0x3d5486081390ad2 0x234c2aa86851486) (w 0x13a46df859f1492 0x3743978e8c83ff 0x381c09c83a5085a 0x13ec60f85690266)) (q (w 0x38142b485008de3 0xea45ab8e8d1c0e 0x15a6378867d09c2 0x15a43b88f450f21) (w 0x29240ff86850d0e 0x225c274859f11a6 0x15540ffc7af1b7e 0xcc4077824e8ad3))) (q (q (w 0x167e0b88ea6849f 0x1332378c1190a25 0xfdc006477188fa 0xf4475647919a6a) (w 0x74c7bd8abe8f4b 0x6046d547af8c3a 0x47408c87c08f67 0x1f6e22f84388f9f)) (q (w 0x58a3f5c17f0da1 0xd4c7b647fd975a 0x209614d8d809007 0xe544608a431131) (w 0x23046d688cf1612 0xe564608bcf11a6 0x22ea41fcde911a5 0xe5641b883f072a)))) (q (q (q (w 0x231a41fcde91175 0xe561ca886ba14e 0x233a438c35314c5 0x3bcc465847914e2) (w 0x11e45fe88ca90eb 0x234c1ca8e2b119e 0x21e443a805090f3 0x140c2b683950822)) (q (w 0xa6c7b7405191a6 0x128c30e87868adb 0x21e6818839510eb 0x5ec43c8deb119d) (w 0x20fe469883f11a6 0x20fe41f8ef31195 0x396c45c83570285 0x40c3e7811f106e))) (q (q (w 0x234c6f488bb02f6 0x50e02888c509ba 0x38ac4678b090ad9 0x15441ab844107b6) (w 0x22ec2aa8411106e 0x20fc44c88d31bd2 0x3d43e08409072a 0x2cdc52d84f91cb6)) (q (w 0x50c5c585131d2a 0x14446288d309ba 0x50e6f588d280a3 0x233c58484a31049) (w 0x5ec41f88990286 0xe544698de91176 0x50e02888c30a6a 0x23642fe80db1945))))) (q (q (q (q (w 0x38ec4648b2d20ee 0x1eec30d862315b2 0xa6c2b08d81168a 0x50c32088cf0946) (w 0x5ec02888c30a6a 0x234c4668de91176 0x20fc44c83950822 0x12a455d405190d6)) (q (w 0x50e165845281b7 0x1ada1cac44d0721 0x1ad2226c20b05f6 0x1b2c5ff445390be) (w 0xaa463986f48adb 0x1444292867e8553 0x19fa06bc0d301ae 0x13f428f877b01ba))) (q (q (w 0x15ec26e80d709f6 0x2ecc304905a81af 0x35e00480d681bb 0x1ae228fcd051b4d) (w 0x1b1415446b586ae 0x1bd63c885148553 0x15ec2dd827b0b61 0x9ee31a863707fa)) (q (w 0x409a31ac07d0861 0x348c21a46379376 0x1f060428dee8ef7 0x2d923e7c3cd0861) (w 0x16dc1a74825875e 0x95e12b80a0869f 0x13aa41bc35f0f0d 0x102428944eb873a)))) (q (q (q (w 0xb5c090830c907f 0x21ae07d8c7a90bf 0xe9a2f4c5e90fd1 0xc6c7598b8b01a6) (w 0x21f678c83da90f3 0x296a440c2690e79 0x21e626e8e5b10f2 0x2c3a441c3532031)) (q (w 0x1f0c3a780ef159a 0x191a442c7b913fe 0x2f822f4c61d0bd2 0x1dea444cdfb175e) (w 0x37423bdc19107fa 0x10ae74a85130856 0x3bec106861b1f35 0x20f4235488f8536))) (q (q (w 0x45406782e6907b 0xb143ab874b10ce 0x100481b489986a6 0x164412c8b349173) (w 0x36cc2dd857b037a 0xc4245dc57b037a 0x23060f78bcd04fe 0x2692461c3190ee9)) (q (w 0x36606c88c301be 0xc8c3ba80d31349 0x15ec06c867f063e 0x3dc45d40d9859e) (w 0x6f42c8825905ea 0xb3c2bd81ef046e 0x2606c80150012 0x37e00482cf0be5)))))) (q (q (q (q (q (w 0x6f42c8825905e9 0x9643d1823684b3 0x36400485af01be 0x26167857b002a) (w 0x704650887b1875 0x8dc2738c52802b 0x21ec305844505ea 0x70465085910816)) (q (w 0xcec11b40d9800e 0xf5412c82f50c2e 0x3642c9859110f6 0x7cc1d381c11942) (w 0x16bc2d68bcd032a 0x36600482cf0af6 0xec43d88b90749 0x15ec0de82590b26))) (q (q (w 0x16c206fc009059e 0xb3c2bd81f31782 0x193c341892a84b3 0x110c1d286f70b1e) (w 0x242bd8259074e 0xb3c2bd801501b2 0x1d8c00940158ae6 0xc8c33f84df1766)) (q (w 0x16ac20580630622 0x34e47088237059e 0x18b400a85730af6 0x164c5b983a481b3) (w 0x704303879284b3 0x3642d881f304b2 0x542b9857b0012 0x7cc12c8d230b1e)))) (q (q (q (w 0x242bd80d90b62 0x96206cc0150ae6 0x16b40f983a70382 0x15cc004857b0b5e) (w 0x171c3ca4311802a 0xc8e12c81c1063f 0x16c403188c11789 0xb3c2bd832303e6)) (q (w 0xc4400a85730012 0x163c328842e8647 0x22e465083cb074e 0x15cc188832301b2) (w 0x56004857b002a 0x2412c8d231851 0x3662b9857b002a 0x185a12cc409206d))) (q (q (w 0x1644006833b0c5a 0xec69183d505ea 0x4a2188c57b074a 0x1a5c18885930382) (w 0x12cc0f780df046e 0x2416785b10b5a 0x15ec00a825901b2 0x31ac34e86168623)) (q (w 0x138c11b867f03de 0xf5417a800d0d2e 0x7042c9859110f6 0x2416780df074e) (w 0xff42bd825901b2 0x2600a83110806 0x2c0c981991d81 0x36418883fd0012))))) (q (q (q (q (w 0x262bd801504b2 0xb3c45e90cb1e25 0x2e00485730b52 0x560de834305e9) (w 0x2eec06cc7a30dd9 0xb3c3ba8b57066e 0x1ab206fc00b0ae6 0x2eec59d41998a8e)) (q (w 0x46c61b4259a0fe 0x2d043d182588623 0x7cc2da8573059e 0x962191c00b0af6) (w 0x9662b989a50f4e 0xcdc5dd833d01b1 0x964069831f193a 0x15cc16780df0646))) (q (q (w 0x2e00580090b6e 0x2e005811718bd 0xb3c45e8311063d 0x2c004c0090b6e) (w 0x2c07980088017 0x229401488a68013 0x34e6288c7c8017 0x36607a80fb0885)) (q (w 0x37e29d854120d1 0xe9418f85c10869 0x12e421c4259874e 0x190c4214323878a) (w 0x416c418806c87ab 0xb4c2e344b38c0e 0x139e17b81c105e2 0x163e30385cd0b21)))) (q (q (q (w 0x99e17f82670601 0x2b1c737840d0a25 0x16462a18a2e881b 0x1e2a2d8c11f0e59) (w 0xd9453b45f38326 0x19462b989a28c9f 0x6e233fc6bf1405 0x139437841b98baa)) (q (w 0x169e36285a68d07 0x28e234bc6c51121 0x17ac1394195832a 0x17ae08d8f3c84e7) (w 0x136a34ec5ed0e19 0x1b1438744db858a 0x1bc60088af68ddb 0x8d20dcc1b9140d))) (q (q (w 0xed43a0423581fa 0x1a7e762869e8def 0xf02066c9b90199 0x3b1463b43c194da) (w 0x1c3e67f8b488e1b 0x6122f7c17b0bdd 0x1ca439e418583fa 0x16bc13884fe8e5b)) (q (w 0x12c424744ff8cba 0x16be006831e891f 0xe9c1d488150f61 0x1d0668182068cbb) (w 0x1d8e08c811d0f69 0x1d1e3438df10e8d 0x1e2e2bd85bb1415 0x33f23cac0f905ed))))))))) (q (q (q (q (q (q (q (q (w 0x82c34d8021003a 0xb140e986db15da 0x250a010c1a50af2 0x13fa105c9310052) (w 0x16b40e081b7005a 0x16dc82d8c2d0af6 0x13fe0bb8ea6805b 0x16b611782330579)) (q (w 0x3bba34dcb1b12a9 0x5a40c1890701de 0x15a434d47a3858a 0x1a6e4b288b71326) (w 0x18da3d8c56912a9 0x1f643ea875b101a 0x243c408463786a6 0x199c26790270a26))) (q (q (w 0x1423ecc3530cde 0x1e8c09481011746 0x4d409c811d0ace 0x15a44aa86832182) (w 0x1a144ec8353116e 0x41ba3d1c69b0aaa 0x1e8c47648158302 0x2f840e583e11bda)) (q (w 0x24843f38a91187e 0x1a144ec8815105e 0x25fc52189430aaa 0x262430e86870ba6) (w 0x1a6c77b89991de6 0x37ec42a47a3916e 0x187449087e71396 0x5b41628b22902b)))) (q (q (q (w 0xd4c6f388d30662 0x474476812910aa 0x22409b8fa7023e 0x38c40a882f0302) (w 0x27644a189890f46 0x1a145218ef31332 0x22dc2aa869b1dee 0x1a6e1988ea28253)) (q (w 0x21542b48b8512a9 0x20565fe89888f47 0x47482a87a312c9 0x3a8a418c00f000e) (w 0x20bc6088171064e 0x2f646f381390586 0x3c043c9885501f2 0x15544ec87a312ca))) (q (q (w 0x20c641881030d0a 0x14485982cf17b1 0x23b41a988309123 0x1a142aa89d91122) (w 0x10a44a1483180a2 0xbcc5e783270336 0x1ebc161898905e2 0x2a444d9845b05fe)) (q (w 0x27641ab859f0eca 0x224609485550d0a 0xc9c2ff80950491 0x32740cd80a312fe) (w 0xb3c577801b117a 0x1c5c44888ed2166 0xd5c2cf87650ed6 0x6040938855105e))))) (q (q (q (q (w 0x264c028883102d2 0x276422d829b125a 0x40c09485550d0a 0x21541ab824e8493) (w 0x1a144ec845b0536 0x924127c1290aaa 0x2ba43f6888e8493 0x21c43b4876b1312)) (q (w 0x250c2cf84a70cf2 0x16403e882f0a26 0x20c6034835300ee 0x262442a861d1b25) (w 0x1e4c5eb81f302d2 0x317c18680f301f2 0x116c14d86cd059e 0x4a42aa868513b2))) (q (q (w 0x1b3612780510492 0x321403884a70839 0x17145fe83e11286 0x25944c486870a2a) (w 0x2a441048ad90f5e 0x20bc3b287691366 0x159c0c0837b10aa 0x4a422d829b02d2)) (q (w 0x1b3447683530492 0x826342855513b2 0x1e8c4b2883110a9 0x4cc5fd80f30f26) (w 0x1b344768209026e 0x4a4124824f00a2 0x1a142aa845b13b2 0x18746a541298f62)))) (q (q (q (w 0x27fc3e38bb88413 0x93e5528f208493 0x392222dc8010f35 0x266a366c4df0a76) (w 0x3cc3c9479b8252 0xbe463f47a381f2 0x1ec67a6899a8f5f 0x2f3c4a148019312)) (q (w 0x26644c484d1218e 0x25cc4cd897f1002 0x1e6c4b985350f36 0x134456988549003) (w 0x266c4008e3b0c36 0x21481948019312 0x22dc37789429063 0x2662447c8010f5e))) (q (q (w 0x223c4838db52016 0x1f544cd88b703a6 0x26a43d5880f0f52 0x1ebc85788010f5e) (w 0x1e6c84d89728f53 0x42a44ff8b688f5f 0x39c42ad81030f72 0x14429a885502de)) (q (w 0x1e6c4b9899b09a2 0x13463d488ed0f5e 0x1f2420985771779 0xed40d2879d13fe) (w 0x264c3cc84d08827 0x15de08b905489a3 0xbe48548799974a 0x1ea636889e08f3b)))))) (q (q (q (q (q (w 0x26643d48ff51285 0x241c4c4817b1e66 0x4a44b982111de6 0x23b23d4c4d112aa) (w 0x1ea44cd47998f32 0xc745c982368f53 0xb4c3738a5116ae 0x10b439746e789c2)) (q (w 0xbdc33e8687183e 0x4cc09a838b1fda 0x13444aa899b0d0a 0x2f3c30e8988885b) (w 0x1a1c1af872f1542 0xbdc254867d11da 0x26646328fed0eea 0x266c34286cb0716))) (q (q (w 0x20bc0c18973116e 0x25543d4885502fe 0x19f45ec47af89a2 0x15dc476480190d6) (w 0xdac70387928aef 0x21ac3c9488f912a 0x2ff44348c190cfa 0x1b2c4cc84791312)) (q (w 0x266c34281391c0e 0x25543d7888f1286 0x22c23d7c7a909a2 0x15dc49388550a56) (w 0x4cc09c8e071002 0x255444b812912e6 0x1e4a447c99b09a2 0x3f8a448c08100ee)))) (q (q (q (w 0x4643c948b187fa 0x16944cd48b9823a 0x26643b2899d064e 0x2e5c181829b1366) (w 0x13444aa816d06a2 0x1dca2d2c7a9116e 0x2f3c5fe82350cfa 0x16940e989891336)) (q (w 0x13444aa88550206 0x22e44b287a9116e 0x14ec4ef42358aee 0x223c48345a589be) (w 0x200445c89650f5e 0x1dce07e81330272 0x20c23cdc79b12e5 0x3f409a8e83112a))) (q (q (w 0x1b9c44881868f53 0x1e6c2aa889706de 0x1b9e07e81350ee6 0x34cc048851b1b1d) (w 0x3c5461484dd0062 0x15540bf842d12ca 0x3f409a87730f36 0x10b43738906885b)) (q (w 0x430409a442d8f52 0x1ea421680fd1eaa 0x3143d885ac885b 0x3a471a80b908be) (w 0x61c5c88b93068e 0x2d43ae8b710f5e 0x25947468b571a46 0x45c08d88bd193a))))) (q (q (q (q (w 0x1e642bb811f059e 0x1e6c2aa80fd11da 0x3a63b9842d0256 0x4040628f4d0991) (w 0x2e428d824d1e1e 0x2e4c5b88d33068e 0x398c17982d1030e 0xf34232803d006e)) (q (w 0x30a426e811d1172 0x1e6c2aa80fd1e2a 0x9363b9842d0256 0x266c1268c450469) (w 0xbe421680fd120e 0x1a144cd40e981d2 0x259461488b91586 0x10b407e80e90f5e))) (q (q (w 0x21ac0178f4481d3 0x3cc789423581fa 0x346a126c2cf01f2 0x290c4cd43478ca6) (w 0x14442938148885b 0x4cc0c788b888cb 0x5a441b8854831f 0x18743ce88ed031e)) (q (w 0x17644c489990946 0x4a43438ef312e6 0x255426889651336 0x63e216894301d2) (w 0x14d44cc8c851699 0x1a1c4b985d90ba6 0x250c07489550252 0x266c0c780e3085a)))) (q (q (q (w 0x13541ce442d82d2 0x10b409b44c989a6 0x3e407988b92182 0x25542688965031e) (w 0x1324276418f81d2 0x474792442d89e6 0x28623180a08993 0x365a231c53512a9)) (q (w 0x14d42898179099e 0x1e8c03b8059105e 0x25cc099813701c6 0x13444b2899b0252) (w 0x32122bbc0e912aa 0x266469e861d102a 0x25cc48386cb106e 0x16b64a1899b0252))) (q (q (w 0x16b414c83511425 0x1a46088173064e 0x379c09c882f1ece 0x215447687a306d6) (w 0x15dc08f811d1172 0x266c094868512e6 0x3a44aa84d112ca 0x17e22bbc18f116e)) (q (w 0x1cd42898f4518ca 0x32143e183e10b96 0x3d9c69e855f15be 0x25cc0b4818f116e) (w 0x1a44a186870252 0x25942bb812b025a 0x17e6074895509a2 0x20416987471c15))))))) (q (q (q (q (q (q (w 0x4ac09685f91122 0x3a44aa84d112ca 0x17e64cd8577031e 0x25cc4bf8b1d1819) (w 0x1b42329c9430252 0x5a40bf86530b96 0x194e09489730a6a 0x2664632859d0f95)) (q (w 0x1cd45fe85cb1312 0x351c59e87c3190a 0x20bc7b380710ac2 0x4d407185350ca6) (w 0x15dc0b4818f116e 0x1a14343812912e6 0x16764a180e912aa 0x2b645fe8c851eb9))) (q (q (w 0xdec0e987691312 0x16b414c8351172e 0x25cc4178f6700e2 0x16b64a1899b0252) (w 0x1ac3b786e10695 0x1ae2b08b3d0f86 0x14d40948e9912e5 0x16b40bf890706a2)) (q (w 0x40c08f885511da 0x63c45b85f90b3a 0x4a44b9857702d2 0x13444b2899b0d0a) (w 0x2c0a1a8c0e912aa 0xd442eb86850252 0x36022cec99b0d0e 0x5fc29a861d18ca)))) (q (q (q (w 0x63c45b859d120e 0x4a44b9857702d2 0x175c4cc8bcf1312 0x3a44aa868706a2) (w 0x1fac41740e99336 0x175c4cc80e90952 0x4a44b9857706a2 0x3a64cd86850d0e)) (q (w 0x1b5a0c7c3fb086d 0x272c38743518b9a 0x1ee43db85778f8e 0x16b60bf8abc8b3b) (w 0x16822fcc4011b0d 0x1f822d0c621039e 0xf4c28046218cd6 0xaae15a82aa87a7))) (q (q (w 0xad61ab81751c6d 0x1d943b68a0d13b9 0x1b5e7a68b748ca7 0x2342373c54f1d79) (w 0x284064405180a2 0x28611582a71936 0x35e23a3cde901d1 0xae419f82a9195e)) (q (w 0x1e6653889628ee7 0x1d023cec6c31529 0x1d060e6875b0e6a 0xb92376c6ed0d51) (w 0x3bc1628331142a 0x1ea619f80508f47 0xbfc81d80cf1445 0x1da44d9860315d2))))) (q (q (q (q (w 0xd4c14d87650ece 0x128c03a47af858a 0x83c6a181d1003e 0x1cc43e487ed040e) (w 0x1ebc1bd8ad71132 0x1b8c37c81a51222 0xa6c16287ef20d6 0x7e3a8895d06a6)) (q (w 0x1d3c17f80cf1f01 0x213c54988110eb6 0x288c03a8f710c46 0x1fbc83586f90652) (w 0x83c3a88353058a 0x69414d820703a2 0x4544fd867080eb 0x1fb403a80012076))) (q (q (w 0x24440ba88990e62 0x1fbc83586e3034a 0x25741a9829b058a 0x213a000c01f0ea2) (w 0x1d9431189cb1526 0x7c000837b1462 0xb143a887ef0652 0x61a9829b1222)) (q (w 0x2afc0e68d17109d 0x2ec4888a931366 0xa6c1bd87651396 0xb2c396401f86a6) (w 0x2ec39c801f0cd2 0x17f4488895d1526 0xdec3b289cb0bfe 0x255c0bd83530536)))) (q (q (q (w 0x15ec2db8e10803f 0xb2c1ac870480eb 0x1b0c54e40bb8d1e 0x26ac5048cf2819f) (w 0x1b8e41f831e8ce3 0xf4a382cbe51755 0x47441f43d38a82 0x50e16681428e5b)) (q (w 0x250a166c2cf1d19 0x37a44cc47519bd2 0x1d463a88db50f5f 0xe2c17881271349) (w 0x1ec634282cf070e 0x1fae2188b71081d 0x200670580f3063d 0x20564b284d112a9))) (q (q (w 0x1dce19f87730731 0x7ea418c3ad15fd 0x427c32d488f84ee 0x199c71b48918cc6) (w 0xa44a848959bb2 0xff431a831e912f 0x150451b46358322 0x3c04264831e9133)) (q (w 0xfec217436b86d6 0x23067318b9c9177 0x230e07981191d05 0x2f446a082d7063d) (w 0x47c26e8d2b050e 0x6442728bd0918b 0xf745fd831f05ae 0xc7a1eec11f0992)))))) (q (q (q (q (q (w 0x265a463c1230242 0xe5474548c98ea2 0x15c02a830e872b 0x142e2e0850a9197) (w 0xea2466cd6d00a1 0x1e1627d87850eba 0x142467c1bb0f29 0x1afc06a48d181d2)) (q (w 0x23be094897291a7 0x156a478c02912ad 0x18547e4490f93aa 0x244e01484d09223) (w 0x20e248dcdbf11d9 0x41dc25186670ff2 0x23844768de911aa 0x23a45e788db1236))) (q (q (w 0x1423fccbfd11c6 0x389c46a87330772 0x20e407d88ed1bd2 0x15cc08e81190cba) (w 0x13743438bcf11c2 0x197248ec7f911ba 0x247e26e8d6301ea 0x247c75580fb1739)) (q (w 0x13745e78bfd107e 0x23742b9891d123f 0x14476491d8ff2 0x3bcc5fe891d11be) (w 0x246c3fc88dd179e 0x16c461b85c68ff3 0x247616780f901e6 0x1c1a493cdbf0251)))) (q (q (q (w 0x3a2383c1a514da 0x1ec409c433f867e 0x2f3c0a780050dae 0x42a408f896110d2) (w 0xb3c188880101f2 0x1ec401480e88f63 0x3e4854811f12c2 0x1ec616783111002)) (q (w 0x12496c3651811 0xa44a8895d979e 0x257e5fe8ef31332 0x247a371c8c70dc5) (w 0x37fc415491f823e 0xea422d811101c6 0x37b428981f3099e 0xed40d28573176e))) (q (q (w 0xd2423a4111823e 0x16a4186830f0586 0x69408f86870222 0x247a088cbcf127e) (w 0x25441d4c7f90ae6 0x25bc4bd89030222 0x249c3d880511166 0x25845fe8ef30ff2)) (q (w 0xb5c5fb411192be 0x4422d4c8c70dc6 0x2b3c42f41118f5e 0x7cc54b47af8d06) (w 0x2442371c6e30b8e 0x2ec43688f190632 0x1a14185838706d2 0x32dc28a867d09c6))))) (q (q (q (q (w 0x2fec0f78acf0a26 0x1ab218cc7af0dc6 0x2ec428d86151f22 0xda43688f190aa2) (w 0xb542018685070e 0x37b41878fd70cee 0x2fec18c8f1d061a 0x1fe41d487af0dc6)) (q (w 0x47c5fe8111124e 0x13942d443198ff2 0x24b45dd43698dc6 0x53a2d4c2cf16aa) (w 0x250c3d7c029000a 0x12442247b19266 0x1447b882b8662 0x249c18c86d7029e))) (q (q (w 0x24463fc8bfd1de6 0x381c08b80810b8d 0x256248fc1330272 0x24b625188fb170e) (w 0xa6c20980ef090d 0x24b440a802911ee 0xc643d8891109d2 0x2ff477987f90222)) (q (w 0x30c335845a8827 0x6941da80ef0187 0x121e6f4896488b7 0x33e4387815f0e19) (w 0x180c4d789cb141a 0x1fa43f387f10f8e 0x21920afc1a50946 0x5fc48f80e302de)))) (q (q (q (w 0x128c0af864d18ca 0x1a7c39d415f9326 0x33a438788d906c2 0x1f1c4d789cb15b2) (w 0x40343dc87b70f76 0x17c4c9815f0bfe 0x21542518487034a 0x116c0a78487000a)) (q (w 0x44418c84130f62 0x57e5fe8ef30ff2 0x57c4ac87af12fd 0xc643fc8ef317fa) (w 0x2574005415f979e 0x2ff40af88b7114e 0x22da0afc3191de6 0x104e4538bcf0f5e))) (q (q (w 0x180e5e7800501d1 0x1a1436b86a30f09 0x247418882cd1fda 0x16a47e746d7859e) (w 0x180e2b986030dae 0xb3c2d4891d1c15 0x21140ba8b828daf 0xbc449983270946)) (q (w 0x23dc14d891d179e 0x134236bc2cf0dae 0x1b5c5e7814f0f5e 0x104e2b984130c06) (w 0x142268c913029d 0x2ff418c815f0826 0x44449387f91de6 0xb3c188880082bf)))))))) (q (q (q (q (q (q (w 0xa44ae89468633 0x317a209c95712e6 0xc642d4811f123a 0xc662b984130a06) (w 0xa6c5fd81690841 0x47c34388f906d2 0x2f3c49a83b51bd2 0x259c4b9802912ae)) (q (w 0xc6618c80511152 0xea44ab800511dd 0x44418c8947179e 0x249c5fe8ef30ff2) (w 0x19e450d411182be 0x93e260824e82bf 0x30e1da81a50185 0xc6631684030b65))) (q (q (w 0x99a088cf4d0221 0x1bc03542678206 0x14d483b8b3d09aa 0x128c17c800302f6) (w 0xb4c07b82f480d7 0xb140d28cfc81ef 0xea616284ee86d3 0x40c35c875510cd)) (q (w 0x1582209c3530a26 0xc7a210c17b0f12 0x23c44a344ef823a 0x180e6f488ee8b53) (w 0xc17f81430605 0x188c0a8414385f2 0x345c332868d0c4a 0xbe40018a2d0d72)))) (q (q (q (w 0x1d9c3e387651396 0xd4c1af883a82a3 0xa44a346d78222 0x1d564ab870d800a) (w 0x3ba236bc6030dad 0x219c7cf8f810206 0x13fc4134785858a 0x4dc5fd855300ee)) (q (w 0x13fe14d837b02d2 0x40c3b18e5f05fd 0x1e140288f0109fe 0x13fe14d837b02d2) (w 0x17142dc89670eaa 0x1d6c39a874f0d0e 0x22a408888110ede 0x17142dc80048eab))) (q (q (w 0x1e1601489470d0e 0xa6c4d987650c7d 0x23e4454864112de 0x1ebe64e80508c7f) (w 0x13fa120c2411ec1 0x1f343b787350e9e 0x1894311884f0482 0x1adc35c86650d1a)) (q (w 0x16e449a89671a2e 0x25ac17c80030b8a 0x255c31f86870222 0x19044b787550f0a) (w 0x1cca120c8a911f2 0x3c5426e80fd0d46 0xed40a844ff8d0a 0x1c344ab84ff128e))))) (q (q (q (q (w 0x1445e789350d0e 0x29b45fe896710c2 0x44412083750ece 0x23e4320896f0536) (w 0x180c77988ef1152 0x11a42ba41518dae 0x36fc47742418a86 0x1c3a0a8c15106eb)) (q (w 0xd7c67644698f92 0xe9227fc83b02de 0x391472d80f50e5a 0x23da2dcc4dd14b6) (w 0x3bcc00c85b912ba 0x30345e788f28b8b 0x3bc7c0874d0f3e 0x3bcc44e8111058a))) (q (q (w 0x18fe0a8853511f6 0x144c27fc10309fd 0x20746f385528daf 0x2d1c0b481791e02) (w 0x1b5c29a83e10812 0x1445e788f30946 0x240c47d81110c7e 0x54429a802911ee)) (q (w 0x29a486388f28813 0x14d420484cf0cf2 0x23ec0a8811105f2 0xa447b8ef31206) (w 0x241c2e288f50813 0x1d042468ce48b8b 0xbe4001875b0e9e 0x14231fc1a5058a)))) (q (q (q (w 0x13fc74a46d79182 0x1467088f709ba 0x102447a853f0a8e 0x128c2958ef30222) (w 0x240c0a88bcf11e6 0x20ea204c9070b8a 0x13fe08888f70c86 0x128c41d816f106d)) (q (w 0x186c27f8d8b11e6 0x44417c84091c76 0x102648181511de6 0x10262048641120d) (w 0x13fe7ae86f70f01 0x17161af816f1c6d 0x15cc29585b908c5 0x16742ae46f79bd2))) (q (q (w 0x1bdc42a835f02de 0x26642518051034a 0x250c45b80e912fe 0x37a45e7856d17fa) (w 0x3bcc08882f90006 0x190c42a456d82a2 0x15b40888de912ca 0x396c43e44098812)) (q (w 0x310a2b6ce4510f2 0xd4c088459d9836 0x57c53446f78812 0x25220afc11105f2) (w 0x2512386c029000a 0x2c5449b43d587aa 0x2d6c506810302be 0x5d456b87650eda)))))) (q (q (q (w 0xa6c0a881111092 0x10244bf864112f6 0x1c320afcef31156 0x25fc0af8959179e) (w 0x11d20afcbfd1de6 0xb1420481510dee 0x3a402881a50222 0x3a677988b702be)) (q (w 0x1bde45183b51149 0xd2c6d08ad50e71 0xc9c65287670f72 0x1441a98cc5162e) (w 0xed429a817b08b6 0x262c459893f12a2 0x10240a882f90006 0x19040af81111de6))) (w 0x45b81d2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4340715460159291967631831064813609),(1,1491011),(2,9335079439123485098071),(4,127008962437301),(5,1139528367697362984),(6,119860593524869),(9,119860593524871),(10,9335083925129450070164),(11,119860593524883),(12,1573027),(15,4543789623710964566954029707878441),(16,3800484175735572308009),(19,139103322169537),(20,16979255381),(21,126033025614159698469126149),(22,596759038729724023150413791413),(33,124807321936022),(36,436884902009806879),(38,116011228913830),(40,1474612),(46,77380587570808036982833302),(47,67),(53,18777495625973131304878976113385594921),(54,1139543212379906212),(58,1085494519158710445),(80,477902587829124466117000102020),(81,5801031609882269859949141360254980),(82,1040449725517078711),(84,107),(86,139103321989303),(87,539804728798110070748749037703),(89,1008924527857025174),(90,125355601207437),(93,1878034033922203674),(94,1396146124611772457),(97,3726625148993387438100),(99,515041393876433066745964642444),(102,824256049930616982),(103,9335137992517187403981),(104,122607224619151),(105,1080969473349263401),(106,1153060607929049303),(107,69823915677937124003561619),(108,959380530956247174),(109,1585329197751697425),(110,72846304058987637320040653),(111,8302030245798761267240),(116,16913473767),(123,959370086870974611),(128,122060220711091),(136,16711999542),(137,1116992768985014320),(138,767606847874518221259964399634),(148,16913473761),(161,767554863178799545422083964932),(162,139103322161237),(163,7121267470700840763542),(166,1071983720276877513),(167,136903426236500),(168,16711999584),(169,69520835587228885514117270),(172,29319845686869884164800524),(175,16711999588),(178,262463237744553761983627837444),(190,900773256620417077),(194,61151141169391593414703951042989858833),(196,421967749017621098016838501415330152333316),(197,11363649248705133223956),(198,16643711031),(199,8560226112736668483719),(200,127008023060627),(202,9445872482559699771552),(203,14295670947),(204,9335178530960543686844),(214,15089945617330784911409),(220,76473118411317473239965865),(225,810742502202318980),(226,1026915284316102788),(227,1026919682362613892),(228,1026919682631049348),(237,262460819745340580137078677510),(238,3023159),(239,30528955906382802507399209),(250,819750800968704134),(251,1035927981531660455),(252,1035923583082487942),(253,1035927981531652230),(255,136904298897504),(256,34156213174254881670037540),(258,292768064196575252),(260,4169428086949476229161),(261,116561655029832),(264,1008923427472842921),(265,1116971880009179217),(267,33249039122127751831879711),(276,1769972931565568044),(278,8486470664937690030214),(280,108210962383546307593183300),(282,117110136184965),(283,102266259734690),(285,13577312605488510509093),(287,4132561606655657517102),(288,633901773527669425848630968480),(291,13577312588992682000429),(292,15385039467770273890324),(293,9445818460808271995045),(294,896316943308701845),(295,633898146455049152787792527496),(296,39216871107069651019518920144669016232),(299,112162870763652),(300,69822882403525879189782660),(304,402911936794601760948778541626901246558212),(306,16644489303),(307,767611685976053553343999836166),(309,1022572326136200961024501923844),(310,12819284141),(311,115465624150921100168511526),(313,4021840609816753848364),(317,8855513641600037798089),(321,77380587593335930254500013),(323,117111478468741),(324,14610298719827592028177),(327,2398346975800010768416),(328,9335137994714801275044),(340,9335137994714264248482),(341,1085469776657268881),(344,869296994543485073),(346,549492487027695647),(351,13577312605488041173069),(352,2068969201561778894193766430818310),(358,117110270763172),(365,1139536062601142440),(366,4169459615997507534880),(367,193530690281552),(368,227799103071384261606997393420),(392,127005875388551),(394,25636085819),(395,136903425425472),(396,8892375605649576943782),(397,122060220833990),(399,131951194325124),(401,8892375595753301155976),(402,3800484176835083935785),(415,12953559221),(418,864796144500637868),(419,596757225156504634774636798129),(421,122113314174702019078856736),(423,1085494519158989007),(424,596757527018943584467126845576),(435,12886466742),(436,30528992813382848521510932),(437,1080982121559269536),(438,3984960646211910934569),(440,139103321980992),(442,16711950432),(448,188573828309030),(450,193520556646417),(458,5192893615154119108663922715328674),(461,102770058275970783923052564),(462,262470492295739760873408970758),(463,1445703313504264223),(465,125906229469331),(466,887298196832829572),(467,896305396087570564),(468,34155881083301065189138473),(469,124804368744580),(476,53330676457503),(478,138544975192117),(480,8458014894000928654900112006651910),(481,1860087259002101847),(484,8301958181607116439685),(489,1013427027905249413),(490,117661971939383),(492,14765695123),(493,1026932878649892996),(494,1080982121559285920),(495,1026937276964839556),(497,819747495520755752),(504,12027664488512367419398),(505,1013429776953188485),(506,12027736550504854511622),(514,122060220784775),(515,69823804943402543954854023),(516,16711999552),(517,963883583378350214),(518,532377693099202665149365559446),(519,1035945575865442438),(521,64987511328570479873548341),(522,16712081633),(523,59153140828614983371089976507165425700),(524,139103657795686),(527,479136350120297424656449204589598236573728),(528,3579082728199984521269),(530,1080925489730166837),(531,8412620620654405927060),(532,180758893067900761519392292881),(533,8597218684474540343433),(534,841831266642862133021270769670),(541,15053020595190753755202),(543,923326993851793540),(545,932334193106534532),(547,986377388634980484),(548,7010555477762455486575),(549,571996609764312226406668419120),(550,945875655025935287088899612680),(552,193520556679200),(553,4501501006573151379494),(554,77380587552798586611278025),(557,1121523315036979312),(558,4169459592354249048095),(561,138552692973661),(562,968389381089091734),(564,1052364489977765491259207876639),(568,70126147137343280272277672),(569,32038969464754120205443078),(570,3578961118363849736228),(571,1860048774350102601),(572,62129319895113),(576,819708462857895989),(578,131406069620886),(579,136903560536150),(582,11437373169107428777991),(583,72846562295392469364818062),(601,76473450461726246140805320),(609,8781690632659889864870),(612,118210990178439),(616,136903426236503),(621,886454532439467932373360123908),(627,8449455562004655816817),(629,56494339984085082871243868794341441542),(631,1080982118203539588),(635,125359158239381),(639,2048763558144870203021163397152785),(644,16643711061),(645,1085494517279514710),(652,1891562427138105370),(654,616566985794377865346520776836),(655,108210298300759652438523911),(657,89619996655748),(660,9445872508950931841197),(662,436893148682518559),(665,2150175606465544500002193808932908),(681,99515601305732),(692,16711950549),(693,93091014627378053465317403),(694,564568365877567608051954417826),(695,1008923424519667808),(697,163),(699,1032566818524301420236925861919),(702,15436906723),(706,1387155418501275701),(707,1044961022799651021),(711,9335137994716479037604),(712,1139534415615606868),(718,8560329705973928763527),(719,11806208975237504294929),(720,13208377720165357707305),(722,123709756711093),(723,76473450452703651844030626),(724,1139533865390080096),(726,110513871831185),(727,8855419053362740609158),(728,100615448461398),(732,1040452474631790754),(735,279807697917532493240246542368),(738,549492487027613727),(739,80273342496881),(754,1013428127752904905),(755,1013428127752904839),(756,4169450606049742061616),(757,118209782218887),(759,7140200496266596183354317740711977),(760,3129451),(761,896314743211597958),(762,1139542110049312935),(763,1044949476249747589),(764,8560329696077853892743),(768,65804249997893968256935446047940362281),(769,16711688288),(770,3579082728199984545812),(778,1080994217999302828),(779,1135039063399170220),(780,9664471073),(784,13134536689678197006341),(789,1607818055877165076),(794,72544072541028086879649924),(795,1616852743728062486),(796,131407076245678),(798,77380587588826833874542796),(799,130870131137938629398536233),(800,139104932995303),(801,5838921759),(804,4169428084750654242847),(807,869295345141883030),(808,9335092958717990576297),(809,1445708812538994720),(810,13134568225872584286281),(811,1603411766250586180),(814,7932829615108083712054),(824,7748160275083671605451472985579564),(831,9335174023513430990996),(833,14430027923),(840,9335137994716411928752),(843,9335137989766461898914),(844,76473745587109028571832501),(845,19647332212729983992594454),(846,33854018585804027250196524),(847,14648255073431599702020),(855,77380144848943670346965168),(857,1139543211977121952),(858,210014103412767),(868,136905372770529),(870,1031448024424554697),(875,7933059321779763331124),(876,117112082866309),(877,10957829906074121445417),(878,1787965337157812228),(879,42540427911505465924779328036943560866),(880,1823994134176776196),(881,594281042255989469686505963633),(882,508954591950872624),(883,1013428127551504567),(884,124826092160020613624643610),(885,4169428061660104695839),(886,5192923331761462150471321870934178),(887,3800421132487614603286),(888,76471679385118692879810695),(889,657599221734055969),(890,67103426737414140121596054),(891,7822320299544079278120),(892,3318025),(893,3350793),(894,9998612718994336612418),(895,170981642264614),(896,3350799),(897,3547409),(898,1720571877821046854),(899,126038634221539773659914281),(900,9150657044827889516646),(901,3350807),(902,9335079431974511476823),(903,945893788581395292528247603231),(904,34155954726160523019419665),(905,3514653),(906,3547421),(907,3383583),(908,9335047913926496157736),(909,3514655),(910,3547423),(911,3456759802112509794809503356636015011421011972),(912,7121294493398921978018),(913,963869836059918422),(914,139104865665236),(916,1720442135448633391),(918,127008023134343),(919,8597142120531425009812),(920,3481897),(921,70427788251393435224154260),(922,3547433),(923,1085487370991116421),(924,14942340130748496445506),(925,1783483730447679532),(926,1819512527466643500),(927,1842030525603495980),(928,15975128093302922223652),(929,15385134047211947704346),(931,16711688373),(932,160950945671151468505186172948),(935,3547445),(936,136902150586440),(941,3547447),(942,120960574595205),(943,12064648055249806393410),(944,3318087),(945,1008924524165496928),(951,3547457),(952,8855446084306689687696),(953,77380587593311189430714528),(954,103366375415956),(956,7121267466852751392918),(957,70126220901794977823129734),(958,31133566403653505653219348),(959,123709756727446),(961,9187509990133503131796),(963,495449290693918752),(964,1589824000480518197),(965,1040457422434017446),(966,2271904730338006202848682145497134),(967,14610298737421724516418),(968,8043748802220925706402),(969,138548264091780),(970,103366241058949),(972,1139543211238563926),(973,2064480),(974,76473450493253093336817872),(975,3514709),(976,1391668916283555878),(977,25692072022793869228113952),(978,1031448024021835924),(979,100617462079638),(980,139101174472756),(981,3514711),(983,103366039478324),(985,1153054010859290769),(986,1008886589873487968),(991,4169428067157797150761),(992,950370033166598281),(995,3416421),(996,3481957),(997,4169459609949052469280),(999,7859249834636969312389),(1001,3449191),(1002,3481959),(1004,7932991724900036649015),(1005,8560284658432313163912),(1006,32946918338680239438708780),(1008,13134536697924534214661),(1009,1139537711398125655),(1010,8523265057398753345686),(1013,41875347376097628528194824467591004294),(1014,3481969),(1015,250083535267882063511752671273),(1018,3800421132488285806633),(1019,9445872508950864896200),(1021,1153045214430617760),(1022,389300641610713888257781824311457445306390),(1023,1085494517682479270),(1025,4169428086949677555750),(1026,227054990114838),(1027,15385039458423552778281),(1034,16913187028),(1035,1085494518890438791),(1036,756683909819277361),(1039,76472860084835697019748486),(1040,900799097895395409),(1042,12544222866021097775177),(1045,963823652343128117),(1048,13134969046239419998249),(1049,80273342496798),(1051,4058720589364112654367),(1054,4787215711312213236697871265726632),(1055,1040449725516660871),(1063,279807395833728110513388732462),(1067,9335137996365679403184),(1068,304565289076457720656460890156),(1069,9445872500153832145056),(1070,139101174259764),(1071,118209782268051),(1072,11363649245956488470569),(1073,1153054010859307153),(1076,8412530547011919970441),(1077,117112082342021),(1078,136354073264332),(1079,1139534415213011092),(1080,508963387104223273),(1081,197370525392999),(1082,4169428084751191228448),(1083,9482495749231247278216),(1084,999920077985456290),(1085,70126147164364328548991125),(1086,8412724226537056411780),(1087,200118431785009),(1088,14905469169393964777511),(1089,11806353092075787198481),(1090,1589824000480477237),(1091,1657386790648406055),(1092,4169428086950013181983),(1093,1085493419378811013),(1094,1153060607123661005),(1095,1035932929870848134),(1096,633898146602654646517913485486),(1098,3579082729298287919126),(1099,1139542661348065367),(1100,1013427027905683604),(1104,887309742778802308),(1112,8560329699926614810769),(1116,138552894742660),(1117,8560226112736668975239),(1118,125906363785349),(1119,136351724003460),(1121,968384432951337107),(1122,8855405546411948171432),(1123,1080982120351064196),(1124,131954348261448),(1125,104465886683271),(1126,633901773896662832674883518516),(1127,103366241132677),(1128,2064436),(1129,1139547610023682263),(1131,9335097462319832735945),(1132,99136086627477144262221829),(1143,16913473632),(1152,70126184003803232857030790),(1156,8855446018328407760969),(1157,1819512527936528430),(1159,495449291499225120),(1161,712789),(1163,16643792929),(1164,1860034478551121942),(1165,136904298643510),(1168,13577312605486161862673),(1169,1035946125218201747),(1170,8523395679379461947524),(1171,2040033),(1173,136349240836228),(1175,959359089606967336),(1182,117111143235765),(1191,16712081637),(1206,87970997739655),(1217,11363649245956354228265),(1224,1612356293946564646),(1232,1540287703248683087),(1234,104465887043734),(1235,3800484190580187119638),(1237,25636266046),(1238,34156213174253781957345348),(1239,3383639),(1240,9335083936124767641736),(1241,3383607),(1242,1071984270166614182),(1243,1720442135448969278),(1244,12282257558),(1246,194067963502614),(1247,9445818460256972906672),(1248,423328047210754673847215404663010836602902),(1249,188022327238678),(1250,138003474981012),(1251,9445872506202152935572),(1252,4442283510990026350577335271522436),(1253,3383679),(1254,34156139261156903927382064),(1255,1013428127551529110),(1256,1153045214430617793),(1257,1085493418036633764),(1259,1085494518957596873),(1261,13208377720165559361615),(1263,120960574963893),(1265,34155954726160523019550752),(1267,9150625502586591281192),(1268,9445872500154369171649),(1269,3137889),(1270,4501514517374382506016),(1271,1044949476249747591),(1272,549474892828344352),(1273,1441187618040913952),(1274,226505905537056),(1275,64987179143083960426365063),(1279,3416405),(1280,3579082728200118861844),(1282,8707894651363880632489),(1286,3514721),(1287,32039670540121858879045636),(1288,3579028674008131698720),(1289,29319402897474615681351712),(1291,1932097572630560800),(1292,65894242622850078675615876),(1293,1040449725517078678),(1295,1720563081526566934),(1296,9445818439365111021737),(1298,1013427028241260745),(1301,999917328266346631),(1302,210014908719159),(1304,495431697299800096),(1305,140754200436937),(1309,12987016787981436002336),(1310,9445818456959310438560),(1311,65894242622850079749456006),(1313,16711753897),(1314,136349441753140),(1315,9445872508951536042172),(1317,1080945831702069300),(1318,262470492037476332793191841836),(1319,824256599686299783),(1320,117110606307475),(1321,7933005284632488460420),(1322,9445872513898734166197),(1324,115464959973545108205715476),(1325,120960709206164),(1327,104465886945415),(1330,77380587498732848208527522),(1331,210014305050686),(1334,3416373),(1335,9445872508950931939516),(1340,77380587593326032837787810),(1341,4169428067158266871840),(1343,29319845709414273399390228),(1345,8892375584755768656008),(1346,227056735281214),(1347,9335137974922786513058),(1348,9335178524913900683425),(1350,1153060607592603709),(1351,1031448024156020871),(1352,3383655),(1353,25636331582),(1355,116010759012502),(1356,25636094003),(1359,15384967400829514850324),(1360,508967236401610800),(1363,1139547059999383758),(1364,495449289687171103),(1365,15090976931199420915716),(1366,9335137974922383736977),(1367,1720563079982858262),(1368,1139547610358268000),(1369,292766964819214368),(1370,279804976653788186213557207060),(1371,1441205211435073591),(1372,2398346975800010735636),(1375,1396151622304153638),(1378,9126993941),(1379,968374537145360519),(1380,8449626716386238996644),(1381,227062506512466),(1385,495443793269940255),(1386,1585320400316342304),(1387,1441205211434975263),(1388,3449161),(1389,3579082725450735714312),(1390,1589814653826416648),(1392,34088820334630),(1393,3579060207452061687830),(1394,9335183041157240832201),(1395,1139514621721690274),(1396,3449129),(1397,136345280765975),(1398,1387141674270367780),(1399,100617461989524),(1400,1153027620096827559),(1401,210023566729366),(1402,1589804757013643302),(1404,495449840583925815),(1405,1396149973036736550),(1406,1441205211435089968),(1407,13134545706772720951337),(1408,633883637721679578931959398432),(1410,508954591950872584),(1413,1396151622304178214),(1414,1531278304836354068),(1415,1531277205324841013),(1417,13134568224770857803817),(1419,3579082717203660242976),(1423,508967237542486033),(1425,19647332235247982129446932),(1426,227056735281190),(1428,1855545176266473552),(1429,12544240884268099321929),(1432,1044949476249731217),(1433,1531305793096949828),(1434,103366375415972),(1438,29319845686892426971840520),(1441,1819512527668027438),(1442,34156139337732942207516704),(1443,279804977834523939713378205728),(1445,3579051200253008281620),(1447,13134590742768994590756),(1448,89464680070542517336350758),(1449,31133566403654604560826376),(1451,99517749108884),(1452,5801031612904732064010244695703569),(1453,227053513662486),(1455,34155880939179279103819796),(1459,132506789404744),(1462,136352931922057),(1463,15238051037014466945046),(1464,138553499295951),(1466,1135044011402985664),(1468,3579060207452397240342),(1469,1031445275242299525),(1470,34155954870289456265691158),(1471,115465034386599273395052606),(1476,193520556802079),(1482,1860048775423647785),(1483,19647332212727234408218646),(1485,120960977641668),(1486,118211795779732),(1488,15237474523479364083743),(1490,824258248953725061),(1491,1612349146651058246),(1492,1153060604975915181),(1493,210014909112423),(1494,262466865186185465618499887131),(1496,12886466733),(1497,1031444175731146949),(1498,1040455223679312073),(1503,9335174023510544482358),(1504,109413689344135),(1505,9150431837907345137798),(1507,33551491928950896100589612),(1509,227060359241831),(1511,16711999689),(1513,139102919499972),(1515,11208491143),(1519,512560070679870683213390626860),(1520,1612350795918647366),(1521,1657386792527913008),(1523,9445872500153832251552),(1525,1441187617906696224),(1527,9445818456958974943392),(1533,10738647173),(1538,136350784438409),(1539,9445818463007429484711),(1542,12544240884268099248148),(1543,1044962118283944007),(1544,103366240837765),(1545,9445872513900143747260),(1546,1080990368634101844),(1550,210014305050715),(1551,117112082825397),(1552,124807187701924),(1553,1080981018557595760),(1554,124806717800596),(1555,2292187139941215097370564656316460),(1556,118211795779765),(1557,70126110207819738898407560),(1559,210014103265311),(1560,1013430327111630998),(1564,105565935607982),(1565,1031423832416747653),(1566,16643530785),(1567,1612349146651205670),(1570,117659959222405),(1571,34155954726160523019493408),(1573,34155954726159422702485535),(1574,14094924861596077269095),(1579,96718234826097955610812433),(1581,66498779216027807061704836),(1583,864791745917010068),(1584,9150490364358582894632),(1585,1080956279209861169),(1586,1135039057156775977),(1588,9445818456959444811983),(1591,508963389520265278),(1592,1139534415078768788),(1593,1139516821281816738),(1596,12885696545),(1600,1130533264211607716),(1603,11474338740137988890665),(1604,77380144857966263838302384),(1605,1031441426616492201),(1606,4169428065508529709097),(1607,14647106643980540108804),(1612,8560329695528098078856),(1613,7047444454062500708488),(1616,8560320698774204096645),(1618,126037453485803870320500804),(1619,1044949476249731207),(1620,2150190453584585897409895756611588),(1624,15237519568272670400574),(1627,138003139313814),(1629,11806425149670160670752),(1631,77380144848956864553672879),(1632,1116998822943662096),(1634,436899197338763296),(1635,31133566480215799031472148),(1636,292768064666492960),(1637,3579082728198776291348),(1639,9445872508950931792053),(1640,193520556793888),(1641,123323420617485105863606304),(1643,13208332681418425950249),(1644,210014103330847),(1645,7674777890300112208007),(1647,990909030104211589),(1649,8707894651364685815941),(1652,25636069407),(1653,141304224686144),(1654,29319845686886378785472534),(1655,8855473093258928382016),(1658,51509734935509093791522631834990166022),(1662,30528992813381748808515604),(1667,9187509973085166886966),(1668,1139516820879220884),(1675,25636069431),(1681,108312969494662),(1683,235851754471456),(1685,1040449725718405270),(1688,210014103388219),(1693,9445602263833748308143),(1697,13577312604387119996969),(1698,136353669718109),(1700,1139540462862303419),(1701,4058747622507218919465),(1703,31133566412661804285370376),(1704,8781690634858913194150),(1705,1153058960205250748),(1707,67962582246787854555916321520433102854),(1710,8560329699926614810760),(1711,8892371093253386739848),(1712,1117025213370474697),(1713,8412674679794329354372),(1714,1720563079982800927),(1716,9445872508951535780027),(1717,116560313360519),(1719,8412697195593711812805),(1720,68916815457832183499653268),(1721,2941239),(1723,70126110207819734737518663),(1724,1085473625552068770),(1725,3578997150457994027016),(1727,122060220457095),(1728,34156213124709237045723168),(1729,968391031363379333),(1730,1040453574143320214),(1732,70126110207819738898301060),(1737,495431696360144927),(1739,3579082728200118468628),(1740,999917328266616967),(1742,549499634189041696),(1743,564564738657337360201624461447),(1744,1585320400450560032),(1746,1067478469435760772),(1750,139104932995273),(1752,7859218307238809895077),(1758,1008928926910283980),(1759,16980582625),(1760,76472859994752709356159124),(1761,9335178533710866424028),(1763,1139534415078654100),(1764,9445872513900143747292),(1766,9335137974922383736992),(1770,31133418915284153847250952),(1773,100617260531847),(1776,1013429776953188487),(1779,99516540919941),(1780,16980582593),(1781,16980582641),(1782,118210789040294),(1784,16711983305),(1786,69521167673658758919274630),(1787,13134590742771008118852),(1788,13208377720165357969481),(1789,1720437186975244319),(1790,279805582297433744278649307167),(1792,9150404762425725722646),(1793,8153897777577735749654),(1795,10738630791),(1798,9335178527112722612397),(1804,436895897461702676),(1805,1139547060267884750),(1807,1062977070912282788),(1809,235851083300934),(1810,118211795796118),(1812,7859128219301800099880),(1813,139104932995301),(1817,1540287703248609302),(1819,549492487027671072),(1820,633901773380063927712812089376),(1825,4058747620859629322262),(1826,120960709206212),(1828,1031445275242807497),(1830,9335178533710396661980),(1833,1603340847884836900),(1836,1396151622304153622),(1837,120960574963845),(1838,77380587633858430155210914),(1840,1139534415078768836),(1841,887312492832915590),(1846,1585329197751197713),(1850,1441205211435032629),(1853,123709488226439),(1855,1585320400047562769),(1857,110512261218452),(1858,30528956027997586780192841),(1859,1031441426750709908),(1860,9445872513899807908013),(1866,118211594543254),(1869,1139528917520588948),(1872,117112082899092),(1873,19647332235249081641074710),(1877,13221675141),(1879,122060220809351),(1880,1080994217999245484),(1881,122060220833927),(1882,18740379571072435893780502),(1883,118209782030471),(1884,72544109506583725417742471),(1885,118211594469511),(1886,122060220711095),(1887,9335137996365948010660),(1889,118211594215559),(1893,1950094376470724646),(1894,1616828004045307942),(1895,1044931881915957383),(1897,8560329692229227577479),(1899,138003609215111),(1900,125908377215123),(1901,1031445275242733716),(1902,1031445275242733749),(1904,118209647952019),(1907,1441187618577842207),(1909,1396163716931960851),(1910,936859236700815493),(1912,16712081601),(1913,16711999657),(1915,136905372737705),(1917,13577312605486631624745),(1920,118209648001171),(1921,9445818463007429746864),(1922,9150634525732254580777),(1923,8560329696078257004680),(1924,1441205211435089980),(1925,7933032307332180639879),(1929,7342628397935618048132),(1930,120960709206197),(1931,1031445275377049801),(1932,15034212557),(1934,100617462005910),(1935,70126147096801536703266948),(1936,8892375602350102446216),(1937,13577312605487772336145),(1940,9335137994716412084412),(1941,436895897260122132),(1943,139104932995304),(1944,123160269398222),(1952,1013427027099844741),(1953,1139534415213011125),(1954,116010624778388),(1957,1031442526463664276),(1963,1117024113858846924),(1967,136905372475561),(1969,1157562007659872340),(1974,508963389520199718),(1975,4169459609948582821936),(1976,13577312605487772540976),(1983,77380587570810235804811452),(1984,11363649242107862130708),(1985,11363649243207575085076),(1987,1153060608667254963),(1990,118211661512887),(1991,122060220833975),(1992,105565801316527),(1995,120960574890117),(2001,117110606307488),(2002,118209782366374),(2003,10738622600),(2004,11437445230550093045801),(2005,13577312601639481843760),(2006,2150158273491163044391432973639684),(2007,140754200338633),(2008,118210252169382),(2010,3800484172986658979881),(2011,117108726890629),(2012,1391638675888308232),(2015,13134536697925339521029),(2018,117108727005331),(2019,819750800968704151),(2021,118211795378312),(2022,118209782218888),(2026,1139534415213011077),(2027,999917327058518166),(2029,1035927981732978822),(2030,1860043276791914558),(2031,1445712111073828926),(2034,11363464594523139940357),(2035,107598198429891477224464425),(2037,33249260523574189116170278),(2038,117110606307506),(2044,68916889244808478203641988),(2046,1585329197751697481),(2048,210014103412795),(2050,11806425149670295044137),(2054,193520556703775),(2055,1585320401323032641),(2057,117108055801989),(2059,126037453485803870320500809),(2062,17614319690372888063741565640026431525),(2068,13577312604387119996945),(2076,869295345343234198),(2081,11363487112520941248532),(2084,210014304714799),(2085,1153060607593504956),(2088,1387137825308483604),(2089,122113314174702019414458412),(2090,1134990129024237622),(2093,1085497268072390852),(2097,138553096519884),(2098,15385039471619370270793),(2102,1603338098971279396),(2104,77380144848943670346776751),(2105,16643530815),(2107,34155881083312062117519425),(2108,4543769844176793034921651578470536),(2111,869299743725289634),(2112,17614238560735380225211535125561524228),(2113,851279296895164548),(2117,69218419633349396719222920),(2119,792729753027379335),(2132,100617461874836),(2141,1540340479806816278),(2143,16711983273),(2146,9445602257236141539471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695527 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14b41da884d00d5 0x452035c29b0946 0x2ec385813d0282 0x213c21d82cb0656) (w 0x1fb45498d430bfa 0x1d9c3b589b31396 0xdec31286230eca 0x1ac4a6817b0b7e)) (q (w 0x44417c800306a6 0x57c0a884a30a06 0x1ae22d84090536 0x144c3ad872704cd) (w 0x11c07687c30dc2 0x19bc26784d507c2 0x2d1c53f8b3d0ac2 0x1bdc0bd853520ee))) (q (q (w 0x1664251806b114a 0x44477982f90006 0x10240a8845b02be 0x15740408820808f) (w 0x19f4169883f0aa6 0xbfc081813510d2 0x1d943b689b3141a 0x77c028835306f6)) (q (w 0xa6c0af857f0222 0x5ec22d8ef31146 0x24c40a885350812 0x2d6c3b2406b808e) (w 0xc9c09a8cbb0206 0xb1402882f110d2 0x228c0bd806b0586 0x10240a8845b008e)))) (q (q (q (w 0x57c2bf81111de6 0xa140628c62808f 0xd4c5ad876515fa 0xc6c081847d0916) (w 0x35bc01884031d2a 0x3a6c6b180370a7e 0x11c26e8b9d0b72 0x10241b7801902a2)) (q (w 0x57c2bf81111de6 0x308a00cc0e90c82 0x3862018c4dd0e5a 0x544018895106a6) (w 0x3a432081110812 0x4072018c01901c6 0x19943268583093e 0x2a4c5168d17109e))) (q (q (w 0x188c4e587c70fda 0x1d9c3b585ed0c4a 0xc1bd8a310eca 0xde1a9829b05f2) (w 0x57c0a8804782f6 0x1ae20481110062 0x316251817b1695 0x1ac45188a50dee)) (q (w 0x64071815f1de6 0xc620481510062 0x3ec07a872d063d 0x190400c803109ba) (w 0xea4028401981d2 0x1407e88a712c2 0x11c08840318afe 0x57c77980190016))))) (q (q (q (q (w 0x2e204815101d2 0x4440a884090062 0x19040af8ef30032 0x225c4b0406b81d2) (w 0x3bcc088803100d6 0x19040af840902a2 0x2542018c01901d2 0x3a432080290016)) (q (w 0x1ac005896080d7 0x2e00c80e90c82 0x1a1c399867d1fd9 0x7c4e68051064e) (w 0x128c14d83530002 0x14453893312c2 0x190400c80310016 0x10240a8855501d2))) (q (q (w 0x57c2bf81111de6 0x2e08189bc8003 0x17da000cbcf0001 0x378451f401987e6) (w 0x286200fc4b70956 0x1d747a24031801a 0x16ba035ccdf01fe 0x1e1a074c0170026)) (q (w 0xa447b41118c46 0x4c018411591ea 0x14fc2a380e88063 0x54625b80e88283) (w 0x57e589844f0c99 0x63e0748de1031d 0xa5c2ff81a90401 0x8061e6890083bf)))) (q (q (q (w 0x13e2133cbc70d75 0x179206fc0df1766 0x110431e42cb89ba 0xfce3ad8afa8753) (w 0x33f2204cfa300a1 0xea2227c3bf0356 0x187441b43a98a7e 0x5045d98e4488b7)) (q (w 0x14b66f488b6896f 0x13f22a9c6671b39 0x2a1c1c945af8cea 0xfdc7854393872e) (w 0x16e629688b4872f 0x160a00ccbb50031 0x11c211dc5ff0476 0x11b41f844718796))) (q (q (w 0x22dc11487190eee 0x38a2114c8af0476 0x17447a5843500aa 0x2be411488ab0796) (w 0xc0c029859b03ae 0x1f9c02888110eb6 0x104c3ec8a670f8a 0x2274208835316b6)) (q (w 0x389408184dd0a06 0x4456861d0b72 0x389202ac3e1116a 0x277c0284229823e) (w 0x226c20980550b37 0x4456861d0452 0x16e444e83e1116a 0x4f4374405589ba)))))) (q (q (q (q (q (w 0x33e25e80ce8453 0x2092169c2d300a1 0x3ec1e945b993fe 0xe4e362839287a7) (w 0x34aa294c6c50a51 0x6ec02845e5823a 0x6be0d780508377 0x142177c2ef00a1)) (q (w 0x269402842f385e6 0xbc617880508bdb 0x14219bc33700a1 0x3f4028433d867a) (w 0xbd617a805081fb 0x14217bc2f700a1 0x3e402840f381e6 0x3fe07f805081f3))) (q (q (w 0x1420dac1b500a1 0xb4402842cf859e 0xcee19d805085a3 0x1420dbc1b700a1) (w 0x70402841bd837a 0x70e16c81c28383 0x7220e3c2d9038d 0xbb402841c985b2)) (q (w 0xd0e1a1805085db 0x14231ecb3500a1 0x3044028464195de 0x1ba660f80508d77) (w 0x14237bcc2900a1 0x2d5c028470b9752 0x1cce57380508e4f 0x1423aacc5f00a1)))) (q (q (q (w 0x1e9c02847779786 0x1e9e61d80508f0b 0x1423d8cc2100a1 0x329402847d9984a) (w 0x1fc668480508fd3 0x1423bac77500a1 0x38a402845f58bea 0x200676e80508ff3)) (q (w 0x142410ce6300a1 0x3b84028482594aa 0x21367a180509093 0x3c7a213c42700a1) (w 0x360c028486585b2 0x21a678a805090cf 0x1421d1c3a300a1 0x3c0402842118422))) (q (q (w 0x226e6f38050912f 0x142460c2d91ad5 0xb647c848bd917a 0x2406854805091e3) (w 0x142390c72100a1 0x37040284911a116 0x19463288050923b 0x14216dc2db00a1)) (q (w 0x3fb4028491f9942 0xd1616c8344925b 0x1423f1c2d90fc5 0xb6412849459362) (w 0x24f649e805084a3 0x1424accce300a1 0x29e4028495d999e 0x51e0a3805092bf))))) (q (q (q (q (w 0x14228ec2d90a39 0xb648414197832e 0x2636528805092f3 0x20f234cc69900a1) (w 0x54028483d85b2 0x139e2738050802b 0x142004c00900a1 0xb402845a58b4a)) (q (w 0x265678e8050805b 0x1424cecf4500a1 0x2e9402847958f2a 0x9361268050933f) (w 0x14211ac23500a1 0xdac02842cd859a 0x1dce3b9805086d7 0x142391c72300a1))) (q (q (w 0x3dc02847478e8e 0x233e467805081ef 0x142461c8c300a1 0x1d4028433f867e) (w 0x268e80b805080eb 0x11c2028c06b00a1 0x44a5406b85b2 0xd4421b42d992a6)) (q (w 0x60c26086cf147a 0x11c61ac8cf486a3 0xc345eb821503f1 0x1fec0744215826e) (w 0x256a3fdc6c710b6 0x54242dc2d90052 0x14840a441518956 0xff477686348957)))) (q (q (q (w 0x146c22f886c8a43 0x3ec4bc85948c6b 0x25e627c85010cf2 0x28924d2c0fb16f5) (w 0x30c400949a989ba 0xe9408e83ff139e 0x3e5c07a857309f2 0x137427d89a909ba)) (q (w 0x26c608c89ce9353 0x418a4ddc8c91205 0x150c29d85410596 0x15143c842cb9352) (w 0x1b0c342453b8a7a 0x19b466b479192a6 0x254a4d4ca9105fa 0x43c4d349cd9bd2))) (q (q (w 0x276613d814c93ab 0x226a4eec10105e5 0xd7c7b6489b8302 0x2b1c3bb814693bf) (w 0x51e4498721059e 0x266c0138f2b12e1 0x1c8608f85ed0692 0x1c8407187f111a1)) (q (w 0x1c86475891312c6 0x24425f809b018d 0x3a5405c840d10da 0x224c0c1877f026e) (w 0x40e4117822b09ca 0x24608f892b05ae 0xc2c1a480ef1e55 0x24ac16b809112e2))))))) (q (q (q (q (q (q (w 0x266a048c411023e 0xcb4114409b8d8a 0x1b7405f828906b6 0x199c26a83b7014e) (w 0x2c3c279842d0cde 0x1ee43db870313fe 0x3bc25285590f86 0x22d405cc0710a6a)) (q (w 0x20b40b480411252 0x2fe0c1897102fe 0xdfc10e82551aa5 0x19dc3bc80cd070e) (w 0x193c0f38c0514be 0x47c44980bf158e 0x24604885eb001e 0x2fea05fc3411335))) (q (q (w 0x10a063c091023e 0x32043548595070e 0xeb44be81bf0c26 0x1ee44ff84f3181a) (w 0x3bc0b485591336 0x5fc41684a50a6a 0x2fe05f818312e2 0x2e42ac83eb15b9)) (q (w 0x261c32788b500e2 0x14d405f87e50ef2 0x5fc4b8882d094a 0x24406381690306) (w 0x2464498929023e 0x2e653689ff0735 0x244c475809112c5 0x42c1804091931e)))) (q (q (q (w 0x386c2ba40bf83a2 0x47409840c797de 0xb1434d40cd80fa 0x8261a982088453) (w 0xe3a144c29b1f55 0x258a153c2a702fe 0xe6e47b835b890e 0x2592206c48711ed)) (q (w 0x31145fd44879b7e 0x121e2438962897f 0x272c4db8d3110b1 0xa3414b8495093a) (w 0x19542f489ad0f8a 0x135630e8579076a 0x114c3348ecd1321 0x1f544c845e986a6))) (q (q (w 0x2c2c30e875708a6 0xd4c43a445386a6 0x255c000895b02f6 0x258c3cc8961090e) (w 0x184c52189328c27 0x184e4b288f712c6 0x23dc243882b12ad 0x19560ba8dfc8c9f)) (q (w 0x3e439185b1149d 0x16c43aa466f859e 0x237c327866f133e 0x2a821adc35b0c26) (w 0x193e30e84a9053a 0xd6c453845d11ed 0x258c000895b0c3a 0x27fc606435b908a))))) (q (q (q (q (w 0x258c6f5896488bb 0x5ec1ad466f92c2 0x19bc1b7848712ae 0x185a1adc963081a) (w 0xb4c178440d8d4a 0xe5651083948cdf 0x6fc2ca825b007d 0x6fe1c0850c807f)) (q (w 0xfec1d38c45050d 0x3b643e083cb0862 0x214a12dc57309ba 0x207c4b8869b8772) (w 0xfec06c89051336 0xf2c21884390ba2 0x1aa62b98ed90f82 0x40c0e581bf130d))) (q (q (w 0x41fc1cd82870612 0x96c354836f1192 0x1374267867d0822 0x10e42dd85cd0ba2) (w 0x3641d3803f07c2 0x15cc3e0843107f6 0x6fe1e586791db2 0x7044ac840d05e9)) (q (w 0xe9c76d803f037e 0x19f421e83fb01b2 0x10e42e684310cf2 0xf2c76c85730f82) (w 0x18c07e8134807f 0x16ec26e803f081e 0x1f041e584310872 0x4d20dfced90ae6)))) (q (q (q (w 0x1374207806309ea 0xf2c21884390b76 0x3b6401f85730f82 0x20f4308899a84b7) (w 0xfc01881bf04b6 0xf2c64584390ba2 0x15cc3e084df0cf2 0x117c2a5403f9db2)) (q (w 0x1ac2e8899a837f 0x137c01f801f037e 0x185a035c5731db2 0x28140d98d6108c2) (w 0x19e41e58ac91486 0x1ae035803f09be 0x14ca0d9c47b0019 0x11ec018425b8a5e))) (q (q (w 0x1754502843508c2 0x1f0426f86790796 0xe6e01f8ed90ae6 0x10d443288d70365) (w 0x25e40cc41b38cf2 0x19d4018814108c2 0x25e4356419989be 0x118630e8d80881b)) (q (w 0x261c4168179053a 0x13d645a8971132e 0x19d420685338a56 0xd2418488ea881b) (w 0x2c9435c81cb03a6 0x1f9c4e5867d0c3a 0x261c416829d0c9a 0x10342fd88b5132e)))))) (q (q (q (q (q (w 0x17342dd8199095e 0xf2c03581b30ba2 0xfc00f84910f82 0xe6c76c84df0ae6) (w 0x16ec248853280d7 0x12b4257847b086a 0x200422f8df10062 0xfc00f839b00d6)) (q (w 0xf2c2b984df0f82 0x336c074401f9db2 0xf2c36685411bc2 0x3b6418f807d1c92) (w 0x336a01fc01f0db2 0x16ec769406b895e 0x50428d81be8333 0xffc1cb85150862))) (q (q (w 0x8920d9c07d023a 0x19426681370182 0x10d45b8845f00c6 0x1f42ea81b91916) (w 0x3b6418f803f0366 0xf2c00f8e490db2 0x1b547d7899a8367 0x5042668df10b5a)) (q (w 0xc7c01f847b00c6 0x392422f86d91db2 0x5044cd4063803e 0x6e425784f48373) (w 0x124403184350ba2 0xfc03e81990a56 0x392436c8ed9063e 0x18e0d983cb003e)))) (q (q (q (w 0x10c42e883fb0371 0xc7c03e80630872 0x392436c83cb1db2 0x1f41d34063803e) (w 0x14720ccc439085e 0x24ac1d58435011e 0x1ba476c8573074e 0x173400f86d90796)) (q (w 0x173434341b380c6 0x4c29f899b00c6 0x12b4724845f0366 0x7c36c85cd0332) (w 0x18c2b983cb1db2 0x4c25688ba803f 0x18c25c8ca680c7 0x138426f803080c7))) (q (q (w 0x72c0e987088333 0x1a8c65f87328367 0x1ae03c806a8373 0x1e64d789cb143d) (w 0x14121cdc7dd0c99 0xfb44d78a91174e 0x1cfc66943a78c3e 0x272c30e8a1e8757)) (q (w 0xcac1d5440d935e 0xddc11e828d141a 0x37ec1ab8d93101e 0x22b444f88af0c3a) (w 0x14b444e817b0002 0x22d2217c835116a 0xee43fc44399bd6 0x12e645a852d113a))))) (q (q (q (q (w 0x14ac45984a31bf9 0x5d425c8a5b0872 0x14b444e8001115a 0x10e64518835116a) (w 0x133626e892f18e1 0x10e626684391151 0x12e44448e871155 0xb2c45988a900aa)) (q (w 0x445684391b5a 0x22d426e852d113a 0x1ac38c4439906a 0x22ac40c8f170796) (w 0x15430e88891552 0x36b416588b31152 0x14b444e8001115a 0x15645a8439106a))) (q (q (w 0x5d4035c4a30f0d 0x187402a83571146 0x227400088ad1166 0x15641a88b50a5a) (w 0x22a446985e701bd 0x10e445a84dd00aa 0x22241f08eba80ab 0x22b445980551156)) (q (w 0x20d4296889d0002 0x37ac26e88b50872 0x22da02ac8b7116a 0xf2e45a80df9b7e) (w 0x36b434085cb0009 0x1d9421744398d7a 0x22dc21c88b30786 0x229c45a8001115a)))) (q (q (q (w 0x12e61e588a900aa 0x299c408876f085d 0xf2c4548001115a 0x14b444e84b907c6) (w 0x10e445943cb916a 0x22dc02a88a70796 0x37ec41a4055916a 0xb8c12286468797)) (q (w 0x76a122c32f052e 0xd54824405380a6 0xebc24d841a83b7 0x106e1988ab887c7) (w 0x10be0bd87890ab5 0xf2a21cc6671755 0x1ab21e5c7b71396 0x126e34586650cae))) (q (q (w 0x445683cb0ab5 0x5ec02a88a50a6a 0x37c454852d113a 0x37ac45b40559166) (w 0x29ba02ac8b500aa 0xea407440df8a8a 0x150c00f89d10d66 0x2734363818317ce)) (q (w 0xe421e5c027028a 0x38cc4b144b984da 0x1b1c4f444cd9282 0x9c6f487248a0b) (w 0x1e42282c5050a37 0x2ecc128451d8052 0x393433986750d26 0x147400286071e52)))))))) (q (q (q (q (q (q (q (w 0xf2c24380290b22 0x1acc39242518a0a 0x94612881831dee 0x942296c54d10d9) (w 0x1a4c3fd4251804e 0x9440c186c70d56 0x141401381450b22 0x31c407a89c88a67)) (q (w 0x95c07481990562 0x15d44d2888d0996 0xce4639851b0482 0x60c0a285910a66) (w 0x14141288573004e 0xf52120c3cb0d8e 0x51442e891d01fa 0x51612080270306))) (q (q (w 0xb4c120c7a905e1 0x95e0da82f684a3 0x184a158c43909d9 0x36fc4294339828a) (w 0x254219cc3390c86 0x1c3416c81150412 0x121c01480050a3a 0xce402a8411028a)) (q (w 0x140445087548053 0x45616680fd0eba 0x109a19cccb1130d 0x2f821e5c0fd059e) (w 0x22c00243d590e6 0x28ac4a044398112 0x272c1374487823a 0x3db2137c61d1522)))) (q (q (q (w 0x14d446e44cb8396 0x166429a82d88a0b 0x258c23c89868a37 0x14ce137872a8a3b) (w 0x150621e84450a91 0x1e1a2a4c5531b2d 0x129c814454b8692 0xcdc2558848894f)) (q (w 0x21a40cb8821074a 0x38920cbc0fd0dee 0x3f408e813500b2 0xe9639b8430866f) (w 0x23422a9c22700a9 0x9c4684575923a 0x179e12088d08b23 0xe5c21b858b07bd))) (q (q (w 0x47428a800708fa 0x36f4412461180fa 0x184e28a8cb71e32 0x25141ef839720f1) (w 0x185e03e83ff000e 0xbc2323c60312e1 0xa0405b46578cf6 0x2de03384070b6a)) (q (w 0x152140c2d105dd 0x16443234407836e 0x19f4178459186b6 0x3cc16982f28c8f) (w 0xcf619e88ce8d03 0x96612c850b063d 0x47c2f683870c25 0x21743d48775049a))))) (q (q (q (q (w 0x142e3628772870f 0x1e52128c0f304a1 0xcdc36b46138382 0xdaa363c0fd0d53) (w 0x3622366c85d0a16 0x2a0c48881b514a6 0x230c04785db0ae6 0x1c0e19f8b008dab)) (q (w 0x3a0a384c5351261 0x145212bc25709de 0xc7c52986171e32 0x95c0bf80f9024e) (w 0x1ea42b982110d9a 0x95e2aa88d104a2 0x214c277c16f08b5 0x25042518651130e))) (q (q (w 0x1ee42ab4617932e 0x23ac30b897d1346 0x265c4a081470946 0x23443d48de912a6) (w 0x164412b85550422 0x37a46a2414786b6 0x51c23185550422 0x51e2c885550422)) (q (w 0x95e29a85c50e41 0x6dc2e78c05044d 0x129474241b78746 0x5fc381882d0cce) (w 0x2344675850b02d2 0x6dc4be889306de 0x155410889530572 0x3d7c4a989410a6a)))) (q (q (q (w 0x8441ad81470daa 0x335a0a3c5910aaa 0x89e18281b79ae6 0x304c345825710a5) (w 0x13aa1d1c36f19d6 0x188c66589ff01ce 0x20dc66286670f72 0x14d40b782571712)) (q (w 0x1c841af84a3131e 0x1041b5894101cf 0x265c30982511256 0x214c36389530746) (w 0x15ec2dd8eb884af 0x121c3278a53130e 0x23ac073835f1282 0x95c0bf8387105a))) (q (q (w 0x104449855510a6 0x265c30982511256 0x164436389530746 0xd6c4be814700aa) (w 0x132444b892a81cf 0xe1e079866e84af 0x65a073c0e711a1 0xcfc0734197866e)) (q (w 0xcde08f878481cf 0x4ec09f80a72101 0x58c0b3855d03a2 0x1d6c38e8a0d060a) (w 0xc12053c811101e 0x74c113413b9ae6 0x12a4218878d07c2 0x33b424884990942)))))) (q (q (q (q (q (w 0x336435b8a930cca 0x40c4168535014e 0x1b3409a816902fe 0x904161898f00be) (w 0xd7c3d486c712a6 0x29e3f888eb10a6 0x7460bf8c9b054d 0x20b40b980711af5)) (q (w 0x29c4a083b503a2 0x254c05a825f10a6 0x1b1c3ca86bb046e 0x23443d482db1042) (w 0x1c00d80f9067a 0x224c02a859106b6 0x294c28940a78afe 0x24ac08e88931282))) (q (q (w 0xed42528a7e816b 0x2d433e82ee83a3 0x3cc29a817903a2 0x254c2c882f701c6) (w 0x2ca05ac35b032e 0x121c5298f190c22 0x5e408e81d11282 0x38c079892b0a6a)) (q (w 0x254c44985910aaa 0x29c416835b032e 0x24aa0bcc14701ce 0x4d20e8c119023a) (w 0x2d41ad81d102f2 0x39c0a380a7105a 0x89e1da84fe82f3 0x24ac27284651091)))) (q (q (q (w 0x5e4113894100fa 0x2d40cd81c5045e 0x254c29a81d100aa 0x15fc1ad80a7032e) (w 0x20b42c8814701ce 0x142c4cb40b5867e 0x1ee42ab88d10946 0x25041da833f0fd2)) (q (w 0x14d405a817f04ae 0x39c053819712a6 0x51c2c8835b1126 0x5fc4b640a78e8e) (w 0x1643238512816b 0x16d202cc11d026a 0xa8484740e783e2 0x5e633b82f0828f))) (q (q (w 0x8da0cbc71d0145 0x139c30d83e101ce 0x261c41b8b79037a 0x104423c84a3000a) (w 0x1608781930cae 0xa747e3844b09e9 0x20b41fd81350952 0x14ac553807d0456)) (q (w 0x13ec6918db102fe 0x144a0893d0812 0x214c475816f06be 0x8446f4805512e2) (w 0x19f41288657139a 0x1fc417b824105a2 0x1646880a71226 0x23440028de9132d))))) (q (q (q (q (w 0x39e85f8054800b 0x60c17b81930ae9 0xc7a002c005037b 0x7c67038139005e) (w 0x140c9850b11a1 0x43c44a421185ee 0xd24475897110a6 0x1b1435583910a56)) (q (w 0xb441678d7911a2 0x1417b819302f2 0x179c053821102d2 0x160de80051de2) (w 0x1864423816b104d 0x1619f80048327 0x29120dec14f12a5 0x29c00287470a12))) (q (q (w 0x1ee03d8054800b 0x171a053c47911c9 0x47c2f5892317f6 0x2a4426d42118002) (w 0x331c36d87c501e2 0x46449142279fce 0x37a442a42418002 0x84427788ec84a3)) (q (w 0x44c484110946 0xd6c6f488ef04a2 0xd7c6a542119226 0x290c4bf88ed00aa) (w 0x8444a18df107ba 0x262430e863b04a2 0x4489835b1bd2 0x118c07785488423)))) (q (q (q (w 0x13a430e821102d2 0x23bc0008989000a 0x3bc44cc42119bd2 0x10aa108cde90422) (w 0x94626e886b1172 0x47c1168ec310ed 0x14ac2b642a789ba 0x15450690bf0aba)) (q (w 0x23b466c86eb101e 0x144a184a3054e 0x266430e81290ae6 0x5bc4c486850d96) (w 0x94447784dd10aa 0x37a410889550d0e 0x1bac47642518002 0x9445218055118a))) (q (q (w 0x1a14365899910aa 0x146f489551312 0x2152108c2110002 0x290c00280550dd6) (w 0x1b2c4cc84791286 0x844000898906b6 0x1f9c5e5830e84a3 0xa9e327864b0692)) (q (w 0x16b44178c650952 0x1faa16dc9990c3a 0xf3404284df037e 0x46c82a8f970db2) (w 0x290c02a82db022e 0x11e44a1825111da 0x44c486cb1332 0x8441ad88150252))))))) (q (q (q (q (q (q (w 0x212a094c68511de 0x37a409441bf8c86 0x238c00f88da8253 0xd9472e899a8423) (w 0x14944758877061e 0x3b0c74a85511e62 0x4dc0c181291d5e 0x3f2c2b9865d023a)) (q (w 0x14fc27b806284a3 0x51a031c6970bb6 0x51e002822b0392 0x3b3a16dcceb0fed) (w 0x2a84142821d0b16 0x265c646861d00aa 0x11041ed835f05b6 0x1294429800506de))) (q (q (w 0x4dc0c189711282 0x47405a8129105a 0x2a9c27c8551067b 0x94424180651336) (w 0x261c08e81370306 0x2f4a19fc1290e5a 0x19c2458551067a 0x47409b81831336)) (q (w 0xe2c35640678252 0x2c94594433d8d4e 0x17ec30389970c3a 0xe2e27c83db067a) (w 0xd7c2ae83f30f85 0x144a084a510a6 0xe2c29581cb0252 0x3c644cd80670396)))) (q (q (q (w 0x5a4128833f196e 0x2504252872d130e 0x20b409b818312e2 0x19e08e80b50252) (w 0x74c111c22300a9 0x36941c585890b1a 0x2a9c27c833d08ce 0x3b5c6bf84051336)) (q (w 0x25c44a084a500ce 0x9440948987105a 0x4dc0c180b50e5a 0x72c4ef4067823a) (w 0x18c068899713ee 0x25f409a80b5028e 0x1454429899b003e 0x4740088fcb14a6))) (q (q (w 0xc9402a40118252 0x214c4be835f0022 0x1cb4033801f130e 0x461288129000a) (w 0x18e281819104b1 0x1aaa033c2b304b9 0x3a2205acaa715ca 0x1ac4cb40d18c1e)) (q (w 0x5dc0b6881280d7 0x3e407986f2828f 0x5dc040881284a3 0x4e408b816d1066) (w 0x2060b481331c0e 0x46c09b8077028d 0x1de0b4808104a2 0x20626085cd0f39))))) (q (q (q (q (w 0x51e2a88f312095 0x21b206fc6c301bd 0x111c221831f1bd6 0x5de3c98523087e) (w 0xc2128c5db00a9 0x13040a84031802e 0x96623e863482a3 0x169a12ec0011561)) (q (w 0x10f406e42b38ae6 0xc964dc877881bb 0x41ca19fc00113cd 0x9f4050438b8002) (w 0x3c6078844e8143 0x45213ec17118ad 0x7c1e54115800a 0xf2e46386e28747))) (q (q (w 0x6e21f9c6c50dd9 0x68c0c441b98d4a 0x57e2fe815e8313 0x1521d0c3a10ce1) (w 0xab402a44098bb2 0xabe1578054855b 0x1520d8c1b100a9 0xa8402a41af835e)) (q (w 0xade15b80548543 0x15215cc2b900a9 0x177402a442b8ba6 0x11062e78054887f) (w 0x152221c5bd00a9 0x170c02a44478baa 0x113e2e480548897 0x152152c2a500a9)))) (q (q (q (w 0x86402a42a38546 0x22604480548433 0x152046c08d00a9 0x20c02a408f811e) (w 0x1fe03f80548107 0x1520dac1b500a9 0x78c02a41e183c2 0x7960f2805483c7)) (q (w 0x1520f5c1eb00a9 0x21c02a41e983d2 0x86e10d8054810f 0x1520f3c1e700a9) (w 0x87402a421f843e 0x8961128054843b 0x7da02ac22100a9 0x7f40fa41f783fa))) (q (q (w 0x7e60fe81f883eb 0x70a0e2c1fd0389 0x7f40e341c383fa 0x8860fe82ba838f) (w 0x178a15dc1fd0579 0x7f42f042bd83fa 0x61631d818483fb 0x10d2231c2b90449)) (q (w 0xb3c4964435811e 0x119e047822288cb 0x88c18481b120fd 0x263c00089808363) (w 0x241c6d688f28613 0x23f2241c9bb0ea2 0x8da243c0010252 0x291a24cc2af054a)))))) (q (q (q (q (q (w 0x1f5c38244a199d6 0x1bd44a044c9901e 0x136e222843d1126 0x802272c4970ab9) (w 0x94421b4201800e 0x153c29644e7811e 0x12e02580aa89d7 0x5c009800d02ed)) (q (w 0x94c01a81c2801b 0x12f4304859508d6 0x5e0418f408027 0x3e9c09b811b02ed) (w 0x94e08b8fc48387 0x13be0e188cb02ed 0xc341a4867b16fd 0x7a45b78103061e))) (q (q (w 0x5da27ac9cb135e 0x5c12981c300f6 0x94e03d8010802f 0x13fe0f38123061d) (w 0x13747128e9502a5 0x1426044813682a7 0x5da285c0f502ed 0x9ec23f859d0bee)) (q (w 0xff40a685bb0af6 0x11fe6cc81f884f7 0x5da0a9c11f02a5 0x148e33e84e11bb6) (w 0x61a292c1b50599 0x14b609a81330112 0x38922b6c0832025 0x10fc34345759bea)))) (q (q (q (w 0x1636011815c8b17 0x31322c8c3d71739 0x422caca911396 0x4626e80071d6e) (w 0x3acc2a884891911 0x94a2cec6070552 0x6c2129c00709ba 0xa840e4823705aa)) (q (w 0x7a41128223055a 0x64413d41b1889e 0xb561eb86f6855b 0x1a220e1cfb70385) (w 0x22221ebc6bd0812 0x6d417b45a787ce 0x4ec61f45b581f2 0xb34291872e8277))) (q (q (w 0x31ba2ddc68701fa 0x1e822dece2507c2 0x13742ba45c387c2 0xc2c13b81f88aeb) (w 0xb5c090885f04ef 0xa6c299820c8243 0x171645e85ba8a67 0x45c16b82770619)) (q (w 0x403e80850f6a 0x23e42d3884684ef 0x259c00089690252 0x1a1c204896f01ce) (w 0x1ec2b745a7926a 0x88a099c133026e 0x154a2e3c5531fb6 0x162c2d345c9855e))))) (q (q (q (q (w 0x175c104896e8b4f 0x259c2d3812911f2 0x173e00089690ba2 0x12444a383e10f9d) (w 0xd5c55089131112 0x45c3da88470c3a 0x25a42e788e10236 0xa6c2e889670002)) (q (w 0x23e434385d712de 0xe8a2e7c5a70252 0x23844b985a916be 0x23e400089690412) (w 0x5a4071896f0252 0x259c2e78135026e 0x140c34385d70ba2 0x1af44b943a38b4e))) (q (q (w 0xd4c299896f1466 0x1a413b88e103a6 0x23e400089690746 0x5da034c5a70252) (w 0x242208dc11b022e 0x24d44b986850d7a 0x1a6000896900d2 0x112c112427792e2)) (q (w 0x66c11143a383d2 0x169e397821c8a67 0x20c10d868102ed 0xffc2b7421b80f6) (w 0x13743b18a5b0a26 0x1aba034c06912ae 0x79c231447b88f6 0x154a03fc07f04a2)))) (q (q (q (w 0x78c02b8237035e 0x12e61a084b888c7 0x1b7c52382b30965 0x15be15485b70c0e) (w 0x14f62a2853d0019 0x2c22a2c54f18d1 0x218c20284c304f2 0x2c62a78403091e)) (q (w 0x18e414182210cbd 0x51405688dc8443 0x3c1424c427991ea 0xb2141c6590cbe) (w 0x198a247c6070012 0xabe220860b055e 0x126622084070b2d 0x130e4458a8f02ed))) (q (q (w 0x19e404e8013055d 0x182427c846b01fa 0xf4c3d98bb30f4a 0x118c10f4013897a) (w 0x87e5f7800c813b 0x5da00bc183002d 0x18f2157c07b0106 0x3cc3aa43d3835e)) (q (w 0x48c4ca4117822e 0xd0c1e9412383ce 0xf4e13b89568687 0x91a0d6c1ad0875) (w 0xa7c791423d847a 0x118e0d785c8848f 0x154a235c3bb1bed 0x1942e34597854a))))))))) (q (q (q (q (q (q (q (q (w 0x93c1a840658446 0x93e128808f0306 0x23c21a83cf00c5 0x1e2c0f583fd089e) (w 0xa940f2822486a3 0x1ec443d45a98896 0x13be5fd84ee8b93 0x17b22e7c00511a9)) (q (w 0x131445845d1823e 0x3f435186a88ba7 0x14fc00645d590d2 0x176e0e4821c8bb3) (w 0x4e42eec0fb02ed 0x5a430c80891f96 0x137407e8ea08bc3 0x94404783228bc7))) (q (q (w 0x179e1dc88428647 0x29322f5c1e118e5 0x40e22f6cbc7185e 0xa2c7b84609823e) (w 0x444613460b8c4a 0x221c02946118f0e 0x185e2c5893a8c27 0x124e24986270f0d)) (q (w 0x3231ac6770d59 0x196c33986310b0e 0x1cb40bb45878cc6 0x179a321c4dd01ea) (w 0x162c43e45e78a6a 0x391472d80e70c8f 0x1a6c2f384dd10f2 0x179e2b985550a56)))) (q (q (q (w 0x3761a780dd10d9 0xd3e0d2862b15fd 0x193477d861f0fb9 0x1dac53687ed20a2) (w 0xa6c2518cbb0ece 0xe6a315c17b0662 0x1dac53687ed2086 0x3bea1cdc29b0ece)) (q (w 0x1dac1cd87ed0c3e 0x187e1dc884a8737 0x194634d864f8002 0x25443df81bd11b9) (w 0x179c29580e314b6 0x19a41ea41bd8ca2 0xaf434346578efa 0x18aa337c0010cbb))) (q (q (w 0x2ecc42085170a6e 0xa6c32b86490cde 0x3a5402f8e45075a 0x47471283ff07c2) (w 0x396c52d80f502ee 0x145e212852b09ba 0x76c80090511499 0xe6c4e58a6d092e)) (q (w 0xdf455a87650ece 0x14dc297833102f6 0x24344a88c150536 0x179c0de8517129a) (w 0x6f6328869b0002 0x6f2138c27103ed 0x253c4bf41bd8a6a 0x38c1a7439b9bd6))))) (q (q (q (q (w 0xcc47228a5b075a 0x14ac1cd8deb12aa 0x6f4328869b0bce 0xd4c54241bd8a6a) (w 0x1f444048c4c8737 0x400781208a2f 0x311c4a7896e801f 0x259c423816d06ae)) (q (w 0xcc40008969069e 0xd240a9434f875a 0x25a455c85bd11c2 0x4cc0b483310002) (w 0x10244b780e712ce 0x1a43b1834f0d0e 0x391452d8e5b01c6 0x1a61ba894709ba))) (q (q (w 0x24d42e580c312cd 0x9ca099cdad1e5e 0x62c5f1834d06aa 0x1d143f3900520a2) (w 0x238408f85950eca 0x4cc4b7829b0f7e 0x25a4477833101de 0x6b482941338002)) (q (w 0x202411890010e72 0x2a7c3b387810fa2 0x24d40ef83b50c3a 0x25bc21f85790c3a) (w 0x39c1eb868712ce 0x14e419888ef0266 0x25ac4b480ef0a62 0x1a41ba805f0002)))) (q (q (q (w 0x13aa034c1bd0a56 0x1b0c0638571097a 0x62e5d883448267 0x33c06a85450019) (w 0x18e414141df8d86 0x4c6e186430d2a 0x254c165886f1faa 0x15942a6854f0d86)) (q (w 0x77c275860d0266 0x1b44be40138ae6 0x8843a4819b034a 0x886416836f0532) (w 0x23ac32f82850f45 0x23aa1a2c30b0c72 0xa142d587a31f4a 0xd1422586630cb2))) (q (q (w 0x1763068f8700ba 0xd16081811f1c01 0xd1402e80ef0441 0xd5c478818b0026) (w 0x1594429860d01be 0x153c27581690302 0xdbc0ef81330d86 0x60428440138662)) (q (w 0xd5c0b6820480bb 0x21bc4a9420590a6 0x81610280e301de 0x266c0de806912e2) (w 0x181c2c3406980d2 0x2a3401041bd9b92 0x14c264402186da 0x10fc3444053964a)))))) (q (q (q (q (q (w 0xd3e1508d3a8443 0x372422086930379 0x15cc67586970572 0x33a411d8612837b) (w 0x18742bc8b250992 0x21c63043559396 0x15cc0f481b110be 0x17fc1318052810f)) (q (w 0x1e1c3db8a0d0d1e 0x157c4f682dd0f96 0x2b447540538c3a 0x94c28540ad828a) (w 0x254c26e84fb1cb6 0x98e295853503d3 0xb764b88069120a 0xdb647586eb10a5))) (q (q (w 0x190c0bb89870022 0x137427d8e5b01ea 0x1a4482852b12a6 0x25c416e8535132e) (w 0xdd60e88e9485bb 0x254c72d84f91766 0x372433a86930a6a 0x23aa25ecceb0a56)) (q (w 0x261c008857906d2 0x3d43218177075a 0x13ec72d84f901c6 0x2414295895309ba) (w 0x149c436436980d2 0xda2284ce950a22 0x98c25e897d0a6a 0x1a4482899b05ba)))) (q (q (q (w 0x9c4cd426392e2 0x1a44828263004f 0x391472d864684c7 0x14d447a84dd10f2) (w 0x4a407388f90a56 0xb762b9806904c6 0x54a1b4c45b00a5 0x1bac35688d50316)) (q (w 0x162425b883b0d26 0x1a1c6f58903057a 0x4a472284870002 0x47471283ff1d2a) (w 0x3d426e8e5b02ee 0x14d447a890714b6 0x4a403488f90a56 0x98c49382dd04c6))) (q (q (w 0x181c7818aa680d3 0x33ac15c81bd0882 0x17ac1c841bd86de 0xc32131c573061e) (w 0x2b44cd42dd83ce 0x8de2b9823687ff 0x1cca25ec57318e5 0x15cc532450b8ae6)) (q (w 0x14e62b9881e8a4f 0x23322a2c5731141 0x15cc6e6454d8ae6 0x161e2b989248ae3) (w 0x1a5a2d5c57320fd 0x15cc55645e78ae6 0x184e2b987e48bd7 0x257a315c57318b5))))) (q (q (q (q (w 0x15cc06b46478ae6 0x195e2b987c081af 0x362154c5730551 0x15cc78940d98ae6) (w 0xaae2b982aa8cb3 0xfca126c5730499 0x15cc1c943f38ae6 0x14ee2b9853a8727)) (q (w 0x6e21cac5730729 0x15cc52941b98ae6 0x4562b981148ce3 0x2720d8c5730361) (w 0x15cc141409d8ae6 0x15be2b9856e8507 0x622b9c5730b39 0x16441ba401987fa))) (q (q (w 0x6a4387459d89ba 0x1c743e389cb0146 0x15743e187b90f6e 0x23ac0bf882d06be) (w 0x20c081811f0272 0x25f46b1801b0ada 0x36442985e10b3a 0x7a426e82530282)) (q (w 0x24a44c7806912a6 0x265c4a084a3120a 0x57412183a08b3b 0xe82121c2c505d2) (w 0x13b42698243066a 0x1d3c38a89ff1396 0xebc3e187b90f6e 0x3bc2518a7f0ac2)))) (q (q (q (w 0x263c03488eb122e 0x90e4a08971132e 0xbe4048c09110a5 0x25044b8859d0486) (w 0x35c0bb4243920a 0x14440a08551134a 0x35e26e883f1d2a 0x35c0b7800b0ab9)) (q (w 0x214c1af86eb130e 0x25c44a084a300d2 0x8b2005c953132e 0x23ac08f801101ae) (w 0x190a005c9530016 0x218206bcd711cb6 0x1d3c3a08f8108e6 0x15744de87c30216))) (q (q (w 0xb14429816f06be 0x128c494898f00d2 0x25f40d289971282 0x396c43e84f889db) (w 0x47c7c78e950282 0x137400584ed11d6 0x155a005c97112a6 0x182a276c4a3110a)) (q (w 0xe8205ec0bd03ba 0xebc3db84d31396 0xcd430285571402 0x1a407784a309da) (w 0x25040488941131e 0x30e061897c83bb 0x265c4b881dd0015 0x2e4cd89050486))))))) (q (q (q (q (q (q (w 0x5da0eec0fb0b21 0x13741298fcb0db2 0x164a121c08f12a6 0x144c09a80430be6) (w 0x13c408f830b075a 0x199c4758f8d09fe 0x299c5d58cd90692 0x111c1a889870c3a)) (q (w 0x27fc04788530486 0xc2e3db89cb0f72 0x272c30e8cd906a9 0xeb41af8a5886ab) (w 0x113c043843511d6 0x25f41aa898707fa 0x1f1c4e587ed0616 0x1edc3de8a0d13fe))) (q (q (w 0x263c034855d0f72 0x742043c8530486 0x16b406581390066 0x12a4416817f056e) (w 0x1152019c08f0922 0x21a065c3c70fb6 0x5bc12180ef0066 0x24144b8899710a6)) (q (w 0x16543f340338016 0x3ed432588eb010f 0x18742d6882d053a 0x286c4c385ad0426) (w 0x7c36c897d03a2 0x84e4cb895309ba 0x192c3f3859506d9 0x18742d6882d053a)))) (q (q (q (w 0xd5608f836c8617 0x16b4416430b8616 0x261c1aa830b0952 0x24140058033132e) (w 0x11f4290430b92e2 0xf2c6c280b31d56 0xd560c883fd023e 0x1d143a589cb08d1)) (q (w 0xd54475835f1f06 0xab44be81a510a6 0x84c07789971252 0xc2c4b889050066) (w 0x1d9455b400b8016 0x84e19880338736 0x2e4b8869b0015 0x91a065c4470195))) (q (q (w 0xc2e30e85950fce 0x266a1aac0271209 0x2c1aa800b040a 0x1874043864a8017) (w 0x41b40d480a2810f 0x1d4c3ac87c70e36 0x5fc0e5882d060a 0xf409c8103043a)) (q (w 0x6c435856d075a 0xd7c06c8d63173a 0x6f44298aa712fa 0x263c15c825303d2) (w 0xb14482800b1252 0x25f2051c95309ba 0x151c01084f907a2 0x3ea469387588043))))) (q (q (q (q (w 0x96432f425386be 0x11ec4e384850a2a 0xaa430380d903a2 0x321c4be857303ba) (w 0x21b4429835f1f52 0x33ac16d80a30042 0x261c47589050016 0x864cd895309ba)) (q (w 0x116404a866704cd 0x13cc587813f027a 0x27fc4e5815b02ba 0x1f0c3dc87b70e2a) (w 0x5bc07784a50ab2 0x12f401c80a08147 0xe4c1cc812f043a 0xae40bf8089032a))) (q (q (w 0x12f401a8c9a8073 0xe4c1cc81d1043a 0x5fc0448039032a 0xedc38f40358572) (w 0x13cc60681d9020a 0x27fc17e82ff05ce 0x1f0c3dc875b0e9e 0x28c2ac8335065a)) (q (w 0xd7c01a882d094a 0x1a4675885302de 0x24140058929131e 0x266c4b880ef058a) (w 0x168c1f28a0e8143 0xedc1d7866b0a3e 0x1d343cf84f3161e 0x2e42c287530fa2)))) (q (q (q (w 0xe42051c0ef058a 0x117c32f863904fe 0x181c2508f7f0a82 0xc9c4cd8ceb0552) (w 0x89c0e9897d0146 0x1a401084e90142 0x24144a0800b131e 0x864c388eb12e2)) (q (w 0x100c33082590635 0x254c0f48aa70c5a 0x1ee2050c44b0572 0x15bc2ac897d08ba) (w 0x129405084e901de 0x33ac01a882d0326 0x2414005897100d2 0x2a9c06b40a19336))) (q (q (w 0x15ac40340a389ba 0x3ad417f875314da 0x214c1d6816f06be 0x3a5406c8103173a) (w 0x374396897d0146 0x2c4a984dd0fee 0x15bc06140a3858a 0x33ac05184e901de)) (q (w 0x266c48289410016 0x250447580210142 0x44116402192e2 0x24604889528143) (w 0x28617c89410142 0x3a544cd8aa70a51 0x284309800b09ba 0x8417c8091023e)))))) (q (q (q (q (q (w 0x241401389051282 0x2864b8869b0043 0x8605082050041 0x266a009ce1b0025) (w 0x18b405840218042 0x1cf412f81fa8143 0x4f409a86e11182 0x56c081810b020a)) (q (w 0x24c38b871316b2 0x1d143a68095012e 0x24e16282e905c2 0xe440e48007111d) (w 0x20b404983270566 0xd425c84e901de 0xd7c4cd86c50486 0x263c494806911d6))) (q (q (w 0xae42a9819b044a 0x214c0b7800b04a2 0x92a01ac021011e 0x47c0f083250136) (w 0xae41128553006a 0x84047800b04a2 0xd7c4294035920a 0x321c04acfa90127)) (q (w 0x23ac010801f12fa 0x1d144d98094812f 0x25f415983270b0a 0x25c4a980ef198e) (w 0x261c48280210016 0x266c4b8803511d6 0xa1c090892a812b 0x3ec2008c11f0022)))) (q (q (q (w 0xacc448837f180e 0x1b142e682a90c0e 0x170c17440978ae2 0x18247c682c30a26) (w 0x26e08f822b06ca 0x14a46cc85411e61 0x72c04d832503f2 0xdfc0a3409b823e)) (q (w 0x37b47d88fd707ee 0x23046ed40a3823e 0xe54578830703f2 0x15e4051809b064e) (w 0x15c404b897d034a 0x3bc4c3800b0d8a 0xd404a801112a6 0x266c010890512e2))) (q (q (w 0x1dea008c9710d36 0x23c2a9822503d6 0x24aa01ac5c10572 0x6442f284dd0db2) (w 0x40c18c80b2812b 0x26cc17e82ff0396 0x3bc4be8f830e8a 0x1b1404a89530ade)) (q (w 0x23ac162835f1336 0xd41fe88530b82 0x2c0108011120a 0x2cc33c89d6806b) (w 0x2561fe811f014a 0x25c404a83b90069 0x2c010801110a6 0x2a013c0270023))))) (q (q (q (q (w 0x254c1a289cf0026 0x266c01080110596 0x2932005c027120a 0x199c3dc86290b72) (w 0x243c19783290926 0xd5c15a8cc50ab6 0x139a008c1750092 0x1b72009c4ad07ee)) (q (w 0x1c3a010c10b020a 0x1d4c3ad87c71022 0x18dc5f0402785fe 0x104c2de83e10206) (w 0xd630e84dd06a6 0x256000861f090d 0xf840b48a170991 0x85a04bce25026e))) (q (q (w 0x26e46a883b18f2 0x20e2051c61d0252 0x28c052c6550426 0x18d204bc097023e) (w 0x2ec478c818b0c2a 0x389474a8bc10282 0x47c0a9822d1f1e 0x128c04b40a389ba)) (q (w 0x2c8c5628ea2812f 0xb141a9817b0662 0x28c04b88e91206 0x39c0008069012a) (w 0x2c0948241055e 0xed407780c4812b 0x4243894b12ea 0x29404d409781ce)))) (q (q (q (w 0x128c09480970c3a 0x272c1588974812f 0x1ee43db83b513fe 0x5a4071856114fe) (w 0x47c0a78fcd026a 0xabc0738001012e 0x2c03484a30482 0x240c0088850812f)) (q (w 0x25c4c2898b12a2 0x17c0008069012a 0x4a45ba800b0252 0xd447040958016) (w 0x25bc00089690146 0x4a447c80e712ce 0x199c1f283d4806b 0x7642fe8b2b141e))) (q (q (w 0x114c07884d50f2e 0x15e416283530736 0x4d43cb8b32812f 0x25c470811f0b2a) (w 0x25cc01a8947076a 0x25a44b788f912ce 0x4034809512d6 0xabc073805f0252)) (q (w 0x237201ac00b0482 0x249c01a4095829e 0x5f449a40358016 0x4a447989431b7e) (w 0x20ea01ac00b006a 0x26e47e80978dd6 0x47c2ca87b70aad 0x447e809b11aa)))))))) (q (q (q (q (q (q (w 0x193a04dc4a30252 0x195441c40a38f7e 0x296251800111ca 0x62c5cd85890d59) (w 0x2f0425b81410cee 0x389474a82bd0da2 0x8b4343868502a6 0x137405180a5023e)) (q (w 0x28e04d81290002 0x1efc000842f1295 0x252052c0a30136 0x26c05180a50842) (w 0xd24277409b8946 0x1d9465d900502d2 0x2384198811f0b2a 0x26c4b488f90f7e))) (q (q (w 0x26e00082410252 0x26a051c9270015 0x1a40058035124e 0x240c212896e8137) (w 0x2c04d80a30252 0x28e32488408137 0x28c49a8dbf1285 0x23cc14d80011272)) (q (w 0xd404d893f0252 0x1b4411040358016 0x25fc6f488fa8137 0x104404b89ba8147) (w 0x20740698f22812f 0x1a3c40685ec814b 0x2f841ea87d50d1a 0x1574248843107c2)))) (q (q (q (w 0x294045883b09ca 0x2bfc11d82bf075a 0x16543db87c50fce 0x23fc02f8dbf11f2) (w 0x15e420889bb0c3a 0x23541ee8169023e 0x121c6f888fb012e 0x4a448381290b16)) (q (w 0xde0ba8036812f 0x44c4861f04b9 0x16543b240a5812e 0x20e2058c29b06fa) (w 0xcc405840b98c92 0x2c608f83dd02d2 0x2943df829b0172 0x238205cc0970b16))) (q (q (w 0x25c05287bf124e 0x2c01a80b90b16 0x25c2c580b100d2 0x1a40058035014a) (w 0x25e2128096814b 0x29404b892712dd 0xd6034800b006a 0x1c78c8f311ff1)) (q (w 0x13741168f8f1d2a 0x241a04bc11f0002 0x2c609480a59bd6 0x25544c9801110a9) (w 0x1a1a008c9891286 0x5d412940b98812 0x30e4c488ed10aa 0x37ac061894f012d))))) (q (q (q (q (w 0x2e405885550002 0x17c0008010812f 0x466f580970162 0x460088deb11dd) (w 0x44208863b0905 0x446d683bc812f 0x446d688ef012e 0x2e034800b006a)) (q (w 0x132433387ab1341 0x388a008c3ed07aa 0xd61ea84c90cce 0x1a61d3849713e9) (w 0x25e15c8ceb04c5 0x196c331888d1ead 0xb0448c40c38fee 0x189417282e309b2))) (q (q (w 0x1e44e1850711d6 0x1edc3a789af09ea 0x2de42af83e90f86 0x258c4948479130e) (w 0x3164a084a30016 0x5fc66084bd071d 0x2dbc416831303de 0x1b7447581850e76)) (q (w 0x11c44be8025033a 0xb9417184d90692 0x141c55786251306 0x1e456c87ed1386) (w 0x1cd43a789af1396 0x1edc3dd87bd0eb6 0x2de42af83e90f86 0x263c4948479130e)))) (q (q (q (w 0x128c00589631336 0x265c48280c51282 0x4f45264025922e 0x75c38e84d702c6) (w 0x1f143f38ad30476 0x18747b68811093e 0x299c1b48b7d081a 0x263c49489870af2)) (q (w 0x3e9c09240c586be 0x12440bf85ad0bf2 0x1edc736855f105a 0x25f4062844f100a) (w 0xd7c17c8963003e 0x266c392808f10a6 0x72c607850c81a7 0x272c18289ab0d72))) (q (q (w 0x149a06bc9b3135e 0x3761c682a10712 0x5dc19e80f51389 0x8940e4825503d6) (w 0x14ac7cb80dd067e 0x7c0bf882d01b6 0x24144cd808f0e4a 0xba206ec44f0016)) (q (w 0x24ac07181eb0a66 0x3747d38139097e 0x113c06b87450f6e 0xb1417c8963132e) (w 0x94047885306be 0x5bc06240d78016 0x7c4be899701ae 0x1c94012885312c6)))))) (q (q (q (q (q (w 0x16b2062c00b1336 0x10c441683cd0a8a 0x390c24884a907c2 0x23ac047898f00a6) (w 0x187400f897d0af2 0x2b9416e80d881af 0xcf445f862b0cee 0x191429585fb1f2e)) (q (w 0x5fc41684a901b6 0x3663f387b7011e 0x23ac0e1816901ad 0x23ac0d88987011e) (w 0x241404780c501af 0x9400f899712c6 0x316005899b0e4a 0x1d144d9809305fd))) (q (q (w 0x7c4be82c510c2 0x266c39280250127 0xa9a06dc0c50016 0x22fc41684a9053a) (w 0x1c940e1820102fe 0x13f206ec9870c3a 0x3d427087c71062 0x1f445f831f0a2e)) (q (w 0x261c0fe80dd010a 0x1c944cb801f12fa 0x2da06ec99b0016 0xc4420081f30cf6) (w 0x18ac45f80f51256 0x135c3a140b79f2e 0x1ac45268bad01df 0x272c6748b5906c2)))) (q (q (q (w 0x1fb432587b70e2e 0x1ee43de85ff0bfa 0x2a9c2ae8b4508da 0x12a414e80b70a56) (w 0x214c0b4817f105a 0x25f44c789290386 0x12ac27d40f1803e 0xb5c27080e1045e)) (q (w 0x22fc18f861301ea 0x374078808500fa 0x266c392899712c6 0x36c47580f18016) (w 0x964828025018a 0x2240bf90c50191 0x157c2f3882d0922 0x22543db852b1cfe))) (q (q (w 0x214c0b782b9100a 0x169c11240899282 0x7840958127009a 0xe4447584bd012e) (w 0x2241a4835f0726 0x241442982b919d6 0x724622856c809b 0x92c0e440898972)) (q (w 0x154c04483a30402 0x258c026808f04a2 0x24140de82b919d6 0x30a026c00b0e4a) (w 0x22615486070b6e 0x1f3413586210a0d 0x218431f87450f5a 0x1bbc4c3808912fa))))) (q (q (q (q (w 0x18ec392898f1252 0x2264a0800b12c6 0x26bc13589c31fc9 0x1f0c3db83e70e9e) (w 0x20b42528e7f16f2 0x15c42f5885302d2 0x24a44a0808911d6 0x22600589630c76)) (q (w 0x24e00580930e49 0x133c26f90bb0749 0x336a061c6d9079a 0x1aac05a84f7095a) (w 0x2bcc07a81770de2 0x272c06188bf026a 0x30e2b8801f135e 0x3ec20785af07e5))) (q (q (w 0xfec05a40c5800e 0x4d407a81770de2 0x358421880c5117e 0x394c1d685fb17a6) (w 0x258c06187c515fe 0x1c9400f897d034a 0x30e4c385710016 0x8cc1b181f9061d)) (q (w 0x138407084fb0956 0x4b4095892b05ae 0x1c94061808500fa 0x3c1a061c5710016) (w 0x2d9c05b8aa7095a 0x12ac29440c58822 0xb5c27080e1045e 0x4b4095892b0c26)))) (q (w 0x30c062808500fa 0x24c47585710bd6 0x13400587250112 0x24144cd802519d6) (w 0x4b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,1491011),(2,1581108),(4,127008962437172),(5,1761333),(6,14631420108),(7,1121514516997365801),(8,508963389520404559),(9,1085485721589456936),(10,9335083923479846879284),(11,1013427027100229672),(12,8560329705424642711685),(15,15369674953),(16,14647012062339440762884),(18,9150021944912191594518),(19,2292162369050138072353560097710102),(20,9335079445721493610551),(21,126033025614159698469126149),(22,596759038729724023150413791284),(24,119860929085644),(25,4169428084750654341175),(26,508963389520404550),(27,34155881083301065189040159),(28,77380587593311187350200360),(31,1080989819751538889),(33,124807321936022),(35,4169419077551399559209),(36,436884902009806879),(37,9961593105865477586959),(38,626472622170986053987576643606),(40,120960574332980),(41,2292174759634533792797056532021280),(42,8560081975006121230376),(44,968377283910885428),(46,123705125642280),(47,67),(49,8523364146483743998084),(50,70126183936238790938525736),(51,72846488364282292471103628),(52,4169428084752130891808),(53,74962255748711679640715296),(54,1139543212379906212),(58,1085494519158644788),(59,100609676443681),(60,227056533823510),(61,9195020328),(63,8892235973168259457064),(64,9335137999664482885833),(65,9195003944),(67,6752183933051121303600),(70,110510650499112),(71,13490004008),(72,9150539929788711616565),(74,136903425425462),(75,626470504780333197503201017896),(77,76171514195257414724878376),(78,70124560519167615516966952),(80,9445818460258180980943),(81,136904499298368),(82,136905372467264),(83,8486321991166821212214),(84,107),(86,139104865755329),(87,539804728798110070748749037703),(88,16712081472),(89,1008924527857025174),(90,77380587624847383616626876),(91,614088083069158130850838216840),(92,16712081448),(93,1878034033922203674),(94,34155733401256586763427881),(95,11437229051169969790983),(97,348491185593042022876177087593977450143766),(98,5132063720829662152795699960479880),(99,633901773822875877823273894048),(101,77380587539274592313999400),(102,968384431541878919),(103,1139543211977195725),(104,9445872513900143452333),(105,41210408802697804150409060009061384214),(106,1153060607929049303),(107,22655817953535605108070724212278821965158546735126),(108,4594297917863020877169585980839352067496353832),(110,5030631862445122335925018590355497),(111,1139543211977056444),(115,16711983144),(116,131956026753228),(119,15385134047211947745306),(120,5030631853680114950730499494322198),(121,10000425012),(123,959370085729984564),(124,10000310324),(126,14295408692),(127,117107988668468),(128,122060220711091),(136,4169401053807980822560),(137,1116992768985014320),(138,120960574742580),(139,105565398392884),(141,12282159236),(145,968374534258720808),(148,2040001),(153,76473708761177075257893024),(157,272377942209160293485207928854),(160,1139542661952872654),(161,767554863178799545422083964932),(162,139103321989175),(166,1071983720276877513),(167,136903426236500),(168,123709689569481),(172,29319845686869884164800524),(175,911231467481404650877782196265),(178,262463237744553761983627837444),(187,9798992004),(188,138001326964788),(196,51509734987502575441508606129801043986),(197,105565935607861),(198,16643711031),(199,594281344856536910495453610119),(200,127008023060627),(203,8782545821619065412269387299299332),(204,117112150016204),(214,2292174755704676234238833057022001),(215,95118829191208),(216,571997214338024133840117080104),(217,74962182511230063470780455),(218,90718635196456),(219,11474338738489728098345),(220,626470506219318860588716105780),(221,95118829854772),(223,126450683011127),(224,125905155432500),(225,117110270591112),(226,1026915284114505769),(227,1026911433608568873),(228,1026915284114505781),(232,136353871487108),(237,210014304739375),(239,9335137992517187502295),(240,100617059360808),(241,96218475716648),(242,127005338427432),(243,100616522227752),(248,1080954631016841362),(250,819750800901324841),(251,1035927981531652137),(252,1035923583015108649),(254,9150666052579048063017),(255,136904298897504),(256,70126184003809830262341765),(260,4169428086949677555753),(261,116561655029832),(264,959366782899519542),(266,70428415319082655842304150),(268,128104984256552),(269,128102298976296),(270,792724804889280552),(271,77380144799409572540940448),(272,140754200109096),(273,1044926384022028328),(274,1044931881714384936),(276,2398355982999265476630),(280,108210962383546307593183300),(282,117107183362100),(283,12483674284),(286,1657386790648520749),(287,4132561606655657517102),(288,136903627702419),(290,911216960371609801127262306349),(291,13577312605487772475409),(292,15385039467770273890324),(294,109413689106484),(295,9445818456958035304488),(296,132506789158952),(299,9150553444991479349300),(301,262472608211071987804788867116),(304,402911936794601760948778541626901246558212),(306,16644489303),(309,1022572326136200961024501923844),(310,12819284141),(311,1860048775423705126),(312,1035927981732978729),(313,4021840609816753848364),(315,15033172055),(316,1139534415010627648),(317,8855477612803018793106),(318,11806425149670160588817),(320,103366643712052),(321,42540326499458052276906483848052277434),(323,117111478468741),(324,111225344832630635264221225),(327,2398346975800010768416),(328,9335137994714801275044),(337,97318524297256),(338,132503030849576),(341,132503634845841),(342,1080990919531618505),(343,9799016488),(345,9335137994714801250492),(346,549492487027695647),(347,106114751537192),(348,132504104607784),(349,8855301943827497320489),(350,8855486620552901754921),(351,13577312605488041173069),(357,123709488275657),(358,117110270623796),(359,12282388532),(360,12550823988),(361,12013690932),(362,1031442526463107124),(364,14227914836),(367,193530690281552),(374,103914923008052),(375,103366039732276),(376,103366039601204),(377,97867541938228),(378,846774597487591476),(379,103365100077108),(388,876646),(389,55313890779554786860081169),(394,25636085819),(395,136903425425472),(397,122060220833990),(401,1085484621943611432),(411,118209782341684),(412,124830741496161064767266878),(413,139100906020916),(417,1139511322648936488),(419,596757225156504634774636798129),(421,122113314174702019078856736),(423,9445602263833748299816),(424,1040457422434017320),(429,1753174),(435,12886466742),(436,2292174759634533792797055592431647),(437,1080982121559097396),(440,139103321980992),(442,1117010919182426244),(448,188573828309030),(450,193520556646417),(451,12617670708),(453,15502680127),(459,968387732828618887),(461,1860048775423729719),(462,262470492295739760873408970758),(463,1445703313504264223),(466,72845824317529935047622789),(468,9445872508401713111253),(469,7139687986974379670578996768505888),(476,53330676457503),(480,8458014894000928654900112006651910),(481,1860087259002101847),(484,8301958181607116439685),(489,15034138720),(490,549501283859210310),(491,139104932995112),(492,14765695123),(493,1026932878649892996),(495,1026937276964839556),(497,12101501008251732959302),(504,12027664488512367419398),(505,76473782548159416604680385),(506,12027736550504854511622),(511,16644841665),(514,122060220784775),(515,125905154768936),(517,963883583378350214),(518,1860048775423909910),(522,16712081633),(523,59153140828614983371089976507165425700),(524,139103657795686),(525,292764215905878036),(527,479136350120297424656449204589598236573728),(530,1080925489730166837),(531,8412620619003259420724),(532,180758893067900761519392292881),(533,136904835899432),(534,841831266642862133021270769670),(540,9335079439119793856599),(541,15053020595190753755202),(543,136904835670056),(544,132506789388328),(545,128108608659496),(547,128108474212392),(548,7010555477762455486575),(549,132506789404712),(550,945875655025935287088899612680),(551,128108608430120),(552,193520556679200),(557,34155954870285606364381215),(560,34155954870292205112000544),(561,8892375573758436868136),(562,117110606323764),(563,1044945625609961512),(565,13134590742771008184397),(569,32038969464754120205443078),(570,3578961118363849736228),(571,1860048774350102601),(572,62129319895113),(575,569519521387268814209994252329),(576,819708462857895989),(579,16710942784),(582,11437373169107428777991),(583,76473450493252543580897332),(585,3800466171783631323168),(588,8892393618947298459688),(589,107603732989098573951705156),(595,13577312604386650234897),(597,14832582811),(601,76473450461726246140805320),(607,117659959296133),(609,8892362091552159899794),(613,752163267090882622),(614,12618689956786087976982),(616,136903426236503),(618,18777536203173552980152905003721826366),(621,9150584977888606601288),(626,12987016787981905813536),(627,1085481872896081960),(629,1117016417613045964),(634,1860113651978657832),(642,954863183070994486),(644,9150553449942234652822),(645,139100905914420),(652,1891562427138105370),(653,127007820882013),(654,1117019165787299913),(656,8855477605105967636676),(657,959382731388780676),(658,959367334869762088),(660,1139543211641413805),(662,1008911879714799656),(668,9335065928324669931654),(669,9335065932723656401095),(670,139103322218702),(672,123160135106767),(676,4058720595963195686932),(677,860248008477507616),(678,77380587633869974691758132),(681,1044931881580167208),(692,16711950549),(694,117108055777320),(696,1139543209829392544),(698,8486470664937689759878),(699,1032566818524301420236925861919),(702,15436906723),(707,1040453574142902404),(709,16711753768),(710,85837127704329595746680837),(711,9335137994716479037604),(715,8892375574859828232232),(717,120960574963764),(719,11806208975237504294929),(720,13208377720165357707305),(722,123709756710964),(724,1085494515534463016),(725,106115691372716),(726,110513871831185),(728,100615448461398),(730,103363018915880),(733,9187437925391431401524),(735,279807697917532493240246542368),(738,9187509990133436178484),(739,70126183859667699789512744),(740,574473397053909695616869638196),(743,100059853537332),(744,118210252169268),(745,8892375605649576894609),(746,1157564206885281844),(748,1139532216055480524),(749,564553856996624082707566469160),(750,117107988775046),(753,118211795853364),(754,1040449725718405255),(755,1139543211641413806),(756,495452588222111782),(757,1139543209829392529),(759,7140200496266596183354317740711977),(760,3129451),(762,1139542110049198132),(763,1044949476249747589),(768,65804249997893968256935446047940362281),(769,16711688288),(773,13577312598339336134697),(776,153825244086824920563365292238524668805152),(777,1040437629076996246),(778,1080994217999302828),(779,136896378896424),(780,9664471073),(783,1035883995898322997),(794,1139540462862303411),(798,103366375276596),(800,100616321007668),(803,9445872508950931685428),(808,56081603108917),(809,1445708812538994720),(810,34155954870292205112139807),(811,116011966808201),(812,896316943107244164),(814,9187559539077065277481),(823,1121528263913046057),(824,968384434159108228),(831,9335174023513430990996),(832,11007057972),(833,14430027923),(840,9335137994716411928752),(844,76473745587109028571832372),(845,136345951936565),(846,33854018585804027250196524),(847,14648255073431599702020),(857,1139543211977121952),(858,210014103412767),(868,136905372770529),(875,7933059321779763331124),(876,117112082866309),(880,1823994134176776196),(882,508954591950872624),(883,1013428127551504567),(884,117112082825268),(891,118211795779636),(892,3318025),(893,3350793),(894,9998612718994336612418),(895,170981642264614),(896,3350799),(898,1720571877821046854),(899,126038634221539773659914281),(900,954873078675644488),(901,1153060604707446836),(903,945893788581395292528247603231),(904,34155954726160523019419665),(906,3547421),(910,3547423),(914,139104865665236),(915,97868145918004),(916,1720442135448633391),(918,127008023134343),(920,3481897),(922,3547433),(924,14942340130748496445506),(925,1783483730447679532),(926,1819512527466643500),(927,1842030525603495980),(929,15385134047211947704346),(935,3547445),(938,864791743836618804),(941,3547447),(943,12064648055249806393410),(944,3318087),(951,3547457),(952,8855446084306689687696),(957,70126220901794977823129734),(961,9187509990133503131796),(963,495449290693918752),(967,14610298737421724516418),(973,2064480),(979,1031422181135917108),(983,103366039478324),(984,124807187562548),(985,1153054010859290769),(991,4169428067157797150761),(995,3416421),(996,3481957),(1001,3449191),(1004,124805576818740),(1008,13134536697924534214661),(1009,1139537705760907317),(1012,126037453125510951858634804),(1014,3481969),(1015,250083535267882063511752671273),(1018,3800421132488285806633),(1022,389300641610713888257781824311457445306390),(1023,1085494517682479270),(1025,4169428086949677555750),(1026,227054990114838),(1034,16913187028),(1035,1085494518890438791),(1040,887312490618208308),(1060,118207835955252),(1062,1139534415213010996),(1063,279807395833728110513388732462),(1067,9335137996365679403184),(1069,1139537163924963430),(1075,968391031362986036),(1076,120960709206068),(1078,136354073264332),(1080,508963387104223273),(1087,200118431785009),(1088,14905469169393964777511),(1089,11806353092075787198481),(1092,4169428086950013181983),(1098,3579082729298287919126),(1100,1013427027905683604),(1101,123704789999668),(1118,125906363392052),(1119,136351724003460),(1123,1080982120351064196),(1128,2064436),(1132,99136086627477144262221829),(1152,100615381483572),(1157,1819512527936528430),(1159,495449291499225120),(1161,712789),(1165,136904298643510),(1167,8560320698774203703348),(1168,13577312605486161862673),(1171,2040033),(1173,136349240836228),(1174,117110606282804),(1191,16712081637),(1198,9445872508950931791924),(1222,117110606028852),(1226,100616455241780),(1230,116009483796532),(1235,3800484190580187119638),(1236,1022632168001088806074351689766),(1239,3383639),(1240,1013428127551529107),(1241,3383607),(1242,1071984270166614182),(1243,1720442135448969278),(1245,131948912115776),(1247,9445818460256972906672),(1248,423328047210754673847215404663010836602902),(1251,9445872506202152935572),(1253,3383679),(1257,1085493418036633764),(1258,31133566489232894025056287),(1259,1085494518957596873),(1260,8855477612803018834121),(1261,13208377720165559361615),(1262,8191322751509583790132),(1263,4169428086949006327839),(1265,34155954726160523019550752),(1269,3137889),(1271,1044949476249747591),(1272,549474892828344352),(1273,1441187618040913952),(1275,64987179143083960426365063),(1279,3416405),(1286,3514721),(1288,3579028674008131698720),(1289,29319402897474615681351712),(1302,210014908719159),(1309,12987016787981436002336),(1314,136349441753140),(1317,1080945831702069300),(1318,262470492037476332793191841836),(1331,210014305050686),(1334,3416373),(1341,4169428067158266871840),(1346,227056735281214),(1348,9335178524913900683425),(1351,1031448024156020871),(1352,3383655),(1353,25636331582),(1355,116010759012502),(1356,25636094003),(1363,1139547059999383758),(1365,15090976931199420915716),(1369,292766964819214368),(1371,1441205211435073591),(1375,1396151622304153638),(1381,227062506512466),(1386,1585320400316342304),(1387,1441205211434975263),(1388,3449161),(1389,3579082725450735714312),(1392,34088820334630),(1393,3579060207452061687830),(1396,3449129),(1397,136345280765975),(1398,1387141674270367780),(1401,210023566729366),(1402,1589804757013643302),(1406,1441205211435089968),(1407,13134545706772720951337),(1410,508954591950872584),(1414,1531278304836354068),(1419,3579082717203660242976),(1423,508967237542486033),(1426,227056735281190),(1432,1044949476249731217),(1438,29319845686892426971840520),(1441,1819512527668027438),(1442,34156139337732942207516704),(1443,279804977834523939713378205728),(1447,13134590742768994590756),(1448,89464680070542517336350758),(1449,31133566403654604560826376),(1459,132506789404744),(1462,136352931922057),(1466,1135044011402985664),(1476,193520556802079),(1482,1860048775423647785),(1483,19647332212727234408218646),(1488,15237474523479364083743),(1493,210014909112423),(1494,262466865186185465618499887131),(1496,12886466733),(1498,1040455223679312073),(1503,9335174023510544482358),(1515,11208491143),(1519,512560070679870683213390626860),(1520,1612350795918647366),(1525,1441187617906696224),(1545,9445872513900143747260),(1546,1080990368634101844),(1550,210014305050715),(1557,70126110207819738898407560),(1564,105565935607982),(1566,16643530785),(1567,1612349146651205670),(1573,34155954726159422702485535),(1592,1139534415078768788),(1596,12885696545),(1606,4169428065508529709097),(1607,14647106643980540108804),(1612,8560329695528098078856),(1620,2150190453584585897409895756611588),(1627,138003139313814),(1629,11806425149670160670752),(1634,436899197338763296),(1636,292768064666492960),(1637,3579082728198776291348),(1640,193520556793888),(1641,123323420617485105863606304),(1643,13208332681418425950249),(1652,25636069407),(1653,141304224686144),(1655,8855473093258928382016),(1667,9187509973085166886966),(1675,25636069431),(1681,108312969494662),(1700,1139540462862303419),(1703,31133566412661804285370376),(1704,8781690634858913194150),(1707,67962582246787854555916321520433102854),(1710,8560329699926614810760),(1711,8892371093253386739848),(1713,8412674679794329354372),(1714,1720563079982800927),(1716,9445872508951535780027),(1723,70126110207819734737518663),(1728,34156213124709237045723168),(1730,1040453574143320214),(1743,564564738657337360201624461447),(1744,1585320400450560032),(1746,1067478469435760772),(1750,139104932995273),(1758,1008928926910283980),(1759,16980582625),(1763,1139534415078654100),(1770,31133418915284153847250952),(1780,16980582593),(1781,16980582641),(1784,16711983305),(1788,13208377720165357969481),(1789,1720437186975244319),(1793,8153897777577735749654),(1798,9335178527112722612397),(1807,1062977070912282788),(1813,139104932995301),(1819,549492487027671072),(1820,633901773380063927712812089376),(1825,4058747620859629322262),(1833,1603340847884836900),(1836,1396151622304153622),(1840,1139534415078768836),(1850,1441205211435032629),(1853,123709488226439),(1855,1585320400047562769),(1873,19647332235249081641074710),(1877,13221675141),(1880,1080994217999245484),(1885,118211594469511),(1886,122060220711095),(1887,9335137996365948010660),(1893,1950094376470724646),(1907,1441187618577842207),(1909,1396163716931960851),(1917,13577312605486631624745),(1922,9150634525732254580777),(1924,1441205211435089980),(1932,15034212557),(1936,8892375602350102446216),(1969,1157562007659872340),(1974,508963389520199718),(1975,4169459609948582821936),(1984,11363649242107862130708),(1995,120960574890117),(2003,10738622600),(2006,2150158273491163044391432973639684),(2012,1391638675888308232),(2015,13134536697925339521029),(2030,1860043276791914558),(2031,1445712111073828926),(2037,33249260523574189116170278),(2046,1585329197751697481),(2048,210014103412795),(2054,193520556703775),(2055,1585320401323032641),(2088,1387137825308483604),(2093,1085497268072390852),(2098,15385039471619370270793),(2104,77380144848943670346776751),(2105,16643530815),(2107,34155881083312062117519425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695527 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2260058aeb12c5 0x23ac27a87b705bd 0x128c23c89870112 0x2c4b18941132e) (w 0x13d47ee89868127 0x39fc04b87b70692 0xe4087882d11d6 0x266c0498ceb10a6)) (q (w 0x25040128103120a 0x36201cc00b12c6 0xd2430e8a671396 0x6c41878997130e) (w 0x24ac47581e700fe 0x4dc42980f5021e 0x1c9400f8287026a 0x40c00589631336))) (q (q (w 0x241401c807f811e 0x345c0c44039804a 0x1cc4226409395da 0xbac3a2874b1396) (w 0x323c03781a301d6 0x25e29b852f0f1e 0x1b943a2820315d9 0x4142064c477160a)) (q (w 0x68c07582931f72 0x1a3c647873d00de 0x32404b878f0e72 0x263c49485370a5e) (w 0x2f40058963004a 0x24a04bc9410072 0x1edc3ad874f1396 0x2f404b8ffd0f86)))) (q (q (q (w 0x42401c8941131e 0x265c0058963004a 0x203c50682de8127 0x25e1a08e0d15e6) (w 0x25044cb84a32019 0x182c0b240bd90a6 0x2b643f68ce911b2 0x1edc3dd87bd1396)) (q (w 0x214c083810d017a 0x263c494809712fa 0x261c30982390946 0x265c005896308f2) (w 0x2b6a04bc1031282 0x1b8403780eb0b1a 0x4340b78ce90e7a 0x1fb43058853020e))) (q (q (w 0x1edc3de87151396 0x25c2958ffd0f86 0x11e44c386130472 0x258c081898f1252) (w 0x2c4a089970946 0x24144cd809311d6 0x184a049c039004a 0x2bcc6ea898701a2)) (q (w 0x129473f87b71396 0x5a4429882d00e2 0x266c67585710bd6 0x250408180bd920a) (w 0x224475800b12c6 0x22601280390126 0x1f4049c3d91255 0x1ac407740c9816e))))) (q (q (q (q (w 0x192c1b08161149a 0x272c3f6870f19d2 0x1edc3de85fd0f8e 0x15745a2846d0f72) (w 0x8e4064852b154e 0x43c47580dd0c26 0x214c0d2829d0952 0x16b44be882d0c32)) (q (w 0x266c392801f050e 0x258c081898f1252 0x2414064c9970016 0x3460448039004a) (w 0x16ac18781ed0125 0xfca049c5290bce 0x272c7298af30bf6 0x3663dc87b70f8e))) (q (q (w 0x16ac1bf860f00cd 0x40c06c855a80cf 0x3644eb898681b3 0x12b404f80670086) (w 0x24c2958aa70a8e 0x69408788eb0ae2 0x25f40e3861910a6 0x1c9400f82870b5a)) (q (w 0x2c4b181031336 0x9448280d100cf 0x1eda012c0890072 0x14bc2af873908ee) (w 0x128c0aa8b430a6e 0x14bc1ae86108073 0xcd401c81550a6e 0x263c49484a3065a)))) (q (q (q (w 0x2c4b18997004a 0x359442940899282 0x3ff43db89af1396 0x258c4a089970112) (w 0x2bac02640898016 0x2244cd800b12c6 0x3ff40aa855e8113 0x11e44c384f50f6e)) (q (w 0x258c4a089970946 0x179c3078e388127 0xd3c0b483490b56 0x266c67585710722) (w 0x23ac04989050572 0x2c01283270112 0x2c0c689628113 0xe431280788127))) (q (q (w 0x128c0aa855f0f6e 0x263c494852b012e 0x23ac0448025120a 0x266c4a089970126) (w 0x56201cc00b12c6 0x2b6c1d98023175a 0x5bc34f806f01d6 0x182c11e873b10a6)) (q (w 0x272c23b87ed062a 0x3ff43db87bd135e 0x944c789290072 0x258c4cb80890946) (w 0x1eda011c9410016 0x12941c28dd504d6 0x5a4416801b00e2 0x15c42f58103117e)))))) (q (q (q (q (q (w 0x2414494899b017a 0x23ac011863b1282 0x2c4b180890126 0x7c06b89628047) (w 0x23c005899b0e4a 0xe6482802300fe 0x214c416817301a5 0x2414011807f0016)) (q (w 0x176a03cc9970072 0xe3c092826d00c2 0xadc2d684bf1f4e 0xe417c807902fe) (w 0x941938905011e 0x266c392801f132e 0x3c201cc0230016 0xe401189050192))) (q (q (w 0x43c1af802680c3 0x69403088eb058a 0x258c4cb89290072 0x1c9400f897d10a6) (w 0x9e011800b1336 0x8c482807f0099 0xbfa01cc99b004e 0x43c1af816f1382)) (q (w 0x266c159897d10a6 0x241401283270046 0xb140058963004e 0x4ac021404d8072) (w 0x26fc06289d70706 0x15c42f580670186 0xc9c05a804d11d6 0x33ac0118039004a)))) (q (q (q (w 0x266c0058725004e 0x220435c4023920a 0x13c34789cb0dc2 0x1d940d581a901ca) (w 0x106c559822913e2 0x5ec1988e7508ea 0x3c22012c353058a 0x3d42ee40279fbe)) (q (w 0x8e34d80228073 0x81c22b81d50781 0x1f1c0d28aff1ca6 0x83c02283c08087) (w 0x2ba43f6815f16a2 0x1d9c3b4876b0f8e 0xa6c0bd83311976 0xffc4824045834a))) (q (q (w 0x13e4898952809b 0xce2030c09311d5 0x258c01187e306ae 0x25044cb87650016) (w 0x1844298017120a 0x265c13e802312e2 0x5c48288530662 0x8c4b8806112a6)) (q (w 0x70c0c0882d1336 0x8c4b8806112a6 0x1384638899a80cf 0x19c03cc2af01ea) (w 0x244c011897112a6 0x2da033c00b12c6 0x312c4cd89870a86 0x20b414f816910a6))))) (q (q (q (q (w 0x241419881c30302 0x19c0478997002e 0x13c030802312e2 0x242033c00b12c6) (w 0xbe40118971002e 0x37c1ed401780c2 0x894730818b0882 0xe40f38a97061e)) (q (w 0x1eb203fc56d026a 0x22fc266801b032e 0xa1414a807f0206 0x261c7ee876506f2) (w 0x263c49487e306ae 0x214c033800b12c6 0xcc40c0882d02d2 0x8c4b880610386))) (q (q (w 0x266c4a08017120a 0x13c011897100f2 0x93a00bc00b12c6 0x2ec40e440798d9e) (w 0xe40f38467061e 0x258c4898953003e 0x3aac09a80790016 0x25c40478f2100c2)) (q (w 0x19c00b82510046 0x22fc1e6804e8073 0x23c1288f210072 0x258c0308067002e) (w 0x5e01189710016 0x147201cc6b31335 0x2c01189630fc6 0x1864cd8941132e)))) (q (q (q (w 0xa641b98ba10ec9 0x214c416833106ae 0x5a40c18181120a 0x25c400b800b12c6) (w 0xe44a940678046 0x8c4b880399226 0x19c005896300c2 0x258a030c941130e)) (q (w 0x1f8c4cd40398072 0x8c005896300c2 0x19e2a1872480c3 0xa641ab8cc90fdd) (w 0x7c482897d0662 0x25c400b8725015a 0x5ac00580610046 0x1e64cd882d10a6))) (q (q (w 0x1c1c3b38c3d1975 0xfc482897d0662 0x2c39280ad00ce 0x8c4b88061002e) (w 0x60401c899b132e 0x2c011897100f2 0xb8c23982e6802f 0x33bc23c861e8047)) (q (w 0xd6c13b80010252 0xee442880170016 0xd6c13b812919de 0x210400b80010016) (w 0x9dc0948cef0772 0x2c1ad80170002 0xfe005835a8073 0x121c00f802512e9))))))) (q (q (q (q (q (q (w 0xc005898110b6 0x299a030c0170002 0x272c2068b2505f6 0x1fe2c5801680f3) (w 0xeaa044c12911fd 0x1edc1ae835920a2 0x2465ca8c8d0e8a 0xc040758aab19a5)) (q (w 0x1bfc1c080910f6e 0xb140018089172a 0x1fc048c7bf03a6 0x26a030c01700c2) (w 0x1844c480910252 0x2352030c0170002 0x5c03081290902 0x25ea030c039007e))) (q (q (w 0x940cd80e30f06 0x2544198828f0836 0x1844c589bb11d2 0xc48980390822) (w 0x31e2012c017007e 0x4a448340618d82 0x10fc030868880ff 0x3bac0c4802280c3)) (q (w 0x1d141ae8359091a 0x74c5ca8c8d0dfe 0x4a446a4023858a 0x22403f80610046) (w 0x940bd84871376 0xfc00180390822 0x105c5d54023802e 0x1f244ed85a1183a)))) (q (q (q (w 0x1d143a58a911396 0x46c18640258af2 0x98461f801b0396 0x202c1f787350fa6) (w 0xb245d583d51022 0x41441618669058e 0x694012861d1f02 0xa4c130401b80be)) (q (w 0x20241f787350086 0xb1c5d583d51022 0x69401282e30cd2 0x146420f402580be) (w 0x2c943e9828b0f6e 0x52c6548c3f1fd6 0x94196833502ae 0x17c00d80e501d6))) (q (q (w 0x2246f880a30c3a 0x162c20884871376 0x25d200dc0171226 0x9145264025803e) (w 0xd3433483ed093e 0x30745d587050c96 0x76c01289e30c3a 0x272c53687ed0be2)) (q (w 0x1d943b3876b1522 0x4022829b1976 0x162c198805f0822 0x244c00d8425029e) (w 0x37a463c401b802e 0x8c00d817b00fe 0xf4c01f8039002e 0x249c00b401b8016))))) (q (q (q (q (w 0x240a00dc01b0047 0x12bc00640258252 0x10ac01489308073 0x25435f86890442) (w 0x10e09488f2807f 0x5da022c1291075 0x2e400b40618082 0x2c400d407f8036)) (q (w 0x72c2244089802e 0x15e41f389a71c86 0x252c3fa80948123 0x37ac00d40938002) (w 0x8fc7294097802e 0x69456b89f308a2 0xca43b287b70f8a 0x5d40248ba112fe))) (q (q (w 0x5c34388550b96 0x2c1ad801b0c76 0x22403f8651012e 0x250c2eb86868093) (w 0x12400d8017012e 0x2c01183d2802f 0x9e44aa400b802e 0x33446d08738802f)) (q (w 0x176200dc17b15aa 0x5446ae40238a8e 0x1fe2218e1e8093 0x24ca01cc4bb0071) (w 0x26c413d40898416 0x113c024409793b2 0x5da024cbb5011e 0x18a042c0850322)))) (q (q (q (w 0xf7a00cc0850032 0x3c642448397029a 0x4742f285870166 0x62031c3fd000e) (w 0x1f6475f4019902e 0x21600584070882 0x1cb4201868302ed 0x27e08f89008137)) (q (w 0x28e00585d50d09 0x21a416a802306ea 0x2b600588d109ba 0x26d2058c0e71281) (w 0x261c30d844303ca 0x128c23c83530f0e 0x2d6005850b02f6 0x2d44b885430b35))) (q (q (w 0x2c4073899711d6 0x19044ce82f305ee 0x7c07e8407010a 0x37ac4a040858016) (w 0x1a743b789f28163 0x11b4199832b0f86 0x8c58b890f0ab6 0x2b2a05ac17b0a56)) (q (w 0x18bc3b281b30cce 0x142c55b8ab313e2 0x2c0bd8353064e 0xccc1958bde816f) (w 0x21b411b85370a5e 0x1a4c34a8e3713e2 0x2d405b86ad0d16 0x1d482d83d102f6)))))) (q (q (q (q (q (w 0x18ec02f89870b6e 0x1fd418483530c0e 0x2c042801f0162 0x261c8398026816f) (w 0x1194193800b0012 0x2c46f580b711d6 0x2842013c00b003e 0x11e44c3838b02f6)) (q (w 0x25044cb829b0946 0x2c60138085003e 0x2de49f88711271 0x2de05b87f5037d) (w 0x2f6005801f0b89 0x2f410880a711d1 0x9c0588001016e 0xd6c042801f0afe))) (q (q (w 0x19fc08a8264804f 0x3f401383d30a86 0x92013c00b06b6 0x23cc6f5848708f2) (w 0x2b41ad8027120a 0x2c00288d1003e 0xd4c30e85be803f 0x2c19d8d68804f)) (q (w 0x1d943db85ee810b 0x26a2034c0690786 0x3f404f40a79366 0xad4425409f8016) (w 0x2740798176815b 0x142c19d803b054a 0x3afc24c87b10fb2 0x2c22084070c0e)))) (q (q (q (w 0x5dc04185c68077 0x2c01d88d0813b 0x145406087708077 0x1942a9811d086e) (w 0x23c1b580cb013a 0x101c3408351088e 0xa0411b40658016 0x88c38581e30a16)) (q (w 0x2c6005807b0aa6 0x16d411181e50a15 0x2c40bb809d0106 0x9ba041c00b0d02) (w 0xa143db821d0396 0x14d40bd8d810ac2 0x250430e83530946 0x261c4a988eb132e))) (q (q (w 0x19404184430436 0xd6c203801f11a2 0x15541b7803b0da6 0x18c0bb403b8016) (w 0x17342bd8191123e 0x2c46840658016 0x5ec00d834a8163 0x2de6a482368037)) (q (w 0x142428988490ce1 0xa4433c83cf03a2 0x2f6005858f13a6 0x2e243348ecb0f85) (w 0x283400d40c1856a 0x30442940c38ede 0x74c00f89530a6a 0x5dc3388eba818b))))) (q (q (q (q (w 0x18bc28580b68193 0x10dc1c386708197 0x2acc04584c5064e 0x5a41b78555030e) (w 0x261c12b81d30016 0x234405e80650382 0x19600585cd0aaa 0x12cc24780750195)) (q (w 0x2c430380c5130e 0xec00f88eb00ca 0x261a032c9630016 0xec4cb82ad10e2) (w 0x22e032896311d6 0xd4c4cb829b15f9 0x146c80740bd91d6 0x1fb45068289130e))) (q (q (w 0x7c05e876b0eda 0x22c4a089970946 0x10b201dc03b00ca 0x38c07c80f300c2) (w 0x1448240618016 0x142a01dc00b0076 0x2743d8807b0b2e 0x1a04220806d1d7e)) (q (w 0x13a032c00b080e 0xd6a01dc03b003e 0x3d8c344406d9226 0x7c71589508117) (w 0x214205ec00b11a2 0x26140e985350182 0x23440008e2b004a 0x2c01d80bd01ce)))) (q (q (q (w 0x2c01d88d1177e 0x2f62e482f6804b 0x7c16c802701cd 0x5ec00f8df11262) (w 0xec012801f062e 0x2c00f80bc804f 0xd4c0e9826e817b 0x30451d89388183)) (q (w 0xdec3b2876d141a 0xd4c6f880e70536 0xec01380250002 0xdbc63c402782f6) (w 0x121c22d80448183 0xec6f880430946 0x31e2013c025004e 0x9c021c00b000a))) (q (q (w 0x3166f8803a804f 0x7c68385051b01 0xa6c06288db0946 0x173c012803b01ce) (w 0x173c0bd800b004e 0x254a012c00b004e 0x7c4a889470d92 0x2c0dd4027804a)) (q (w 0x31600582ee8077 0xbc2065c00b05e5 0x2c17a40d18016 0x35e00582f681a7) (w 0x3e206cc00b01e5 0x2c07f40db8016 0x38600582d281bb 0xb42072c00b059d)))))))) (q (q (q (q (q (q (q (w 0x2c19d40eb8016 0x3c600582ec81df 0x2912079c00b0b35 0x2c52540f58016) (w 0x3ee005863c81f3 0x1ba207fc00b0c81 0x2c37b41078016 0x42e00587268213)) (q (w 0x1e9a086c00b0a15 0x2c3ec41218016 0x4a600587e8824b 0x17d2096c00b0a99) (w 0x2c3d7412f8016 0x51e0058820826f 0x109a0a5c00b1091 0x2c433414d8016))) (q (q (w 0x556005886882a7 0x24020abc00b1179 0x2c4ae41598016 0x576005864682b7) (w 0x26320afc00b1259 0x2c34c41618016 0x5ae005875482cb 0x3f200ac00b0029)) (q (w 0x2c00440fd8016 0xb6005802c8013 0x26720b7c00b1329 0x2c12641738016) (w 0x5fe005823482fb 0x1b5a0c1c00b0599 0x2c1b541858016 0x3de00580f68313)))) (q (q (q (w 0x213203ac00b00e9 0x2c2d2418b8016 0x1460058050831b 0x27720c9c00b1135) (w 0x2c0dc41958016 0x6760058406832f 0xe1a002c00b0009 0x2c0bc41a38016)) (q (w 0x166005805882f3 0x1da0d2c00b0369 0x2c08a40778016 0x6a600581ae822b) (w 0xcda0d5c00b0b75 0x2c34041af8016 0x6d6005821a8363 0x16d20dcc00b08c9))) (q (q (w 0x2c08b41bb8016 0x6f60058342822f 0x48a0dfc00b08c5 0x2c29241238016) (w 0x70e00585d48383 0x17420e3c00b0bc5 0x2a3c04e400b8016 0x7260ce81b1088e)) (q (w 0x2c40738065132d 0x36400a823680cb 0x130c042827501c2 0x25c436186910102) (w 0x131c06340159bd6 0x2063618deb0302 0x335c60983e1196d 0xdcc081866d064e))))) (q (q (q (q (w 0x2a443b5830305fa 0x83439587311366 0x204416829900e2 0x1b0c4a0885302da) (w 0x74c1a9801512e2 0x9c489835b1bd6 0x241403280b1004a 0x5605880051bd6)) (q (w 0x544b78dbf132d 0x29a00ac0b1004a 0x44b8402783a6 0x54012806592d2) (w 0xb43178236814f 0x1b244c3801f00ea 0x2c430386c3010a 0x2f2016c0a7002a))) (q (q (w 0x1fc22180830d42 0x840a14075833a 0x2614000899680ff 0x23aa00ac02d002a) (w 0x5447088e90d92 0x39c4b84015804a 0x21c4032402d804a 0x1447c8015005a)) (q (w 0x25c03a402d804a 0x64c0e8805c80cb 0x1f9c490805d905a 0x18740738941150a) (w 0x36fc0e48987002a 0x36fc482835300ca 0x5431d80b1028a 0x249c4a04065805a)))) (q (q (q (w 0x194438801480eb 0x2c40a2841906e2 0x4f405d40a7805a 0xebc037841c8177) (w 0x10ec01083f5093a 0x19a43468e59017e 0x1cfc39d8761145a 0x2f62cc85030e7a)) (q (w 0x67c03780990055 0x414010839d01da 0x1a3472c80bf0c02 0x1d944d987670cd2) (w 0x5b41bd876b0fda 0x2f4516829b06a6 0x2b643b289cb1366 0xd4c0b6837b0ed2))) (q (q (w 0x188c77d40218536 0x19a455f402b892a 0x26cc1a981cd0e52 0xcac05d406f9396) (w 0xac03780210133 0x1d943b3876b0fda 0x2504429816d06f6 0xc00f8953131e)) (q (w 0xb405380970002 0x5414d83530c76 0x4fc3a1406580ca 0x25e346853109a6) (w 0x1943cd81451209 0xb401280a70002 0x7c073895280cb 0x29c032806c814f)))))) (q (q (q (q (q (w 0x18742f48016817b 0x1b400f82d903a6 0x19400a802d017a 0x7c3928814802b) (w 0xb6151821c802f 0x2384032c91b11d5 0x5da00ac015004a 0x540ce81570362)) (q (w 0x29c03680150246 0x196465b812c804b 0x55c2d88117035e 0x21400a850301ca) (w 0xd2453d40858d86 0xa6c00a80770016 0x7c4a940a7804a 0x2f600a801f029e))) (q (q (w 0x39409088c702d5 0x14d466540bf802a 0x2c0b5834901c6 0x2f403b8157117e) (w 0x2f61b78971002a 0xdbc4cb80851335 0x29c4c34085817a 0x21604280150012)) (q (w 0x3940ab86591d79 0x11f405740a7802a 0x61c21e84450576 0x2cc5d8851500ae) (w 0x5f40bb821502de 0x1a1c08d800b035e 0x39471580bf02ae 0x9400a800f0012)))) (q (q (q (w 0x15c4a78b7480af 0x85202bc08506de 0x46c0d780a70ace 0x5400480e502ae) (w 0x3c053c6850d0e 0x21402b8015004a 0x7c268801700af 0x5e00a805706b6)) (q (w 0x15e00b80051209 0x5c02b894f1205 0x2c021854a810b 0x37c447984a3002a) (w 0x23f4042861d00ae 0x2600a8009002e 0x3c00480a711f1 0x5c012805711ee))) (q (q (w 0x7c47a8913002a 0x2ba004c005002e 0x61c0fb82710456 0x3e066807d13ee) (w 0x8bc18e81c501ed 0x240aa814b0956 0x1014245800e802b 0x12b400a8177023a)) (q (w 0x3e0e380fd02a6 0x3c6b180070ae9 0x13740aa853f0046 0xa0a003c00901fa) (w 0x1a940c38631096a 0x4e408680ef0d46 0x4c6b1817f0376 0x55401180fd09ba))))) (q (q (q (q (w 0x12d40c340138012 0x6140bf81970272 0x3c08e8d631e0a 0x14fc0118013000e) (w 0x2426e80fd02aa 0x197c1558186800f 0x3bc352813908fa 0x70c0c2817f0636)) (q (w 0x1cb404d862d0806 0x5540588023000e 0x1e4cb84dd01fa 0xd6a007c9d70019) (w 0x17042e94007800e 0x1e00389528027 0x5606e81a50195 0x258c003809f12a5))) (q (q (w 0x7943198d50800f 0x49408681410bbe 0x51c0a980b10106 0x47408c81d11a46) (w 0x3f431d86d30a5a 0x5e00481550212 0x23ac00b803710a5 0x254c003800912fa)) (q (w 0x27c482897112c6 0x30aa003c96312a6 0x4d406c80db0ce2 0x5e0048251011e) (w 0x154c09283471abd 0x74406d81a5013a 0x5c128811d0232 0x21fc2c04017811e)))) (q (q (q (w 0xeec3ef855d15ae 0x1cfc3e38a0d0eca 0x1d4c3ac89b30e72 0x2acc55f890b0666) (w 0x14d40e986290c4e 0x4c40818b96803f 0x2db40d98c2b0532 0x6441fe882d030e)) (q (w 0x7c4c38b670026 0x28b454c861b0cca 0xc54986b519d2 0x23ac1a9897d131e) (w 0x214c27480170822 0x3efa00fc00912e2 0x4c03f89870af2 0x2fac195882d0e76))) (q (q (w 0x1f1c1bb888313e6 0x2044404876f0eb6 0x263c0018853003e 0x25c4475835312fa) (w 0x5ec00484e9002e 0x1504355401392e2 0x7443388cb70166 0x15200bc1bb0346)) (q (w 0x72c22780630ef6 0xcc55982a3130e 0x2c400b8327021a 0xdc0478189030e) (w 0x5ec4be84e910a6 0x24369899712e2 0x4a2009c8eb0026 0x156c58b87b9064e))))))) (q (q (q (q (q (q (w 0x23ac1a981750a6a 0x214c004897d076a 0x1ee43339064802f 0x6a00fce370ab6) (w 0x250200dc7670f72 0x25c40038013002e 0x157c4f58d168027 0x4e0098904802f)) (q (w 0x35c19081a9046d 0x6ec0bb80d90296 0x361423f816e804b 0x5f428a4033835e) (w 0x2ec40e2405582d6 0x38c665405781f6 0x2c1a4811f02d6 0x25c448280770a6a))) (q (q (w 0x1e4b180070026 0x3f40bb81a501ad 0x2c347df401382c2 0x140034063877e) (w 0x1c5ba80b9000f 0x1f4051835a80fb 0x740394083800e 0x108c27983eb003b)) (q (w 0x1cf41d783e30df2 0x1fb4800864504e6 0x1ef44ff89cb15b2 0xa5c3dc87b70f76) (w 0x36042b0829f051a 0x1874251817b0a6a 0x25244ba897b126e 0x162c000897711f6)))) (q (q (q (w 0x2022039c00907ae 0x26dc071819b0492 0x18d43458179018a 0xd5c00f40858d5a) (w 0x25440bd853510a2 0x1d7a00fc58b127e 0x222440483f1012e 0x11ac42084e51bf6)) (q (w 0x10454287b70f8a 0xb2020c17b0af2 0xb0c09d81870396 0x4d4065810d0206) (w 0x36c0d281bb0272 0x1cc1a9804102ee 0x20c38489310c3a 0x1a1c0da858b0482))) (q (q (w 0xb6003807d06b6 0x2c0d78c390049 0x185c01688db0246 0x1cc00f805f0b16) (w 0x1f41ad83d70106 0x264421402d800e 0xa5c3e98df9149a 0x3dbc0eb88091016)) (q (w 0x18742bc880314ce 0x195429b852f06a6 0x72020c4a31086 0x2cf42a483eb053e) (w 0x1bec29a8b471b02 0x17f42498cc50876 0xd4c02083b509aa 0x14c251861d00be))))) (q (q (q (q (w 0xf5c00f84a30182 0x20c039802d0152 0x2b200ec00700fa 0x252c83b85350cce) (w 0x400e8939130a 0x20c03983d70b16 0x20ea00ec00700fa 0x240c251804306d2)) (q (w 0x7447f88fd11e6 0xf5c000808300e6 0x76003807d0b16 0x20241f280bb1499) (w 0x7e1a98a671112 0x214193810d04be 0x17f42fd852b0a62 0xb61a984d50bfe))) (q (q (w 0x2a14118879700c1 0x5dc3c087d100b2 0x15e44b581bb0252 0x1060048967076a) (w 0x1a3404b8809136d 0xc9c086825f003e 0x17fc423802d0082 0x259c1a984d50bfa)) (q (w 0x7e004896b122a 0x2c0d7810d0049 0x251c00f88e10246 0x162c49a80a30482) (w 0xf5c4b7800112d2 0x1f41ad801d11f2 0x2c200ec005000e 0xc0a00fc0070146)))) (q (q (q (w 0x143c08183e1036e 0x2ca012c1d30a22 0x5dc3388127080a 0x9433e813701a2) (w 0xec30a40258346 0x36c09b80d70c6a 0x138c018402d8012 0x5dc1ef80c9072e)) (q (w 0x9478c8dbd005a 0x7c55983270346 0x6240bd897b0af2 0x175c4c281d306a6) (w 0x7400380010d0e 0x240c34286d10012 0x7e00386870bae 0x9608680db00ad))) (q (q (w 0x47c00581af029a 0x1b4400f88e901ca 0x7434386850bae 0x56200fc009000e) (w 0x37ac4a1402d823e 0x7e003801f127e 0x1a1415e86bd0161 0x2420880010d0e)) (q (w 0x14003801d003e 0x25bc6f580b0803f 0x17a200fc01f000e 0x277c41d403183a6) (w 0x18740e9803111f6 0xdc425403b8012 0x401d848712ea 0x3c646cf40378012)))))) (q (q (q (q (q (w 0x7e40be88290922 0xcc0b7830b010e 0xa6c08f81af005a 0x1a1c15e88fb11c6) (w 0x28c00e80370002 0x7c31d86850da2 0x2932019c009000e 0xccc19581cf012e)) (q (w 0x3db4404846f093e 0x37ec444865513c6 0xa6c282883906ae 0x5bc1a484ca8077) (w 0xea020c11f0016 0x10446a81690152 0x62405180950066 0x1a1c34282bd0da2))) (q (q (w 0xdc02f863b0002 0x24003801d003e 0xb401286d08067 0x2394342800b035e) (w 0x7400080370066 0x2400f863b000e 0x104470400b800a 0x259c00f801d0412)) (q (w 0x1c000800b12d2 0x180c47c401d8012 0xd6c003800b003a 0x2e004897c800f) (w 0xf640cc83fb02ed 0xc8c7cb84e701e6 0x10ec38e8d56803b 0x1eb4721826903b2)))) (q (q (q (w 0xf9c4ea8493094a 0x124400e8941099a 0x14ac297853715c6 0x15e417c80030a06) (w 0x24141a9817b131e 0x22540038853021e 0x5ec0058853021e 0x254c003890506a6)) (q (w 0x7e4cb80071226 0x43411b80eb02bd 0x9622585a9037e 0x16cc34e846d0815) (w 0x97c0f2862f052a 0x43400b87871426 0x4c4a084a5064e 0x10e403d808f105a))) (q (q (w 0x5ec1a9844b004a 0x7c2818905130e 0x2c44a98009000e 0x4e4cb80071226) (w 0x70400fc11b0a59 0x244c4a980f511d6 0x242009c013000e 0x4d4081805b06ce)) (q (w 0x1ec49f8219021a 0x5dc2c5868702be 0xf64028867d02e6 0x44c2897b01e6) (w 0x23c49f40258012 0x1edc0818fdd026a 0x94295855b112a 0x240c07c835302f6))))) (q (q (q (q (w 0x405883d7130a 0x1c281801300da 0xf5c4a8402585f2 0x4c0368025102a) (w 0x6aa012c0070a06 0x2e447481c10b16 0x12c0b34033812a 0x9401940378e02)) (q (w 0x1c009850300da 0x34c11581c48027 0x964f7819703ea 0x19e426f83c5001d) (w 0x92007c0f30a02 0x275c256867b0bee 0x3c01187ff07f2 0x3e4c38b670012))) (q (q (w 0x38dc2ad866915e9 0x18a4313833304b6 0x74c0188ae11566 0x3c012c17b06a6) (w 0x3e17c898f0822 0x160c33e819b01a5 0x1ab41d685fb09f2 0xc634586650936)) (q (w 0x3a8c29b86531f59 0x1f841938b1706ee 0x19a4332868d0062 0x6c3e3817b06a6) (w 0x2044061880e8037 0x1fd405a801b145a 0x263c1a9800f1282 0x244c07a899712fa)))) (q (q (q (w 0x380a007c009000e 0x3e5c00dc4cf0206 0x4d2018c6d9050e 0xbc28081070036) (w 0x60c08581c5007a 0x3c47580e500ee 0x17c058890501ea 0x2400389130026)) (q (w 0x3e003891312a6 0x19f40b9810b0389 0x6e0048f9709f6 0x148c0b240338d46) (w 0x262c4c2802511d2 0x15f400d80311b5a 0x3f4004817b0002 0x37ac32e402580be))) (q (q (w 0x2c401280090002 0x960078013000e 0x3440e286a300a1 0x1a1407280ff0216) (w 0x29448140318012 0x9600780250077 0x1b44a885d70115 0x24c04440418a06)) (q (w 0x94281806d0082 0xec0038013001e 0x1bf2007c005001e 0x59c0b180ab027e) (w 0x276c15f824710a6 0x203438e87d30fda 0x7640eb88111016 0xc30e8f6d14ce))))))))) (q (q (q (q (q (q (w 0x5ec4c7835305f2 0x2cc41e280e88027 0x113c0c380391932 0x4d40818013130e) (w 0x24144a0808f0272 0x1b4c1d480fd0016 0x1c058800f0c76 0xec40d640138012)) (q (w 0x1994427864d0b02 0x272c3f68a2d1526 0x1ee43db87bd0f8e 0x4442af80170c4a) (w 0x5ec00984a300d6 0x3c31d800b131e 0x24141a982f90006 0x3c482800b008e))) (q (q (w 0x4e003891312a6 0x39400a80fd003d 0x250200ac01311d6 0x166423c81fd0402) (w 0x5e004863b0a06 0x214c3b285770ecd 0x5c4c3838b06f2 0xc9c0cd81c5005e)) (q (w 0x3f40dc81830216 0x1dc00580e500be 0x241400a80090536 0x1c00988eb001e) (w 0x4e003891312a6 0x25d449b88710b15 0x56004800111f6 0x5e000858b1271)))) (q (q (q (w 0x23f40e989df0089 0x11e400a401f808e 0x56004800112ea 0x334c4208103006d) (w 0x24ec0da817b026a 0x1c7407e858b0d0e 0x2c7c0eb88110f6e 0x200c533801100f2)) (q (w 0xc00384790c3a 0xe1a9800f05f2 0x4d43db81031009 0x1a1c25181b50abe) (w 0xc07e817b002e 0xe007800706a6 0x54001858b19dd 0x4007863b000e))) (q (q (w 0x7c00a40038026 0x4c000800f000e 0x7040d540038006 0x562c588db0023) (w 0x104423c801111c9 0xca008c001002a 0x19bc0dc868501fa 0x1ff200ac00911c6)) (q (w 0x204419981cf0e3a 0xd5c6fd8c4b1eda 0x10e409a88390206 0x11b424f84a91036) (w 0x6c295802308c2 0xa6c23c817b11b6 0xc446a88e711ca 0x17c004800101fa))))) (q (q (q (q (w 0x2c431d8011002a 0x4c00780070006 0x6946bb8be08007 0x72c40582230fa6) (w 0xd4c4018a67011e 0x22421f894911ea 0x4c03682d908f2 0xc0038503001e)) (q (w 0x43405b40118012 0x7841518224802b 0x10cc2958eb1002a 0x208c3db808d0ab6) (w 0x2c7c1e1849107c2 0x6f403b8053006a 0x205421f801111ba 0x460a894d11ea))) (q (q (w 0x11e404489490c76 0x3c009806d05b2 0x2400180070a06 0x237403b80688003) (w 0x243416c800110e2 0x140c03688f5129a 0x14001800f000e 0x6003850307a6)) (q (w 0x44bd841512f9 0x1b9c29e40038012 0x6bc016815d02fa 0x62003c0010d86) (w 0x39ec0bb400f8b82 0x37c0dd81a3001a 0x87a006c6c301aa 0x1cea008c6c301aa)))) (q (q (q (w 0x2f5c0bb401380fe 0x32dc08680db1512 0x45c0be805502de 0x5608f81af005a) (w 0x14f435284b120e1 0x4d200bc10d0d86 0x8740d280f103a2 0x215c32f81b5025e)) (q (w 0x77c27585650c1a 0x43415280170266 0x36fc4cb86c3001a 0xe9401e80ca801b) (w 0x4040e881270256 0x77c29e853b09b6 0x1304063841101aa 0xf2200bc6c3082a))) (q (q (w 0x3245b6802707c2 0xdcc33a814b0eca 0x56c19386a70292 0x13ac2b180df0c1a) (w 0x3c0638987002e 0xa6436180d50982 0x3e20a8081105a 0xf840ca81270a29)) (q (w 0x261c5a98d4f0336 0x33c29e80110142 0x4620a86c303be 0x1d9c4d980bb0025) (w 0xdcc0d081a70eca 0x574193825f0852 0x153c275853d01be 0x25041da80710022)))))) (q (q (q (q (q (w 0x20b40b88299001e 0x1054040898f12a6 0xd4c000818b0d86 0x265c003885311d6) (w 0x4058800d1b7e 0xe1ad805f0006 0x1448184151209 0x14e2001c0010006)) (q (w 0x130400e400781fa 0x371c4e380511b4a 0x2407e86c300ce 0x13c28180010162) (w 0xe7c475400d8006 0x20b408a83570b3e 0x19c39287b310a6 0x241428180010d86))) (q (q (w 0x3400180b1000a 0x265c002c001082a 0x2542006c0010ad2 0xc002800d1226) (w 0x4165835a8007 0x360328000800b 0x2d3a007c8710005 0x3b403140118342)) (q (w 0xcac009c73b00fe 0x2ec009401780be 0x461d68011002e 0xa7c773839b0ec9) (w 0xd6c0c48181105a 0x4e001863b0002 0xd6c0008049130d 0x5c00988ea802f)))) (q (q (q (w 0x54400885208027 0xd6c16c8987176a 0x27fc3e380a912fa 0x1d943b389b300de) (w 0xa6c0068ee7001e 0x18ec00080050026 0x241ab805f0006 0x240148932800b)) (q (w 0x1fcc3b78ee6801b 0x174008c921053e 0x4001861d00ea 0x129c04c884e8027) (w 0x1d9c3b580970fda 0x4477386250c46 0x1d402e8003053e 0x2c02f801305b2))) (q (q (w 0x23ac000800d0316 0x1d401580208017 0x40c582d9130e 0x3c3b587ed00be) (w 0x1d9c04c876500de 0xc1ab829b06f6 0x23ac000800d02da 0x2c4002800b0152)) (q (w 0x54000400590a6 0x2c4002836f06b6 0xb62002c001124e 0x132005c8dd001e) (w 0x362aa879b1b7e 0x261a002c001000a 0x604227882d0e22 0x57c0f8818f064e))))) (q (q (q (w 0x5cc32b800702da 0x22641ec88530cfa 0x3d40c680f31282 0x36fc47583530052) (w 0x1428180030c76 0x24000854309d2 0x1e00085550f36 0x1c14d81130009)) (q (w 0x42aa81ff0006 0x1e6c01f89528007 0x140c00085551226 0x2a003c003000a) (w 0x1400180071226 0xc00680008007 0x1e6c4a98543022a 0x1400085551226))) (w 0xc49380008007 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h28 h44 h47 h52 h58 h59 h62 h63 h64 h76 h79 h92 h108 h122 h123 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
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
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695527 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,Z995,Z1801,Z2769⟩,⟨⟨(R u76 Z178 76),Z4002,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1171 85),(R u101 Z1988 101),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z510 u78 78),Z4074,(R Z510 u78 78),(R Z510 u78 78)⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2169 u108 108) u122 122),Z3390⟩,⟨⟨(R u76 Z821 76),Z4148,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1636,(R (R Z2562 u52 52) u58 58),Z3653⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3906,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1038,(R (R Z1843 u44 44) u52 52),Z2813⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4021,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1213,Z2026,Z3199⟩,⟨⟨Z554,Z4091,Z554,Z554⟩,(R u85 Z1487 85),(R u101 Z2311 101),Z3491⟩,⟨Z896,(R u37 (R u1 Z1677 1) 37),(R (R Z2616 u52 52) u59 59),Z3715⟩⟩,⟨⟨⟨Z88,(R Z3969 u79 79),Z88,Z88⟩,(R u21 Z1081 21),(R u101 Z1891 101),Z2869⟩,⟨⟨Z399,Z4038,Z399,Z399⟩,Z1232,Z2054,Z3303⟩,⟨⟨(R u14 Z624 14),(R Z4111 u60 60),(R u14 Z624 14),(R u14 Z624 14)⟩,Z1541,Z2366,Z3531⟩,⟨Z929,Z1734,Z2679,Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3986,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1130 21),(R u101 Z1934 101),Z2910⟩,⟨⟨Z455,Z4056,Z455,Z455⟩,(R Z1309 u28 28),(R u121 Z2100 121),Z3325⟩,⟨⟨Z736,Z4129,Z736,Z736⟩,(R u63 Z1573 63),(R (R Z2461 u44 44) u64 64),Z3594⟩,⟨Z967,Z1765,Z2695,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1012 u52 52),Z1811,Z2791⟩,⟨⟨(R u76 Z184 76),Z4007,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1188,(R u101 Z1998 101),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z528,Z4079,Z528,Z528⟩,(R (R Z1389 u92 92) u123 123),(R (R Z2194 u44 44) u59 59),Z3428⟩,⟨⟨Z830,(R Z4152 u62 62),Z830,Z830⟩,Z1646,Z2579,Z3660⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3910,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1851,(R u63 Z2824 63)⟩,⟨⟨(R Z322 u5 5),Z4025,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1217,Z2031,(R Z3206 u122 122)⟩,⟨⟨(R u76 Z593 76),(R Z4097 u60 60),(R u76 Z593 76),(R u76 Z593 76)⟩,Z1501,Z2325,Z3506⟩,⟨Z901,(R u101 (R u65 Z1703 65) 101),Z2630,Z3721⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3973 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1102,(R u101 Z1901 101),(R Z2882 u52 52)⟩,⟨⟨Z404,Z4042,Z404,Z404⟩,(R u57 Z1245 57),Z2058,Z3307⟩,⟨⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z4116,(R (R (R Z668 u69 69) u78 78) u79 79),(R (R (R Z668 u69 69) u78 78) u79 79)⟩,Z1553,(R Z2377 u78 78),Z3566⟩,⟨Z934,Z1751,Z2683,Z3780⟩⟩,⟨⟨⟨Z141,Z3990,Z141,Z141⟩,(R u21 Z1142 21),(R u101 Z1938 101),(R u57 Z2925 57)⟩,⟨⟨Z469,Z4061,Z469,Z469⟩,(R Z1313 u58 58),Z2117,Z3330⟩,⟨⟨Z777,Z4134,Z777,Z777⟩,(R (R Z1603 u79 79) u127 127),Z2477,Z3616⟩,⟨Z971,Z1774,Z2699,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1018,Z1818,Z2796⟩,⟨⟨Z190,(R Z4011 u60 60),Z190,Z190⟩,Z1194,Z2011,(R u57 Z3124 57)⟩,⟨⟨Z532,Z4083,Z532,Z532⟩,(R Z1393 u123 123),(R (R Z2219 u108 108) u123 123),Z3454⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4157 u60 60),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R Z1654 u92 92),(R Z2589 u122 122),Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3961 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1065 85),(R Z1866 u108 108),Z2842⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4029,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1222,Z2045,(R u63 Z3226 63)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4103,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,(R u14 Z1512 14),(R u14 Z2336 14),Z3512⟩,⟨Z921,Z1724,(R Z2644 u123 123),Z3735⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3977 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1107 85),(R u37 Z1907 37),Z2888⟩,⟨⟨Z429,(R Z4047 u60 60),Z429,Z429⟩,(R u121 Z1268 121),(R u57 Z2067 57),(R Z3314 u127 127)⟩,⟨⟨(R u14 Z683 14),Z4120,(R u14 Z683 14),(R u14 Z683 14)⟩,Z1559,(R (R Z2432 u79 79) u127 127),Z3572⟩,⟨Z944,Z1755,Z2687,Z3786⟩⟩,⟨⟨⟨Z160,Z3994,Z160,Z160⟩,(R u85 Z1156 85),(R u37 Z1961 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z479,Z4066,Z479,Z479⟩,(R (R Z1337 u92 92) u122 122),(R Z2142 u58 58),Z3337⟩,⟨⟨Z785,(R Z4138 u60 60),Z785,Z785⟩,Z1608,(R Z2484 u108 108),Z3620⟩,⟨Z981,Z1787,(R u37 (R u21 Z2720 21) 37),Z3831⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3900,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1028,Z1831,Z2804⟩,⟨⟨(R u14 Z264 14),Z4017,(R u14 Z264 14),(R u14 Z264 14)⟩,Z1199,Z2020,Z3187⟩,⟨⟨(R u76 Z542 76),Z4087,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u85 Z1475 85),(R Z2299 u47 47),Z3463⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4163 u62 62),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R Z1658 u92 92),Z2594,Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3965 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,(R Z1870 u108 108),(R Z2858 u127 127)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4034,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1226,Z2049,(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z4107,(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,Z1530,(R u14 Z2347 14),Z3519⟩,⟨Z925,Z1728,Z2675,Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3982,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1111 85),(R u37 Z1912 37),Z2906⟩,⟨⟨(R u65 Z441 65),Z4052,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1288,(R u57 Z2080 57),Z3318⟩,⟨⟨(R u14 Z693 14),Z4125,(R u14 Z693 14),(R u14 Z693 14)⟩,(R u63 Z1566 63),(R (R Z2457 u44 44) u47 47),Z3578⟩,⟨Z956,Z1760,Z2691,Z3792⟩⟩,⟨⟨⟨Z174,Z3998,Z174,Z174⟩,(R u85 Z1167 85),(R Z1983 u47 47),(R u121 Z2942 121)⟩,⟨⟨(R u76 Z499 76),Z4070,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1341,(R (R Z2164 u108 108) u122 122),Z3357⟩,⟨⟨(R u14 Z792 14),Z4143,(R u14 Z792 14),(R u14 Z792 14)⟩,(R Z1630 u64 64),(R u57 Z2490 57),Z3645⟩,⟨Z985,Z1797,(R u101 (R u85 Z2746 85) 101),Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1001,Z1808,(R Z2777 u62 62)⟩,⟨⟨(R u76 Z181 76),Z4003,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1180,(R u101 Z1995 101),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z512,Z4075,Z512,Z512⟩,(R (R Z1366 u28 28) u59 59),Z2170,Z3399⟩,⟨⟨(R u76 Z822 76),Z4149,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1640,(R (R Z2563 u52 52) u58 58),Z3654⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3907,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1039 u92 92),(R (R Z1844 u44 44) u52 52),(R u63 Z2814 63)⟩,⟨⟨Z305,Z4022,Z305,Z305⟩,Z1214,Z2028,Z3200⟩,⟨⟨Z558,Z4092,Z558,Z558⟩,(R u85 Z1488 85),(R u101 Z2313 101),Z3500⟩,⟨Z897,(R u37 (R u1 Z1678 1) 37),(R (R Z2618 u52 52) u59 59),Z3716⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3970 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1082 21),(R u101 Z1894 101),Z2875⟩,⟨⟨Z400,Z4039,Z400,Z400⟩,Z1235,Z2055,Z3304⟩,⟨⟨(R u14 Z625 14),(R Z4112 u62 62),(R u14 Z625 14),(R u14 Z625 14)⟩,Z1544,Z2367,Z3540⟩,⟨Z930,Z1735,Z2680,Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3987,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1131 21),(R u101 Z1935 101),Z2911⟩,⟨⟨Z459,Z4057,Z459,Z459⟩,(R (R Z1310 u28 28) u58 58),(R u121 Z2102 121),Z3326⟩,⟨⟨(R Z747 u47 47),(R Z4130 u60 60),(R Z747 u47 47),(R Z747 u47 47)⟩,Z1580,Z2465,Z3613⟩,⟨Z968,Z1770,Z2696,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1013 u28 28) u52 52),Z1813,Z2792⟩,⟨⟨(R u76 Z185 76),Z4008,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1189,(R u101 Z1999 101),Z3105⟩,⟨⟨Z529,Z4080,Z529,Z529⟩,(R (R Z1390 u92 92) u123 123),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3430⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4154,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1648,Z2583,Z3661⟩⟩,⟨⟨⟨Z61,Z3914,Z61,Z61⟩,(R u85 Z1060 85),Z1854,Z2829⟩,⟨⟨(R Z323 u5 5),Z4026,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1218,Z2042,(R Z3207 u122 122)⟩,⟨⟨(R u76 Z596 76),(R Z4098 u60 60),(R u76 Z596 76),(R u76 Z596 76)⟩,(R u14 Z1503 14),Z2329,Z3508⟩,⟨Z903,(R u101 (R u65 Z1704 65) 101),Z2639,Z3722⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3974 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1103 85),(R u101 (R Z1904 u69 69) 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z405,Z4043,Z405,Z405⟩,(R u57 Z1248 57),Z2060,Z3308⟩,⟨⟨(R u14 Z677 14),Z4117,(R u14 Z677 14),(R u14 Z677 14)⟩,Z1554,(R Z2379 u78 78),Z3568⟩,⟨Z936,Z1752,Z2684,Z3782⟩⟩,⟨⟨⟨Z151,Z3991,Z151,Z151⟩,(R u21 Z1144 21),Z1957,(R u57 Z2926 57)⟩,⟨⟨(R u14 Z476 14),(R Z4062 u60 60),(R u14 Z476 14),(R u14 Z476 14)⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2138 u44 44) u58 58),Z3331⟩,⟨⟨(R u14 Z779 14),Z4135,(R u14 Z779 14),(R u14 Z779 14)⟩,(R (R Z1604 u79 79) u127 127),Z2481,Z3617⟩,⟨Z972,Z1775,(R u37 (R u21 Z2710 21) 37),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3897 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1019,Z1819,Z2797⟩,⟨⟨(R u14 Z258 14),(R Z4012 u60 60),(R u14 Z258 14),(R u14 Z258 14)⟩,Z1195,Z2016,(R u121 Z3137 121)⟩,⟨⟨(R Z533 u12 12),Z4084,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1447,(R (R Z2220 u108 108) u123 123),Z3456⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4158 u62 62),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1655 u92 92),(R Z2591 u122 122),Z3670⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3962 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1066 85),Z1867,Z2851⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4030,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,Z1223,Z2046,(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z4104,(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,(R u14 Z1514 14),Z2340,Z3514⟩,⟨Z922,Z1725,(R Z2645 u123 123),Z3737⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3978 u60 60) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1108 85),(R u37 Z1908 37),Z2895⟩,⟨⟨(R u65 Z434 65),(R Z4048 u62 62),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1271 121),(R u57 Z2070 57),(R Z3315 u127 127)⟩,⟨⟨(R u14 Z684 14),(R Z4121 u60 60),(R u14 Z684 14),(R u14 Z684 14)⟩,(R u63 Z1560 63),(R (R Z2434 u79 79) u127 127),Z3574⟩,⟨Z945,Z1756,Z2688,Z3787⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3995,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1157 85),(R u37 Z1970 37),(R u121 Z2939 121)⟩,⟨⟨(R u76 Z488 76),Z4067,(R u76 Z488 76),(R u76 Z488 76)⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2143 u44 44) u58 58),Z3339⟩,⟨⟨Z786,(R Z4139 u62 62),Z786,Z786⟩,(R Z1627 u28 28),(R Z2486 u108 108),Z3632⟩,⟨Z982,Z1788,(R u101 (R u85 Z2736 85) 101),Z3832⟩⟩⟩,⟨⟨⟨⟨Z35,Z3902,Z35,Z35⟩,Z1031,(R (R Z1839 u44 44) u52 52),Z2806⟩,⟨⟨Z289,Z4018,Z289,Z289⟩,Z1200,Z2022,Z3188⟩,⟨⟨(R u76 Z546 76),Z4088,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u85 Z1478 85),(R u101 Z2304 101),Z3465⟩,⟨⟨Z883,(R (R Z4165 u60 60) u62 62),Z883,Z883⟩,Z1659,Z2610,Z3710⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3966 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1077 21),(R u37 (R Z1888 u5 5) 37),Z2859⟩,⟨⟨Z353,Z4035,Z353,Z353⟩,Z1229,Z2050,(R u63 (R (R Z3237 u47 47) u59 59) 63)⟩,⟨⟨(R u14 Z619 14),Z4108,(R u14 Z619 14),(R u14 Z619 14)⟩,Z1533,Z2356,Z3521⟩,⟨Z926,Z1729,Z2676,Z3760⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3983,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1112 85),(R u37 Z1913 37),Z2907⟩,⟨⟨(R u65 Z443 65),Z4053,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1293,(R u57 Z2083 57),Z3319⟩,⟨⟨(R u14 Z694 14),Z4126,(R u14 Z694 14),(R u14 Z694 14)⟩,(R u63 Z1569 63),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3579⟩,⟨Z957,Z1761,Z2692,Z3810⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3999,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1168 85),(R u101 Z1985 101),(R u121 Z2943 121)⟩,⟨⟨(R u76 Z500 76),Z4071,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1358,(R (R Z2166 u108 108) u122 122),Z3359⟩,⟨⟨(R u14 Z793 14),Z4144,(R u14 Z793 14),(R u14 Z793 14)⟩,(R (R Z1631 u28 28) u64 64),(R u121 Z2516 121),Z3649⟩,⟨Z988,Z1798,Z2753,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3880,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1010 u28 28),Z1809,(R Z2778 u62 62)⟩,⟨⟨(R u76 Z182 76),Z4004,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1182,(R u101 Z1996 101),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z524,(R Z4076 u60 60),Z524,Z524⟩,(R Z1367 u59 59),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3410⟩,⟨⟨Z823,Z4150,Z823,Z823⟩,Z1641,(R (R Z2565 u52 52) u58 58),Z3656⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3908,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1040 u92 92),Z1845,(R u63 Z2815 63)⟩,⟨⟨Z308,Z4023,Z308,Z308⟩,Z1215,Z2029,Z3204⟩,⟨⟨(R Z564 u79 79),Z4095,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1496,(R u101 Z2316 101),Z3501⟩,⟨Z898,(R u101 (R u65 Z1692 65) 101),(R (R Z2619 u52 52) u59 59),Z3718⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3971 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1083 21),(R u101 Z1895 101),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z402,Z4040,Z402,Z402⟩,(R u57 Z1239 57),Z2056,Z3305⟩,⟨⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z4114,(R (R (R Z665 u69 69) u78 78) u79 79),(R (R (R Z665 u69 69) u78 78) u79 79)⟩,(R Z1547 u78 78),Z2369,Z3563⟩,⟨Z932,Z1749,Z2681,Z3775⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3988,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1133 21),(R u101 Z1936 101),(R u57 Z2923 57)⟩,⟨⟨(R u14 Z465 14),Z4058,(R u14 Z465 14),(R u14 Z465 14)⟩,(R (R Z1311 u28 28) u58 58),(R u121 Z2106 121),Z3327⟩,⟨⟨(R Z748 u47 47),(R Z4131 u62 62),(R Z748 u47 47),(R Z748 u47 47)⟩,Z1584,Z2470,Z3614⟩,⟨Z969,Z1771,Z2697,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1014 u28 28) u52 52),Z1814,Z2793⟩,⟨⟨Z186,Z4009,Z186,Z186⟩,Z1191,(R u101 Z2000 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z530,Z4081,Z530,Z530⟩,(R (R Z1391 u92 92) u123 123),(R (R Z2196 u47 47) u59 59),Z3451⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4155,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1652,Z2586,Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3915 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1061 85),Z1860,Z2838⟩,⟨⟨Z332,Z4027,Z332,Z332⟩,Z1219,Z2043,(R Z3209 u122 122)⟩,⟨⟨(R u76 Z602 76),(R Z4099 u62 62),(R u76 Z602 76),(R u76 Z602 76)⟩,(R u14 Z1506 14),Z2330,Z3509⟩,⟨Z906,Z1712,(R Z2641 u123 123),Z3724⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3975 u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1104 85),Z1905,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z406,Z4044,Z406,Z406⟩,(R u57 Z1251 57),Z2061,Z3309⟩,⟨⟨(R u14 Z678 14),Z4118,(R u14 Z678 14),(R u14 Z678 14)⟩,(R u63 Z1557 63),Z2409,Z3569⟩,⟨Z941,Z1753,Z2685,Z3783⟩⟩,⟨⟨⟨Z154,Z3992,Z154,Z154⟩,(R u21 Z1145 21),Z1958,(R u57 Z2927 57)⟩,⟨⟨(R u14 Z477 14),(R Z4063 u62 62),(R u14 Z477 14),(R u14 Z477 14)⟩,Z1331,(R (R Z2140 u44 44) u58 58),Z3333⟩,⟨⟨(R u14 Z780 14),Z4136,(R u14 Z780 14),(R u14 Z780 14)⟩,(R (R Z1605 u79 79) u127 127),(R Z2482 u108 108),Z3618⟩,⟨Z979,Z1782,(R u37 (R u21 Z2716 21) 37),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3898,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1025,Z1822,Z2802⟩,⟨⟨(R u14 Z261 14),(R Z4013 u62 62),(R u14 Z261 14),(R u14 Z261 14)⟩,Z1196,Z2017,(R u121 Z3138 121)⟩,⟨⟨(R Z534 u12 12),Z4085,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u21 Z1449 21),(R (R Z2221 u108 108) u123 123),Z3458⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4159 u62 62),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1656,(R Z2592 u122 122),Z3680⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3963 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1069 85),(R Z1868 u108 108),(R Z2853 u127 127)⟩,⟨⟨(R Z349 u69 69),(R Z4031 u60 60),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1224,Z2047,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4105,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R u14 Z1517 14),(R u14 Z2342 14),Z3515⟩,⟨Z923,Z1726,(R Z2646 u123 123),Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3979 u62 62) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1109 85),(R u37 Z1910 37),Z2897⟩,⟨⟨(R u65 Z437 65),Z4050,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1274 121),(R u57 Z2074 57),Z3316⟩,⟨⟨(R u14 Z687 14),(R Z4122 u62 62),(R u14 Z687 14),(R u14 Z687 14)⟩,(R u63 Z1562 63),Z2435,Z3575⟩,⟨Z946,Z1757,Z2689,Z3789⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3996,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1159 85),(R u37 Z1971 37),(R u121 Z2940 121)⟩,⟨⟨(R u76 Z489 76),Z4068,(R u76 Z489 76),(R u76 Z489 76)⟩,(R Z1339 u122 122),Z2150,Z3341⟩,⟨⟨Z787,Z4141,Z787,Z787⟩,(R (R Z1628 u28 28) u64 64),(R Z2487 u108 108),Z3641⟩,⟨Z983,Z1791,(R u101 (R u85 Z2742 85) 101),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3903,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1036 u92 92),(R Z1841 u52 52),(R u63 Z2811 63)⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4019,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1201,Z2023,Z3193⟩,⟨⟨(R u76 Z547 76),Z4089,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u85 Z1481 85),(R u101 Z2307 101),Z3467⟩,⟨Z894,(R u37 (R u1 Z1666 1) 37),Z2613,Z3712⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3967 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1078 21),(R u101 Z1889 101),Z2862⟩,⟨⟨Z358,Z4036,Z358,Z358⟩,Z1230,Z2051,Z3301⟩,⟨⟨(R u14 Z621 14),Z4109,(R u14 Z621 14),(R u14 Z621 14)⟩,Z1537,Z2358,Z3524⟩,⟨Z927,Z1731,Z2677,Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3984,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1128,(R u101 Z1932 101),Z2908⟩,⟨⟨(R u65 Z446 65),Z4054,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1296,(R u121 Z2093 121),Z3321⟩,⟨⟨(R u14 Z697 14),Z4127,(R u14 Z697 14),(R u14 Z697 14)⟩,(R u63 Z1571 63),(R (R Z2459 u47 47) u64 64),Z3589⟩,⟨Z959,Z1762,Z2693,Z3816⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4000,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1169 85),(R u101 Z1986 101),(R u121 Z2944 121)⟩,⟨⟨(R u76 Z501 76),Z4072,(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2167 u108 108) u122 122),Z3384⟩,⟨⟨Z797,(R Z4145 u60 60),Z797,Z797⟩,(R (R Z1632 u28 28) u64 64),Z2537,Z3651⟩,⟨Z989,Z1799,Z2765,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1011 u28 28) u52 52),Z1810,Z2790⟩,⟨⟨Z183,Z4006,Z183,Z183⟩,Z1187,(R u101 Z1997 101),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z525,(R Z4077 u62 62),Z525,Z525⟩,Z1378,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3424⟩,⟨⟨(R (R Z827 u78 78) u79 79),(R Z4151 u60 60),(R (R Z827 u78 78) u79 79),(R (R Z827 u78 78) u79 79)⟩,Z1642,(R (R Z2567 u52 52) u58 58),Z3658⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3909,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1041 u92 92),Z1847,(R u63 Z2823 63)⟩,⟨⟨Z309,Z4024,Z309,Z309⟩,Z1216,Z2030,(R Z3205 u122 122)⟩,⟨⟨(R u76 Z592 76),Z4096,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1500,(R u101 Z2317 101),Z3505⟩,⟨Z899,(R u101 (R u65 Z1698 65) 101),(R Z2620 u59 59),Z3719⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3972 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1085 21),(R u101 Z1898 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z403,Z4041,Z403,Z403⟩,(R u57 Z1242 57),Z2057,Z3306⟩,⟨⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z4115,(R (R (R Z666 u69 69) u78 78) u79 79),(R (R (R Z666 u69 69) u78 78) u79 79)⟩,(R Z1550 u78 78),Z2372,Z3564⟩,⟨Z933,Z1750,Z2682,Z3776⟩⟩,⟨⟨⟨Z139,Z3989,Z139,Z139⟩,(R u21 Z1140 21),(R u101 Z1937 101),(R u57 Z2924 57)⟩,⟨⟨(R u14 Z466 14),Z4059,(R u14 Z466 14),(R u14 Z466 14)⟩,(R (R Z1312 u28 28) u58 58),Z2112,Z3328⟩,⟨⟨(R Z749 u47 47),Z4133,(R Z749 u47 47),(R Z749 u47 47)⟩,(R (R Z1602 u79 79) u127 127),Z2471,Z3615⟩,⟨Z970,Z1773,Z2698,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1015 u28 28) u52 52),Z1817,Z2794⟩,⟨⟨(R u76 Z187 76),Z4010,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1193,Z2009,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z531,Z4082,Z531,Z531⟩,(R (R Z1392 u92 92) u123 123),(R (R Z2217 u108 108) u123 123),Z3452⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4156 u60 60),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R Z1653 u92 92),(R Z2588 u122 122),Z3665⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3916 u62 62),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1062 85),(R Z1865 u108 108),Z2839⟩,⟨⟨Z333,Z4028,Z333,Z333⟩,Z1221,Z2044,(R Z3210 u122 122)⟩,⟨⟨(R (R u76 Z612 76) u92 92),(R Z4100 u62 62),(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,Z1511,(R u14 Z2333 14),Z3510⟩,⟨Z920,Z1723,(R Z2642 u123 123),Z3733⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3976 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1106 85),(R u37 Z1906 37),Z2887⟩,⟨⟨(R u1 Z408 1),Z4046,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1265 121),Z2064,Z3310⟩,⟨⟨(R u14 Z681 14),Z4119,(R u14 Z681 14),(R u14 Z681 14)⟩,Z1558,Z2413,Z3570⟩,⟨Z943,Z1754,Z2686,Z3784⟩⟩,⟨⟨⟨Z157,Z3993,Z157,Z157⟩,Z1154,(R u37 Z1959 37),(R u57 Z2928 57)⟩,⟨⟨(R u14 Z478 14),Z4065,(R u14 Z478 14),(R u14 Z478 14)⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2141 u44 44) u58 58),Z3335⟩,⟨⟨(R u14 Z781 14),Z4137,(R u14 Z781 14),(R u14 Z781 14)⟩,Z1606,(R Z2483 u108 108),Z3619⟩,⟨Z980,Z1785,(R u37 (R u21 Z2719 21) 37),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3899,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1027,Z1825,Z2803⟩,⟨⟨(R u14 Z262 14),(R Z4014 u62 62),(R u14 Z262 14),(R u14 Z262 14)⟩,Z1197,Z2019,(R u121 Z3150 121)⟩,⟨⟨(R u76 Z541 76),Z4086,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1470,Z2276,Z3460⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4162 u60 60),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R Z1657 u92 92),(R Z2593 u122 122),Z3707⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3964 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R Z1075 u69 69) 85),(R Z1869 u108 108),(R Z2856 u127 127)⟩,⟨⟨(R (R Z350 u69 69) u79 79),(R Z4032 u62 62),(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1225,Z2048,(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z4106,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,Z1527,(R u14 Z2344 14),Z3517⟩,⟨Z924,Z1727,Z2674,Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3981,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1110 85),(R u37 Z1911 37),Z2902⟩,⟨⟨(R u65 Z440 65),Z4051,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1277 121),(R u57 Z2076 57),Z3317⟩,⟨⟨(R u14 Z690 14),Z4124,(R u14 Z690 14),(R u14 Z690 14)⟩,(R u63 Z1563 63),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3577⟩,⟨Z954,Z1758,Z2690,Z3791⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3997,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1166 85),(R u37 Z1974 37),(R u121 Z2941 121)⟩,⟨⟨Z495,Z4069,Z495,Z495⟩,(R (R Z1340 u92 92) u122 122),Z2161,Z3351⟩,⟨⟨(R u14 Z791 14),Z4142,(R u14 Z791 14),(R u14 Z791 14)⟩,(R (R Z1629 u28 28) u64 64),Z2488,Z3644⟩,⟨Z984,Z1796,(R u101 (R u85 Z2745 85) 101),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3905,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1037 u92 92),(R (R Z1842 u44 44) u52 52),Z2812⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z4020,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1202,Z2025,Z3194⟩,⟨⟨(R u76 Z548 76),Z4090,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u85 Z1482 85),(R u101 Z2310 101),Z3488⟩,⟨Z895,(R u37 (R u1 Z1672 1) 37),(R (R Z2615 u52 52) u59 59),Z3713⟩⟩,⟨⟨⟨Z87,(R Z3968 u79 79),Z87,Z87⟩,(R u21 Z1080 21),(R u101 Z1890 101),Z2863⟩,⟨⟨Z378,Z4037,Z378,Z378⟩,Z1231,Z2052,Z3302⟩,⟨⟨(R u14 Z622 14),Z4110,(R u14 Z622 14),(R u14 Z622 14)⟩,Z1539,Z2361,Z3525⟩,⟨Z928,Z1732,Z2678,Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3985,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,(R u101 Z1933 101),Z2909⟩,⟨⟨(R u65 Z447 65),Z4055,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1305,(R u121 Z2096 121),Z3322⟩,⟨⟨Z730,Z4128,Z730,Z730⟩,(R u63 Z1572 63),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3591⟩,⟨Z962,Z1763,Z2694,Z3817⟩⟩,⟨⟨⟨Z177,Z4001,Z177,Z177⟩,(R u85 Z1170 85),(R u101 Z1987 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z505,Z4073,Z505,Z505⟩,(R (R Z1364 u28 28) u59 59),(R Z2168 u122 122),Z3385⟩,⟨⟨(R u76 Z820 76),(R Z4146 u62 62),(R u76 Z820 76),(R u76 Z820 76)⟩,Z1635,Z2541,Z3652⟩,⟨Z992,Z1800,Z2766,Z3866⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
