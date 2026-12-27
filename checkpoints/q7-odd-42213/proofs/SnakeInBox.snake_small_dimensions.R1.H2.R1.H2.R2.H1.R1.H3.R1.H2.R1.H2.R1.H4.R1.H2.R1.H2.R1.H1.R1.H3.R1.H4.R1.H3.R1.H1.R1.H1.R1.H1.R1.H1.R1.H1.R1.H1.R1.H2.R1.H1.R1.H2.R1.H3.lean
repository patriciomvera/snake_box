import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2749861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (lf 88253503491431971867082756) (lf 1613893) (lf 1925227)) (node (node (lf 40134926082057) (lf 11274616862) (lf 40134926082057) (lf 40134926082057)) (lf 828759099802157192) (lf 114362699792520) (lf 17181909176)) (node (node (lf 29139004465171) (lf 125356405981236) (lf 29139004465171) (lf 29139004465171)) (lf 3959857203) (lf 15101206673) (lf 3424537)) (node (node (lf 1261021641035644936) (lf 16644833376) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4228358203) (lf 69825498701903) (lf 3375433))) (node (node (node (lf 1409359877) (lf 100065222246416) (lf 1409359877) (lf 1409359877)) (lf 8412526037914533249156) (lf 117111478853765) (lf 15906480301)) (node (node (lf 110512261243017) (lf 11275624488) (lf 110512261243017) (lf 110512261243017)) (lf 7315267629) (lf 630853) (lf 1720444884832075870)) (node (node (lf 99516339626131) (lf 16644489270) (lf 99516339626131) (lf 99516339626131)) (lf 1387141674136010772) (lf 5704818709) (lf 3211559)) (node (lf 10404368998033204142098) (lf 499765) (lf 140202833862863) (lf 3490133))) (node (node (node (lf 7231862348606289805445) (lf 10201096216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100616656707719) (lf 56630687948871) (lf 9372022478413690945710)) (node (node (lf 43432789811215) (lf 15033720928) (lf 43432789811215) (lf 43432789811215)) (lf 4228259887) (lf 7449731143) (lf 141304358969569)) (node (node (lf 17044108140563) (lf 1597547) (lf 17044108140563) (lf 17044108140563)) (lf 30239992635415) (lf 122060220809366) (lf 3178801)) (node (lf 846764701413228692) (lf 4228309023) (lf 140752589553824) (lf 3514795))) (node (node (node (lf 11208417415) (lf 98966515908636) (lf 11208417415) (lf 11208417415)) (lf 1333091880732508196) (lf 8486430125394151096454) (lf 1007667)) (node (node (lf 1543675923) (lf 116559507521576) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 53331750395977) (lf 3490053)) (node (node (lf 84022336846697872777953286) (lf 126458065109076) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 828762948696850582) (lf 745501) (lf 3391803)) (node (lf 319523) (lf 139650796011694) (lf 125909249589412) (lf 3211631)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359103) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413531813) (lf 55531042054213) (lf 1007723)) (node (node (lf 92919001325703) (lf 1597470) (lf 92919001325703) (lf 92919001325703)) (lf 10994736881380318609442) (lf 12175328519692063703106) (lf 1007675)) (node (node (lf 46731190542357) (lf 16644472884) (lf 46731190542357) (lf 46731190542357)) (lf 12282405043) (lf 5704933395) (lf 3162395)) (node (node (lf 153933305774088) (lf 15772450916) (lf 153933305774088) (lf 153933305774088)) (lf 16845873339) (lf 52232909938719) (lf 3490121))) (node (node (node (lf 4630618117) (lf 117657408552976) (lf 4630618117) (lf 4630618117)) (lf 56628003282983) (lf 125907840311429) (lf 69826438291535)) (node (node (lf 7379454317793767399556) (lf 12215148598) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 7315234829) (lf 15906513101) (lf 14093884496544365527102)) (node (node (lf 99516339658901) (lf 14227767363) (lf 99516339658901) (lf 99516339658901)) (lf 103915996995749) (lf 14295908500) (lf 3408169)) (node (lf 120407060603027) (lf 4094074925) (lf 1008928926708973774) (lf 3424599))) (node (node (node (lf 2617319431) (lf 117657945423896) (lf 2617319431) (lf 2617319431)) (lf 127005875364007) (lf 98531217821735768159698950) (lf 17248936113)) (node (node (lf 113261375774854) (lf 15436374118) (lf 113261375774854) (lf 113261375774854)) (lf 7449468967) (lf 14966989007) (lf 3162371)) (node (node (lf 30238650343447) (lf 17047249022) (lf 30238650343447) (lf 30238650343447)) (lf 1396149973036711958) (lf 778331) (lf 3391797)) (node (lf 52228882882575) (lf 8523341855) (lf 8634112179769926238370) (lf 3424613))) (node (node (node (lf 1122313) (lf 109961632350236) (lf 1122313) (lf 1122313)) (lf 97318121824421) (lf 1477224663142154308) (lf 1666398938913718322)) (node (node (lf 10134659219) (lf 126455112319016) (lf 10134659219) (lf 10134659219)) (lf 3288702993) (lf 123709085573321) (lf 3178761)) (node (node (lf 118207768879239) (lf 139652204838996) (lf 118207768879239) (lf 118207768879239)) (lf 101717107974297) (lf 794653) (lf 3408193)) (node (lf 1368227) (lf 175926021685296) (lf 61029808136231) (lf 3342703)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (lf 125906229469349) (lf 55531042021381) (lf 2056427)) (node (node (lf 92918464454789) (lf 15033171998) (lf 92918464454789) (lf 92918464454789)) (lf 1925293) (lf 1925325) (lf 17114816731)) (node (node (lf 29139004465157) (lf 109963377180726) (lf 29139004465157) (lf 29139004465157)) (lf 12282388627) (lf 14430150867) (lf 3359007)) (node (node (lf 720660063086346376) (lf 15772467302) (lf 720660063086346376) (lf 720660063086346376)) (lf 9224227824150620029082) (lf 69825364418591) (lf 3244363))) (node (node (node (lf 78582687194285503361908741) (lf 139647641436176) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56628540203047) (lf 8412670170696942895236) (lf 13503584176538449985582)) (node (node (lf 112710479126669) (lf 1597603) (lf 112710479126669) (lf 112710479126669)) (lf 12684992677) (lf 15906480269) (lf 141304358887647)) (node (node (lf 117110136316053) (lf 15033172035) (lf 117110136316053) (lf 117110136316053)) (lf 103915996881045) (lf 1761367) (lf 3522857)) (node (lf 1286173) (lf 103916332548252) (lf 6510338129) (lf 3178845))) (node (node (node (lf 2617434119) (lf 10201423896) (lf 2617434119) (lf 2617434119)) (lf 8486322021408760414342) (lf 127008023060679) (lf 140753462198480)) (node (node (lf 79724190736521) (lf 2031779) (lf 79724190736521) (lf 79724190736521)) (lf 12819243183) (lf 13893165199) (lf 3252619)) (node (node (lf 47832447000599) (lf 125357748158536) (lf 47832447000599) (lf 47832447000599)) (lf 101717107957927) (lf 16846151899) (lf 3522869)) (node (lf 10551960982613777367054) (lf 69823216672799) (lf 1603340847750594628) (lf 3359079))) (node (node (node (lf 40134925950983) (lf 125354795368476) (lf 40134925950983) (lf 40134925950983)) (lf 101716168335497) (lf 1477224663142137864) (lf 1859795)) (node (node (lf 10403111059) (lf 139649252048936) (lf 10403111059) (lf 10403111059)) (lf 11879702673) (lf 14027432137) (lf 3358995)) (node (node (lf 819738705199775878) (lf 14362173526) (lf 819738705199775878) (lf 819738705199775878)) (lf 136901614297241) (lf 12839366270349736509468) (lf 3522881)) (node (lf 29140078370853) (lf 565315) (lf 13208364209366475784230) (lf 3539315)))) (node (node (node (node (lf 1335443) (lf 9663963152) (lf 1335443) (lf 1335443)) (lf 125905692565637) (lf 117111747322053) (lf 7315497005)) (node (node (lf 110512261111941) (lf 1925150) (lf 110512261111941) (lf 110512261111941)) (lf 1053944579064430754) (lf 1053962173398220994) (lf 1007725)) (node (node (lf 83418980840616371454885892) (lf 125356540198966) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1387141674136125476) (lf 14430134419) (lf 3178789)) (node (node (lf 828750302635262088) (lf 2031851) (lf 828750302635262088) (lf 828750302635262088)) (lf 499771) (lf 123710025195735) (lf 3211601))) (node (node (node (lf 13221601413) (lf 10939990040) (lf 13221601413) (lf 13221601413)) (lf 88859811120685952352403462) (lf 56630151028807) (lf 17114718415)) (node (node (lf 918820095555379332) (lf 14228414548) (lf 918820095555379332) (lf 918820095555379332)) (lf 15906218125) (lf 6376005711) (lf 1153061709118423230)) (node (node (lf 117110136283269) (lf 15435874371) (lf 117110136283269) (lf 117110136283269)) (lf 846776247694688404) (lf 1540278906820018198) (lf 3260715)) (node (lf 103914654638235) (lf 4228341815) (lf 123709957996704) (lf 3375457))) (node (node (node (lf 10134560903) (lf 10469228572) (lf 10134560903) (lf 10134560903)) (lf 22542605918217) (lf 118211393151111) (lf 140753461969072)) (node (node (lf 7674638256168252850316) (lf 100066832859176) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040452263) (lf 1712209) (lf 3350935)) (node (node (lf 30238650327047) (lf 139651399532616) (lf 30238650327047) (lf 30238650327047)) (lf 105015642841255) (lf 1126021967331868826) (lf 3473719)) (node (lf 123705863905425) (lf 140200551833775) (lf 1603340847750348836) (lf 3539303))) (node (node (node (lf 40134925950981) (lf 16644276252) (lf 40134925950981) (lf 40134925950981)) (lf 828759099802173604) (lf 114362699792580) (lf 2097401)) (node (node (lf 1220629) (lf 109963242962996) (lf 1220629) (lf 1220629)) (lf 11879653521) (lf 14027432081) (lf 3326229)) (node (node (lf 963870385950048390) (lf 125359358771296) (lf 963870385950048390) (lf 963870385950048390)) (lf 136901614182553) (lf 53332690034719) (lf 3293509)) (node (lf 55528894308389) (lf 1614019) (lf 130857387704486) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 548869) (lf 548869)) (lf 88255274414894044227608610) (lf 46734412161093) (lf 893035)) (node (node (lf 79791760605864921497911300) (lf 12080021534) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 385069) (lf 114362699776136) (lf 2056315)) (node (node (lf 46732801122323) (lf 126455917625396) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 1728595) (lf 3473689)) (node (node (lf 153933305790484) (lf 139653010145376) (lf 153933305790484) (lf 153933305790484)) (lf 94905178124558541550665754) (lf 53332689936415) (lf 3408201))) (node (node (node (lf 2483101701) (lf 13087408144) (lf 2483101701) (lf 2483101701)) (lf 8412526040113556504708) (lf 125907571875973) (lf 130307497500845)) (node (node (lf 6198790635083801870468) (lf 12080021539) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4094009381) (lf 7315497029) (lf 1720444884832075838)) (node (node (lf 117108525670547) (lf 139650191573046) (lf 117108525670547) (lf 117108525670547)) (lf 103916265447603) (lf 1531270608053633044) (lf 3227943)) (node (lf 10404369013426501156891) (lf 4094009373) (lf 140202699612375) (lf 3539285))) (node (node (node (lf 1105927) (lf 13087473688) (lf 1105927) (lf 1105927)) (lf 127005875314855) (lf 47834057990151) (lf 17248936173)) (node (node (lf 9961593105863934074886) (lf 15301640227) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3288719375) (lf 7449862223) (lf 17249067233)) (node (node (lf 30238247673875) (lf 2031683) (lf 30238247673875) (lf 30238247673875)) (lf 34638307581975) (lf 118211594469526) (lf 3211569)) (node (lf 846763051944411276) (lf 8523341879) (lf 1859683) (lf 3539297))) (node (node (node (lf 13355901063) (lf 100066027552796) (lf 13355901063) (lf 13355901063)) (lf 1333088032240467976) (lf 8486466157489704943750) (lf 811091)) (node (node (lf 1812111379) (lf 117659019165736) (lf 1812111379) (lf 1812111379)) (lf 3288719401) (lf 53331750363153) (lf 3514795)) (node (node (lf 100615582834835) (lf 14227955796) (lf 100615582834835) (lf 100615582834835)) (lf 855785096552431766) (lf 794709) (lf 3277119)) (node (lf 417827) (lf 175926021685296) (lf 1062975421309026468) (lf 3244399)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (lf 95119098552453) (lf 46734143692805) (lf 1941739)) (node (node (lf 110511187370119) (lf 13422362654) (lf 110511187370119) (lf 110511187370119)) (lf 1433773) (lf 1695949) (lf 8523833435)) (node (node (lf 29138736029701) (lf 139650057355316) (lf 29138736029701) (lf 29138736029701)) (lf 12550840499) (lf 6107619411) (lf 3244315)) (node (node (lf 101715631349909) (lf 16644866148) (lf 101715631349909) (lf 101715631349909)) (lf 16845889723) (lf 69825364451359) (lf 3539273))) (node (node (node (lf 2483200005) (lf 123154966773776) (lf 2483200005) (lf 2483200005)) (lf 30239321546759) (lf 125908377182341) (lf 69826438291503)) (node (node (lf 9887797121271134814221) (lf 548899) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 11879686309) (lf 14027432077) (lf 141304358985967)) (node (node (lf 117108525703317) (lf 14228676692) (lf 117108525703317) (lf 117108525703317)) (lf 103916265447589) (lf 117112082825364) (lf 3424553)) (node (lf 120409073885339) (lf 4094074909) (lf 1144037465621479630) (lf 3473751))) (node (node (node (lf 4764803079) (lf 123155503644696) (lf 4764803079) (lf 4764803079)) (lf 127005875298439) (lf 118211393167559) (lf 17248919761)) (node (node (lf 1187857) (lf 1335403) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 16040730831) (lf 3187075)) (node (node (lf 47830836387863) (lf 116561655005256) (lf 47830836387863) (lf 47830836387863)) (lf 1396146124410372118) (lf 6376087635) (lf 3424565)) (node (lf 10551960965571011592206) (lf 34638576148511) (lf 1876069) (lf 3457381))) (node (node (node (lf 13745036271623) (lf 116558702215196) (lf 13745036271623) (lf 13745036271623)) (lf 101716168335525) (lf 12101424440460528091144) (lf 2056419)) (node (node (lf 10403094675) (lf 11275165736) (lf 10403094675) (lf 10403094675)) (lf 3288670225) (lf 14027448521) (lf 3293453)) (node (node (lf 118209782161559) (lf 123159664394326) (lf 118209782161559) (lf 118209782161559)) (lf 136901614297269) (lf 696397) (lf 3440961)) (node (lf 1466531) (lf 21475344432) (lf 1612349146651181126) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (lf 125905424130181) (lf 97926090784102505085681668) (lf 1941613)) (node (node (lf 110510650499205) (lf 15301640222) (lf 110510650499205) (lf 110510650499205)) (lf 1532079) (lf 1794255) (lf 17114816699)) (node (node (lf 46732801122309) (lf 116560447045686) (lf 46732801122309) (lf 46732801122309)) (lf 12550824083) (lf 14698586323) (lf 3440927)) (node (node (lf 828750302635278484) (lf 16644882534) (lf 828750302635278484) (lf 828750302635278484)) (lf 1548349) (lf 69825364353055) (lf 3293515))) (node (node (node (lf 10000343173) (lf 85772107743256) (lf 10000343173) (lf 10000343173)) (lf 56628540137479) (lf 8412670172895966150788) (lf 17114718439)) (node (node (lf 112710479093893) (lf 13422362659) (lf 112710479093893) (lf 112710479093893)) (lf 11611185293) (lf 1062963875027648652) (lf 140203773386943)) (node (node (lf 99516339626117) (lf 15033983072) (lf 99516339626117) (lf 99516339626117)) (lf 846777897163571364) (lf 52232641470487) (lf 3162411)) (node (lf 1946378261) (lf 103916332482716) (lf 193520556818512) (lf 3342685))) (node (node (node (lf 4764917767) (lf 15771828248) (lf 4764917767) (lf 4764917767)) (lf 8486322024707295297670) (lf 118210990497927) (lf 140753462198448)) (node (node (lf 97317584773257) (lf 17046683683) (lf 97317584773257) (lf 97317584773257)) (lf 16040468655) (lf 16040845519) (lf 3260675)) (node (node (lf 30238650327059) (lf 126457259802696) (lf 30238650327059) (lf 30238650327059)) (lf 105015777091751) (lf 14967070875) (lf 3359031)) (node (lf 88521223381137) (lf 69823216607263) (lf 1603340847750594596) (lf 3424615))) (node (node (node (lf 13745036271621) (lf 126454307012636) (lf 13745036271621) (lf 13745036271621)) (lf 101716705222821) (lf 114912455614661) (lf 1859763)) (node (node (lf 14161207443) (lf 100067638165556) (lf 14161207443) (lf 14161207443)) (lf 97318390276241) (lf 114912724066449) (lf 3178773)) (node (node (lf 963853893275631750) (lf 15772336214) (lf 963853893275631750) (lf 963853893275631750)) (lf 101716973658265) (lf 1826911) (lf 3547567)) (node (lf 24741763391493) (lf 581699) (lf 127008828350631) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 10939924496) (lf 1597587) (lf 1597587)) (lf 125906229436549) (lf 125907840344261) (lf 13429720636300764741676)) (node (node (lf 92919001391241) (lf 2031646) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 1679437) (lf 892989)) (node (node (lf 86321931657363) (lf 126456051843126) (lf 86321931657363) (lf 86321931657363)) (lf 1387141674136125460) (lf 14698569875) (lf 3227941)) (node (node (lf 1269787) (lf 17046683755) (lf 1269787) (lf 1269787)) (lf 4094124085) (lf 140202833862875) (lf 3375445))) (node (node (node (lf 11074183301) (lf 92369177608216) (lf 11074183301) (lf 11074183301)) (lf 100617059377319) (lf 56630687899719) (lf 17114718383)) (node (node (lf 918828892453707908) (lf 14362001443) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707709976289488437388) (lf 7449747535) (lf 1153061708313116862)) (node (node (lf 6641530511650192507012) (lf 15436636262) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 846777897163456660) (lf 1540282755446259734) (lf 3309867)) (node (lf 103914386186381) (lf 4228341791) (lf 140752589668512) (lf 3408225))) (node (node (node (lf 11208302727) (lf 10469269532) (lf 11208302727) (lf 11208302727)) (lf 26940786663433) (lf 127007486173319) (lf 140753327751344)) (node (node (lf 7674638256168252850312) (lf 11274838056) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040583343) (lf 53331750412361) (lf 3416479)) (node (node (lf 47830836371463) (lf 117661971955796) (lf 47830836371463) (lf 47830836371463)) (lf 105015642742935) (lf 6510305365) (lf 3506487)) (node (lf 88521156264080) (lf 105015844192430) (lf 130307497435301) (lf 3178861))) (node (node (node (lf 22541666230281) (lf 139648446742556) (lf 22541666230281) (lf 22541666230281)) (lf 792726454291169416) (lf 936859236700815496) (lf 17181909176)) (node (node (lf 15944596496403) (lf 116560312827956) (lf 15944596496403) (lf 15944596496403)) (lf 797232803100295312) (lf 15101206729) (lf 3211543)) (node (node (lf 1253401) (lf 126458870415456) (lf 1253401) (lf 1253401)) (lf 833265998702641304) (lf 53332690001999) (lf 3342661)) (node (lf 55528088969221) (lf 1630403) (lf 127008761233574) (lf 3375485))))) (node (node (node (node (node (lf 155655) (lf 3506557) (lf 155655) (lf 155655)) (lf 88255274378863047984037892) (lf 55530505183301) (lf 909419)) (node (node (lf 84122371432583) (lf 12214255646) (lf 84122371432583) (lf 84122371432583)) (lf 483373) (lf 647235) (lf 1040507)) (node (node (lf 15944596496389) (lf 12080472116) (lf 15944596496389) (lf 15944596496389)) (lf 3959873587) (lf 5839167571) (lf 3490073)) (node (node (lf 1261021641035644936) (lf 126459138850916) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12819341499) (lf 69825498701855) (lf 3424585))) (node (node (node (lf 4630585349) (lf 109960827043856) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 125908377247941) (lf 1067481769849749676)) (node (node (lf 7379454317793297612932) (lf 12080930868) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7315234853) (lf 893005) (lf 1720444884831944766)) (node (node (lf 117110136283283) (lf 13422362691) (lf 117110136283283) (lf 117110136283283)) (lf 101716973740197) (lf 117112149942421) (lf 3309863)) (node (lf 10404369013426366930962) (lf 499757) (lf 140202699579599) (lf 3359063))) (node (node (node (lf 1006706695) (lf 109961363914776) (lf 1006706695) (lf 1006706695)) (lf 127004935774343) (lf 56630687883271) (lf 16040960209)) (node (node (lf 96216999387271) (lf 15302156388) (lf 96216999387271) (lf 96216999387271)) (lf 7449485359) (lf 7449731087) (lf 17249018081)) (node (node (lf 47830433718291) (lf 2031811) (lf 47830433718291) (lf 47830433718291)) (lf 11437260579116744491030) (lf 122060220711062) (lf 3326257)) (node (lf 846764701413179532) (lf 4228243487) (lf 6913040483) (lf 3375461))) (node (node (node (lf 13356032135) (lf 10469531676) (lf 13356032135) (lf 13356032135)) (lf 1333091880732508168) (lf 1646665) (lf 811059)) (node (node (lf 1812127763) (lf 123156577386536) (lf 1812127763) (lf 1812127763)) (lf 3288719377) (lf 12396576851988690042896) (lf 3547567)) (node (node (lf 118207768879251) (lf 15772319828) (lf 118207768879251) (lf 118207768879251)) (lf 855784546461073558) (lf 794701) (lf 3350935)) (node (lf 811043) (lf 175926021685296) (lf 129757741613220) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (lf 125905692598437) (lf 55530236715013) (lf 1958123)) (node (node (lf 110512261111943) (lf 14227767326) (lf 110512261111943) (lf 110512261111943)) (lf 1417379) (lf 1679555) (lf 8523833403)) (node (node (lf 46730922074117) (lf 12214362166) (lf 46730922074117) (lf 46730922074117)) (lf 12148170899) (lf 5839151123) (lf 3293467)) (node (node (lf 101715094446217) (lf 139653278580836) (lf 101715094446217) (lf 101715094446217)) (lf 12550824091) (lf 69825364418639) (lf 3162443))) (node (node (node (lf 4630683653) (lf 126453501706256) (lf 4630683653) (lf 4630683653)) (lf 56628540153895) (lf 7822338331541218279556) (lf 69826438094895)) (node (node (lf 86321394720901) (lf 1597475) (lf 86321394720901) (lf 86321394720901)) (lf 12685025453) (lf 15906480325) (lf 141304358985951)) (node (node (lf 99516071190661) (lf 14362001475) (lf 99516071190661) (lf 99516071190661)) (lf 103916265447573) (lf 117112082825364) (lf 3457321)) (node (lf 102265051635858) (lf 103916399665309) (lf 1144036915530088654) (lf 3490135))) (node (node (node (lf 1543626759) (lf 125354526933016) (lf 1543626759) (lf 1543626759)) (lf 6715398561535624495238) (lf 127007486189767) (lf 17248919729)) (node (node (lf 44533509398537) (lf 1925283) (lf 44533509398537) (lf 44533509398537)) (lf 91277957943850287122137102) (lf 14966972615) (lf 3195139)) (node (node (lf 30238247673863) (lf 117661166649416) (lf 30238247673863) (lf 30238247673863)) (lf 1396149973036613654) (lf 6376087579) (lf 3473717)) (node (lf 10551960982613777399830) (lf 69823216705591) (lf 55531981545509) (lf 3506533))) (node (node (node (lf 22541666164743) (lf 117658213859356) (lf 22541666164743) (lf 22541666164743)) (lf 92919941079177) (lf 1477220814650114056) (lf 2056403)) (node (node (lf 12013707411) (lf 15771959336) (lf 12013707411) (lf 12013707411)) (lf 11215841098488869093392) (lf 15101206735) (lf 3293455)) (node (node (lf 118209782145171) (lf 125358687682646) (lf 118209782145171) (lf 118209782145171)) (lf 101717107875993) (lf 696349) (lf 3473729)) (node (lf 1859747) (lf 21475328048) (lf 1612349146651181094) (lf 3359091)))) (node (node (node (node (lf 1335431) (lf 85771570872336) (lf 1335431) (lf 1335431)) (lf 99517413499013) (lf 97926681079912863791333380) (lf 7315693645)) (node (node (lf 92919001325701) (lf 15435874334) (lf 92919001325701) (lf 92919001325701)) (lf 1925295) (lf 1925327) (lf 16846119099)) (node (node (lf 83417800140907063963435012) (lf 117659958689846) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1482805) (lf 14295916691) (lf 3490079)) (node (node (lf 828746454143238280) (lf 139653412798566) (lf 828746454143238280) (lf 828746454143238280)) (lf 4094124085) (lf 105784551419033653416149022) (lf 3342667))) (node (node (node (lf 13221568645) (lf 10200793112) (lf 13221568645) (lf 13221568645)) (lf 88858040197222780681601030) (lf 1630279) (lf 16040911055)) (node (node (lf 112711552966797) (lf 13423108168) (lf 112711552966797) (lf 112711552966797)) (lf 15906218149) (lf 1695823) (lf 1153061709118554334)) (node (node (lf 117108525670533) (lf 15301640259) (lf 117108525670533) (lf 117108525670533)) (lf 846777897163571348) (lf 1540282755446358086) (lf 3195179)) (node (lf 4093878293) (lf 103915929829532) (lf 141302345490593) (lf 3211615))) (node (node (node (lf 4765048839) (lf 16644243480) (lf 4765048839) (lf 4765048839)) (lf 1384489) (lf 127007083520135) (lf 130857723101360)) (node (node (lf 6493974569610265067656) (lf 17046986878) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226791) (lf 16040714383) (lf 3293443)) (node (node (lf 47830836371475) (lf 13422649416) (lf 47830836371475) (lf 47830836371475)) (lf 105015777091735) (lf 14698569883) (lf 3408183)) (node (lf 123705863938201) (lf 96114251522628260181950494) (lf 1603336999258325028) (lf 3457383))) (node (node (node (lf 22541666164741) (lf 10469859356) (lf 22541666164741) (lf 22541666164741)) (lf 101716168319113) (lf 110514274869385) (lf 1728691)) (node (node (lf 14161240211) (lf 12080144436) (lf 14161240211) (lf 14161240211)) (lf 11879686313) (lf 15101206733) (lf 3277077)) (node (node (lf 963870386017198226) (lf 16644751446) (lf 963870386017198226) (lf 963870386017198226)) (lf 136901614280873) (lf 53332690034775) (lf 3178821)) (node (lf 55528357437477) (lf 680003) (lf 131407143297191) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 92368640737296) (lf 873787397950718084) (lf 873787397950718084)) (lf 6641602578041397330052) (lf 112713432342661) (lf 15906676941)) (node (node (lf 110511187435657) (lf 17046683678) (lf 110511187435657) (lf 110511187435657)) (lf 3288703013) (lf 5436448837) (lf 208915397443644)) (node (node (lf 99516071190675) (lf 12214689846) (lf 99516071190675) (lf 99516071190675)) (lf 1387137825643986964) (lf 8043744303020015894674) (lf 3309861)) (node (node (lf 32437673631771) (lf 17047576702) (lf 32437673631771) (lf 32437673631771)) (lf 4094074925) (lf 123710025162959) (lf 3391829))) (node (node (node (lf 13221666949) (lf 98966247473176) (lf 13221666949) (lf 13221666949)) (lf 96218610196615) (lf 47833655336967) (lf 140203773452495)) (node (node (lf 1171471) (lf 14362632278) (lf 1171471) (lf 1171471)) (lf 1433647) (lf 5436465167) (lf 1148555359906676926)) (node (node (lf 7822230220957683957892) (lf 876611) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1499191) (lf 122609976533143) (lf 3326251)) (node (lf 88521223348365) (lf 8523341883) (lf 1153045214564843680) (lf 3440993))) (node (node (node (lf 13355786375) (lf 10940022812) (lf 13355786375) (lf 13355786375)) (lf 26940786647049) (lf 127008023044231) (lf 1007715)) (node (node (lf 7674638256168252833928) (lf 13087604776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452239) (lf 44535523123217) (lf 3449251)) (node (node (lf 47832447049751) (lf 123159530176596) (lf 47832447049751) (lf 47832447049751)) (lf 855785096552530086) (lf 794715) (lf 3522871)) (node (lf 1335331) (lf 139650796044470) (lf 129757741859012) (lf 3309933))) (node (node (node (lf 40133852274697) (lf 286750) (lf 40133852274697) (lf 40133852274697)) (lf 828755251310133384) (lf 936859236700815496) (lf 17181909176)) (node (node (lf 29138736029715) (lf 117659824472116) (lf 29138736029715) (lf 29138736029715)) (lf 1466419) (lf 123709085524113) (lf 3375385)) (node (node (lf 13745439023113) (lf 15033262176) (lf 13745439023113) (lf 13745439023113)) (lf 1116994424628641944) (lf 69825498701911) (lf 3227975)) (node (lf 55528894341157) (lf 1728707) (lf 130857387475110) (lf 3391869))))) (node (node (node (node (node (lf 548883) (lf 3539325) (lf 548883) (lf 548883)) (lf 88255274414894044026257412) (lf 42336097181701) (lf 876643)) (node (node (lf 110510650499207) (lf 548894) (lf 110510650499207) (lf 110510650499207)) (lf 876591) (lf 745551) (lf 1007707)) (node (node (lf 29139004497941) (lf 15772057652) (lf 29139004497941) (lf 29139004497941)) (lf 3691405331) (lf 6107603027) (lf 3522841)) (node (node (lf 153933305790472) (lf 15301697636) (lf 153933305790472) (lf 153933305790472)) (lf 12685107355) (lf 69825364451415) (lf 3457353))) (node (node (node (lf 1409392645) (lf 116557896908816) (lf 1409392645) (lf 1409392645)) (lf 30239724216359) (lf 117111747289221) (lf 1957999)) (node (node (lf 7379454317793767399558) (lf 12214255651) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 7315365933) (lf 14027432133) (lf 1720444884026638398)) (node (node (lf 86321931657349) (lf 13423370312) (lf 86321931657349) (lf 86321931657349)) (lf 101716973740181) (lf 14295908548) (lf 3375401)) (node (lf 102814874558611) (lf 499741) (lf 9371954918371161194702) (lf 3408215))) (node (node (node (lf 1543577607) (lf 116558433779736) (lf 1543577607) (lf 1543577607)) (lf 100617059360903) (lf 98531217785703672605851654) (lf 17248936145)) (node (node (lf 113811198713999) (lf 15435874339) (lf 113811198713999) (lf 113811198713999)) (lf 3154436111) (lf 14027448519) (lf 141304291852512)) (node (node (lf 17044108140551) (lf 17046683715) (lf 17044108140551) (lf 17044108140551)) (lf 1396149973036711974) (lf 999917328870719638) (lf 3375413)) (node (lf 52231030431771) (lf 8523341871) (lf 15504023779) (lf 3391845))) (node (node (node (lf 7305658333200028598407) (lf 13087506460) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1333091880732491784) (lf 40136939708425) (lf 679987)) (node (node (lf 82814444134824463330082835) (lf 125355600674856) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3288703017) (lf 12396644407632502292496) (lf 3383707)) (node (node (lf 100615582834823) (lf 16644735060) (lf 100615582834823) (lf 100615582834823)) (lf 101717107974313) (lf 6510190621) (lf 3375425)) (node (lf 1351843) (lf 21475344444) (lf 1892455) (lf 3309935)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (lf 99517145063557) (lf 55531042086981) (lf 1925347)) (node (node (lf 84122371432581) (lf 14362001438) (lf 84122371432581) (lf 84122371432581)) (lf 1532077) (lf 1794253) (lf 8255135803)) (node (node (lf 46732801155093) (lf 13087719478) (lf 46732801155093) (lf 46732801155093)) (lf 12550856883) (lf 6107586579) (lf 3326235)) (node (node (lf 6789122479188201341064) (lf 15435915366) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16845856923) (lf 52232641437727) (lf 3195211))) (node (node (node (lf 4630814725) (lf 16644177936) (lf 4630814725) (lf 4630814725)) (lf 56627600613383) (lf 8412634141899923931268) (lf 13503516619794991923246)) (node (node (lf 95118293082253) (lf 1335363) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 13758931085) (lf 141304358985919)) (node (node (lf 117108257235077) (lf 14362894422) (lf 117108257235077) (lf 117108257235077)) (lf 101716973625493) (lf 14295793812) (lf 3506473)) (node (lf 119859250946194) (lf 103915996946589) (lf 1843297) (lf 3539287))) (node (node (node (lf 2617368583) (lf 126454038577176) (lf 2617368583) (lf 2617368583)) (lf 8486285992611741450374) (lf 113812943986823) (lf 17248690353)) (node (node (lf 10035389073414974177288) (lf 2031651) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 11879702695) (lf 16040714439) (lf 3227907)) (node (node (lf 47830433718279) (lf 123158724870216) (lf 47830433718279) (lf 47830433718279)) (lf 11437260579116744491030) (lf 14967070931) (lf 3506485)) (node (lf 10551960982613777399822) (lf 69823216672815) (lf 59930162274341) (lf 3539301))) (node (node (node (lf 40133852209159) (lf 123155772080156) (lf 40133852209159) (lf 40133852209159)) (lf 101716705222823) (lf 1477224663142154248) (lf 2056371)) (node (node (lf 14161191059) (lf 16644374568) (lf 14161191059) (lf 14161191059)) (lf 11879702697) (lf 123709085556937) (lf 3457297)) (node (node (lf 118209782145159) (lf 126458199326806) (lf 118209782145159) (lf 118209782145159)) (lf 136901614297257) (lf 630813) (lf 3506497)) (node (lf 1351717) (lf 1597507) (lf 1612345298024710182) (lf 3391859)))) (node (node (node (node (lf 1597575) (lf 9663922192) (lf 1597575) (lf 1597575)) (lf 125906229502117) (lf 97926681115943859833552900) (lf 7315693613)) (node (node (lf 110511187370117) (lf 876574) (lf 110511187370117) (lf 110511187370117)) (lf 1532067) (lf 1794243) (lf 1144052309766652090)) (node (node (lf 83418980732527781374738436) (lf 123157516910646) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 29140480991253) (lf 14698602707) (lf 3522847)) (node (node (lf 828750302635278472) (lf 2031723) (lf 828750302635278472) (lf 828750302635278472)) (lf 4094124061) (lf 105785658228184424664121374) (lf 3178833))) (node (node (node (lf 11074117765) (lf 10200834072) (lf 11074117765) (lf 11074117765)) (lf 88859811084653856798556166) (lf 47834058006599) (lf 16040911023)) (node (node (lf 774704907479523460) (lf 14227767331) (lf 774704907479523460) (lf 774704907479523460)) (lf 15906349229) (lf 5436465223) (lf 1153061709118554302)) (node (node (lf 117110136348821) (lf 15302418532) (lf 117110136348821) (lf 117110136348821)) (lf 828761849185206420) (lf 1540282755446358038) (lf 3244331)) (node (lf 88521223397525) (lf 1564735) (lf 140752589668560) (lf 3318163))) (node (node (node (lf 9597689991) (lf 139648178307096) (lf 9597689991) (lf 9597689991)) (lf 26940786663461) (lf 127008023109831) (lf 1153052362329948336)) (node (node (lf 7674638247921714299016) (lf 98967321215016) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11745419407) (lf 8781650092566125265038) (lf 3326211)) (node (node (lf 47832446984211) (lf 16644636744) (lf 47832446984211) (lf 47832446984211)) (lf 101717107859607) (lf 16846119067) (lf 3424567)) (node (lf 123705863938193) (lf 140200551866551) (lf 13134568224772871192612) (lf 3506535))) (node (node (node (lf 40133852209157) (lf 15771861020) (lf 40133852209157) (lf 40133852209157)) (lf 6789194545579406164104) (lf 114912455598217) (lf 137454121795762)) (node (node (lf 7748434236364146507923) (lf 13087703092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879686289) (lf 123709085556881) (lf 3293461)) (node (node (lf 963870386017198214) (lf 139652339056726) (lf 963870386017198214) (lf 963870386017198214)) (lf 136901614280857) (lf 69825498701915) (lf 3227973)) (node (lf 29139809902597) (lf 811075) (lf 130857387704518) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 98965710602256) (lf 1089541) (lf 1089541)) (lf 8412490009117514285188) (lf 125908377215173) (lf 15906676909)) (node (node (lf 110512261177481) (lf 11274616867) (lf 110512261177481) (lf 110512261177481)) (lf 4094042157) (lf 663629) (lf 2089087)) (node (node (lf 117108257235091) (lf 15772074038) (lf 117108257235091) (lf 117108257235091)) (lf 11363464594523139899412) (lf 1744981) (lf 3326245)) (node (node (lf 50029859676187) (lf 17047683198) (lf 50029859676187) (lf 50029859676187)) (lf 4094074909) (lf 140202833862871) (lf 3473749))) (node (node (node (lf 13221798021) (lf 100065759117336) (lf 13221798021) (lf 13221798021)) (lf 127005338443943) (lf 56629748359175) (lf 131407143362735)) (node (node (lf 25840603766799) (lf 15033172003) (lf 25840603766799) (lf 25840603766799)) (lf 3288719399) (lf 6375989319) (lf 17249067257)) (node (node (lf 1237015) (lf 1925187) (lf 1237015) (lf 1237015)) (lf 34638307680295) (lf 122060220809414) (lf 3457327)) (node (lf 720662262378037388) (lf 4228309039) (lf 1153045214564843680) (lf 3490145))) (node (node (node (lf 13355835527) (lf 92369446043676) (lf 13355835527) (lf 13355835527)) (lf 10920688686960707141640) (lf 7896134315035445444742) (lf 1007699)) (node (node (lf 1204243) (lf 109962437656616) (lf 1204243) (lf 1204243)) (lf 8781505959783715618958) (lf 53331750412305) (lf 3457285)) (node (node (lf 47832446984199) (lf 125358553464916) (lf 47832446984199) (lf 47832446984199)) (lf 855785096552530070) (lf 745557) (lf 3359035)) (node (lf 303139) (lf 139650796044462) (lf 129757741858980) (lf 3342701))) (node (node (node (lf 40134926016521) (lf 1335326) (lf 40134926016521) (lf 40134926016521)) (lf 828759099802173576) (lf 110514207752328) (lf 2039992)) (node (node (lf 46730922074131) (lf 123157382692916) (lf 46730922074131) (lf 46730922074131)) (lf 3691421747) (lf 14027399313) (lf 3408153)) (node (node (lf 1261021641035644936) (lf 15772418144) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1116994424494424216) (lf 53332690001951) (lf 3293511)) (node (lf 55528894275589) (lf 1859779) (lf 1071983720075411622) (lf 3416479))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14d24d0c3c107cd 0x15ec29a49a38876 0x1fd43de49a58882 0xebc19d49a78e02) (w 0xd7a4d4c133042a 0x83c19d49ab8612 0x1a1435249ad8266 0x14da4d8c3d1135f)) (q (w 0x197c35249b38a0a 0x1f1e3ff87c6936b 0x1bf437387a50a75 0x15fc4dcc187136f) (w 0x26f62bf853a9377 0x26fe17f810f0635 0x1e924e0c5a50a7d 0x27163c089c39016))) (q (q (w 0x1bf44e3c80b0ea5 0xbfc0c183491393 0x16144d849cb821e 0x273e3ff87fc939b) (w 0x224e8c4af0385 0x17e24e9c06d00ea 0x5440c149d58ce6 0x276633686b493af)) (q (w 0x6b60db80eb0359 0x6fc0e28387035d 0x6fe4e186fc836f 0x1f40c383878a6e) (w 0x1a94330834893b7 0x1b8c407875b13bb 0x277e3d487ad0dba 0x724f0c6670a6d)))) (q (q (q (w 0x149c294803d0246 0x57417f834893c7 0x279e405880893cb 0x277c29b49e98ff6) (w 0x27ae282815d0b22 0x27b62ce844b0a89 0x4e44f7c4210a55 0xe7c083831a93e3)) (q (w 0x26f24fac66713e7 0x17142f549bd8296 0x27e6098852893ef 0x27ee3d2880b0f35) (w 0x1e3a4fec7ff0ed1 0x13ec2db49ff8ff2 0x280e40587b89403 0x148a502c5b31012))) (q (q (w 0x1fb433449fb93f6 0xddc47747ed8dce 0x1fd43a54a0786e6 0x1f543f587aa8e97) (w 0x282e4e387469413 0x1e92506c7ff0f39 0x1b9c3a34a039406 0x284622885fa941f)) (q (w 0x1dbc3dfc7c10f7d 0x28564fe87489427 0x11442a14a1787c6 0x286e32f86a09433) (w 0x149a50ec7ff0f75 0xde44844a1f8832 0x1512503ca0711ae 0xf0c3524a2188a6))))) (q (q (q (q (w 0x289640587669447 0x582513c4fb0901 0x271c3b341618df6 0x28a61f583470df7) (w 0xf8c3b5874b0641 0x2184098886a8e97 0x28b620c852e9457 0x1702517c753068d)) (q (w 0x4c446b4a3189f6 0x4c44b34a3391c2 0x4c44b44a359212 0x1edc3c94a379216) (w 0x28e614484890e76 0x49451dc30d0669 0x28fe092801c947b 0x1cf2520c4530039))) (q (q (w 0x14a239ec2890db2 0x26d429a4a438a22 0x291e33285d4948b 0x23ea524c3b707d5) (w 0x28ae51581290256 0x292e2d98a1307d5 0x293623f84a70901 0x1d22155c2ab0531)) (q (w 0x251400e4a4f8ffe 0x1f043a7494591a2 0xc743d0c7a114a3 0x1fac3cf4a538a46) (w 0x1e7e2ea85230f96 0x295620c81230a5d 0x202252bc3d70531 0x29661f58a25944a)))) (q (q (q (w 0x19ea52dca1507d9 0xfec5204a5d86ea 0x28862cc8a209483 0x1f1452fc80b0fa1) (w 0x298e34586a494c3 0x148a532c67506c1 0x1cec1444a678cce 0x29a626786408e77)) (q (w 0x1562535c4ad0ca1 0x14da536c51b0352 0x222400e4a6f936a 0xad4329488990fe) (w 0x59c0b1801c94e3 0xf9a539c9491246 0x1d4c1a54a758df6 0x1fd44004a778dce))) (q (q (w 0x28fe09c8a3e94f3 0x278c53dc56910d1 0xfec22f894b0a22 0x126253ec06503d2) (w 0x28fc2948513145a 0x106409a852e94ff 0x144c28a8499003a 0x189432a4a8193c6)) (q (w 0x4bc08f801c9507 0x2a1e04e8190950b 0x14a2544c2e107d9 0x1ab434b4a85950a) (w 0x1ab614a82930aa2 0x19da545c5df12bd 0xc9e3568529064e 0xf044d086fb0689)))))) (q (q (q (q (q (w 0x15041d3813f106a 0x14444f183271066 0xc9e19e837b108e 0x23ea1a2c5111509) (w 0x20fa356c84706ee 0x23ca542c83d06d6 0x2a16542837106ee 0xd1a546c5691065)) (q (w 0x1d9c1f34a8f8786 0x2a4e53a83469523 0x27f43fe4a958786 0x2a5e093819893fb) (w 0x1daa54cc6bf12d1 0x223254dc72b0fea 0x107c2f04a9d8782 0x2a8634a8676953f))) (q (q (w 0x1064551c4f10905 0x29fe0f48a7e954b 0xfec2268a811519 0x2a9e429806503d2) (w 0x150401e80e90039 0x14442a885270a52 0xfec33689e29553 0x15a4419806503d2)) (q (w 0x12244ff87e09557 0x15741e38aad8c5e 0x203c4d786a10aca 0x1a1429a87a90dba) (w 0x133435e88570afa 0x1444424845f096a 0xd4c1a886770a06 0x19421a83fb06f6)))) (q (q (q (w 0x278a557c84110a2 0x7a41fd845f0a22 0xdec33f4ab180ca 0x179c12a8aae9567) (w 0x2aac33f85f30bea 0x1eb45224aaf954e 0x1d6c36e86e3101e 0xf0c2be83470eae)) (q (w 0xedc1d08a928dc7 0xbfc37188570d7a 0x2abc41d8243107e 0x2ac422b84cd1092) (w 0x20f42b488331556 0x2a9c2fa8225086a 0x2a9e1d383ec948b 0x1ea2555c6bf0cf1))) (q (q (w 0x2ad64078aaf8fea 0x199c5118ab78a6a 0x1b8e2be86e30cc2 0xbf433b8aa90d2d) (w 0x1b8c4248511064e 0x9341498aab10ae 0xc541ba836b150a 0xfec33f8679148a)) (q (w 0x19411281e9086a 0xc9e28f88530be6 0x1e12522c3c907d5 0x2ae63de87858fea) (w 0x1d5a55dc5b308de 0x2af640787578fea 0x20d255fc6a5068e 0x1fcc3674ac182ba))))) (q (q (q (q (w 0x2b1600487371587 0x1e42563c7f50e55 0x2b0e24480091586 0x1e42564c2ff0631) (w 0x19742e94acb8fe6 0x2b3e1848336959b 0x1e0a568c57d0a69 0x28a23cec79d0ffe)) (q (w 0x1b9c5174a298786 0x2b4e3328346945f 0x175256ac2ff068d 0x1b6436b4ad783f2) (w 0x1b6618680f68daf 0x19da56cc1210039 0x273441a4adb861e 0x2b7e2b1884695bb))) (q (q (w 0x1f043d64327864e 0x28ea571c75b15c3 0x28ee4d6801d0242 0xa62572c1f904c1) (w 0xf0c56a4ae7861e 0x2bae1e18abe95d3 0x894576c3a11529 0xf4455f4aef85fe)) (q (w 0x1d22578c6850b0a 0xe844df4a1d943a 0x2bd61d0831a95e7 0xf9a57bc5050a69) (w 0x2be618d8a15942a 0x194c26386210931 0x194257dc3fb0cb2 0x14ea157c659055e)))) (q (q (q (w 0xabc3124afd95c6 0x9bc1264aff8ca2 0x1a4c14c4b01859e 0x2c164fe869c9607) (w 0x2bb2583c3a107da 0x2b8c1a54aed85fe 0x54417f853b1613 0x52c4dd4b0b8afa)) (q (w 0x220c586c0811377 0x1f043c44b0f91ae 0x11bc588c72f0f13 0x7bc0fc8a8a9627) (w 0x1da436d87490632 0xe8458383ed0c26 0x2c5e07c81c2962b 0x98a383c6e50e0d))) (q (q (w 0x1b3c0044b139626 0x12a43124b198da2 0x62258dc6530cb2 0x1ec0c34b1d8102) (w 0xfc253842c963f 0x2a82590c5df0caa 0xa6424c8b238a2e 0x2c96305861f0c3a)) (q (w 0x11b2590cb210bb9 0x1cf43f44b278102 0x2cae30986549653 0x2b9c1af4b2d89b2) (w 0x2c92597c1e90492 0x7a41248b2f06b2 0xcca1acc60b0c3e 0xe2c33b4b318612))))))) (q (q (q (q (q (q (w 0xa64597830f1667 0x1cc2597c24903d2 0x1b943ae47318dca 0x2cd611f82988ebb) (w 0xa22372c6e50ea1 0xdac5674751958a 0x2cde35f890a958b 0x122259cc7370511)) (q (w 0xeb414c47918f22 0x1afc4ce4b3b875e 0x2cfe35f887a967b 0x6221edc28f07b5) (w 0x1ffc37f4b4180d2 0x1f1c3c14b438e92 0x2d1e3e38728968b 0xc725a4c2b10669))) (q (q (w 0x1fac3c34b4b821e 0x148a5a6c7030f0f 0x1984511479d8f3a 0x1b9c3a98809151e) (w 0x2d462d987b9169f 0xfaa5a9c36b1661 0xdac4d54b558ed6 0x2d660a4834c96af)) (q (w 0x2a3c5adc6610d49 0x2d7e4e4818696bb 0x283437f4b61869a 0x1b2c364800896c7) (w 0x1b2e04082628d93 0x2d6251dc3751475 0x1da41f64b6587a2 0xcd401d8ad896cf)))) (q (q (q (w 0xc241b58b3b16a6 0x2da64e1874695b3 0x1c0c5b5c7eb0e59 0x2dbe0df853896db) (w 0x2dc6282815113ae 0xbfc584cb090a71 0x4fc29d4b7382a2 0x2dde2bf888296eb)) (q (w 0x2c0a5a5c6e51695 0x92456c4b038c22 0x5340c34ad983d2 0x2dee4de889c96f3) (w 0x1dac5bec7f50e01 0x2e061f5818316ff 0x223a5c1c3c10699 0x2c025c2c1510292))) (q (q (w 0x2dec4bb4b0183d2 0x2e1e0a5888496f7 0xb2c31783bd1651 0xc72594c6a10d4a) (w 0x2e2e0c48b899686 0x1b9c3d289bd1109 0x2c4e0fc8b12971b 0x11aa5c7c0f90a51)) (q (w 0xa6c597446b8802 0xfec2268a7e965f 0xdd433f4a7f80ca 0x2e4e2b4885e9723) (w 0x2e5629c86670695 0x17d434b86bf0d75 0xfec22f84cd0926 0x10ac2f04b9780ca))))) (q (q (q (q (w 0x2e6e00e8a831733 0xcac5cb86770a2a 0x7a42f985f50646 0xb3c16a82930516) (w 0xfec22f84c70916 0xc8e032829514fe 0xcdc5cbc30d1735 0x117c263848b147e)) (q (w 0x86c5414b9b87f6 0x14545cec01d1507 0x117c263848b0cee 0xc8c5cd832907f6) (w 0xa2c14a82cf14fe 0x7a403285f50be6 0x2e6e33385388653 0x2e563a987a51729))) (q (q (w 0x19ec19486bf0d2d 0x117c24982930646 0x19414a8a7f07f6 0xca64dd88848647) (w 0xc8c28889e30765 0xa2c03281e907f6 0x28fc52143238526 0x2e7e1fd81e900ca)) (q (w 0xcd419d830d1739 0x2e5e1928b96973b 0x14ac2edc5db0ca9 0x2a0c00e821f0a2a) (w 0x17d45ce8b970672 0x2e440f48a3f0be6 0x122c19182cf0516 0xfec5cf845f098e)))) (q (q (q (w 0xc8e032829514fe 0xfb451fcb7f030d 0x19fa541c08114ff 0xc8c1268b9786d6) (w 0xc8e03281e91722 0x7a411f8b3b1475 0x1d4c5ac888c9477 0x22323a9c3c3044a)) (q (w 0x1b9c37e81870292 0x11444a580810ea6 0x1afc4b486e312b6 0xc9c33c8225086a) (w 0x2b644898a3b11c2 0x1944b2856910d6 0xc8e191856307f6 0x2a623a9c1ef1515))) (q (q (w 0xe8434e4a3b9616 0x2a6608581889517 0x1b7400489d30e02 0x16cc36887bd0d9e) (w 0x2ca414484bb0e6e 0xef41e38b1505ce 0x22dc2f389af0d42 0x25a434289631252)) (q (w 0xb8459646cf8d7e 0x1fec1f685b30d3a 0x1b3a368c7670f72 0x14ec333850d029e) (w 0x1b9c3d288090a6a 0xe84342857d0da2 0x90c47086bf12d2 0x89421a8a3b1226)))))) (q (q (q (q (q (w 0x23ec19385f30bea 0x1b3e2b186790646 0x2c8426c8b1312bd 0x252c21a83fb0caa) (w 0x1cde0fc82628e03 0x257c1ac83511649 0x1ca40c3813f0e6e 0x1a743fe86db0dfe)) (q (w 0x20411281e90c26 0x1afc4b486850742 0x1d4c12f43598492 0x1dac36e872b0e6e) (w 0xd6438082e107da 0x25a41d08aed1226 0x8941fd80810d7e 0x23ec19385f30bea))) (q (q (w 0x252c22b86790646 0x158c367895b08a2 0x1afc576896884bf 0x97c47082431226) (w 0x158c11288fb0cf2 0x15a4431425f8646 0x2bb428889e306b3 0x19411281e907f6)) (q (w 0x2a0422f46cf84be 0x1b7603281e907f6 0x15f41d08b8d0da1 0x1b3c3428aef122a) (w 0x1b3e19385f5086a 0x2ac2380c7f70e11 0x248a384c6dd08a2 0x1d4e367872b8d7e)))) (q (q (q (w 0x2caa3fecb3d0e11 0x1fec1f6869d05c2 0x197c5ca86e70ece 0x1afc4bb8b7302a2) (w 0x10d43fe84c708ae 0x1b3c12f85f5044a 0x1d4e1d083270ea6 0x15a43a986cf167d)) (q (w 0x1c14528831a8d9f 0x280c2d947538306 0x2d340c347fd8a76 0x280e215852e93a7) (w 0x21c40c48b6d0e6d 0x149c42f84250102 0x14a424c80f90ad2 0x19dc3088aa90e12))) (q (q (w 0x144453e867f06a2 0x7a41fd845108ae 0x158c2f98065044a 0xc9c367824304be) (w 0x29463368a1e9477 0x12ec36d87bb0b65 0xc8459486a10e92 0x21c437381f91012)) (q (w 0xa6c07c841f0da2 0xa6429485270afa 0x1264348869510f6 0x216c43a885f14a2) (w 0xfec36e845f10da 0x18441d0806503d2 0x216236dc6830cda 0x21a442f80811376))))) (q (q (q (q (w 0x10d41fd89e310da 0x1134336806503d2 0x90c1248a3b0db6 0x17d4193825f0d9e) (w 0x20444046db8bce 0x16144d746dd9116 0x21c644787498792 0x19dc5948351165d)) (q (w 0x140c44b887d027e 0x15f456889bd0a76 0x20245bd868510e2 0x17cc2f384350f4a) (w 0x2562438c4b5092a 0x22744788977161a 0x1954309869d0d0a 0x1d9c3fd83ed05c2))) (q (q (w 0x17d421a88710dce 0x113426383a10486 0xc9c22b85690db6 0x20439b46e78d9e) (w 0x1b9e35f86e690e3 0x278e28a83110ced 0x1b9c47e8b0f11f1 0x115c1918327086a)) (q (w 0x1b8c59b4327889a 0x1b3c47e88f30dcf 0x10d411283270486 0xc9e33c84570646) (w 0x1c24528c56910c1 0x117c51d8709920e 0xc9c33c832307f6 0x1c2251dc06504be)))) (q (q (q (w 0xc9c33c83230d9e 0xc8c38446cf84be 0x2a8a191c25f064e 0x108424c852f0066) (w 0x278c33b801d0a26 0xfec0f485690db6 0x19e436783510be6 0x28ec33f8065064e)) (q (w 0x21da191c32304be 0x10842b4852f026a 0xc8c30889e3003a 0x1942f983fb03d2) (w 0x97e12f8a3b0d9e 0x2baa191c3710cfd 0x202c393432785fe 0x1b3e1e889ea8be7))) (q (q (w 0x2b5236dc3c11139 0x285418c47098782 0x1a9251dc3a110ef 0xc9c4424a7d8792) (w 0xc8c12f4327844a 0x2aa61bc867e9503 0xc9e3428a81064d 0xd12540c5110a81)) (q (w 0x7a4447834587f6 0x15f4446825f00ca 0x19da193c563064e 0x22321c6c38f071a) (w 0x279c368438f8ac6 0x1a141d083c90d4a 0xc9e19385f50b0a 0xe8417f83c11525)))))))) (q (q (q (q (q (q (q (w 0x8941b88923113a 0x2272193c32704be 0x2abc29a46d182ba 0x2ac62b189689527) (w 0x1ed2193c3270cfd 0x6624ffc48913fe 0x1afc1934ad98142 0x2bbe17583ec864f)) (q (w 0xd3c585cae30a71 0x2c360ae888c869f 0x23ea587c3770cfd 0x7a45878563068a) (w 0xd16193825f00ca 0x2c4e2bf815d0ff9 0x2a141bb86e711f9 0x97c0bd8435044a))) (q (q (w 0x97e33f8345064e 0x21aa193c2b10765 0xa3c1da43458ad2 0xdc433d43b18762) (w 0x1b9e3428a22876b 0x97c33c4b158afa 0x2c86505831a84bf 0x2c961f586fb0699)) (q (w 0x27261a689c90305 0x260a595c36b0cf5 0x2cb633c825f0d8a 0x2cbe2f084ad0bbd) (w 0x61a59bc4010a5d 0x1cb639687eb0e06 0xf044484b3f84ca 0x19e435f8b2c969b)))) (q (q (q (w 0x2dce288852a965b 0x1f125bdc9a11121 0x164453e4b8d9016 0x2e5633285d294fb) (w 0x2e7632c84a90ca5 0x2d7e0a48b5f16b1 0x2041324b9f8786 0x6400a81729743)) (q (w 0x14e433185ea9747 0x2e9e27e847a974b 0x6760ce819f1471 0x6020cfcb8d1011) (w 0x1fd4407418196c6 0x2eae362867a9753 0x2eb6145828f07bd 0x5ca5d7c5c70bf5))) (q (q (w 0x1f225d8c00d0016 0x2ece34e8a7994f2 0x14fa5dac59d0a7d 0x150a5dbc5170b32) (w 0x2eee0b68bb98a32 0x20925dec16d1289 0xd825dfc08100f6 0x28e25e0c06300ca)) (q (w 0x17ba5e1c6290c56 0x27142364bc58cc6 0x2f262e385f8978f 0x17ba5e5c5911361) (w 0x1eb433287c10fae 0x17021a7c539069e 0x1fd43e447ad89de 0x1f363e087cc8f93))))) (q (q (q (q (w 0x1f4a3ebca0f1011 0x1fac3ea48099752 0x283e27685be8fab 0x1f425d4c5990b75) (w 0x25c54b45f38be6 0x67605f819c8fa3 0x26ba54bc4350bfd 0x1fac3e54bcd876e)) (q (w 0xcd41c283268f97 0x9241ae4327866e 0x2f4620085d4979f 0x14e42ea8b8d0f49) (w 0x2e362e2843b0812 0x17ea155c2d10555 0x19ac35b4bd380ba 0x2f5e339833697ab))) (q (q (w 0x225ecc4fb0cb1 0x16642a246d78dae 0x2f7621d834e97b7 0x295a5efc38507bd) (w 0xa4c1d94a5787b2 0x2f8e10d833697c3 0x1c4c29181b30399 0x1ea440587f50f36)) (q (w 0x141420485370f4a 0x1e9616c835c8e27 0xc244d582d506c1 0x2f9651286a68f53) (w 0x2f7a5f3c5c50bd9 0x12025efc9ab0f52 0x2d2419b4be988aa 0x2fae2cf85409693)))) (q (q (q (w 0x5e6006800b02f1 0x1dc25f6c3890ced 0xfa61f487718ee6 0x295c4d54bef9026) (w 0x2fce28080dc97e3 0x2fd621d85c50bdd 0x164453e8ab50a6d 0xcd25fcc68517ef)) (q (w 0x1c125efc30917be 0x4c0ba47cd8f9a 0x1841ae417582ee 0x1f4e3fa87d282ef) (w 0x1fd630e841b0bb9 0x2a4a5fdc5c70bed 0x29f2549c80f0b22 0x2fbe1e4868517de))) (q (q (w 0x1a8a38bc7730e2d 0x115451347738d0a 0x29f63428a7c944f 0x2c0a5fec3a710c5) (w 0x2ffe35d86b90c76 0x21a2600c3a710e5 0xedc35c4c03874e 0x301633086830692)) (q (w 0x10542448acb0eed 0x29f41e48a58882b 0x301e33585e29597 0x942604c591135d) (w 0x184434b425183d2 0x190630686408d2f 0x1182231c3fb08c5 0xffc2e4446187f6)))))) (q (q (q (q (q (w 0x117e1fd845e8b93 0x10ca28ec3fd0a39 0xfe4216443387f2 0x10be1fc842e885b) (w 0x932218c3f90861 0x7a4129424d83d2 0x93e0f4824e84a7 0x87a312c60b0c49)) (q (w 0x79c10e421f83ce 0x8860f38220843b 0x29a2111c1e70445 0x79c1554a698c1a) (w 0x186e301861a8557 0x8e211ac1e10469 0x78411b423983c2 0x105e1f88416846f))) (q (q (w 0x111a224c3f30891 0x77c100444787e6 0x18c630286308403 0x18ba209c3f10825) (w 0x77c102462f8c0a 0x81e0ef8206840b 0x29ca101c1df0405 0xdbc33f4a7391aa)) (q (w 0x30360ae8b829817 0x2f0a57dc29115f5 0x1b540044bc38c0a 0x1b3636680088dab) (w 0xc2004c6d30011 0x1b7c01846d38dc2 0x39e37880e68063 0xa2236fc7330511)))) (q (q (q (w 0x1ce414446e18e6a 0xb3639f82cc8513 0xe0a378c75f0705 0x1e3424443838ec2) (w 0x1cd63c784888e67 0x122239cc7930911 0x1fbc33444898f2a 0x19a63f886688e7f)) (q (w 0x39a388c80b0e21 0x202c37840e79016 0xe0e3ff83828de3 0x1bba39fc7ff0e7d) (w 0x1fac01846ef8fd6 0xb363f582cc8063 0x1c52382c7c10e09 0x1f0436947158f82))) (q (q (w 0x1b7e3fb86de8da7 0x1b32399c7f70e65 0x1fe437046cd8ff2 0x1cd63fc87348dc3) (w 0x1c8a38dc7f30e35 0x1fcc3bb47238fe6 0x1d863f9877c8ebf 0xa22004c7e50011)) (q (w 0x1edc37542898fca 0x1bb63db86ec8dd7 0x1c3237bc7b70ded 0x1edc3bc470d8f6e) (w 0x1de63db877e8eef 0x1ce236ac7b70da9 0x1d9438f47398f6e 0x1c3e3b2870e8e3f))))) (q (q (q (q (w 0x1d1237cc7650df1 0xff400e47458eca 0xfe61fc801c87fb 0x723b2c8ad0039) (w 0xfbc00e477d9282 0xfee1fd801c87df 0x721ffc3ff0039 0x125c00e448d891a)) (q (w 0x1dfe46e801c892f 0x723c6c9370039 0x24ac00e478f924e 0x1e564a4801c8f27) (w 0x723dbc92f0039 0x24ec00e47c1921e 0x1fae421801c8fcb 0x723f7c9330039))) (q (q (w 0x208c00e47f191ee 0x76433801c8fe7 0x126200dc01b0931 0x4424c47f79162) (w 0x5e00b84988023 0x172224cc8cd0fed 0x7743b245c983da 0x1d96465877c83bb)) (q (w 0xffa1f7c8af07dd 0x22843bf43ff83da 0x1dfe462878c8efb 0x1e4a3c6c8b50f1d) (w 0x23543ca478f9172 0x1e5645e87b68f27 0x1f923dbc8a90f81 0x20e43f547c19192)))) (q (q (q (w 0x1fae46087ee8fcb 0x1fca3f7c8a50fe1 0x217400e47f19036 0x279437d83e2803b) (w 0x291c18c47f38782 0x22c51347f783f2 0xc0c18087508ff3 0xc8418d81f70fff)) (q (w 0x206e20f84829017 0x1fde52787c70fed 0x4400b801b1289 0x108c24148239332) (w 0x58c1fc484389f6 0x58c4a2485d82ce 0x5741a4486782ce 0x1d741a448ad8782))) (q (q (w 0xc9c1ae48af9026 0x187427a86509163 0x166c2d08016916b 0x2d241d983349173) (w 0xd7a462c66f0d26 0x4bc3be48c994ae 0x128c51c48cb823e 0x174c2ea86030542)) (q (w 0x23e421d890291bb 0x143421e8b1891ef 0x248a487c5370a76 0x22b2493c3c90782) (w 0x83c19b492b85fe 0x9041fe492f8612 0x13b42db493394ca 0x14541fc49378b42))))))) (q (q (q (q (q (q (w 0x222c1e089109277 0x252631989d49283 0x742523c4010ba1 0x74406081cd033a) (w 0x1fce1cf87f2833b 0xf0417f8b2113c9 0x2c860a4889a94cb 0x37252dca5b0631)) (q (w 0xec1994c0f89b2 0x1dd63ba84129823 0x2b0e28485071585 0x293c5068a670635) (w 0x8a4117875094cf 0x30560a18b189827 0x1e3a531c57714c5 0x3940d04c178242))) (q (q (w 0x306e12d834c9833 0x99260ec22d17cd 0x1ad21a1c1870686 0x1d4260fc6270ae6) (w 0xd1c0fd8c21860a 0x77c1304c2384c6 0x1c1c1a14c2583c2 0x1b436b43438e62)) (q (w 0x50c1a44c2780ea 0x89c39e86d7060a 0x9940fd81f50456 0xc1c1a44c2984ce) (w 0x30a2616c1431857 0x1cfa613cc2d184e 0x99c13283410b9a 0x5040c145cd830e)))) (q (q (q (w 0x168c4114c2981fe 0x30c61e0889a985f 0x1bd2619c3c91135 0x4640a680098012) (w 0x61c1338c2d0056 0x1c1c3ae83430312 0x8b42f743438e62 0x1d743988c268deb)) (q (w 0x30d609b8528984f 0x14a261bc44b1381 0x3ec36a4c398272 0x204204847081f7) (w 0x30f6115834a9877 0x267400880170f25 0x2b404980dc987f 0x1b40a381869883))) (q (q (w 0x30560a68c149887 0x61a622c081030d 0x5bc3c94c1b9836 0x31260a48348988f) (w 0x1bf2625c25b030d 0x1c5c0e64c4d93ce 0x279c4ee4c4f9026 0x1f0c3dc875d18a3)) (q (w 0x180c304869c98a7 0x315e09b8a4298ab 0x2ef262cc3a710f1 0xb143514bbd82de) (w 0x3e40c44c5b8582 0x1e5e399879698bb 0x114429f4c5f89ca 0x104c36b877a98c3))))) (q (q (q (q (w 0x2c9a631c3f1005a 0x174a632c3f307e2 0x1d142444c678c0e 0xb0415f834c8e8b) (w 0x26004811898d3 0x2f9a029c0530bdd 0x622635c2c5057e 0x104a636c075021a)) (q (w 0x243bd81890102 0x38436b4c6f8dae 0x9740fd8189030e 0x14e028805284bb) (w 0x1742638c6330cb1 0x6940e74c738b8a 0x182430286a098eb 0xef434686a498ef))) (q (q (w 0xb0416181d098f3 0x31f625285d098f7 0x14a63fc4510bed 0x12ec3504c818b8a) (w 0x319a641c5810b66 0xef41f34c678c06 0x24a462b8864990b 0x322626d846e990f)) (q (w 0x16ca645c0e10011 0xfc1fc4c8d897a 0x176634d85d8991f 0x2234648cc5710b1) (w 0x325652189129927 0x325e1cc83bb07cd 0x224a63ac2c318e9 0x1b45bc4c998292)))) (q (q (q (w 0x326e015826296f3 0x32760fd807504cd 0x325264fc5111431 0x32564318913026e) (w 0x328643d8c5712d1 0x1122651c7050305 0x2db413347798ef2 0x18cc2fe4b6d8312)) (q (w 0x144409b852c994b 0x323e0f38c8e994f 0xfaa654c7e30c5d 0x181c2e84cab878a) (w 0x1a343514cad8c06 0x32c600d83fa995f 0x32ce39c87dd0c35 0x61a65ac7e90c5d))) (q (q (w 0xe646424cb7934e 0xb8c173873a990b 0x18dc12485f89973 0x4400b87949977) (w 0x11c265ec9730036 0x321255cc5b31572 0x279c3524cbf8ee2 0x315c43c4cc18ece)) (q (w 0x25d42b1856912ce 0xf563b183d49987 0x1d8e1f58a9b04c9 0x682662c227077e) (w 0x2df40c381490286 0xf9c3b3876b0de2 0xe6434483b9060a 0x68465c8c268343)))))) (q (q (q (q (q (w 0x1224238870f0f16 0xf0c2c085b10e72 0x2042ae85650ad2 0x331e33586bc8343) (w 0x150a664cbbd0a81 0x11ea665c45302de 0x16441184f10832 0x30dc29f85430b46)) (q (w 0xf9a666c4530a22 0x33041f34ccf8ee2 0x1c1c62e8b7299a3 0x16cc55c87c30802) (w 0x31e663c8a3898bb 0x334e5be876b07cd 0x1a9a66acb7f0311 0x2f941f54cd793ce))) (q (q (w 0x336636a8cb897cb 0x1d9c628c9c718a1 0x17cc1324cdb87d6 0x1c0c3c3847099bb) (w 0x3386206846c99bf 0x8b42ea8b4704c5 0x8b41314b478b8a 0x1bb43f3862e99c7)) (q (w 0x89c33080c30d52 0x2d941a4804f045a 0x1c444e389e703a2 0xf440a481870dfa) (w 0x307426085ee809f 0x3182354c22d0b8a 0x189c3504ce58a22 0x33a63838b7899cf)))) (q (q (q (w 0x208a675c4510901 0x2732676c4eb09e2 0x5fa677cb65157a 0x27344098707171e) (w 0x33ce092852899e3 0x150429f806302e2 0x96c5b24cf58a22 0x96e3b8875d07d6)) (q (w 0x1afc4ac89cd1026 0x1b744a080810cf2 0x1b76040891104aa 0x32141f58c2d19b1) (w 0x26bc40987710eba 0x2e5c36e49cd8786 0x1afc59546dd9986 0x1f363e6818899b3))) (q (q (w 0xfaa67bc13f147d 0x158c4af4cf999aa 0x14fc031817099f7 0x31b458c4cfd8a82) (w 0x244a621cc431852 0x1afc33e4cff8ac6 0xd62681c9691a03 0x341667f8511186a)) (q (w 0x33d2683ccc3172e 0x17e267ac17b067a 0x18cc35a8d098cd6 0x16144ee4d0b8d7e) (w 0x8b44b08d0b12d2 0x271c4f3834d044a 0xf040a481870dfa 0x1ad433585f693bb))))) (q (q (q (q (w 0x1afc685863304be 0x34363ae87d89a17 0x1c146168b7918dd 0x22dc393872f138e) (w 0x27744464c6f9252 0x2c1658283e693bb 0x343e2c085770e71 0x1a944e68ce91025)) (q (w 0xe6465c8d0f19d3 0x99413185cf160a 0x22dc206840518de 0x1a142b4892912c6) (w 0x1de423645cf8786 0xd0c3c28cb916f2 0x203c26d83050e0e 0x1a945a88abf1026))) (q (q (w 0x258c45b85cf0342 0xf0c34285691252 0x1a8c55e8c2c8ef3 0x1f9c244862f0dae) (w 0x273468785810aee 0x1a141e1840d080a 0x1f1c2ec83e698df 0x204c40681fb0ee2)) (q (w 0x31bc0d086a5139a 0x22dc3bc82270456 0x1a141e1892912c6 0x6840fd8ce88ef3) (w 0x1de411685cf168e 0x24a44b188b70d0a 0x97413141a18786 0x1c1c3988c2716f2)))) (q (q (q (w 0x173e1718cc484bb 0x1de62c085770f21 0x1c1c3988cb90b99 0x204c4068667060a) (w 0x1e443458a63157e 0x1b543bc8b5109b6 0x50c2068405182a 0x17361e18b61029a)) (q (w 0x1d7439882e71845 0x11c42b3878b0686 0x5340a185cf09c2 0xd0e2e683c316c2) (w 0x1e2c2368b470891 0x1d8460a825d03f6 0x15dc1a187790912 0xf0c5b0814d0b02))) (q (q (w 0x7d4611425d8b9a 0x1d7439887c70baa 0x2afc409880d0cca 0xa7c51c43438d4a) (w 0x1a343458a951452 0x136c27083430cc2 0x5342e6825d16a2 0x173c1e18b610286)) (q (w 0x330c67a89dc84bb 0x7421a1cd070dba 0x2df438887bd191a 0x159e0a481870dfa) (w 0x13c5be82eb16a9 0x13e0a48567030e 0x1c9a2b3ca0d0a45 0x2a6c1f145cd945e))))))))) (q (q (q (q (q (q (q (q (w 0x30fa3dec2650b9f 0x2c9a4e6c99d0036 0x32645b049dd8f0e 0xd0e2b18342945f) (w 0x22725a3c5110a4d 0xf0c1e08b519556 0x271c4f38b5c9847 0x22dc4b1825c96bb)) (q (w 0x6d46438a431296 0x1bf41f3818901f2 0x5245a88b5d0ece 0x15cc18a8c2316c2) (w 0xf04449425d9986 0x25a212ec25d145e 0x2aac4ac4a2f9556 0x30c3768cb896bb))) (q (q (w 0x1dac0e883eb192e 0x61c37e8b7d0e22 0x2aac4cd8b510292 0x308c55c84e309b6) (w 0x2d742b98b470802 0x279c4d740c3945e 0x204c35346ed8f02 0x1f8c0c387070c5e)) (q (w 0x11242a18761027e 0x1bb45934449886a 0x100455c84db0892 0x15cc2888b471116) (w 0x11240d0894a8893 0x8ac061804f062a 0x8b461181e1044e 0x224c2b98cc304ba)))) (q (q (q (w 0x7842b980c3009e 0x974611822b044e 0xd0c68386dd1986 0x6861e08b5e8187) (w 0x17ba061c5630185 0x9762e2822d19ba 0x5fa1a1c4cf0d79 0x79c199444996fa)) (q (w 0x269c2d946bd83d6 0x4e400e46dd8312 0x114c65846ed826e 0x32441c749a78896) (w 0x147c650438f8ad2 0x2d4666186bf1562 0x33c25aec51f1929 0x16144d8881304b6))) (q (q (w 0x96e1e881490a22 0x1a6c5234b5d96ba 0x17ec1f384790b86 0x25843b887c708a2) (w 0x8b4409880d0ac6 0x161467789b1044a 0x158c4134a4787a2 0x33fc67d8a4709fe)) (q (w 0xe3c1b58b5116ba 0xd221c7ccc30186 0x1984523c767138e 0x4941fd4b5187ce) (w 0xf042c28c5096bb 0xe3e2b4838e96bf 0x12024fec9fd07d9 0x10cc23f4c23810e))))) (q (q (q (q (w 0x4943764c27949a 0x30fe1e18c508ddb 0x17ec2fb82d90499 0x2d565be8b5485b3) (w 0x21c628c4ff0901 0x330c1b58d0498df 0x324c12d8ca0990f 0x96e35f85690a3e)) (q (w 0x309a2e4c60f0b91 0xd423c4c8d8146 0x16ac2758c918902 0x5c42a185450a2e) (w 0x13a646cc8d001a 0x22544ca83c10b0a 0x114403d82eb04ba 0x10cc23c404f886a))) (q (q (w 0x16ac24584eb04bb 0x1642a185450a2e 0x13c646800b184e 0x16bc0bd86bf19f6) (w 0x321c12d80cb04aa 0xe3c661836b0186 0x30e1e18cda809f 0x14aa12dc22d1649)) (q (w 0x8b43b1438f824a 0x30466088334990f 0x19e4661804f0cfd 0x14641fe404f9986) (w 0x324e34286a0991b 0x71264cc63915fd 0x2cec19a4ca18162 0x2e5c48a4cb1826e)))) (q (q (q (w 0x256a662ccc3009e 0x2aac6614cdb8ac6 0x30c37e8c4a9987 0x5242c28cef16be) (w 0x25dc0278cc5111e 0x16ca5afc04f1986 0x312e26d8469097e 0x31f2655c2e51955)) (q (w 0xf041a44cc3880a 0x68444d4cc58292 0x33a631885ea99bb 0x33c60a483c103a1) (w 0x1b5460a82330695 0x17aa67ac73b1672 0x9fa682c4bb096e 0x341e034822505c2))) (q (q (w 0xfb2688c7e10c61 0x16ca689c3a505d2 0x8ec1ae4d158b06 0x34662d1853e9a2f) (w 0x2e0a68dc2a50401 0x2cb42fc4b838292 0x347634f8b2d8bee 0x117a68fc4cf08c1)) (q (w 0x14f603184cd0a7a 0x1abe357838b0d2d 0xf9a690c4e30b65 0x4a419a4d238786) (w 0x349e27485be9a4b 0xf82694c73f1019 0x19f21eec3dd0526 0x133423143e18d82)))))) (q (q (q (q (q (w 0x2f4e02d8bd29a57 0x196a696c61d0bc9 0x138c40e4d2f8c3a 0xd8402d8194903b) (w 0x34ce32f85369a63 0x66269ac16b0a81 0x22c1fe4d37811e 0x150426684609a73)) (q (w 0x64c02c81989a77 0x34fe5eb85e09a7b 0x177a5e2cbc51345 0x17e26a0c61f042e) (w 0x16ca6a1c5f704be 0x171c2ef4d458afe 0x35262e385dc9a8f 0x150a3d2c2db0f49))) (q (q (w 0x5dc5ab4d4b8a22 0x171c6a141778612 0x80438d87909a9b 0x353e50485ee8403) (w 0x2c0a6a8c45108f1 0x295c35d86b90f4a 0x1714204879e9aa7 0x270c52f8ba49aab)) (q (w 0x355e27d865a974b 0x352a404c8090d45 0x17142e94d5982de 0x30b41188c209ab7) (w 0x16fa610c34d0692 0x54429c4d5d89f6 0x35862e386769abf 0x1d3a6b1c2ff0635)))) (q (q (q (w 0xf42944d659946 0x27743814d678a4e 0x35a6083818293bb 0x35ae0c3808111b5) (w 0x277a6b6c3c107d5 0x35326b7c57d0786 0xfcc6af4d718c4e 0x10842974d7387ea)) (q (w 0x14042de4d75826a 0x35e63f68a909aef 0x18f46bdc44d0bed 0x35fe31986b49afb) (w 0x6da6c0c3a107cd 0x168435d40b38166 0x2b5a6c2c6391b07 0x8726c3c3f707e2))) (q (q (w 0x18f42ff4d89856a 0xfdc1f986f49b17 0x363e20f852a9b1b 0x9726c8c45108fd) (w 0x3314443425d9922 0x365637287ce9b27 0x365e29c81bf0305 0x251a624c2ff1891)) (q (w 0x1f2c2ea4d999556 0x291c1f34d9b8e9a 0xf046cfc3a11b3b 0xbac1f54da185fe) (w 0x36962288a4c9b47 0x369e57088110dcd 0x1b9a6d4c78708d9 0x1a8a694c6851a52))))) (q (q (q (q (w 0xf446244dab8786 0x36b636086789893 0x36be29f80630a81 0xf0453a4db18a22) (w 0x1c5638a875a9b67 0x52466283c1039a 0x132428b80169b6b 0x120452685430a8a)) (q (w 0x19e26dbc05b00c2 0x10b42f04db98d8a 0x36f603085429b77 0x17f26dfc1d50b75) (w 0x27146af4dc18c4e 0xd226e1c08108da 0x2b426e2c2ff0786 0xfd41f9857d1b4e))) (q (q (w 0x369c35f89469b4f 0x61a6e3c92d1b4f 0x1d745474dc980fa 0x8b43714dcb8fb2) (w 0x373607c831a8dc7 0x14a26e7c4eb0905 0x19b46d74dd18aaa 0x37562a985ba9ba7)) (q (w 0x11ee277841b08f5 0x474186851901ed 0x288400b4dd782ca 0x167c2db4a2193da) (w 0x376e28a85289bb3 0x2882421c0971085 0x22c0b4845308f6 0x288628a8d8e88f7)))) (q (q (q (w 0x17826c7c3930381 0x1a442ac4ddd8b8e 0x11442fe45598b36 0x37866dc89429bbf) (w 0x36ba6f1c1511b89 0xe8418c4de58a2e 0x2ebc6db82d89bcf 0xdd446d804f0b8e)) (q (w 0x11446f08931127e 0x146450c404f925a 0xb646db85fa9bd3 0x28143534db788a2) (w 0x37b62e38db69bd7 0x24e41168cef110d 0xdd4027894711b6 0x2c3c33f8aab1082))) (q (q (w 0x14c46f08931121a 0x37be2b18930809f 0x37345214df19bc2 0x1a141d086690dca) (w 0x37c44948aab128e 0xfd402788f505fe 0x34a2027c90d07ee 0x24c41fb83f50afa)) (q (w 0x366448682ff1bc2 0x2102694c04f125a 0x203c5578d73161e 0x2aac4a3857d0dce) (w 0x37844988d2911ea 0x13e486804f125a 0x2194694c12b1485 0x24c42b185691252))))))) (q (q (q (q (q (q (w 0x24c44868dc71bc2 0x3726e3c6791bc2 0x364a27cc4f90162 0x369c52e88f505fe) (w 0x21046b987af0eba 0x24346f089311b8e 0x5443d787071ad6 0x371c420890d1ae6)) (q (w 0x2aca6b5c04f124a 0x1bdc08c4d739b8e 0xfac0c483a71972 0x1dc43838c8507ce) (w 0x1c001893d1156 0x1a8c6b889388007 0xf0c3ec88131b1a 0x2d7c35f89470d0a))) (q (q (w 0x24c412a86791ae6 0x371c4208d6b1bc2 0x158c0014007921a 0xf0c6b98315000e) (w 0x24c433c86bf128e 0x249404082551bc2 0x24346e38841009e 0xbfc1d08d788007)) (q (w 0x251c47a83c30d0a 0x19e433f86bf06ea 0x236c48683f707ea 0x13ac32c40038006) (w 0xe0018942800f 0x1962027c41f08f1 0x118429f41198c72 0x1bde0988a4287ef)))) (q (q (q (w 0x1502455c41f168d 0x36242ee490d8a2e 0x120a49ec6710bc2 0xdc44a14d6b89f6) (w 0xe7c1f34d718006 0x288608f8a209ae7 0x35c66b8867f1285 0x64a698c1671a61)) (q (w 0xc5c39f4d7983aa 0x36261758266862f 0xcda6c6c24306c1 0xf40ca4d938262) (w 0x123c2d54da7806a 0x6d60da83e69b8f 0x3da6e6c7230471 0xcd20d4c51b0352))) (q (q (w 0x8445674de186ce 0x13b464c4df186ce 0xd2a64cc6c30916 0x6c3c74df393c2) (w 0x25964b280170022 0x15142a0845d1919 0x8441858332991b 0x133c02e84629beb)) (q (w 0x11b26fbc4790906 0x9665fa843b04b2 0x37e625285490911 0x8d26fdc03f0439) (w 0x8d62f585ef0592 0xc241b58137066d 0x40c08986d69bfb 0x5444f083489bff))))) (q (q (q (q (w 0xc6a700c9c3138e 0x145c68c47ff8ffe 0x380e0b585449a33 0x1c6c0af8c3d0409) (w 0x30f639d8b390daa 0x379e0ef81e31bcd 0x5743ad8ae11365 0x28546f34e0593ca)) (q (w 0x379a50ac8a30742 0x14145c64e07949e 0x2fd4504853a971b 0x334c0c14e098876) (w 0x382e3628b2a99a7 0x3836040843b1375 0x33e603d82eb19f1 0x6f606d81bd01ad))) (q (q (w 0x1b2e0ef81e10d95 0x380a707cb97119d 0x10242ea4e038b3e 0xd9c096892e9c23) (w 0x2f261248bc89c27 0x230a50dca1b0a6d 0x120c200841f0baa 0x7940ef8505116e)) (q (w 0x385603d81889187 0x10b270bc675066d 0x5441a54e198436 0xdf612a837c9c37) (w 0x31fa70ec671153d 0xddc33e4e1f8b8e 0x10d462888b28cfb 0x98c2f780690102)))) (q (q (q (w 0xbac5b587d51032 0x234c5478a290eb2 0x78c0f086790d7e 0xddc41b81e503be) (w 0x383c4538375113e 0xf0c55e86a29453 0x7843428a8f18a3 0x2a3e70788a703c6)) (q (w 0x189c547863311a5 0x2d7c51488c71a9a 0x227c41b8db9117e 0x231e298837506ee) (w 0x19fa514c4ad0859 0x2f2c43e48c7918e 0x1d7440986c111a6 0xddc41b81510696))) (q (q (w 0x229c5d588c71176 0x19e40f181e11c1e 0x1a142be86a08d83 0x1a142be8aea90fb) (w 0x78c0f08aab11a6 0x231c45d8e0f114e 0x2972360c6c1117e 0x1b0446748c78d7e)) (q (w 0x17e4267845e8d83 0x1b0470388a2951f 0x1e31c800695d7 0x1a440c84ff1185) (w 0x1b2c13182eb1166 0x1ca40ef81e1184a 0x78c3f6874d0f96 0x379c342874703ca)))))) (q (q (q (q (q (w 0x2aac46986c11146 0xdbc44f8aeb119e 0x386c45341df919e 0x1d540f181e103be) (w 0x2aac46741df95d6 0x1b044518ae911a6 0x7845758755114e 0x7941b888ce83cb)) (q (w 0x233c33f81df106e 0x7963198d1c83bf 0xf8240cc563117d 0x3e459b48c386de) (w 0x2cde37287d895d3 0x2b425e5c3c907cd 0x309664184b70cbe 0x355a50ac6c11429))) (q (q (w 0x36e440c4a899512 0x332c36588b29033 0x4ac091883703ba 0x229c42d8a431ace) (w 0x2bac54a87290ad2 0x1afc45f88d30742 0x14440f181e10d8a 0x77c45d8819116e)) (q (w 0x77633c86c11146 0x229c46983c31429 0x77444f8c0b1556 0x77e0b28de883bb) (w 0x35da0f0c03f0859 0x1a455d41e383b2 0x7760ee88ce8d83 0x5da365cd711081)))) (q (q (q (w 0xd9c497417786d6 0x20de36189369033 0x37e2420cc650d95 0x125464c485b8c06) (w 0x29c00580a8892b 0x2a628a8cf2814f 0x227e477808d1289 0x2b5a451c0e91771)) (q (w 0x41407d48a78b8a 0x14c3a840fb83ba 0xc64160838101c2 0x2b541a58261063a) (w 0xbfc3ae87310dca 0xc62082c1dd045a 0x1b940828261053e 0x41611682ff0e62))) (q (q (w 0x31ac16585cd04c1 0x1b521c0cc1d045a 0xd2c016805301c2 0x1f1c4e3831d0baa) (w 0xbfc3948727149e 0x7e42e2833d0006 0xc72016c1dd045a 0xbfc37281050042)) (q (w 0x19a2029c33d0006 0x1b5420986870a12 0x237401284670946 0x14c3e785d50ba6) (w 0xb413182610096 0xcf4001873b0eee 0x171411685ef0d52 0x18140fc82ff0702))))) (q (q (q (q (w 0x19a2016c1dd183a 0x19a2082c68f0a1e 0x1d7c34484131586 0xe060ee84a30f22) (w 0x19a436485070ee9 0xb41c0868f020a 0x174c23384a30542 0xc02987cf0baa)) (q (w 0x307430286a9067a 0x17bc131804b04c2 0x14e0ee85c5045a 0x416117806d04c5) (w 0x19ea1c0c6c31aed 0x1e8419044a386de 0x271c4e18df28a0f 0x143e0df8d5e8a13))) (q (q (w 0x10ec28681450a71 0x19a66cd831c8b9b 0x60c343c1bf1365 0x1d4656985ec8d1f) (w 0x17142f5c43b0bd5 0x1e860a881848ebf 0x3492459c59f03c5 0x384631437386e6)) (q (w 0x22de0ee8189030e 0x165a45dc1450a6d 0x14e22cbc7350f6a 0x4e45ae47b58876) (w 0x55c183834a917f 0x1b243798114919f 0xa74103411583ba 0x234e0968d36840f)))) (q (q (q (w 0x23762c2857f12ed 0x2374447857d1139 0x1aae355867691bb 0x16f2497c56910f1) (w 0xc246f0493789ea 0xbfc52383e4942b 0x1742a24a478786 0x11445db4ac380b2)) (q (w 0xf440ae834c95a7 0x52c2c4853695af 0x2d76338852c95d7 0x16ca5dcc14b030d) (w 0x774594449f893e 0x2f0e0ee8bc29653 0x304a405c1dd1015 0x7743644c1383ba))) (q (q (w 0x1b360ee86cc8d93 0x2c6236bc1dd0dad 0x77436a4b1983ba 0x1cee0ee873a8dab) (w 0x1cf20cec1dd0339 0x77459c473d83ba 0x1b7e0ee86de9673 0xa22370c1dd0dc1)) (q (w 0x774487428983ba 0x31960ee8c78921f 0x32e251cc1dd1471 0x7746214c7983ba) (w 0x260ee80089887 0x318a645c1dd1915 0x77460a4c6383ba 0x32660ee8cf4982b)))))))) (q (q (q (q (q (q (q (w 0x1ffa610c1dd1841 0x7746ff47ff83ba 0x7760ee8c3c9973 0x174261ec4db1471) (w 0x2512679ca39080a 0x11fa08dc11b024e 0x1c9411b4cf58842 0x1340e742378daa)) (q (w 0x1b5439d404d839a 0x317c1748a38839b 0x34de4ea83609a4b 0x1d24667cccf1025) (w 0x6bc0e147498792 0x20c36486e8835f 0x1cec3858c748107 0x1a3a374c6d51632))) (q (q (w 0x5c3f5470b82a2 0x31d64bf801b0022 0x31e26b8c6d70911 0x35de1f383ed0772) (w 0x2cd26cdc1f90639 0x2b0c0c84b3583d2 0x5ac5404de182d2 0x1ccc3d885709bcf)) (q (w 0x323423085448f63 0x58636681609bd3 0x17ea6f9c3671661 0x4526fcc24508ba) (w 0x15d43c8411581c2 0x8ec57345758af6 0x2f8a573c3631192 0xd226ffc12d06d2)))) (q (q (q (w 0x35c2703c3c11b66 0x4bc2974e0f8806 0x19cc1c84e1b8842 0x89454b4e218cd6) (w 0xbfc0a88348952f 0x17740f085de9c47 0x786307860b0922 0x111a248c1f904cd)) (q (w 0x662223c7910ec2 0x2b523b0c19701d2 0x8b45ac4e25845a 0x26bc2c58bc296b3) (w 0x43c0c24e278d46 0x36c428883f69c53 0xf34153802c9c57 0x293c17f8e250632))) (q (q (w 0x174c3938a5f138e 0x17140fc87290f8e 0x4bc0cc4e2d84c2 0x38c601783209c5f) (w 0x2dd2719c1510a75 0x17fc5bac365086a 0xd2c3338d5e8bff 0x177c6fd85dc9c6b)) (q (w 0x183c30582911bf7 0x1cfe286873e9c6f 0x194271cc1570a6d 0x350c4bf86c50a02) (w 0x38ee307860b0c1a 0x30e2be81510185 0x38f62be8d6f0a75 0xa4417d8e3b1331))))) (q (q (q (q (w 0x9bc33f4e3b852a 0x183c30689990bf2 0x2f442964e3b9c76 0xa8c15385d28a5b) (w 0xe401e81b68547 0xa9e55589988073 0x268a5e8c6c50945 0x38fe4e189e7136a)) (q (w 0x2262720c6c512fd 0x241c1d08a470292 0x302c5c8891f05c2 0xa9e4cc82a7133a) (w 0x214a721ccb910b5 0xa9e4cc82a71552 0x39161e18c0b123d 0x1b144bf80c316bd))) (q (q (w 0xb84429837b0cf2 0x38b2723c8ed067a 0x391a716c22d03f2 0x38b4483867f06ee) (w 0x38ec4c882e11312 0x114c6374e2d91da 0x146428883fd03c2 0x1b144bf80c312e6)) (q (w 0xddc42986790cee 0x38dc33f803f064a 0x184471685dd0bbe 0xb84307860b119a) (w 0x78614a829105f6 0x233618083031825 0x2b1c18c8c9d04c2 0x1da43b58617149e)))) (q (q (q (w 0xe840fc83ed160e 0x180471b89890d0a 0x38ec4c882e1127e 0xdac429890711da) (w 0x19fc0f0891f06e2 0x2043b141e1854e 0x18061d0832084c3 0x266249fc1f70631)) (q (w 0xe9451c41e183c2 0x2922609c39912e7 0x1b0c3284a4985c2 0x3276305860d0a02) (w 0x292a5e2c43b1789 0x19441db857309b2 0x266435f86b70d6a 0x7844ce8c9d12fe))) (q (q (w 0x184414882a705f6 0xb8430582950c1a 0xa4609b852e83c3 0x99a14ac14b1371) (w 0x1946de42a78102 0x270c52f8bc48c23 0x292e032846092ff 0x177a5e2c7491131)) (q (w 0x388a64ec60f0c16 0x7843294a7594ea 0xcd20f0c60b0c1a 0x22bc353460b8262) (w 0x5441e18d6f13c2 0x1afc0f046538afa 0x2f161d08bc49b7b 0x241c1168aed1679)))))) (q (q (q (q (q (w 0xde41bb891f11da 0x350c4c8867f06e2 0x39040f0860f0c1a 0x270c3da4b3d83c2) (w 0x8d436a87249c5b 0x27842f48abe846b 0x194c2be8d6f1c7a 0x2d7c392c1510786)) (q (w 0xdac1ba891f11da 0x1a1433f8b3d10a6 0x183c3068d431322 0x2f0a71dcdbd133a) (w 0x2f144834e478aba 0x36f44ce85cb1c76 0x8b46778898978b 0xdac1ba891f11da))) (q (q (w 0x264433f8b3d10a6 0x36f44ce860d1a86 0xbfc43b460d8c1e 0xe841b7891f1c8a) (w 0x7bc30689071c6e 0x19fc5e28989193a 0x7847208dbd133a 0x268c33185ea83c3)) (q (w 0x21f44078aaf0fa6 0x43c533460d8afa 0x17445a284688c1f 0xfac5bf8bb890a7) (w 0x23b666a83ec9133 0x1b9c4ef89e1115d 0xf0c483c151115f 0x17ae3e985ea923f)))) (q (q (q (w 0xbfc7128a0b0631 0x26460fc83189313 0x99a4cec3c3190d 0x1182505c3ed1536) (w 0x10242914b3d80be 0x2f162be8e32968b 0x1742643c1430305 0xc6264ec5d51a36)) (q (w 0xc141a34d1b8602 0x160431486a09b7b 0x43c2048a669c4b 0x80630b82009c67) (w 0x31e271bc6df0fb5 0xb9c1334e3b8daa 0x1e5c2734e4183ea 0x7ec20885d489cf))) (q (q (w 0x138425084708f2f 0x7860f0899888e3 0x1b524ccc3bd195d 0x13f42dc4e4580ea) (w 0x2ce41158b189c93 0x392e2868b188457 0x39360a2814f0dad 0x393e344839b0d39)) (q (w 0x38d2728c43d1631 0x12e0a8804b0092 0x1c8271ac0550dad 0xef439d4e538dc2) (w 0x4d45014e55878e 0x395e112834c9407 0x22b22f6c65d0bd9 0x19762bf815d13c2))))) (q (q (q (q (w 0x39661f2825715a9 0x396e036814f0309 0x324a207c40f18f9 0x31f62c685350982) (w 0x39760a7806d030d 0x1a7272fc14b1101 0xafc11c4e618c2e 0x1a72731c26304ce)) (q (w 0x81c1324e658d12 0x119c20a420784c6 0x14e40c284bf004a 0x148c25089b30a92) (w 0x182454544678a0a 0x7f419044a18c06 0xe947304e67873a 0x39a636185ba9cc3))) (q (q (w 0x1cea735c4fb08f1 0xda41b04e6d860a 0x39961cc8e649cdf 0x39c620584371ae1) (w 0x17ea6e6cdcd1671 0x8464d4e738496 0x39be1848e6e9937 0x1fb630486070fd9)) (q (w 0x99a390c7211cc5 0x18cc5fd4e758542 0x39e60ea8a309cef 0x39ee2b5855f0f21) (w 0x2ce21cdc39b1a35 0x39c268dc3bb078a 0x32e2738c403087a 0x39c4244853902b6)))) (q (q (q (w 0x100e08185050806 0xf9a65cc8dd1305 0xc0c36b4e7d9caa 0x3a0631986b69cff) (w 0x171c741c6330bf1 0x10f4038846c9d0b 0x30ae0ab8c2a80e3 0x2c6a14cc1e10531)) (q (w 0x78459d4b1b83c2 0x2bfe0f08afe9677 0x295a155c1e10555 0x7845f84a5783c2) (w 0x23260f088c897e3 0x5a008c1e10021 0x78400d401783c2 0x22e60f088b88037))) (q (q (w 0x269a658c1e11961 0x7846a949a783c2 0x11ee0f0847a9aa7 0x37b26dbc1e11b6d) (w 0x78459a4ded83c2 0x7860f08ae6966b 0x58636580e102c1 0x1cea573c0110fdd)) (q (w 0x6c3db4e87877e 0x5c3e04e898022 0x34fa745c0110036 0x5c5734d3f8422) (w 0x187c2ef4ae78036 0xcda747c20d1d1b 0x64a748c1eb03ce 0x187c2f24e93827e))))))) (q (q (q (q (q (q (w 0x10b404a82809d2b 0x4400d877c9d2f 0x10605680409d33 0x30346158e350a71) (w 0x165c24483c102ba 0xe541ce873a9c6b 0x3a761d3885e9d37 0x23fa74fc1d515b1)) (q (w 0x14e2750c84b021e 0x162471a4ea3887a 0x17142ea4e358b1e 0x21640e988169d4b) (w 0x2cec52b8d169d4f 0x23fa50aca15075e 0x1ac0c34b7796ee 0x3aa60a581829a2f))) (q (q (w 0x3aae17782f50531 0x52c6b44ead84f6 0x3a8e0ad8ea29ad3 0x7826f9c2111be5) (w 0x57444041e194ae 0x7a41b088a89d5f 0x7f418c4eb183d6 0x16413b4eb3873a)) (q (w 0x7540ec88149d6b 0x3ade14e83ec902b 0x3a2274cc0171d31 0xc246c64e89802e) (w 0x383e2058e0e9b1b 0x3ae607f810d0dad 0x103a75dc2cb0c5d 0xf92207c7c70b8a)))) (q (q (q (w 0x2c6473d4ebd98b6 0x148c08181131d7f 0x10ec5e385348207 0x2f1e4f38daa8227) (w 0x5d474fc1291d3d 0x22c618488b09d83 0x79c4528ac511a1 0x2a3e54785fa9d87)) (q (w 0x2152762cbab1135 0x3b12763c8790212 0x16442be88910b22 0xc2450a899e9d93) (w 0x1ed2765cbab142b 0x230c4844a099412 0x230e7618ecb1216 0x8ec1ae83d91971))) (q (q (w 0x2ddc18483351676 0x230e76185311186 0x1e4a65cc56d10f1 0x17241f0867701e6) (w 0x2d5c0bb82430712 0x37c419388b10766 0x83c1848b49066a 0x22c607c8cb9158a)) (q (w 0x2604766c57f1135 0x21ec08488569d9f 0x3e419e8bdf14e6 0x42435f8d528213) (w 0x3b3c5628b49041e 0x15cc07c83091162 0x2ddc1f089089163 0x3b2446188b11216))))) (q (q (q (q (w 0x219a458c0f91d86 0x2f341ae48c39c26 0xcd47618b3b0476 0x3b12539c0f90612) (w 0x2f7c09f850517f2 0x21ba5bbc0f90d3e 0x29cc5bb856d0ac6 0x4fc4d98ae11022)) (q (w 0x1a7c45880f917be 0x22c45e889089163 0x2dde5fc888294e7 0x29cc5e6c56311fd) (w 0x158c4c148b19162 0xd741ec8ecb14e7 0xc2419a8b3b0476 0x384e4338bf09aa7))) (q (q (w 0x2d2440c899f1d8e 0xff240cc0f90612 0x90c2e4867701e6 0x2fc452b817706ba) (w 0x2d241078109118a 0x37c46a98819158a 0x242a084c0f90612 0x22c408489091a02)) (q (w 0x44a084c0f91d86 0x255c2c880690812 0x75456c8ec5031e 0x264c6f8898b0a0a) (w 0x158c4c041139b1a 0x44e46181131033 0x226c458c14b17f1 0x44e282811310aa)))) (q (q (q (w 0x226a461c5911135 0x141409f8ad997f2 0x2514120830906c2 0x32e408981210266) (w 0x2cec10483328227 0x9041ae83d914ae 0x28540908133128a 0x44c4cf88d10612)) (q (w 0x2fe43c941139972 0x58c0b383d91112 0x8ec3d4835d027e 0x3b0c5628b3b041e) (w 0x2856184812906e6 0x3b146c6c5631121 0x5ca6f8c50517f2 0x8ec1ae82d11d6a))) (q (q (w 0x37c275ac3091676 0xffc5994df1827e 0x48409983df1266 0xd840f4824117be) (w 0x1a7c6f88b570f52 0x354a499c1130612 0xcc475a4b339d86 0x193c13f43318242)) (q (w 0x2564200847d0cf6 0x11f62e28d550f3e 0x19ec13f86490bf9 0x295c4c6847d132a) (w 0x5dc1208bc100b2 0x37cc0f7820902e6 0x1414298833116a6 0x14c45d181210612)))))) (q (q (q (q (q (w 0x2d4c1048bf08663 0x7a41208b3b0f26 0x4cc19887a906c2 0x28544998b330242) (w 0x44c18481090a0a 0x158c5e8886e8213 0x42608481130ada 0x29f2089c50516ed)) (q (w 0x2f445e643319526 0x2422084c1091212 0x4241b3c36f06ce 0x2484367889a8213) (w 0x17e2499c10908fb 0x48444f4a158c6e 0x26b412a833b04fa 0x18ec1778b1a9527))) (q (q (w 0x2d5e2e58b338d86 0x2dde4688b3b075e 0x35fc134853d0bf9 0x2d5c3198b031636) (w 0x264c2e588d10d86 0x255c09f81ef171a 0x4a45bb833b0412 0x3b044cf853102ea)) (q (w 0x5d649981090a62 0x25141868b7706e5 0x7540c780950112 0x43471a42698252) (w 0x15ac4e389c30a46 0x2ee437f86fd141a 0x1024282807d13b6 0x14042e0437382a2)))) (q (q (q (w 0x75c5abc6c313b7 0x148c5b189d696ef 0x2ddc4174b8d8a0a 0x21541b9c89b06e6) (w 0x267c2d7895704d2 0x38042b58e3484d3 0x1d9c08689c71386 0x54428289a119a6)) (q (w 0xb343b64ba38782 0x189c6558231017e 0x355c3288a3905c2 0x13ec1e086130c2a) (w 0x194200847e817f 0x4841298b8d113e 0x95419d8a9301f2 0x94e4d688551242))) (q (q (w 0x2ce411980731631 0x32ac6068c2b1772 0x1f3c3b8875d0e0e 0x2fc12981ef0ba6) (w 0xf0400189930b8a 0x2fe74f88551242 0x18cc6bf82af1605 0x39a40eb882f017e)) (q (w 0x23442b9858f0b12 0x303205fc4fb0d86 0x1d741f58bb91a0e 0x38043d787670dfa) (w 0x94e1e081511366 0x94c05f828b1665 0x3a7c42a85cb1242 0x2e8c1c98399074a))))) (q (q (q (q (w 0x9a474f88551136 0x248400185af02ea 0x2fe499899f0212 0x20620bacd4f1abd) (w 0x3a5a05fccb9017e 0x2cec2ef84ad05de 0x4a419d8bd71a7e 0x2d82129c2111d3e)) (q (w 0x9e41128c3100d2 0x234459d82ef0502 0x9e402d894484d3 0x26b475581210502) (w 0x21541348df50676 0x94e10888d104a6 0x28343828ae108cd 0x21e2134c7550eb6))) (q (q (w 0x248428f856d04a6 0x226a129c9811316 0x248412982cd82ba 0x2fe05f81090ac6) (w 0x158c48b42539756 0x3632233c2530212 0x119e23382530d9e 0x2fc2b18d011305)) (q (w 0x21ba05fc25308ce 0x2cec19d42538ada 0x2c642ba44678252 0x2a4e75c8488935b) (w 0x1cf2599c1511945 0xf45144ba38462 0xd3a514c5e10bbe 0x212a1a7c4450466)))) (q (q (q (w 0xf1c4d74bcd8ac6 0x2ccc3ad8c2c9947 0x27ac4484b338dae 0x12c0c349eb8786) (w 0x24245d588fe9a0f 0x60205fc0bf0ac6 0x10443cf85230046 0x15ac2448eb91666)) (q (w 0x14140a8834f0b8a 0x12e02581848303 0x104605f83751265 0x267c4c0837312ad) (w 0x1c2a1b9c8551972 0xce42b9870b81f2 0x252459d8b031afe 0xabc137827305de))) (q (q (w 0xdd4468863317b2 0x3082139c4fb0d86 0x148c2e8810d0c2e 0x1e9c3ae8a0d0f8e) (w 0x6042208d5f0f5e 0x157c0a88505069e 0x14845b845d18b8a 0xf040c085d10882)) (q (w 0xdcc13989931136 0x262c42a8cb90abe 0x10441ba899f1302 0x248412a8a070006) (w 0x158c05f83750212 0x5442828ad88303 0x337c5dc437390aa 0x20bc26c889b00fa)))))))))) (q (q (q (q (q (q (w 0x267c3618b770b6e 0x15cc42a8cb906e6 0x163c75f44118a42 0x9cc4c9889b069e) (w 0x10444ab8373133e 0x3fc65c81510a0a 0x26041ba8855021a 0x39c45b8427386ea)) (q (w 0xd3e2af8855171a 0x15422383a51745 0x163c5b88cd30912 0xd24182834f1136) (w 0x9cc134834d185a 0x21542e581510006 0x157c2b583751242 0x9ce1ba89211862))) (q (q (w 0xd3e0c280250a45 0xf9c1c9870b0671 0x1d743b8834905fa 0x30c40a889b30f5e) (w 0x248442a821104e6 0x2d540c3427386ea 0x6042b1827286e7 0x95405f8a070212)) (q (w 0x9ce555890a8303 0x242a208ccdf030d 0x23fc0a88dad0226 0x23cc503883d1212) (w 0x60412a8109017e 0x52c44d40bf8ac6 0x44e71686fc8213 0x60630e841b0bc9)))) (q (q (q (w 0x14862cd85a11045 0x174614c8b351429 0x10dc3738ab515ed 0xf1c75e470b8b1a) (w 0x120c26384629267 0xfa43c5494988fe 0x208a1f4c46f076e 0x278418d4ab589de)) (q (w 0x17ae2f5880e95b3 0xfea404c80917cd 0x25fc3dc4af79782 0x159a4bfc57f1a8a) (w 0x157c51c45678802 0x38dc30d4b338ad6 0x10dc7388102966b 0x157c5068aaf0a6a))) (q (q (w 0x5540ad880d101e 0x2d565fc8a7d0b22 0x40a003c00708c5 0x283457084031d46) (w 0x1d543ad858f0b12 0x29941e089e51c0a 0x250c44d83a10a0a 0x100e58c8d1a8207)) (q (w 0x196a231c4f50b81 0x33541f34a6589e2 0x2e1e0a88b8696ef 0x35c24e5c3c11395) (w 0x37025c6c4450882 0x8c2364ba3886a 0x3086620882e97cf 0x350a66fc3b91d0d))))) (q (q (q (q (w 0x297c0294ce799ce 0x89421a8b089a7f 0x34fa6a7c5f90bee 0x174c3e787c50e62) (w 0x34fe17f85c503f2 0x383a6a9c6650f3d 0x18d42fe4d5587e2 0x370604589449ae3)) (q (w 0x37c6211821b0bc1 0x37726fac0610bf5 0x14a702c4230426 0x1f1c5b587d50f2e) (w 0x7e42e287550eb2 0x11342fe4e0f85fe 0x38de5a183209c6b 0x27326b8c44d1ae1))) (q (q (w 0x2f92734c6330c6a 0x25c6e0462d8c5a 0x35ee31a8d7a9b83 0xf9c5adca2516b5) (w 0x2e8a743c3c3152a 0xef45e14ba3844a 0x1b8a74bc6a50d42 0x32ec14c46e38876)) (q (w 0x3aae75488809d3f 0x1a0e335868319cd 0x2db25b3c7f716cd 0x1d2441a4ce780f6) (w 0x3af604e88169d6b 0x28e275fc0810db9 0x2044764ec18602 0x68e2a681a291db)))) (q (q (q (w 0x12ca761ce010df9 0x7c418c4ec58162 0x2d6e5ad8af89d93 0x3d607a85550a39) (w 0x15561878adb0722 0x37fa765c0851289 0x1b0c4594dff8612 0x3b3e3628d5c9167)) (q (w 0x452575c50b15d5 0xfc420a41158d96 0x111e1f98446882b 0x2e32738c3f31ce1) (w 0x5244e54b8d87e6 0x14e0fc80529397 0xf82594cc771651 0x2043d04ed186ee))) (q (q (w 0x3b4e26385f68f43 0x62276ac42d0bc9 0x2dac0294ed780fa 0x22c240405394be) (w 0x13bc27480109db3 0x13be68685ee89d3 0xf9a53bca770df9 0x19945844b5b96b6)) (q (w 0xdca0bac15102ea 0x544560437380f6 0x37fc5a48e129583 0x384e46883690612) (w 0x347276dc08f0321 0x2d8276ec5c70c7a 0x1b3c44a4edf844a 0x2f761168bdc9dc3)))))) (q (q (q (w 0x226c5fbc14b17ed 0x3b9670087669dc7 0x271c4e18b7d1a0d 0x1a9a683c7670ed6) (w 0x19cc3138365076e 0x10d409f85fb0bfa 0x270c4f38ad10a6e 0x3a0c46a4ee78afa)) (q (w 0xffa741c1e903da 0x3ba600b801b0022 0xe1a775cc3316b5 0x2e2a776cea90296) (w 0x60a5c5c08103f2 0x359418e4387870e 0x2ca218ec303028a 0x5141c34d659906))) (q (q (w 0x26dc0c143878a1a 0xc840ff87fe936f 0x12411c4eef9cce 0xee01d852e8473) (w 0x398a778c42b1732 0x171c54f4e6383ee 0xa2614483d49de7 0x2d6a168c2d10531)) (w 0x3d58792 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(3,633902377621581288099164848262),(4,207993875794555023565875363844),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(22,886396201694690895436865437737),(24,128450877253388956818538501),(28,8043667713235424002181),(29,117111143047301),(32,59243416400319521383055493),(37,6937351691901245574964989965533191),(38,10551960982613777399815),(39,1031441426616492230),(41,8621046651157975999391358970568708),(56,12101455965657785245703),(65,178283314408939000453610389508),(83,900812294652559497),(84,14295670931),(89,65894021054729772913016965),(95,761166616981053492),(97,4685909891718528237593),(115,124824616366432827151122451),(122,117661972979867),(125,14942159953224739758086),(129,74957311917710536981536821),(130,10920936384940078211079),(132,136345280520215),(137,10367534088020646502422),(138,15717068780757343856017412),(140,1153061706299728048),(141,1116979029519540358),(176,16321605477540953281576964),(186,31133049957879182753316889),(187,1121500773102297223),(188,117659959222405),(192,125907840344228),(206,389300641935232441916208542080267184160785),(207,3137893),(208,247718872306884616),(209,10404391531424638009371),(212,8080475631340185878675),(214,102265387180181),(215,65893393982524857099894924),(218,175926021431317),(219,8043501078399339872396),(222,62870636581021727692275848),(223,2810137),(230,262463237744553761983627837444),(238,28317776298909169624835092882556359134184931999748),(239,1040449724912705683),(240,77075810226505036154028182),(241,1153045214564393105),(242,140204444541154),(256,148380726297219542958095070402592029057028),(257,10773348927599370633253),(258,10773348923201055662084),(259,732948758531360015135107252228),(270,810742502202318980),(271,1026915284316102788),(272,1026919682362613892),(273,1026919682631049348),(277,17613609726801645310645872814238875652),(282,59485042142221567771490256506192969732),(283,252559716987521837668862312452),(284,10847144912193109417993),(294,819750800968704134),(295,1035923583082487942),(296,1035927981128999046),(297,123155772080213),(300,7261914757906635710466344683380773),(301,3800308532600855928854),(302,8412670175095459225798),(303,1121523314164293729),(304,2693503884329522348057),(308,6308091860250353609142682482032660),(313,136901278285876),(324,311992928758686608703401328670),(328,117111143178397),(330,3468379737509964488712),(332,102266259734690),(337,1603336999258267693),(339,10920801280799883427865),(341,105015844151461),(343,140753461969069),(358,136345280765975),(360,860289795288826018),(364,8523413684433464918150),(395,126035018141776923609833493),(398,3209972179398599802899),(401,16711606425),(403,7047484998006233858196),(404,55009703852667581214433288),(408,572004986935361567),(417,9408965499558397796542),(418,116558702321748),(423,841883854657747412419073966085),(428,100066027905078),(435,101717107875892),(441,2287612460463764455441),(446,1116994424628510761),(448,1148541614937079953),(449,126035017979635242799349786),(451,423386195406520339),(454,124258908332187),(455,959382182505652371),(461,169328750534692),(472,12685050012),(474,140754199961753),(490,4685896366076104794132),(493,105015575691437),(494,17047216310),(496,140204444491960),(500,57729159694451596352421896),(503,80273342496835),(507,69521425950599287018160262),(508,887298196832829572),(509,896305396087570564),(510,950348591616016516),(511,124804368744580),(513,262463237929012188374643032068),(519,1878057676241018957),(520,2951807851951399550984),(521,11953868503918762827780),(522,262473514794756239832910438404),(523,11953940565911115702276),(534,954875284611965060),(535,1026932878649892996),(536,1026937276696404100),(537,1026937276964839556),(547,262474119257666047147497807878),(548,1896029188494884872),(559,963883583378350214),(560,1035941177416278150),(561,140752589529248),(563,55617266207344130883035289),(565,12101951365465422479368),(568,1477234009259450376),(573,8449622213886123122823),(574,1116992771669549141),(580,15053020595190753755202),(582,923326993851793540),(584,10920927384338698674184),(586,140203035205839),(587,986377388634980484),(588,119860593524899),(591,193520556818509),(592,25502244917),(593,140754199961769),(627,262472305868950137102397882384),(628,1013429776953188485),(631,1400676115538296870),(636,7563957791726800871560),(643,1535760461839237140),(644,15237433991081509568534),(647,10367462027677024051225),(654,981902380739747986),(656,1148554259522642124),(662,107602257204514689204895780),(670,122608969900183),(682,619038331847659695132846284983),(684,1148541614736162970),(691,1878109352213757972),(698,119687567288493311217205314),(715,2555846082366163931527589801771038),(740,15436906723),(742,12618036865012607426579),(743,163281637965872),(744,8523413677835724071074),(748,1603336997245001764),(749,8781681617762845589669),(757,14130701413051953504329),(758,1612356293946564646),(761,2941225),(767,56829324605287432133439569433671221335),(768,169328347742228),(773,7859159753297432559769),(774,4685968447312595968073),(775,15384967400829514850329),(776,118211594215559),(781,1639370194458083372),(786,130307430383788),(790,4685896376522069377071),(791,1648378493358686254),(792,1648386740299874350),(800,1144045712428351662),(809,4685968444013389733913),(814,12618969115633971027999),(820,30528992813381748808515604),(830,140754199945369),(833,115461677160245397711233118),(835,1265563178176782358),(839,3468379745755899019284),(843,139654822838458),(852,13208332683068297371689),(853,9482775003198496850098),(854,9187433413538822389784),(855,141304090280127),(862,103366442524835),(864,5054844777042687893574),(868,1751936540138848260),(869,548888),(870,1769950938648330244),(871,572004987136565279),(872,1143983580423577623),(873,129659803073003585993244677),(874,1823994134176776196),(875,1842008532686258180),(876,7748447747163028619411),(877,139646432960567),(878,3579091732646768836616),(879,1751958533056086060),(880,1769972931565568044),(881,38387195238940657974698025),(882,3547445),(883,210015244501047),(884,214020291254243630300654520572190951052600703864324100),(885,3318029),(886,959366236432547868),(887,3481873),(888,124826092160020613624643610),(890,13208332681418425950249),(891,118211795656857),(892,3350805),(893,2629943),(896,3186971),(898,3514649),(899,3547417),(900,1396146124611698719),(901,4685864854624353722423),(902,3318043),(903,3350811),(904,3383583),(905,2048756128993477216217928327995414),(906,2547999),(907,3547423),(909,3252517),(911,3350821),(912,970634455073768626038872539142),(913,3252519),(914,38387896242242555199545369),(917,1157562005646721078),(918,163279154626568),(920,3547433),(921,14352044320389790793794),(922,14499618272979467206722),(923,10920927384338228887560),(924,14942340130748496445506),(925,1819512527466643500),(926,1842030525603495980),(927,15385134050510213890067),(930,11252991316006586122306),(932,69825498415135),(933,2287666510257906286612),(936,108210298332287599078989862),(937,2213848007114865426452),(939,3449143),(942,3547447),(943,13208364209366677250121),(944,828750302635253896),(945,279249567927812104),(946,80273342496875),(952,3547457),(953,210015244632126),(954,14315051745353585434628),(955,3318085),(956,119688342092277903713206338),(958,756685010740740136),(959,1026900988382969956),(962,3449161),(963,3481929),(964,3514697),(966,900800198816596040),(967,954843394345042004),(968,14610298737421724516418),(969,1143994578694602878),(970,963850593599782998),(971,13134536697925339521029),(974,1481731012152557588),(975,30528992889958886600376340),(976,84628017435285879810891796),(978,1076461478293684399),(980,828762948898250902),(982,1153045213423935648),(984,262472305868963647901279993884),(986,12618036865013211799574),(987,819735405523927094),(990,2287666507508657471496),(991,3514721),(992,1035908187637710950),(995,3416421),(996,3449189),(997,3481957),(998,196264503443464),(1000,7416419867934143488133),(1001,3449191),(1002,3481959),(1003,3137845),(1010,684627416702812184),(1013,1008886589873487968),(1014,227056332455986),(1015,810728206269186100),(1016,657604719426961424),(1017,3209981195945246973981),(1018,125909249663177),(1019,15385039458423552778281),(1020,1040455222470844551),(1022,3579091736498750930966),(1023,51177427936563469212387987540404125700),(1028,38387896273771052065603622),(1029,51177427936563469212387987541813526534),(1034,1013398437112283152),(1036,16644833365),(1037,1031441426616492168),(1038,6198754580444501057576),(1041,136354073264332),(1051,17114603727),(1056,180324806451241),(1057,1031448023216103557),(1065,32644723813294625893433412),(1069,1837528577726857282),(1070,7268841412844082880644),(1075,1116993323170717828),(1080,89464237222577360865640473),(1083,279256165802983460),(1086,1720444884026662999),(1092,80273342496798),(1100,3210012718392718598152),(1103,9150490364358582894632),(1105,118210788761747),(1107,13134545706772720951337),(1109,125908511531209),(1110,1396163716932059167),(1111,4685896380920115945494),(1112,572004986935042073),(1113,1148541614467260561),(1114,1153052361860325581),(1115,693271812246254257468029861894),(1116,1148541615004549255),(1117,12617996332616565071891),(1119,7859209291242790887558),(1121,136347965448279),(1122,9408969982265559056532),(1123,140204444131497),(1124,77075810226508334890238102),(1125,7859069664260307075112),(1126,2150190453584401461496005454520324),(1127,1396163716931960851),(1129,6789217058628868120709),(1134,139652338819167),(1142,2693494877130267500564),(1147,8486403092793753395252),(1155,4685896380920115945497),(1158,122060489285782),(1159,983027757818548728225922727940),(1167,572008835561480217),(1171,139650191056927),(1173,1396163716932083743),(1175,16644276321),(1177,14094753694022032130095),(1179,1153045214564819104),(1181,7859263343234412232836),(1182,8449559153044570308740),(1183,11363464594523139940357),(1184,109963377180735),(1186,136349240836228),(1188,8486466154740724072582),(1202,981901280825409620),(1209,262470492037476332793393266734),(1215,31133418915284153847300127),(1220,31132127521588059002183716),(1224,11363649245956354228265),(1228,210015244632123),(1230,4685936895723636596744),(1232,175925887426591),(1233,12618036868861838114889),(1234,12618036870511105556559),(1235,65894390187793823386845316),(1236,828761848849604741),(1237,855785096552554646),(1238,2150175607069896720337864199553028),(1239,210015244501054),(1240,1720444882952577055),(1241,1540282755446382614),(1242,1720444882952806462),(1243,3468379737509561810964),(1244,3468379737509561810952),(1245,3579060201952221798408),(1246,12618009843414641926169),(1247,11363577188362450542617),(1248,1148536116574019782),(1249,3383639),(1250,2810185),(1251,3383607),(1252,2287643984011888607252),(1253,382836208453279769),(1254,1144034165945630846),(1255,3416445),(1256,7564052382712138514580),(1257,180871340670984),(1258,130857387319462),(1259,1261055728110739476),(1260,1153061708313116883),(1261,140752589160593),(1262,10367398970685036765209),(1263,12655038443398636167190),(1264,1540282755446104086),(1265,1126024165952250003),(1266,11437373172956055117855),(1267,3383679),(1268,3137917),(1269,8264713354956952477751),(1270,1013428127551529110),(1271,959382182840926341),(1272,959382182841196677),(1273,1387137825643929625),(1274,1387154318519672857),(1275,1612349146651205702),(1276,117112082702489),(1277,1544781406935744532),(1278,25568968752),(1279,12950091770787864870978),(1280,140752589668553),(1281,125908376854661),(1282,210562987049040),(1283,101715093651496),(1284,13245226163519336554518),(1285,270242368673054728),(1286,3416405),(1287,1153045214564835488),(1288,1040455773166575782),(1289,2892097),(1290,127008761045158),(1291,169878707732528),(1292,1040449725517078678),(1293,115465033918161135642271766),(1294,2892085),(1295,117112082899145),(1296,1031441426146336915),(1297,1720444884831944759),(1298,3137857),(1299,1040455222470705287),(1300,8449626715836416032917),(1301,689132662241525788),(1302,117111747322004),(1303,136903425769556),(1304,140752589496480),(1305,6198795141428650868776),(1306,1116976830227316788),(1307,9371635122109512581172),(1308,262470492037476332793191841836),(1309,34088417640484),(1310,959370087072440467),(1311,176473294159880),(1312,7933005284632488460420),(1313,14430150804),(1314,175930383663135),(1315,4685743240939995267094),(1316,21476401329),(1317,1035941177416278183),(1318,112713432350856),(1319,3416373),(1320,98966516277300),(1321,25692699239112873404039188),(1322,959379434061930643),(1323,1148522920622260386),(1324,25703202864),(1325,270245118056202276),(1326,140754199945385),(1327,3383655),(1328,2941285),(1329,1720444883154198590),(1330,1153051260737888432),(1331,15384967400829514850324),(1332,1144045712428294318),(1333,1153052360450875589),(1334,1126021967331434643),(1335,115465033918152339079282710),(1336,1153052358303129765),(1337,139653010145365),(1338,3210012724991399206937),(1339,1265541735216627734),(1340,3121509),(1341,109961632555080),(1342,210015244443679),(1343,270242367599198216),(1344,122060220833942),(1345,2693494877130267500566),(1346,1121498015665127448),(1347,7416311777694326096017),(1348,11807069258436193099836),(1349,208915397443637),(1350,85772108308504),(1351,8523413693230765883526),(1352,27649359932),(1353,2150158272886700134584116373004294),(1354,571990141716283430),(1355,1071983720074371111),(1356,1261037034399662085),(1357,2629929),(1358,116553870204983),(1359,1031448573777617060),(1360,1017933926403367090),(1361,112713432334472),(1362,117111747321992),(1363,21475229725),(1364,16711491737),(1365,2089209),(1366,274854729019115366590001463342),(1367,3449175),(1368,139652204839009),(1369,1121496374854353048),(1370,9150598490336890831049),(1371,1724930340168548422),(1372,3579091732649990455304),(1373,3579091732649990471688),(1374,3137847),(1375,38387896201690914952200230),(1376,83568722632727),(1377,122060220211335),(1378,1121496924677243028),(1379,3449129),(1380,1387141674270367780),(1381,69824827228191),(1382,1603349094557589540),(1383,828762948898160788),(1384,12618144956902162448454),(1385,1040455223679312073),(1386,1396149973036736550),(1387,11437553330685045162015),(1388,846844077627690166491336065044),(1389,1126024165750956215),(1390,14093997089282956124184),(1391,116558433886232),(1392,3514711),(1393,2810167),(1394,10920927384338698674214),(1395,981897982156111924),(1396,14294753301),(1397,1540281106178498585),(1398,69822679785510),(1399,175925887311889),(1400,4685909874126006566943),(1401,1387155418165714969),(1402,169328347856916),(1403,60150848751903525773131908),(1404,279256165802983444),(1405,9445804942310728138925),(1406,1400671166997774358),(1407,1153052361793077452),(1408,833265998501306502),(1409,1148555905367113890),(1410,67077457559612),(1411,67077457485872),(1412,26297162157928486757777430),(1413,1400667318371532822),(1414,954810955395948567),(1415,16711590041),(1416,2695465),(1417,3579060207452397428767),(1418,1720444883154165815),(1419,846763051944345621),(1420,1787965337157812228),(1421,1153052361792815276),(1422,1261048030589820948),(1423,1261030437330010129),(1424,136343133036567),(1425,1017933926738911410),(1426,279253416688271382),(1427,12101392913613734617113),(1428,115457101795687044351639596),(1429,140754199961781),(1430,1121527164602957950),(1431,125909249663140),(1432,846777897297813668),(1433,32039670517597262464794668),(1434,32947139744644019507281964),(1435,2941237),(1436,1783483730447679532),(1437,851279847053607069),(1438,1035941177416278159),(1439,1771072099553237975048),(1440,153940822007828),(1441,2531609),(1442,12544240880419607224340),(1443,14430150852),(1444,828761849185280148),(1445,15975263202941212065817),(1446,123151745278007),(1447,1860056471401062438),(1448,553976843054014486),(1449,1121499673590669476),(1450,2576128489249363536905600749707295),(1451,140202833346705),(1452,93695551328666361425813529),(1453,4685896367176086364180),(1454,124808865546388),(1455,8412530502476195242009),(1456,2287643984011888607240),(1457,2793753),(1458,11437553313091718209561),(1459,3726548580652896616489),(1460,2810165),(1461,3481897),(1462,1771072098453726330888),(1463,1265559329550417942),(1464,3210116313280386637844),(1465,118211795779732),(1466,846811137941312940441556729943),(1467,279256163923689480),(1468,1261038134985170951),(1469,1441275032503812151),(1470,3449113),(1471,2629913),(1472,279249566853939220),(1473,1396146123605008409),(1474,117651435364375),(1475,100061396803607),(1476,1265540635704983572),(1477,30528070408622419048865812),(1478,262474421489161483201370275844),(1479,14295908373),(1480,16711590057),(1481,92369446510632),(1482,1603340847750209572),(1483,16711606453),(1484,1031448573777313925),(1485,1540278906014556182),(1486,140753461944496),(1487,4685720713594532995080),(1488,10920801280799883444249),(1489,127001042673703),(1490,15237506057473788264470),(1491,8301940165559205372040),(1492,1153045214363574432),(1493,16711950520),(1494,17047216301),(1495,127008962560166),(1496,117657945956485),(1497,196271013724220),(1498,1013428127752904902),(1499,123709756727494),(1500,1261055726500126728),(1501,118210789040275),(1502,1117010917370028164),(1503,900799093062967305),(1504,896317493198864519),(1505,314470321470415540720478142508),(1506,103367843486942513972305945),(1507,1860056473280561207),(1508,1071983720276615343),(1509,175930383761439),(1510,123155503554584),(1511,8523251547150365376687),(1512,136904298651817),(1513,127008760733831),(1514,1153061708313157822),(1515,1022418282630906004),(1516,1153052361591693488),(1517,1013430327111630998),(1518,255041945254959779763485745174),(1519,9371774752393350267028),(1520,103915594285212),(1521,8449437547608159715461),(1522,572017632124321840),(1523,12101392913613734584325),(1524,1040445876621869191),(1525,1148541614467727510),(1526,1017928977191755954),(1527,572004985458786335),(1528,77075810226509984157679766),(1529,8301827554674377588872),(1530,13208332683068834390054),(1531,4686022481711024300057),(1532,572004986935042070),(1533,130857387729094),(1534,100066027610166),(1535,9445881505702812680354),(1536,126454307012669),(1537,109961632350269),(1538,93701196901639459355156502),(1539,1130533264211607716),(1540,1720444882482872351),(1541,16711606441),(1542,1396163716931960863),(1543,6493974569610130817105),(1544,846777897163571333),(1545,32039854985043497655443502),(1546,14647012062339038109700),(1547,64079746868077093224218708),(1548,10404368998033204142103),(1549,767607451451952784539962777622),(1550,13208364209366676987945),(1551,1153061709117513823),(1552,614081131044552416204174696464),(1553,936859236700397703),(1554,945892588104301574292467490895),(1555,8412670171246765342852),(1556,1261054626988498963),(1557,1396163717401862163),(1558,1396149973036507155),(1559,9408956492909435797708),(1560,16643514423),(1561,16644038719),(1562,117112082702493),(1563,1148536116574019785),(1564,117112082702469),(1565,99135643833552435346219033),(1566,17614238560735380151456110419145769004),(1567,1860056471401062422),(1568,62871559003799854209179781),(1569,119996218156275477900419097),(1570,1261048030589820950),(1571,76774722469722402436710526),(1572,11437553313092724842521),(1573,12987985061900918005828),(1574,3137817),(1575,14130629332913430413334),(1576,1400689311288770615),(1577,13023973324872827199510),(1578,25502244924),(1579,118211795656861),(1580,16644276285),(1581,1720444884831576111),(1582,532378595771699729860166623240),(1583,262470492148165809933201719312),(1584,1040453574143393993),(1585,25390246441303524251942918),(1586,63473212927221098099327446318045315116),(1587,195720251220004),(1588,1396146124343336982),(1589,1612345298225864751),(1590,1261054627659587589),(1591,110514207334535),(1592,1153061707843240112),(1593,1603340847884836932),(1594,1008926177124515936),(1595,210015244607582),(1596,1819512527466668073),(1597,10551960975468025602070),(1598,14094852773211485651023),(1599,1071983720075550921),(1600,1612345298225651719),(1601,14094897809210108289103),(1602,21475876923),(1603,1261038133911388179),(1604,12101501004952929615880),(1605,207993875794555024665588318212),(1606,8523395679379461947524),(1607,108312969494662),(1608,114362699792517),(1609,210015244632158),(1610,7932919706338728525852),(1611,21475319839),(1612,3456759802610970293228846808983953707041439748),(1613,1333088032240345093),(1614,881501563282706316697627066372),(1615,1040449725718405270),(1616,7564011834922329342097),(1617,210015244501039),(1618,140203236311206),(1619,968391031027835037),(1620,1783486482179801134),(1621,175925014814737),(1622,195720251220036),(1623,1720444884026376251),(1624,64382089111547529435299997),(1625,269902968788186869195566759980),(1626,1837529677708247086),(1627,194065480204296),(1628,16644276309),(1629,127008761110703),(1630,981902380337037398),(1631,29059178555),(1632,1445725307562344510),(1633,1603336999258398793),(1634,1396146124410314777),(1635,1148548762098712766),(1636,9150584977888808198276),(1637,968389382095954055),(1638,9408956488511255027847),(1639,25703202876),(1640,572024229194088508),(1641,279256163923705876),(1642,176473294143496),(1643,1860056472475123774),(1644,140204444147893),(1645,117661972045910),(1646,1116922946707988488),(1647,1819512527802261548),(1648,12101519016052702380037),(1649,10920936392636995239944),(1650,1040453574143418569),(1651,1771072098453726330897),(1652,906280312266797301755026128942),(1653,1040449725382860936),(1654,136354073288905),(1655,4685909874125201203225),(1656,10551960978765486694414),(1657,3969679664935280474793129573946818688950059052),(1658,959377234837176453),(1659,176481749901320),(1660,279245718563225617),(1661,125358553464929),(1662,8191322758107861549202),(1663,116560447152182),(1664,17114800312),(1665,1121512867796861012),(1666,1612345298024800335),(1667,11843201538727361036295),(1668,138004683088038),(1669,1148554809681100897),(1670,2941239),(1671,122408425186410819356295234),(1672,1765480330611507246),(1673,21475205137),(1674,1585320400517718047),(1675,1261021641035620359),(1676,140202431144134),(1677,1783483730783207455),(1678,1148554810150936802),(1679,1076486768202145926),(1680,1585320401457192977),(1681,175930383761463),(1682,17614096561584327188257083268694155310),(1683,9445746397715132653728),(1684,118211795460249),(1685,1035950524204638342),(1686,125907840303268),(1687,1153047412648550576),(1688,6789226075723727536263),(1689,1540298698834763798),(1690,999917328870596761),(1691,8781690611767021191318),(1692,63778253305456582278062212),(1693,69521167673658758919274630),(1694,828750302635262087),(1695,32644797613767974375989252),(1696,125909249466541),(1697,1121527164602957921),(1698,1585320400987488287),(1699,129757876101284),(1700,129757876101316),(1701,118211795796118),(1702,1121527164602982497),(1703,589329282504243935254789111830),(1704,1040449725382860996),(1705,30528513261094473547677716),(1706,262470492295739760873408970758),(1707,1153051262080065712),(1708,968391031162069127),(1709,1603340847884836900),(1710,1153045214564786336),(1711,12617964804669589348377),(1712,1126026915805282482),(1713,1387141674270367764),(1714,945892580172179107348673708076),(1715,14295908485),(1716,10330568523584068886553),(1717,123708548612232),(1718,175925551824927),(1719,12655038445049581330454),(1720,127007486189734),(1721,175926021627933),(1722,117111478526085),(1723,14906410421716219519017),(1724,8301863581822666064020),(1725,127008761307337),(1726,1148544913740783817),(1727,1153061709118496990),(1728,21475344437),(1729,9445881514501254799550),(1730,1153061707440578750),(1731,1603336997177827369),(1732,1333088032106094600),(1733,9408879933364501004454),(1734,15033081886),(1735,720662262378037309),(1736,1040449724913057928),(1737,7859141737249454194841),(1738,2924853),(1739,3210102802479491235860),(1740,16711139395),(1741,11363649242107862130708),(1742,279256165937201174),(1743,279253417023914006),(1744,30240126787606),(1745,175926021529617),(1746,1040449725181534344),(1747,887310291930628229),(1748,1914069978505052168),(1749,1720444884832075831),(1750,17114800353),(1751,122060220809351),(1752,122060220833927),(1753,170978085101599),(1754,3468235611326772363289),(1755,8523413693780588937384),(1756,2040033),(1757,69219342056134121580953732),(1758,1396149973305188390),(1759,1153045214564425881),(1760,1117003218775326857),(1761,215426352508498191853126230041),(1762,1396185707164639254),(1763,1144037465621381325),(1764,1261048029516054545),(1765,1616862088905768998),(1766,262474118076966323544475885574),(1767,113812943962248),(1768,120410818699412),(1769,138003609215111),(1770,1153045214363123867),(1771,968373436022988947),(1772,1153061707440644304),(1773,14295400595),(1774,127008962543780),(1775,1071983719337238694),(1776,8191322730618124664967),(1777,11437553330685045284889),(1778,122060489285767),(1779,999917329071923353),(1780,549710364806472495737670254724),(1781,4685968444013859700798),(1782,8523427204579471048872),(1783,15033081923),(1784,1031448572972146821),(1785,1031427681043259561),(1786,1040455772025315463),(1787,8818579612809165349060),(1788,1040455773166313607),(1789,8707894651362471149736),(1790,9187437916045448609949),(1791,1031424932129742981),(1792,15237433991081979469849),(1793,9408852905718818726041),(1794,1040457421494231173),(1795,270246217567690774),(1796,31133566520765789206003734),(1797,136904298651829),(1798,31133418915280303409061913),(1799,93997782959226897801060393),(1800,13134536697925339783204),(1801,77078171616918101954863252),(1802,1261030437329993745),(1803,950360688592978068),(1804,69218825511269061470101669),(1805,117111478493317),(1806,1031441426817818788),(1807,1071983720276877513),(1808,1022421581635739802),(1809,11437373172956055117849),(1810,14093884496543895789647),(1811,63473212966837898922990863073946206239),(1812,10330559516384411435016),(1813,8486502191235465855176),(1814,15237474523479968129046),(1815,7859141725702904152197),(1816,11363505130768278126597),(1817,126034243319974085320417305),(1818,1071983718800367782),(1819,1265544484197007380),(1820,12617996332616565317651),(1821,262463237744567271133242507268),(1822,4685909891719534927894),(1823,124826276812127629019258942),(1824,1333121018059104264),(1825,269899643688726556959907684358),(1826,122406174390860263425384454),(1827,314470321470447065917869735980),(1828,1013431975439237265),(1829,14647106653327127003140),(1830,15089828501747556081668),(1831,208914457518133),(1832,119989097659022580941733892),(1833,1328620168083259436),(1834,1819524075560099884),(1835,1396207697866973206),(1836,792375319181330021054232731685),(1837,10330568516986596392967),(1838,1261055727171215367),(1839,756652568838610967),(1840,208915397386285),(1841,6004321182253595136336352428212229),(1842,25502253115),(1843,1387164214124453908),(1844,1076487319165960318),(1845,123708548628676),(1846,14905446623357811671084),(1847,824258248752439446),(1848,262470492369558262365773406226),(1849,1040455772025577607),(1850,10920963408737201324040),(1851,140203236565190),(1852,1153045213155139737),(1853,1783483732259881026),(1854,14906410433264178659372),(1855,15089733919010300411908),(1856,1153061709118496958),(1857,15503483006),(1858,140203236565158),(1859,572008833749540902),(1860,981897982156128310),(1861,1035947774888738918),(1862,125909249400996),(1863,125909249401001),(1864,101167217795220),(1865,828750302635261975),(1866,125907236135076),(1867,7748194942240954539450896461873196),(1868,981897982156013608),(1869,1819512527668027438),(1870,92369446215720),(1871,8523413677836462293154),(1872,8264952076524132671509),(1873,12617964804669790478343),(1874,1603338098971279396),(1875,725163654659670032),(1876,1261055726500126740),(1877,10330933333846187515924),(1878,6862949995027451101320),(1879,756652569845366807),(1880,101166009729078),(1881,1387164214124494893),(1882,684616968858730520),(1883,175925887344677),(1884,15089819494548301324294),(1885,1648378493358686271),(1886,905307646935154704),(1887,29319919473868719998050324),(1888,2150158270771006118239079124811820),(1889,10367493555622657843225),(1890,8707800064226497896593),(1891,1116978479696093205),(1892,11363464594523139973161),(1893,9150274191577006022788),(1894,136345952182359),(1895,1121520017173192864),(1896,1148554809278111897),(1897,1071983720075501775),(1898,71335072920924164893999236),(1899,1261048029516038161),(1900,936859236700463239),(1901,5903647236803349586053),(1902,1148554809681158351),(1903,6161491774034134876168),(1904,8486074287140001980471),(1905,9150157084788662091801),(1906,11843233081519421972505),(1907,1022608294668062850242853920850),(1908,124809201172684),(1909,9150157069393687126036),(1910,3468379744107034255380),(1911,6247244631740855176926266120110086),(1912,125909249728645),(1913,1040457422299799716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749861,get4 s2749861 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749861 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bd62e382131731 0x189c2fe89d516e9 0x197c4da86a1076e 0x279c4e1857d1dce) (w 0x3560dd80d496eb 0x6ee1cb83a30e75 0x286a1cbc4fd0905 0xe8e5e285091746)) (q (w 0x251227ec1230fdd 0x3adc19045098246 0x279c1d14ba3873a 0xe8e2be81511386) (w 0xfe25e2c3c114e9 0x109424c80170036 0xfd429a4eb78856 0x13046544ee787e6))) (q (q (w 0x130629d8a1b121e 0x32a6037843d1371 0x11b2390c6cd0e41 0x53c6544ef7893a) (w 0x14dc16589b49953 0x772165c4c11436 0x2b420eec1f903e2 0xfea260c3f307ea)) (q (w 0x106428a85130932 0x14a422684550842 0xff250dc4810906 0x14542fd8bd303d2) (w 0x14bc01a84750ce2 0x29ba50dca1b0a52 0xf0c6e28d6f157a 0x279c1654a6f8afa)))) (q (q (q (w 0xef463c42cb9386 0x77277cc3ed07ce 0x77619e800305fe 0x16a6245848f0b51) (w 0x3bee2c3850b0a6d 0x1b2c36486f3022d 0x2c640ad890e8de7 0x38e62868e389dfb)) (q (w 0x1bcc0b0850d0a6d 0x129c265801682c3 0x3c061cf8d229dff 0x2e560fc8b951321) (w 0x2ba63fb8ae90641 0x224265ac73d1969 0xc441b24f039796 0x285e50b89909e0b))) (q (q (w 0x318a783c2ff1321 0x149a784c3210606 0x293c4fa4f0b8a26 0x41c6b48eed0dfe) (w 0x60c5a18d629ad3 0x293c4e18ad89ddb 0x2b660c186ff0dfa 0x14b628186630a59)) (q (w 0xbfc0ae8afd1159 0x271c4e1865c95fb 0x20bc03e89569e1b 0xc1c0718db49e1f) (w 0xf6e14583da9b6b 0x1cc43728c9b1b35 0x7e469f8d5b0f9e 0x2b4269fc22d05fe))))) (q (q (q (q (w 0x4fc7044d5b8cce 0x366e1ae835f044a 0x17ce5fa85f30e6d 0x41c71bce370311) (w 0x274c2374f11873e 0xd2c33184ee93a7 0x1f441844ef9612 0x5d433384ee9613)) (q (w 0x3c4e6868c1c82eb 0x35fa6cacd950641 0x2045dc4f158b36 0x2fd278cc9571e2f) (w 0x2d644c94f1b845a 0x10342ea4f1d938e 0x5447764f1f83f6 0x3c860a58ad89ddb))) (q (q (w 0x5d2791c3050399 0x8b421d817582a2 0x3c9e074813a9e4b 0x3ca670086fd1771) (w 0x1e82795c22d12f5 0x7e47884b899712 0x3cbe24c83fc9e5b 0x3b0e1e08ec31d51)) (q (w 0x3ca2798c6670f69 0xa52799c3c30b22 0x1ce463c42958b22 0x3cde0dd8d769e6b) (w 0xefc79cc2e307d5 0x1fc6c44f379e6e 0x4dc4194d8983de 0xf440ae88ae9067)))) (q (q (q (w 0x3ce61e38f389e77 0xa6279ecf0d0f71 0x38e43794f3f85e2 0x3d0620f85269c73) (w 0x3bf235ec6bd1149 0x1fda77ec90f02aa 0x1fde0fc89911e12 0x2a62784c0751c99)) (q (w 0x30942d94f4380ea 0x266a612c9e71386 0x2abc5684f4598ee 0x3d1e64184b7101e) (w 0x1a827a4c93d0a4d 0x4ac42c4ebb9d76 0x3d3627084889e97 0x1bca1e9c3d30d4d))) (q (q (w 0x3c3444e4f4f8056 0x14bc42e81949ea3 0x18143af898e9ea7 0x1cd41648d109eab) (w 0x34467aa875f17ea 0x3d5608580fd0dad 0x2a7a7abca990da9 0x2c9a7acc1e703da)) (q (w 0x7642dc4f5b8876 0x3ee07d81ba9ebb 0x6ee241805d08f1 0x30fa51bca3710ad) (w 0x33827afc59102ba 0x42c36a4ce180ee 0x53c222853a9ec3 0x22ee28688ba9ec7)))))) (q (q (q (q (q (w 0x8d621d85cd0469 0x117a724c1d71c91 0x3d962fb85f900ca 0x21da7b3cbd30321) (w 0x1b5479b4f69873e 0x270c52f82349e6f 0x16cc03780770f72 0x1d0211ac43b1576)) (q (w 0x38f236fc2ed0dbe 0x35bc699474182a2 0x1c962be81510e4a 0x3512699c2951135) (w 0xe747294e3d9e7a 0x2b941f683bd0472 0x1cc40fc83eb04ce 0x319211cc7711e72))) (q (q (w 0x21da1cecb290d16 0xb9c63c8e550602 0x279c79c839c90ef 0x1ee420284370ee2) (w 0x16cc55c8abb0f86 0x164479d439d8afa 0x1fce3f98920880b 0x2c1255cc1d70b79)) (q (w 0x199c3cf4ae58742 0x19a60fc84090cd2 0x319c3e588031515 0x1e7e304860303f2) (w 0x2412401c13917c5 0x2aac4cb4e539516 0x144429f4f3b9336 0x3dae2c288969e7b)))) (q (q (q (w 0x2fea656c4091959 0x27a45454f6d8c6a 0x2b961e48ae493d3 0x18243018b2b120a) (w 0x3cec44b89970d8a 0x2e5c4cb4f6f923a 0x180c4f48c769ee3 0x3dac48286098c12)) (q (w 0x27dc5308c6693d3 0x27a2633c60503f2 0x3cec7b7897d1ee2 0x89c11549e9923a) (w 0x39ec2b086f28457 0x3cee3658b190f22 0xe8444287490e55 0x12e433185348e57))) (q (q (w 0xf0444c4f6b9a0a 0x8ac60a834a9133 0x305617f80fd0216 0xf3e1e782311011) (w 0x17e42fb80650499 0x5040a386d69013 0x7b433b4f6f8912 0x1941b24f7183d6)) (q (w 0x3dd6225853e9ee7 0x20439b82bf04cd 0x10246394f7783f2 0x3dd62ce8f749ef3) (w 0x39aa693c59d1a4d 0x6c00883f9134e 0x19c429f4f7b802e 0x32de0408cb69efb))))) (q (q (q (q (w 0x3dfe31e84570bed 0x3e060b7816d07f1 0x3e0e0c380210305 0x3e16119844502e9) (w 0x282e17383a51415 0x12467887151819 0x158c0048045808a 0x1bf46da8f83030e)) (q (w 0x5442bf8f0d1d86 0x3e1e2b284888e2b 0x3e2627f82f701b9 0x3af60cc8ebd1115) (w 0x3e2e73b80651d09 0x3b227c6ceb70a4d 0x19d42944ec98752 0x58671c81609f1f))) (q (q (w 0x3da172c2e518bd 0x38e628c831102da 0x15a43c78ca70039 0x1d244464f918ac6) (w 0xe843a44f938742 0x1fc2e782669f2b 0x1d2468145cf85d6 0x23ec1b8888d0742)) (q (w 0x1b141da4f97961e 0x3e647cb895c9f33 0x2e9460f853a9f2f 0x152c6884c1f9386) (w 0x270c52f8cc30f6a 0x1bfc37e84b90f8e 0x179c4dc818713a6 0x7922a5c43b0b8a)))) (q (q (q (w 0x5ca7ccce810cd6 0xa54446417381d2 0x302c470843b0102 0x3e5c4238aab12d2) (w 0x204c43b82389f37 0xe7426d8b290e72 0x24a404081f91416 0x15742b2833d12c6)) (q (w 0x211c2be86850742 0x2e5c47d42399f2e 0x25a460588e10472 0x8e6555895f1f36) (w 0x1c9c4f38a7d1119 0x1b943e48b94873b 0x184c54588071002 0xbac41385010cb6))) (q (q (w 0x7e41ce826705c2 0x23ec36283a10d0a 0x20455589691c16 0x8e44ae8f97108e) (w 0x2f444ae439d92be 0x8e61ce88e10472 0x293c4e189f50f69 0x41c0c186ff0dfa)) (q (w 0x1f265af88e2873b 0x209e33486631689 0x27d60f481ed0bf5 0x2b9a5cac8bd08a2) (w 0x28ea5e8c5a50b46 0x2302705c2ff03f2 0x235444487491b72 0x2c3c3f783a11556))))))) (q (q (q (q (q (q (w 0x3e6e00a800f0032 0x26260fc83c31311 0x20e641c8f9b11a1 0x7b40f48015151d) (w 0x3e6e25287b0951f 0x177a2cac9ff0b29 0x11a24ffc1ed03ce 0x1652234cd050872)) (q (w 0xee41f34d058c52 0x3e7e26384609f3b 0x1a5c24985511c55 0x229437683389c57) (w 0x7b40f38b2e9f43 0x32be1e68cae965f 0x1eda413c10f104d 0x14c3a64fa38e4a))) (q (q (w 0x357a029c2ff0e8e 0x167c5404b6996d2 0xcdc09b83b29f4b 0x79c0f5828d0d7a) (w 0x3e82146c8a5052e 0x7ac1c983a1074e 0x367a0f5c1e7002a 0x158c3c746bd85fe)) (q (w 0xd240378f229b3f 0x1d5c0c38f83185a 0x43436a475796fa 0x2047144f2381fe) (w 0x15742bd8a389c53 0x2d8c5a24fa18aca 0x8d25b1c5050f42 0x8d6331853302a2)))) (q (q (q (w 0x36ba299c59d1b5d 0x197c29c4fa78b32 0x1b3607e86cc9f53 0xc6158e230011) (w 0xa444854c2b867a 0x2da44df429192d2 0x43c7904b698a0a 0xb041dc8fa09e43)) (q (w 0x3e861f683e70b66 0x3eae07e81f90639 0x21ea7d6cb0f1215 0x3ec609b8faf8ad2) (w 0x3ece4cf8b911215 0x99a7dacbab1305 0x10dc4dc42678e5a 0x3cdc004472d8af6))) (q (q (w 0x1bf46da8b791f06 0x15fc7008ec30ece 0x3cde0a489471336 0x25da7dbc4571ed9) (w 0x25a44938f371486 0xcbc4788fad10ae 0x3cde485836b1246 0x25627d6c0690901)) (q (w 0x22727dcc9951e4a 0xa4443d4f379e6e 0x3cdc33f42918ad2 0x260a79bc99f1f66) (w 0x267c79b8fb39b72 0x3eee20f82209e6f 0x3eea5c4c2ff1711 0xea7ddc5271ace))))) (q (q (q (q (w 0x107c49e403b807e 0x3eee01d82211f76 0x149478881af10f5 0x6be42b85150a26) (w 0x3e47dec3a11c6d 0x2047a481af0a52 0xa3c15882b312b2 0xec110821d1f76)) (q (w 0x215c478831503de 0x2b245a18186835f 0x18742ee4b4382a2 0x3efe19189229e93) (w 0x248c17f89271475 0xdc40f7889d124f 0x10ec2774fc18cfe 0x3f040d744ef845a))) (q (q (w 0x136c3fe41af933e 0x29dc0c34fc18af6 0x249a53bc06f0466 0x267c44e81ef1816) (w 0x6be4b48f37035e 0x249e2fb84d30a7d 0x61a671c08119c5 0x311a79bc06f00a2)) (q (w 0x37d416c4c4782da 0x2ed622b8bb49beb 0x111a1c7c515071d 0x345c1764447897e) (w 0x1b8436a8743029e 0xfb41f382c10e76 0x1b8624e8416897f 0x39aa486c5991219)))) (q (q (q (w 0x192c2414d1788a2 0x3f0e095887a9cd7 0x14ba020c42b0081 0x41c57c4fc58256) (w 0x130c3514fc785fe 0x1444f38f3b0dce 0x15bc3b3802b0202 0xf9c51d8af91b3a)) (q (w 0x3f1c34282ff152a 0x2be27e3c3a70786 0x3f2e1e18fc985fe 0xd449d4fcd81f2) (w 0x3f1469e81990a52 0x1b0c638403583aa 0x3ce4687873a9277 0x269c225801098e3))) (q (q (w 0x269e65b85b28897 0x147c2b48a2b0a51 0x32de212852e9457 0x2ca7e7cabd15ad) (w 0xb7406440b3891e 0xb765a88b048193 0x2b2a5a8c1d913b5 0xb6c14c4acb85d6)) (q (w 0x1d743e987509fa3 0x3f4e17582648ea3 0x196c32c82b71fa1 0x11746ac4fd1870a) (w 0x2f565ea8d429fab 0x8aa07ac0f50719 0x1d444074fd7860a 0x241a3a8c6a31026)))))) (q (q (q (q (q (w 0x155c34b49078afa 0x34ba2abc38d0cee 0xc4c07b4d2f89e2 0x15042a886769fb3) (w 0x144429480e901da 0x18746a44fdb8b8e 0x11827efceb71fbb 0x322230cd191bca)) (q (w 0x1bc58c40c989aa 0x3e2c22f44d580ee 0x27644e04de59cee 0x6224e0c4cb098e) (w 0x9e03980cf004e 0x34e27f0c9a51471 0x122c6e34d39812e 0x3aee75d86a49b8f))) (q (q (w 0x150a7f1c5c71bf1 0x5b41b04fe588ba 0x392c3c84fe78622 0x392e2be86291346) (w 0x3fa628884530a85 0x31ec39d8f830da9 0xfac6428c2d074a 0x1bf43ae871707ce)) (q (w 0x1b9c61f88130ece 0x10c48288f507a2 0x4fc41e8ccb11e6 0x36bc2b98fe91106) (w 0x2f4263dc51111f2 0x36bc63d890b143e 0x150a63dc51111f2 0x14442298c7b02d2)))) (q (q (q (w 0x15e451c4c7b91f2 0x36e451588fe8af3 0x3a5a515c5111212 0x279c5b58e410aba) (w 0x1a142b286fd0e06 0x149c6e3842e9fd3 0x1b1434f85111ace 0x4d427e4feb8cf2)) (q (w 0x15a4430852909fb 0x14447f5846518f6 0x3fae33c86c511fe 0x290c27e8d671e4d) (w 0x14447f58db11502 0x3a41fd4f279456 0x36c679e8db11502 0xa7c0a080770dd1))) (q (q (w 0x29145e581830312 0x1dc43838717190a 0x1a9427e88130086 0x15a42ae83c910c2) (w 0x36c407c85731106 0x22ac47c8d671486 0x229448288f51e4e 0x1b1447f86850a22)) (q (w 0x2424515883d0cf2 0x3c9e164873a8dd3 0x14ba215c42b16e5 0x23e463d841909fa) (w 0xb1c25e8a3896e7 0x1f0c6788b830b66 0x1bf43838711138e 0x334c0c183a50732))))) (q (q (q (q (w 0x23d4521855d01f2 0x2f4424d8573120a 0x20f40a4859f11fe 0x220c47983c11456) (w 0x2942163c6e91216 0x167c47f8bd116e6 0x802528c6e91216 0x17545938ce11896)) (q (w 0x1f1c3c387c318e6 0x171437f87030e0e 0xbcc1b781e08403 0x207c04081bd11ae) (w 0x3e44528ed70312 0x17c02e89030402 0x35644808fe5086a 0x10042128f81094e))) (q (q (w 0x359c521852709fa 0x126c452890511ea 0x28ac41e8bd1058e 0x21842ae8a510a22) (w 0x242c2cf88ff0ad2 0xf144b941bd8dd2 0x78664b83eb07da 0x290a0dec1bd1211)) (q (w 0x14446b382019b62 0x6f645281bd058f 0x3452179c1d70b71 0x13543c846e989b6) (w 0x28ae1e18da2914b 0x35c06d81d30175 0x10847c08c9e8177 0x3409380b281b7)))) (q (q (q (w 0x11d46ee40b383aa 0x171c13882750bf6 0x1b3608586cc94a3 0x30925b9c4b71ed5) (w 0x58c3c74bd18afa 0xab41684c2582ce 0x14640b842ad870a 0x312e2f38d1085a3)) (q (w 0x10342858c811c95 0x330c2ea89a30a76 0x203c3e38aaf0fa6 0x10ec2e2857d101a) (w 0x10345f345d58c1a 0x330c028850b1c96 0x2fd44d1875f0a76 0x1f1c2be843b0baa))) (q (q (w 0x1f4c3c28aaf101a 0x104a2eac5c5101e 0x13341a14413804a 0x51c201434388be) (w 0x51c58c44038282 0x1154739475f8282 0x2a8628d8aa097cf 0xc2419a83570db1)) (q (w 0x2f2416d83648db3 0x1fd422f42db8492 0x17ec2678c7b8036 0x146c28c80130b8e) (w 0xe141a983349903 0x35ec00d43858612 0x177c256842d1987 0x15544d5832b0bc2)))))))) (q (q (q (q (q (q (q (w 0x1454336800d0b8e 0x3ce28d80f30a32 0x3cc1c28c810bf1 0x31ea077c5c701de) (w 0x17e41b284cf02da 0xe2c34a80130bf6 0x171c18480ef0cee 0x177c2568cc281e7)) (q (w 0x26ac1978a290bc2 0x3cc36c812501d2 0xe341c486950716 0xc242e380ef0cee) (w 0x9246a0829881df 0x3ce07780190b8e 0xd8414c832f1d19 0x6418480e905b6))) (q (q (w 0xcae2e380f301de 0x85c2ef82b70671 0xe3640c8966870b 0xcac1c28a150531) (w 0x171c00c80ef01e6 0x28a45f140ef8612 0x2fb2079c21b1be2 0x124c19c82990a3a)) (q (w 0x177c22f8a290c3e 0xfec005821b1be2 0x17dc5e481e90496 0x3bc18485c70bf2) (w 0x28a45f383f88657 0x85c1c285e1007a 0xf607783090b8e 0x177432186450b6d)))) (q (q (q (w 0x14742a7848f085a 0xd941c6838b0cee 0x17ec5e0806306d6 0xc242e38be70496) (w 0x25121c2c32b01de 0x1774256c6431656 0x171c1c283f90a3b 0xf414c832b01de)) (q (w 0x442a785b6870b 0x18d432186450cee 0x10a419c838d0712 0x17842ef8a2906d6) (w 0xe1410d8df101e6 0xcac18485c70532 0x37c422f40f3807a 0xb6c2fd806307f6))) (q (q (w 0x171c07982490c7e 0x3ce19580ef0612 0xb6e3218b2b11a1 0xcac07981e70bbe) (w 0x3d6454740f38b8e 0x3adc7a480168657 0xd941c586770a26 0xc242fa845f00c6)) (q (w 0x171c65d8d410532 0xe1631a80f30656 0xe2e125821b1289 0x153e2f08b9907f1) (w 0x153c3218b2b0715 0x3bc1c285fb0496 0x1774079832b0b8e 0x17ec125854f191e))))) (q (q (q (q (w 0xcac07785c7070a 0x86c2a7438581e6 0x17e42fb824b07f6 0x3cc19580ef0b8e) (w 0x37c420f851c8657 0x3cc195838517ce 0x17da079c0ef0b8e 0x323c1fd85dd095a)) (q (w 0x171c077854f0436 0x27fc16d85f88657 0xb6e2e3832b03d2 0x42195c45d1ce5) (w 0xe161fc84290c6a 0x17842ee821b0959 0xf414c8b23070a 0x17ec2fb89f50492))) (q (q (w 0xcac16d80ef0612 0x3a7a1c2c5c701e6 0x178421480111646 0xc2401e83fb0436) (w 0x171c19582db01de 0xf6079838508ae 0x3c0f38b2f1b75 0xb6c1c28451007a)) (q (w 0xf62e380f30656 0x1a8a077ca9b054d 0xa9e34280f394b2 0xc245a488c917bd) (w 0xe1651f8a4485b7 0x149a1c5ceb70bb9 0x116c6c544ad8cea 0xc3c155451d8496)))) (q (q (q (w 0xcc5ae8d428a9f 0x11fc27f86470146 0xfe423f455588f2 0x123c2d345f587f6) (w 0x140455c463f8916 0xe060eb83808c8b 0x127c2d9855d1879 0x1b662b28a388d2b)) (q (w 0x39ec07f810d1631 0xf94150869c81ff 0x141c29149ab874a 0x544585834c8a0f) (w 0xb5c1264a3f8a0a 0x13f609b84fc94b3 0x270254dc5171f4d 0x4d402049c18b4a))) (q (q (w 0x115e22b89268083 0x32d2493c2ad1fa1 0x12647bd4ab98c0a 0x2cbe21b8fc09617) (w 0x243a16dce9105b5 0xbac673490f9dce 0xdce175837296bb 0x3bf218ec0fd0639)) (q (w 0xa1c1724bc99dce 0xb960a68a76850f 0x34923fbca4f0fed 0xfd411a4287850e) (w 0xfd627d893a846b 0x29de0a882ff1a9d 0x3f725f1c6031ca5 0x1a4478a4bed8836)))))) (q (q (q (q (q (w 0xc440d44c3d8d86 0x2ffe52b8bfe8353 0x17e2535ca6b15fd 0xb3e3358b03059e) (w 0x3edc569841b1615 0xa2c5f04b0b9a2e 0x29f45128bca97c3 0x276e36289da98f7)) (q (w 0x6240c3814d1d71 0x1de424484d51903 0x3ae464347798b02 0x320403b806f0dae) (w 0x321e31084b29903 0x108c2f04cb5816a 0x5c22d8f6c8847 0x1d42661c5c71e92))) (q (q (w 0x2c3c47c4ce18786 0x33c62cf8dae99cf 0x333e1e18ccf1b55 0x14da688c1231bb5) (w 0x5446af8447888e 0x1d408681849a2b 0xcfc4d5822a9a4b 0x8ae18383050cc2)) (q (w 0xcfe1e48cc11795 0x1f9c28584070e71 0xfc475d85370596 0xd32165c9e71386) (w 0xc1e183490456 0x1b84236422b867a 0x9c4240440788de 0x14144fd87b48dc3)))) (q (q (q (w 0x27ee2828b448fcf 0x33061e080811e51 0x38a26accedd1bc9 0x6fe28287b5037e) (w 0x1e76282879d1eb5 0x362e2c3858d1aa9 0x19a43d186651695 0x1e8e08781f9104e)) (q (w 0x294a413c36b05b5 0x1dc472c4a539aa6 0x1f0c5e84b4b8eba 0x3e226a9c6fd0e0e) (w 0xbac3b14daf815e 0x1afc3198bd49b63 0x297c4d28c4a97ab 0x159c37f4c4b9386))) (q (q (w 0x36ee28989f88acf 0x2bda714c2eb1649 0x2bde184812d023a 0x2faa729c30906c1) (w 0x139a5f5c1650a32 0x622273c55f0ad6 0x189272cc1831e12 0x328a15cc2b90962)) (q (w 0x3bdc23744b18afa 0x1f843f1873509aa 0x1b0c500446f8c62 0x1cce39987748fc7) (w 0x104a3bac4551845 0x318c45b8e590ef6 0x6f447d44139cba 0x10dc64441bd8ac6))))) (q (q (q (q (w 0x242c20288829847 0xdec4798d011107 0x247a631c17b04aa 0xc146ce4c898afa) (w 0x5446834e738732 0x270c5cd83489a0f 0x109c2974b9b938e 0x3a462008f5a9d1b)) (q (w 0x220e555888311e5 0x2bfa74fc2f71e7d 0x3c8c39d4ebb899e 0x36e40de88fe9dbb) (w 0x204c3b88a2a837b 0x3b9e19e8ab29457 0x1ed4342857d0595 0x12245558e4d1216))) (q (q (w 0x24f4480840d1846 0x1bf438189c30f0e 0x140c07c81350312 0x15a4293852f10c2) (w 0x2414040855d0aca 0x95420088fd11ea 0x23fc0de856311f6 0x1d439942cb9b72)) (q (w 0xe1c2098d531fd2 0x2404555890b0afa 0x24145f3893d1206 0x23f4631825511ea) (w 0x149c33885650aba 0x100429784fd01f2 0x23ec2b488611aea 0x36e447f81bd0ac6)))) (q (q (q (w 0x2b9a165c2cb11f2 0x207c26384f31e16 0x1a403d848308fe 0x36e447f856311f6) (w 0x149c7dd8e1c8827 0x23cc644827289e7 0x6f447e8db911fe 0xb2c46b84fd9816)) (q (w 0x398463e8c648597 0x273c4e189e71e72 0x1f0c3dd87b90ee2 0x32fc40947338d0a) (w 0x16ca40fcc651472 0x3982479c57d1e8e 0x27f61d282e713fa 0x26bc573ca251e71))) (q (q (w 0x23cc39c8e55103e 0x23d4482855d0e66 0x1a144fe857d0aca 0x12c2631cdb911fe) (w 0x2f42258cf39144a 0x2f463b3876f0f7e 0x2c6403a8b8f0311 0x39745e88c851672)) (q (w 0x1434258881f1aa6 0x27f463185030a16 0x2414342857d0aca 0x158c47d88fd11ea) (w 0x23fc0de84fd11ae 0x282a139c2731b72 0x28e472581f383e6 0x15f47b18abb09c2))))))) (q (q (q (q (q (q (w 0x13ca568cad10a16 0x2b4447c8c63883e 0x270c25888f5120a 0x240c71289af077a) (w 0x15f464986271a9a 0x242c4f3868511fa 0x23ec13989011556 0x6f427e88d70ac6)) (q (w 0x23da482cdb911fe 0x189c6a6890518c6 0x242c2be89e71926 0x23ec13989011556) (w 0x36e447f84fd0ac6 0x353247bc1bd11fa 0x5c7ad89030c6a 0x10943f7851311f2))) (q (q (w 0x7c6888529083e 0x3e464588610a5e 0x39740c381890ad2 0x23d447b86fd0f02) (w 0x23ec13989010596 0x23fc27e88d70ac6 0xb2e0de88fd1b72 0x20447c841f0825)) (q (w 0x23ec13989010596 0x23fc27e88d70ac6 0xc8c44142739b72 0x6f447e8273107a) (w 0x199c50486f4837b 0x2c52139c4ef0cca 0x320424442cb9456 0x136c21b8aba8827)))) (q (q (q (w 0x274a27ec81f09df 0x135465487ef8b62 0x31ca41ece4d0dae 0x3a5c30b8e6114f2) (w 0x1756342857d0baa 0x2b6a0dec1bd1211 0x16ca430c2991606 0x49c76d488389b6)) (q (w 0x235e07c8b40824f 0x52c45d8f831719 0x202247ac57f137a 0x31fa15ecab9057a) (w 0x37dc45a48099efa 0x13462688b3c91ef 0x2ca224cc4990895 0x32f22bbc68b0aee))) (q (q (w 0x283a345c4a9098e 0x14cc00b48f98b42 0x171c6a045339536 0xc141e6838291f7) (w 0x15fc4d343838d1a 0x20262288808879b 0x1bca47ec36905b5 0x3674015815302b2)) (q (w 0xf0417f8a3b15f2 0x24061e08fc891ff 0x3672481c3890531 0x24166b7857d13c2) (w 0x1a8c54584c31965 0x1b944f38807135e 0x2d2c56449098e8e 0x1694617490b8dca))))) (q (q (q (q (w 0x231646281bc9413 0x364a507c3071fad 0x27ba515c30906d2 0x29b452049ef826a) (w 0x26c251dc6910b46 0x582536cc49157a 0x4c451641618056 0x2b4622784789577)) (q (w 0x2ffa39fc3030e7d 0x25c6b54adb8b3e 0x1641b1441d883a 0xa2c3124b0380b6) (w 0x3e041fd84789653 0x112a59ec16f02da 0x2d060b68bbb121a 0x31612380c505bd))) (q (q (w 0xd12123c2a50641 0x159472343458ac6 0x248c7ca88849697 0x19e43958916985f) (w 0x1cae33c86c5037a 0xcbc29485130715 0x18d42b185df1226 0x1b1448b8d430c86)) (q (w 0x19e433f85c70e56 0x11746fa8fe48e57 0x2abc6ad83189893 0x21f4409880f0dca) (w 0x3ce474d8ef898c7 0x2a86550801a98e7 0x20d263ecf95111d 0x322e42b8c7f9f2a)))) (q (q (q (w 0x6f265ecf97108d 0x31f44bb4cbf9916 0x32fe01e8cbe9ab7 0x1a742d984b71965) (w 0x15944e787bf18aa 0x203440883f30aba 0x1a1443e857d18c6 0x14a407c8e369adf)) (q (w 0xe2c4a685130102 0x7bc4ad88e3083e 0x154434b438b8bbe 0x14646b085410aa3) (w 0xcac7c08c8f0622 0x158c0d78d6f0716 0xfc147829b197e 0x177c6fd81e703de))) (q (q (w 0xc8c33c86430bba 0x79431a83a11816 0x189c01e81bd0b96 0xe2e39585c71a86) (w 0x323c18885191ac1 0x2c1a65fc5c70656 0x10a40084b078d0a 0x35be3308a8a9ac3)) (q (w 0x224270ecc7b1119 0x260c1d08e4798f6 0x2b963428ae49c97 0x32fc7c085511919) (w 0x187c2ee85df007e 0x15462e381e5051e 0x18741878b2318e9 0x3edc2a88dfb0532)))))) (q (q (q (q (q (w 0x23042e38cbb007a 0x391c4b545519b72 0x36e44c183a10aa2 0xf40de85c703ca) (w 0x1cac605838b0e56 0x154628288b08717 0x20f211cc2391295 0x1cae08580fd1ca2)) (q (w 0xdea27bc4f70b81 0xe9439e483d862a 0x32fe6b7831a9977 0x2ba60fc8a4f15d1) (w 0x13f25e7c3d9179d 0x15f425885650aba 0xb9c17186949adf 0x37ee2bf8c9707da))) (q (q (w 0x1e44244872b1cb1 0x16cc24f855d09b6 0x39742388a99135a 0x2ba437f87830f76) (w 0x1cae0fc831d0102 0x1e424d6c3a115d1 0x3f40be84d5165e 0x16cc26c8a1a9c8f)) (q (w 0x3b6e12f85429ca3 0xf3277bcb5f0379 0x198c52943cd8296 0x19c450c46698cd2) (w 0x13fc64887ea94a7 0x1da4577882b18de 0x2eec1d08321149e 0x1e8c087894f08a2)))) (q (q (q (w 0xc8c4254ef983f2 0x1da47814ef99df2 0xe84555898315d2 0xe2c4bc8ef912ba) (w 0x2aac7254ef9922e 0x2392725cef912d6 0x392e48b8e4b1816 0x392c77ccb970379)) (q (w 0x8e44ad4e4b922e 0x392e6dc8e4a8473 0x201c54586131511 0x1a1452786e50ed2) (w 0x2d7c41f4a898742 0x33fc7254efd961e 0x30be5558c2e9e07 0x3bf40de4f099c96))) (q (q (w 0x1cce39988f29dfb 0x27f42b2855d103e 0x207e342857d0962 0xb8419c8a711635) (w 0x89416a82611676 0x4dc19484350bfa 0xedc31980811152 0x7945ea867306b2)) (q (w 0x20fc40f892304c3 0x246448e80030cfa 0x6f41c58f031dfa 0x207a194ce4b1e12) (w 0x19fa40fc91d0006 0x207c49148f3950a 0x3c2477e83290d7e 0xca61c589191c96))))) (q (q (q (q (w 0x15f4258856509f9 0x1afc13044fd93fa 0x23cc04084fd1246 0x392c0de8efd0a16) (w 0xe2c48c891d0006 0x986194865f1e06 0x95427ec17b1565 0x14b2285c261062a)) (q (w 0x218c3a6812b0f96 0x20fc1d085691322 0x199c13081f90a16 0x24647258f030652) (w 0x2c3c0de42618716 0x3bbc50e86948653 0xe845ad83c7077a 0x39545e88d808a17))) (q (q (w 0x3f436b86d50912 0x32a42b2850b0216 0x2ab2285c55d0afa 0x279c3df887d1906) (w 0xa0c73087fb100a 0x142e2b2855d0a16 0x6f2296c12306b1 0x236433f8375185e)) (q (w 0x3a22130ce4b04c2 0x6f232fc4eb09e2 0x22147ca8569192a 0x2aac4918e4b0a3e) (w 0x244a40fcf03122a 0x11342b18e890832 0x296250ec4830902 0x35c426b827100b6)))) (q (q (q (w 0x19fc20c8e890c6a 0x287423c85631226 0x392c13089110cbe 0x22fc0c6837a89af) (w 0x14b41fd418d80ba 0x158c489852f0066 0x287426b805d08ea 0x244432f8e4b1152)) (q (w 0x191c2fe403384c2 0xdec04682450902 0x4dc095847588aa 0x27bc6888529092e) (w 0x244433c867f1152 0x33fc26bc3590a26 0xce72582610066 0x135e13084d71c95))) (q (q (w 0x934296cb290ca9 0x287402d82711602 0x169c32f86351ae2 0x19e435f863f09ae) (w 0x392c2d7838b0cfe 0x207c29882611222 0x158c72540338066 0xce0198f0284c3)) (q (w 0x135e34a84711a1d 0x2045058c731e72 0x10240fc86688b4f 0x1a542c182888c7f) (w 0x3ddc6c085a71472 0x1f0c1cd85650aba 0x293c5b587870ede 0x1bfc38187050e0e))))))))) (q (q (q (q (q (q (q (q (w 0x1c82144c0811416 0x197e04087371e6e 0x19a63dd880d1ac9 0x28e408584430da9) (w 0xe6c1908be30e76 0x15743348a4f139e 0x3eac4fe84b10aca 0x7e42be86850742)) (q (w 0x1cca1f9c3f3037a 0x264455c8667090a 0x18143348a4f0736 0xfcc63189fd0aca) (w 0xe842ae84b103f2 0xfce2be81bd0d0a 0x2ab46398a2510f9 0x31ca221c4b10e72))) (q (q (w 0x354c75f80e11eae 0x110c26d872d17a2 0x24d44c385650aba 0x15f40de83f31952) (w 0x302c01944438102 0x6f47ca888a890b 0xcc725867f06d6 0x1e0c420865e8963)) (q (w 0x19a60fc86ff0e52 0x1e243df876d0b4d 0xa2432f872f16d6 0x293c3e3839b1b0e) (w 0x38dc07e810b0cd2 0x224c1d0808103f2 0x179c5af81bd1f2a 0x197e72589e90716)))) (q (q (q (w 0xdac0de8f951101 0xcc725865f0cfe 0x19fc63f8a848cbf 0xc8c2588e4b0cbe) (w 0x239a258c033090a 0x236c34288eb0a16 0xe2c2f38443090a 0x110e72584b1062a)) (q (w 0x3e5401983231069 0x3e5444584431c96 0x110e0198ef91c96 0x12164358133182d) (w 0x26ba258cb970065 0x3e4a285cd81144a 0x12c40de8e4b04c2 0x2e5406d85548cbf))) (q (q (w 0x392c29884511faa 0x19fc1b783230cf2 0x31f472540db8066 0x197c06d84b1037a) (w 0x235c24047218886 0x1bf43dc86471ca2 0x92c22a8b750bfa 0x110c32f86790066)) (q (w 0x92e72587210afa 0xfce75483f31101 0x261c4738e4518e5 0x60c02383f3126a) (w 0x394407c8189070e 0x2dd43b386fd0f72 0x12c40de838b0bce 0x110c32f867f06de))))) (q (q (q (q (w 0x392c390857d0066 0x13647d68188808f 0x1ee472885b301f2 0xa621f9ce4b0dfa) (w 0xec405c83910576 0x3da05cc12301d6 0x192c00d80b91ba2 0x145427584ff0c9e)) (q (w 0x10846ed83f88173 0xc8c125836f0aaa 0x19e40f480330cfe 0x197c725804704be) (w 0xef414340f78886 0xf9c1f6849f0aee 0xa643b787c30536 0xe4438287071aa6))) (q (q (w 0x62436e83b10742 0x3dc07c812301d6 0x1a0c05c848100d2 0x270c4f384c11e8a) (w 0x106411083f907e6 0xd5c1a885550842 0x7a4124825f06a6 0xe2c2f3824b008e)) (q (w 0x6f423286790d7e 0x19fc1b783230962 0x15f401984430cbe 0xc8c63f87211c96) (w 0xcc72584b1037a 0x2e659e8a18808f 0x309c3388bd30f25 0x114406d8a191776)))) (q (q (q (w 0xcc0238c470716 0x3ef206dc6790d7e 0x6f407c808103f2 0x302c1b5852911e2) (w 0x9844b4867f0a22 0x263401980db12b2 0x19e435f80470716 0x4fc12f8f0481b7)) (q (w 0x60c2408793076e 0x1bfc27f87751b02 0x1ec4d688310ed2 0x25640fc8e3700d2) (w 0x302c47883a10e56 0x19fc1b581bd1336 0x251c06d89770066 0x1afc1c5898d1c96))) (q (q (w 0x1e4a075c0470cf2 0x14a4338851517ce 0x1cac4ac80eb01f2 0x23c41b581bd0742) (w 0x26340198c0b0cfe 0x392c4cd89470716 0x1afc02380db12ee 0x38433440db8cf2)) (q (w 0xa240c38e3715d2 0x21ec6ba89590102 0x7c47881f90ad2 0x158c4b480db1816) (w 0xe2c4c68e4b0bce 0x6f41d0899b128e 0x1afc0238033172e 0xc8c42b40db8cf2)))))) (q (q (q (q (q (w 0x1afc023803301b6 0x12c68a40338cf2 0x157c4e389c30e0a 0x26fc3a3874f0ad6) (w 0xe842828151021e 0x3d44e88e18808f 0xa6459d85dd0bbe 0x171c6a086370c86)) (q (w 0x36e32384808097 0xcf45d782d900b6 0x3eca075c5c70066 0xbfc57a40f58ac6) (w 0x88632185de81ef 0x3ab2125ca5101b5 0xe4c1228df91c42 0x3e44518af90bea))) (q (q (w 0x22742a983c11486 0x108426489cd07ba 0xcf46c88da50902 0x6f401982ff11aa) (w 0x25a467281af1722 0x14a2130c45101ea 0x23404c87931146 0x25a4288845104c2)) (q (w 0x1b6c53a426181ea 0x9844bb83a110ae 0xcc5c881bd1552 0x14a408f837a84c3) (w 0xa2628a833d0152 0xd4603d82eb14fd 0x25a433f82610511 0xce2144c03301ea)))) (q (q (q (w 0x1e4a1a9c30d024a 0xdea049c093010e 0xd5e70d852f0272 0x17d21c5c5691305) (w 0x235423f845506ae 0x4ac09b837a8763 0xe2c289887b0a52 0x120420c84eb139a)) (q (w 0xec421085f508aa 0xcc19e867f04c2 0x3d44b488d50512 0x2f4c1fe438b9b72) (w 0xcf429383570ce2 0x235423b867f0066 0xa241c580f512d2 0xe4c1a843b184c2))) (q (q (w 0x215c1bd81510672 0x1e4c29580970cea 0x11e44bb8455031a 0x2354019833d1aa2) (w 0x3d44b4867f035e 0x24c418826111e2 0x6361d882890716 0x21ec382876f154d)) (q (w 0x286c07c813702fe 0xdec64f897702a2 0x1e4c045805910ae 0xbac1d8818d0842) (w 0xe2c03480931062 0x19fc13088f10512 0x3d44b48033067a 0x3d47d889688127))))) (q (q (q (q (w 0xcf427e418d9306 0x3eba130c03304aa 0x63413088570256 0x6364c180f512d2) (w 0xb844bb8edb04f5 0xfb4034813f02a2 0x1c143b481890306 0xe846b1874f149e)) (q (w 0x2e440de8033035e 0x23c407a8aa910ae 0x25a407c8525031a 0x9ea0c6c98301ea) (w 0x109c1fe824517a6 0x6f453b86491cd2 0x140c33885150a26 0x23542948b910cf2))) (q (q (w 0x6345218977035e 0x3d44b48aa910ae 0x2c2453f42618066 0x5441d082e105f2) (w 0xe2e14e84be8513 0xc647c183ed01fa 0x293c38287671ac6 0xc3aa875b138e)) (q (w 0xe846ce83b9067a 0x23c21d8c2ff02a2 0x95c1a5426184c2 0x1bf45a18a7f138e) (w 0x2040a881870742 0x95e0de82ff10ae 0x28e424d8e691a9d 0x266c19e800305ce)))) (q (q (q (w 0x2ebc4c643f38066 0x14e44c88225086a 0x271c4e18a4f0696 0xfcc1f687670ed2) (w 0x36742ae83bf0772 0xbfc0498959165e 0xcc36883a10066 0x49c04283fc87e7)) (q (w 0xfcc0de44278322 0x14a428986710a06 0x260c521897704c2 0xfce07a8969031a) (w 0x110e1bb8e170a51 0x39a46bb849b0e71 0xce46a1855d0726 0x14a433a86710a26))) (q (q (w 0x1cb44cd833d0006 0x2040c387050ede 0x215c0a8809312b2 0x290c4bb81af0886) (w 0xfcc01980f512d2 0x36e44c1818d04c2 0x1a542d88fa0831b 0x1c1c0fe876f0f86)) (q (w 0x1a40c38b430e0a 0xefc1dc822504f6 0xe841448e230696 0x9860de82ff0762) (w 0x3d44b4818d168d 0x9545c882608513 0x26344cd833d0006 0x3d40d7818d1bba))))))) (q (q (q (q (q (q (w 0x24c4ac803302a2 0xa244bb8db91306 0x95c18a829084c3 0x634019826111e2) (w 0x25dc6dc898301ea 0x5ec04989590512 0xc647a887468127 0xe8447882ff03f2)) (q (w 0x25dc33f8377037a 0xa246dc89831552 0x6340d78ddd131a 0x24c42b803301ea) (w 0x3d61ed8b1a8127 0xfb20c6ce8d0021 0x1d9c18c8c550716 0x271c52789cf0e0a))) (q (q (w 0x42c07e87550eb6 0x216c54542578742 0x270c62a8fa90e7a 0x1bf414e857b139e) (w 0x2d0c53f89b90dfe 0x8dc0248055030e 0xefc1dc82570696 0xcf400183a114ea)) (q (w 0x42c07e82ff02a2 0x1562f3803304aa 0x60c37f8a4f01ed 0x156019815100aa) (w 0x6f211bc3b91ce5 0x95e0498055118e 0xe8441a856911fd 0x340452e8379037a)))) (q (q (q (w 0x98601985630d7e 0xc6418d815f02c1 0x1d743728aaf1b8a 0x1d242b48813101e) (w 0x984049857d162a 0x6f41d0803305fe 0x3ad4144416186ea 0xe840b088491556)) (q (w 0x23fa0b0c375037a 0xde40b042618742 0xa266dc884a82c3 0x58633f837902c2) (w 0x337c0af802b0da9 0x233c18c831b1d66 0x1d743728ad50696 0xa4617f833d0006))) (q (q (w 0x5821c5cd010125 0x2af46e241618ac6 0x150c2b9813f0d4e 0x189c1d8c3c30a7e) (w 0x5860b0828887b7 0xcc22883db0bf9 0x586554816087b7 0xd321f9c9e71361)) (q (w 0xcf40018349141e 0xcc1e180928887 0x12c631e8d8288ef 0xcc23b8dad1699) (w 0xb8c50b861a88ef 0x1ce455687dd0506 0x1a8c2a484a50986 0x204c25fc69d0dce))))) (q (q (q (q (w 0x6f417f890b100e 0xcf400185e7161e 0x23944be84770512 0x24c342803302c2) (w 0x189c15e44779556 0xe8419442bd8bce 0x33ca144c28908ee 0x315425f42a38546)) (q (w 0x1a1448588071026 0xe8417f833d0006 0x2ab42a686f088ef 0x24a25fc4c31572) (w 0x36e414444fd9556 0x15a441985288513 0x14a2292c8490a22 0x101441a452b8a26))) (q (q (w 0x136457f45398126 0x342c41a85a91c7a 0xa242d786bf0c66 0xcc29c88490066) (w 0x14e22a6c5cb1092 0x213401985c703ca 0x11da29cc8490a9a 0x2f4c5f4454d8786)) (q (w 0x155658785388aa7 0x3e5423bc4771101 0x24c1e18555037a 0xcc2f385c703ca) (w 0xe2a2bbc28902c2 0x1af40de8377080a 0x15dc44983c102ba 0x24a1c5c5390066)))) (q (q (q (w 0xcc2f381e50a9a 0x25b42e38555037a 0xe2e0b0838b11c6 0xf045878e0b0379) (w 0x584471838b0a72 0x2f54049438b8066 0xa2401983b70786 0xe2e1c5888e8a73)) (q (w 0x13f22bbcacd1515 0xf9c3b389e7162a 0x14e42aa81bd0742 0xe2e019838b0512) (w 0x150c2fe813f1cad 0x158c29288468aab 0xcf45298db68a4b 0x3ce455c45a98066))) (q (q (w 0x2c3c29245b1990a 0xe2e144838b0a62 0x2aac049874908ed 0x179c1c581bd0742) (w 0x14e4144803302c2 0xa2664484fc82c3 0xa621c5c1610066 0x23ec5f686371542)) (q (w 0x1e5416c830d099e 0x37c445e8033067a 0x115407544778b8e 0x238c5af8d4d08ee) (w 0x19e45c881610716 0x3ac5fd438b837a 0x11de6dc896a81d7 0x3242292cb9b0ecd)))))) (q (q (q (q (q (w 0x3ac12e44e989d2 0x1d74692822a81d7 0x1ebc3b387fb0dfa 0xf0c0a88d5f1736) (w 0x27ac4ae422b8a0a 0x11dc33c80930d8a 0xe2e55580330716 0x204c323875d0aa9)) (q (w 0x24c6e386e701d6 0x14fc44883c10ae6 0x114419e8db70ce2 0x2382075caab0066) (w 0x15565af85398ac6 0xcf46f6853102c2 0x3aa324cb910066 0x2e441c586491b72))) (q (q (w 0x333a075c1bd0cf2 0x2f4c23f438b874e 0x44797464988aa 0x1e543a08e828c9f) (w 0x197e21a83fb0fd6 0x33e2334c4eb002d 0x20ac35f80930786 0x239463781610066)) (q (w 0x14a41fc80f908aa 0x19e42898f0b13e2 0x1a0e5c888c10152 0x149c20c8d71002d) (w 0x1b4634185fb0ce2 0x16c2408a4d0cd1 0x27c2334c6830da2 0x19a416c87eb0ce2)))) (q (q (q (w 0x2a45c88033067a 0xd5e21083568cd3 0x2a43f584550cd1 0xcf45c8867f06ae) (w 0xe8c27e46698066 0x54407c81830dfa 0x17da1d1c1610066 0x14bc33885131dfe)) (q (w 0xe8c5af46838a52 0x4dc7798b9302c2 0x19fc5c88683065e 0x1a0e32984fc8747) (w 0x1b460b0803311c6 0xcc368868316bd 0x17f43138b9102c2 0x120402c805b0b52))) (q (q (w 0x19a45c883a3009e 0xe8e1ff82d8809f 0x19fc1ab80a9009e 0x13e019833d1722) (w 0x13c22884550cbd 0x3ac6dc80a906ae 0x584019833d0cfe 0x2d7a027c1bd1722)) (q (w 0x17e4298864313fe 0xfec12f8679151e 0x5843f5877d07fe 0x370c4b540eb9722) (w 0x350c12fc8e5129e 0x14bc22f8401099e 0x4e428186710a22 0xcc21a80eb1872))))) (q (q (q (q (w 0x3ae0548b9102c2 0xcf461c867105b1 0xe8c0758b910066 0x2e44019833d01d6) (w 0x1ac46e340eb8152 0x22421abc42f05b3 0x1afc04983a3880a 0x10be33c803312d6)) (q (w 0x2e4401982890f91 0x10be217828982c2 0x18445a383570bf9 0x2c21785111e7a) (w 0x8821abc67901d6 0x19fc33c8529065e 0x3adc66142218b8e 0xcbc6ee442f8c6a))) (q (q (w 0x144c217445f8a5e 0x3ac1ab8bfb0442 0x19fc75b845e86af 0x1004144825e885f) (w 0x117422d8513085e 0x140c1ab843501d6 0x97e0b080331722 0x253c4b5850f0f41)) (q (w 0x14bc07c828911ca 0x140c289842f04be 0x10d45c881610066 0x3ac1ab845d08b6) (w 0x25ac4ee87a084bf 0xcc14488e5129e 0x117421a8b9102c2 0x149c20080eb06ae)))) (q (q (q (w 0xa2612f852901f2 0xa242e382210bf1 0x3ac1ab806504be 0x1a141c5886c81d7) (w 0x4e401d8e168443 0x36e4075425f9872 0x1bf2075c04f037a 0x25aa144cdc91736)) (q (w 0x2d7c47343578f92 0x75c27b438b92f2 0x116e6fa8544885f 0x1de424484db1bd5) (w 0x156c19e80031902 0xfac1738c7088bb 0x279c3b78caf0d4e 0xcf400186fd0e0a))) (q (q (w 0x50c22e445f8786 0x11761e1845f188a 0x15ac21e85871525 0x2d8c115891f0e16) (w 0x25e44ae897d11ca 0xc1ab8c89129e 0x116a22fc33d037a 0x130c2d8445b9efa)) (q (w 0x273c4f389ab1b56 0x1e2c3c187810ee2 0x15cc22d8435164e 0x1024342833d0bce) (w 0x12dc209445b8786 0x1e142af8b271876 0x204c40787070ad6 0x2394204845b0dce)))))))) (q (q (q (q (q (q (w 0xc4a7895d12fa 0x1554019833d02c2 0x13c22f85310716 0x2e440b08db901d6) (w 0x6f433c86bf0126 0x225c22e438b8066 0x126c4458881111a 0x35246a3821b085a)) (q (w 0x35342c286270c86 0x24c0198b9102c2 0x2f1a209c6790d7e 0x8dc17386fd057a) (w 0x5242c98385030e 0x239404086851122 0x5846dc8413129e 0x1afc049833d1722))) (q (q (w 0xaf62e380330cf2 0x2244209c149030d 0x20437388130e0e 0x5846dc894f11ca) (w 0x1afc04980331722 0x306a216c2bd0cf2 0x1c1c2d58c8d027e 0x1a9c5f288130eba)) (q (w 0xa6459185390786 0x351c0f3821b064a 0x353431386370c86 0x36e47db82bd085a) (w 0x24c5c881610cfe 0x171c01986790d7e 0xcbc02541e791f6 0x189c32182211a8e)))) (q (q (q (w 0x58433f8c891a9a 0x19e435f80930066 0x13c1c581e7151e 0x28a2110c0eb037a) (w 0x21bc5fd804b065e 0x2394115856d086a 0x8844b5895d12fa 0xe2c2e381e7151e)) (q (w 0x19e435f867f0126 0x2e4402780eb1b72 0x12e0de81610066 0x732027cb9f1121) (w 0x3ce46168b7918da 0x1dc43ae8707190a 0x3ae1e1833d0006 0x22020e6c9c70885))) (q (q (w 0xb8459241e78e2a 0x8ae00b864e8443 0x2be215ec56910d9 0x92c70f4325872a) (w 0xcc19e84511bda 0x3522125c6790cfe 0xdec52886791cd6 0x12c18a8033067a)) (q (w 0xe2e33f816102f6 0xe56239864717f5 0x1744189c3131541 0x154c240865f0032) (w 0x3814747838b072a 0x2fb46bd837b14a2 0x171c33f86790496 0x12c18a817b067a))))) (q (q (q (q (w 0x26da125c1610066 0xe2e15e81510afa 0xe564be8fc710dd 0x14a407c81230716) (w 0xcc025843508a2 0x2aac049851b02c2 0x17ec13880da885b 0xcf41bd842d0bee)) (q (w 0xc540b0817b0066 0x36e33f86790096 0x10ca216c1230a55 0x6c006824b01b6) (w 0x116e28d852681b7 0x25744b5897d008d 0x58402a8cda808f 0x9c46c840558096))) (q (q (w 0x154023445d9422 0x179c1bd845d00ab 0x5840bd8033067a 0x116c232804b062a) (w 0x36e33f801b01b6 0x116e2fb864704b9 0x179c22d845100a9 0xdec33c824b08ca)) (q (w 0x12c18a8033067a 0x116e0b0817b0cfe 0x197c00884211e15 0xcc06d845108aa) (w 0x17d222ec45b02c2 0x17ec122827119ea 0xdec22d845d13ea 0x5ec019833d01b6)))) (q (q (q (w 0x19fc025831502c2 0x179c02a40db9af6 0x119402581610066 0x116e66d896a80ab) (w 0x11c1bd8c8904ad 0xc540bd833d0bce 0x19fc0b080330096 0x2242023c46508b6)) (q (w 0x31d468c809314da 0x15cc02581610066 0x24c536888c84af 0x58401989651a32) (w 0x95c2b185730096 0x114429f825d0992 0x36c338824b008e 0x1204138837a8497))) (q (q (w 0xcf426984c90bfa 0xcc025831502f6 0x114429f867f02c2 0xfe430883da84af) (w 0x290c5a38d6701d2 0x95c7748d190126 0x7b402584511432 0xcf423a42578ce2)) (q (w 0x5ec33c867f0066 0xf6e025831502c2 0x10b41ca8c890579 0x12c2938d6707f2) (w 0xf6c27e81610066 0x95c33881ed1dd2 0x1b8206dc0db0496 0xdec2268d7109d6)))))) (q (q (q (q (q (w 0x5840bd8033067a 0x36c33f804b062a 0x28441388da481b7 0xe2c355809283db) (w 0x14a407c812301da 0x17ec32f84350a2a 0x58401982710132 0x10643248d430cf2)) (q (w 0x36c33f81ed00aa 0x7b402a84191546 0x36a02ac67f01b6 0x1ac42d540ed943e) (w 0x369429f82710bfa 0x19c4076804708a2 0x19fc06d848f0916 0x371202ac0550cf2))) (q (q (w 0x13f4076c68518a2 0x2cb2125c04b0066 0x367412583c30c4e 0x54402582ff0742) (w 0xcc0b0805512d6 0x1540f6867e80ab 0xb642fe405581b6 0x11446d2853f04e2)) (q (w 0x19fc33c867101b6 0x287c02341ed80aa 0x36c02a867103da 0xc547738032808f) (w 0x5840bd80470096 0x158c4b540479b72 0x1da41d58b7a80ab 0x12c17f89f3149e)))) (q (q (q (w 0x15a46dc81610066 0x7b62888d6681b7 0x123424b83b11cd1 0x14443138d1107f6) (w 0x95e32189fe8497 0x3f6c138ceb7168d 0x115c12b824b003a 0xcc2888ef50cf2)) (q (w 0x95e7f185c70096 0x1b943e588070aed 0xaf61d083190e9a 0xb660c380fd09a9) (w 0x22321c5ca9d0065 0x12c17f8161198a 0x36043b389c70066 0x13f21c5c38b0096))) (q (q (w 0x290a1cac0330786 0xe5457c83b181f2 0xbfc2b183a10716 0x36aa1c5c04b0066) (w 0x15ac4998e61097e 0xf0c35e43958dce 0x288c3eb8d6287b7 0x804294857301f2)) (q (w 0xe84019851103da 0xe52100c6850096 0x1b943b4880d100e 0x25744df8e330e8e) (w 0x24c34283c30402 0xbfc19e80030bce 0x11c4a781610066 0xe844bc897d1182))))) (q (q (q (q (w 0x8066dc8aab0096 0x7b412b8c490495 0x12c019833d0a22 0x1da45bd424b8b8e) (w 0x92c4ae89bf149e 0x171c0b080331a3a 0xe8443788c10402 0x201c4d5424b8096)) (q (w 0x293c37289090ed2 0xc4df856b0abe 0xf0c34283a1067a 0xdec7f183f884af) (w 0x7b433f8b471a22 0x92c049825712ba 0xcf4460897d10de 0x584019831502f6))) (q (q (w 0x36e410085cb0096 0x223a06dc0db0716 0xcc0258b851b42 0x68a06dc0db02c2) (w 0x243c28680e7038e 0x1c345c481f703ba 0xc59c873b182a 0x89c71189c3067a)) (q (w 0xbfc0a889c70696 0x584644803281cf 0x36e44be41a381b6 0x27cc76480e6838f) (w 0x129454540e785fe 0x163416289cf155a 0x247c07687550b0e 0xc1d08a471bc6)))) (q (q (q (w 0x179c3428151067a 0x71c0b080330096 0x24e06d80930346 0x3d2076cdb9129d) (w 0x14c46ac833d04de 0x32943198d01008e 0x1d6c570853b086a 0x12c7cc83b71c46)) (q (w 0x7943358d7f0ae6 0x36c01981510d7e 0x34041bd809302c2 0x12c18a817b067a) (w 0xce0b080930066 0x355a023c3750379 0x29a4169828b0c4a 0x12e27d825d15fe))) (q (q (w 0x6f2049c1d713b5 0x10844a440db9656 0x5861c4869681eb 0x6f20d1c12b1459) (w 0x8cc76e41dd9822 0x2b4c27441e58462 0x92e2b6885e8403 0x33c442f8fc711e1)) (q (w 0x290c51988cb0256 0x95e288851f11d6 0x6f2169cc570379 0x3a741d0834b826e) (w 0x1bdc32e88e286eb 0x20ec0de89c3138e 0xdee5278d630a72 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(3,633902377621581288099164848262),(4,207993875794555023565875363844),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(19,84634842762101855451463685),(22,886396201694690895436865437737),(24,128450877253388956818538501),(25,2040039),(26,68009936495049693761577108),(28,8043667713235424002181),(29,14295539845),(30,127008962437301),(32,69218862224589580804358277),(34,28412966742127634680979463),(35,136901614182452),(37,633902075390189448031666536649),(38,10551960982613777399815),(39,67704531803789759357329416),(41,93393320049403090404974596),(42,123159664312405),(56,12101455965657785245703),(65,178283314408939000453610389508),(73,136904298438801),(83,900812294652559497),(84,14295670931),(89,1013422626637553797),(92,571993285661219343515241431172),(93,4219246330294658315468693994274948),(95,761166616981053492),(97,4685909891718528237593),(98,71938096854073946101915783),(100,16040190086),(106,467994533489602041545992814728),(109,140754199961652),(115,68627642527023791811712725483641970713),(117,1072094461327004662373212823577),(118,136902620217416),(119,11843138484485361008665),(121,572024230267830320),(122,69521130793681955910107269),(123,169328482099220),(125,262463237855234218180017823750),(127,32039670517597260249997318),(129,74957311917710536981536821),(130,10920936384940078211079),(132,136345280520215),(137,10367534088020646502422),(138,15717068780757343856017412),(140,1153061706299728048),(141,1116979029519540358),(147,5903665252851260727429),(176,139654822838461),(185,963853893275656326),(186,3800421130838347137049),(187,1121500773102297223),(188,117659959222405),(192,125907840344228),(198,981901830580764805),(206,389300641935232441916208542080267184160785),(207,3137893),(208,247718872306884616),(209,959379434061930649),(212,8080498149338322731155),(214,102265387180181),(215,139649050722388),(218,175926021431317),(219,8043501078399339872396),(221,114362699776135),(222,1474612),(223,255041945365640239257001074710),(227,16710983776),(230,1022570511271587882051303555076),(238,846777896961876020),(239,1040449724912705683),(240,792313664997628419433094840351),(241,1153045214564393105),(242,17614360242809067532637432951517421589),(243,3407685000077673789558952349106201),(245,14295523389),(246,14430150789),(249,24741763153925),(256,8523409190180961697925),(257,10773348927599370633253),(258,10773348923201055662084),(259,732948758531360015135107252228),(270,810742502202318980),(271,1026915284316102788),(272,797171222596337686),(273,1026919682631049348),(277,981900731069595794),(282,2089328375840942513902422696599575),(283,3959873558),(284,75264044950195159594098772),(291,11363685274753373151252),(293,92369446412328),(294,819750800968704134),(295,1035923583082487942),(296,1035927981128999046),(297,123155772080213),(299,68010010412633676059172904),(300,7261914757906635710466344683380773),(301,3800308532600855928854),(302,8412670175095459225798),(303,117110337872005),(304,3099300731501848789016),(307,1771072098453726347272),(308,6308091860250353609142682482032660),(312,1031444175865422030),(313,31133049917346786107006998),(323,2150158271677774314972788484948017),(324,215423632314687558549367865361),(326,117110337724468),(328,1072088114281993254781722206246),(330,4685864846374794895368),(332,102266259734690),(337,3969679664935280474793129573946818689151483950),(339,69826370846768),(341,105015844151461),(342,105016045478050),(343,140753461969069),(348,15906668685),(350,486444288650395684),(355,122060220833954),(357,4685909891718528180241),(358,136345280765975),(359,77078282337941328869294242),(360,7933050311282242281606),(361,118211795460148),(364,983009018693486863787871092757),(365,828762948898046100),(366,486422848643457046),(370,3800358072196891090951),(377,1013431975908974737),(393,1017926779175133331),(395,126035018141776923609833493),(398,391842307055493139),(401,16711606425),(402,279255616047169556),(403,7047484998006233858196),(404,16711360564),(405,1040455773166428295),(408,572004986935361567),(415,572024229194072095),(417,77078245336349749439611014),(418,14228357217),(421,117108525670452),(423,841883854657747412419073966085),(424,270238519308501009),(425,959370086870974611),(427,68917036823248722171969561),(428,100066027905078),(435,101717107875892),(441,279245718563242001),(442,959359089606369320),(445,69294386331432219879866469172451147796),(446,1116994424628510761),(448,1148541614937055377),(449,15385156547615750807578),(450,4685689184548448026632),(451,423386195406520339),(454,16644833492),(455,117111143178387),(459,1013420430231478408),(461,169328750534692),(462,31133049917337438513209366),(465,1008876141962518583),(472,14430150677),(474,140754199961753),(486,29319661219451688064376857),(487,38387896273771052065546287),(489,14093884489946221633567),(490,4685896366076104794132),(493,69822679785494),(494,17047216310),(496,140204444491960),(500,57729159694451596352421896),(503,80273342496835),(505,1860056471401062431),(506,1148544913673625776),(507,69521425950599287018160262),(508,887298196832829572),(509,896305396087570564),(510,950348591616016516),(511,124804368744580),(513,262463237929012188375112933380),(514,69824827285535),(515,812186592452325402544458235908),(519,1878057676241018957),(520,2951807851951399550984),(521,1261038134314082312),(522,262473514794756239832910438404),(523,11953940565911115702276),(526,1013422629590343813),(529,1031448572972007557),(531,4279989567306056674019465418129553),(533,1031442526463230085),(535,1153045213423575185),(536,1026937276696404100),(537,1026937276964839556),(545,767554863178799545422083964932),(547,465523892287816603229916375061740881362950),(548,1896029188494884872),(549,8043748802220925706402),(560,77077507502626044510847176),(561,140752589529248),(563,55617266207344130883035289),(564,108210962383546307593183300),(565,12101951365465422479368),(567,3657493733317138947983921969512596041415991314),(568,1477234009259450376),(571,136903559741526),(573,8449622213886123122823),(574,1116992771669549141),(578,7822234720708013490204),(580,15053020595190753755202),(584,10920927384338698674184),(586,140203035205839),(587,986377388634980484),(588,8043748803320638677191),(591,193520556818509),(592,25502244917),(593,140754199961769),(598,14295793843),(600,9445881510652964102334),(608,1540300898059345987),(616,126457260597391),(618,14647043593583743614985),(619,4516380074775999823191361406006665169036738568),(627,32040076377500329146073104),(631,3579091736498683846664),(633,8449568162993677959336),(636,7563957791726800871560),(643,25692699239116721896062996),(644,9150544413602230616196),(645,69825297104949),(654,9408879933364500881543),(656,1148554259522642124),(658,11843201546976181542934),(661,14698586260),(662,8781677114163687981231),(665,1013428127752880263),(668,116559507628072),(670,122608969900183),(677,2555838656236790269291253364604936),(678,572013231460491305),(679,860288146155643045),(680,572004987136368665),(683,1144038564260364443),(684,1148541614736162970),(691,1265619802891370516),(698,119687567288493311217205314),(700,17614238573113873849913672600012554271),(714,2150173131189928875084353894891550),(715,2555846082366163931527589801771038),(723,32156693779074956526086197370186654347832120868889),(740,15436906723),(742,12618036865012607426579),(743,2693503890926592098321),(746,172881056756119171958539907943962600046658),(748,1603336997245001764),(749,8781681617762845589669),(757,14130701413051953504329),(758,1612356293946564646),(761,255046176679795866753950859272),(762,7416320781044350500996),(767,56829324605287432133439569433671221335),(768,169328347742228),(772,69826169782325),(773,7859159753297432559769),(774,4685968447312595968073),(775,15384967400829514850329),(776,118211594215559),(781,1639370194458083372),(790,4685896376522069377071),(791,1648378493358686254),(792,1648386740299874350),(799,3726625148993387438100),(800,1144045712428351662),(802,1153045214564425873),(809,4685968444013389733913),(815,4685791280266009529418188837019673),(830,140754199945369),(835,1265563178176782358),(837,8744738593318865789014),(839,3468379745755899019284),(842,7139670653093635932187386523795500),(843,139654822838458),(852,13208332683068297371689),(854,9187433413538822389784),(855,141304090280127),(864,5054844777042687893574),(868,1751936540138848260),(869,548888),(870,14499438108649850052614),(871,572004987136565279),(873,129659803073003585993244677),(874,1823994134176776196),(875,1842008532686258180),(876,262472608100391523362531557420),(879,32038674262801896899411984),(881,38387195238940657974698025),(882,3547445),(883,210015244501047),(884,1585320400450560031),(885,3318029),(886,959366236432547868),(887,3481873),(889,25388475337673277540712452),(890,13208332681418425950249),(891,118211795656857),(892,3350805),(893,2629943),(896,3186971),(898,3514649),(899,3547417),(900,1396146124611698719),(902,3318043),(903,3350811),(904,3383583),(905,2048756128993477216217928327995414),(906,240186664193158335813529075737),(907,3547423),(909,3252517),(911,3350821),(913,3252519),(914,4685936918815998140441),(920,3547433),(922,14499618272979467206722),(923,10920927384338228887560),(924,14942340130748496445506),(925,1819512527466643500),(926,1842030525603495980),(927,15385134050510213914643),(930,11252991316006586122306),(932,69825498415135),(933,2287666510257906286612),(936,38387896273771049448300582),(937,2213848007114865426452),(939,69952773394358380187960934883754450966),(942,3547447),(943,14647012049144898576388),(944,828750302635253896),(945,279249567927812104),(946,80273342496875),(952,3547457),(953,210015244632126),(955,3318085),(958,756685010740740136),(959,1026900988382969956),(962,3449161),(963,3481929),(964,3514697),(966,900800198816596040),(967,954843394345042004),(968,14610298737421724516418),(969,1143994578694602878),(970,963850593599782998),(971,13134536697925339521029),(974,255041945365640247503338283028),(975,58830650515497),(977,3726625148993387438105),(978,1076461478293684399),(980,828762948898250902),(982,1153045213423935648),(984,262472305868963647901279993884),(986,12618036865013211799574),(987,819735405523927094),(990,2287666507508657471496),(991,3514721),(992,1035908187637710950),(995,3416421),(998,196264503443464),(1000,7416419867934143488133),(1001,3449191),(1002,3481959),(1009,140202833854665),(1010,684627416702812184),(1011,31133049971391631775154196),(1013,1008886589873487968),(1014,227056332455986),(1015,29319956335830019684352008),(1016,657604719426961424),(1017,74960115822792146969419805),(1018,125909249663177),(1019,8458014894000928654900112006651910),(1020,1040455222470844551),(1022,3579091736498750930966),(1023,51177427936563469212387987540404125700),(1025,8449568153646822473861),(1028,1071983719807115465),(1029,51177427936563469212387987541813526534),(1034,1013398437112283152),(1036,16644833365),(1037,1031441426616492168),(1038,6198754580444501057576),(1041,136354073264332),(1043,1121496924677128340),(1051,17114603727),(1052,1335320),(1054,833265997897203765),(1057,1031448023216103557),(1065,32644723813294625893433412),(1069,1837528577726857282),(1070,7268841412844082880644),(1072,77077359874610465344946338),(1075,1116993323170717828),(1080,89464237222577360865640473),(1083,1000293939048340015339203272740),(1089,1585320401457242185),(1092,80273342496798),(1100,3209981193195327004680),(1103,9150490364358582894632),(1106,2150158270771006149771421596925961),(1107,13134545706772720951337),(1109,125908511531209),(1110,1396163716932059167),(1111,4685896380920115945494),(1112,572004986935042073),(1113,1148541614467260561),(1114,1153052361860325581),(1115,693271812246254257468029861894),(1116,1148541615004549255),(1117,1540282755445891091),(1119,7859209291242790887558),(1121,136347965448279),(1122,9408969982263881269300),(1124,77075810226508334890238102),(1126,2150190453584401461496005454520324),(1129,6789217058628868120709),(1134,139652338819167),(1142,2693494877130267500564),(1145,136892821962776),(1146,56830176156968597781785874137180528665),(1147,5192866380172204075112322702057668),(1148,1153061707440578720),(1149,127008962420909),(1150,824258247879999636),(1152,270246217769017364),(1153,1130507421997170850),(1154,38386973832962032418611222),(1155,4685909891718998056985),(1158,123709756727446),(1167,572008835561480217),(1171,1153035866635477154),(1173,1396163716932083743),(1175,16644276321),(1177,14094753694022032130095),(1179,1153045214564819104),(1181,1148544913673683120),(1182,8449559153044570308740),(1183,11363464594523139940357),(1184,109963377180735),(1186,136349240836228),(1209,262470492037476332793393266734),(1215,31133418915284153847300127),(1220,38387195256940211869229097),(1224,11363649245956354228265),(1228,210015244632123),(1230,4685936895723636596744),(1232,175925887426591),(1233,12618036868861838114889),(1234,12618036870511105556559),(1235,29319919473868719998050326),(1236,828761848849604741),(1237,1711543788449021997),(1239,210015244501054),(1240,1720444882952577055),(1241,1540282755446382614),(1242,1720444882952806462),(1243,3468379737509561810964),(1244,3468379737509561810952),(1245,3579060201952221798408),(1246,12618009843414641926169),(1248,1153061706769506511),(1249,3383639),(1250,2810185),(1251,3383607),(1252,2287643984011888607252),(1253,382836208453279769),(1255,3416445),(1256,7564052382712138514580),(1257,2951807853050911178760),(1258,130857387319462),(1259,1261055728110739476),(1260,1153061708313116883),(1263,12655038443398636167190),(1264,1540282755446104086),(1265,1126024165952250003),(1266,11437373172956055117855),(1267,3383679),(1268,876598),(1270,1013428127551529110),(1272,959382182841196677),(1275,1612349146651205702),(1276,117112082702489),(1277,12544240881519320178708),(1278,67076987658281),(1280,140752589668553),(1281,125908376854661),(1282,210562987049040),(1283,101715093651496),(1284,1148554259388358860),(1285,24741763383304),(1286,3416405),(1287,262463237633895815541051154436),(1289,2892097),(1290,127008761045158),(1295,117112082899145),(1296,1031441426146336915),(1299,1040455222470705287),(1300,8449626715836416032917),(1301,959367338091905177),(1302,117111747322004),(1303,136903425769556),(1304,140752589496480),(1306,1116976830227316788),(1307,9371617095063800545304),(1308,262470492037476332793191841836),(1309,631415616657173125778357067908),(1310,959370087072440467),(1311,26297272838396777641328665),(1312,7933005284632488460420),(1313,14430150804),(1314,175930383663135),(1316,21476401329),(1317,1035941177416278183),(1318,112713432350856),(1319,3416373),(1322,959379434061930643),(1323,1148522920622260386),(1325,270245118056202276),(1327,3383655),(1328,2941285),(1329,1720444883154198590),(1330,1153051260737888432),(1331,15384967400829514850324),(1333,1153052361793077445),(1335,4685909891718528278550),(1337,139653010145365),(1340,3121509),(1341,109961632555080),(1342,210015244443679),(1344,122060220833942),(1345,2693494877130267500566),(1346,1121498015665127448),(1347,7416311777694326096017),(1348,11401240882765657792565),(1349,208915397443637),(1350,85772108308504),(1352,27649359932),(1354,571990141716283430),(1355,1071983720074371111),(1356,1261037034399662085),(1357,123709756727431),(1359,1031448573777617060),(1362,117111747321992),(1364,16711491737),(1365,2089209),(1367,3449175),(1368,139652204839009),(1370,9150598490336890831049),(1371,1724930340168548422),(1372,4095636594410358423596),(1373,959379434062127257),(1375,38387896201690914952200230),(1376,83568722632727),(1377,122060220211335),(1378,1121496924677243028),(1379,3449129),(1380,1387141674270367780),(1381,572004984183578641),(1383,828762948898160788),(1384,936862535437025415),(1386,1396149973036736550),(1387,11437553330685045162015),(1388,28412966764657727445843988),(1389,77380661308241984993198242),(1390,14093997089282956124184),(1391,116558433886232),(1392,3514711),(1393,2810167),(1394,69826236555295),(1395,210564999929897),(1396,15385543879723760132137),(1397,1540281106178498585),(1398,69822679785510),(1399,175925887311889),(1400,4685909874126006566943),(1401,1387155418165714969),(1403,60150848751905175040630933),(1404,279256165802983444),(1405,9445804942310728138925),(1406,3468379737511575330847),(1407,1153052361793077452),(1408,833265998501306502),(1409,855785096552194183),(1410,67077457559612),(1411,69826236555312),(1413,1040457423105220809),(1414,954810955395948567),(1415,16711590041),(1416,2695465),(1417,3579060207452397428767),(1418,1720444883154165815),(1419,846763051944345621),(1420,1787965337157812228),(1421,1153052361792815276),(1422,1261048030589820948),(1423,1261030437330010129),(1424,136343133036567),(1425,1017933926738911410),(1426,279253416688271382),(1431,436896997912944662),(1432,846777897297813668),(1433,32039670517597262464794668),(1434,32947139744644019507281964),(1435,2941237),(1436,1783483730447679532),(1437,851279847053607069),(1439,1771072099553237975048),(1440,68010010372119423368839315),(1442,12544240880419607224340),(1443,14430150852),(1444,828761849185280148),(1445,38387490413872932180148268),(1446,123151745278007),(1447,1860056471401062438),(1448,140752589103249),(1449,1121499673590669476),(1450,2576128489249363536905600749707295),(1451,140202833346705),(1452,93695551328666361425813529),(1453,4685896367176086364180),(1454,184667377609375761),(1456,2287643984011888607240),(1458,11437553313091718209561),(1459,3726548580652896616489),(1460,26297272838395678129823769),(1461,3481897),(1462,1771072098453726330888),(1463,1265559329550417942),(1464,3210116313280386637844),(1465,13209409044479287631951),(1467,279256163923689480),(1470,3449113),(1471,2629913),(1472,279249566853939220),(1473,1396146123605008409),(1474,117651435364375),(1475,100061396803607),(1477,30528070408622419048865812),(1478,262474421489161483201370275844),(1479,14295908373),(1481,92369446510632),(1482,127007083225174),(1484,1031448573777313925),(1485,15237402456538739040278),(1486,140753461944496),(1487,4685720713594532995080),(1488,10920801280799883444249),(1489,1441321209106374676),(1490,15237506057473788264470),(1491,8301940165559205372040),(1492,1153045214363574432),(1493,16711950520),(1494,17047216301),(1496,117657945956485),(1497,196271013724220),(1498,1040455223410835663),(1499,123709756727494),(1500,1261055726500126728),(1501,118210789040275),(1502,1117010917370028164),(1503,900799093062967305),(1504,896317493198864519),(1505,314470321470415540720478142508),(1506,3210003715043230998553),(1508,119998505593084561550729220),(1509,175930383761439),(1510,123155503554584),(1511,9408879910273146044591),(1512,1445725305884565583),(1515,1022418282630906004),(1516,1153052361591693488),(1517,1013430327111630998),(1518,255041945254959779763485745174),(1519,9371774752393350267028),(1520,12685009052),(1522,572017632124321840),(1525,1148541614467260563),(1526,127008962617545),(1527,572004985458786335),(1528,77075810226509984157679766),(1529,8301827554674377588872),(1530,13208332683068834390054),(1531,4686022481711024300057),(1532,572004986935042070),(1534,100066027610166),(1535,9445881505702342918306),(1536,126454307012669),(1537,109961632350269),(1538,93701196901639459355156502),(1539,1130533264211607716),(1540,1720444882482872351),(1541,16711606441),(1542,1396163716931960863),(1543,6493974569610130817105),(1545,32039854985043497655443502),(1548,10404368998033204142103),(1550,13208364209366676987945),(1551,1022615853111144877463259627542),(1552,614081131044552416204174696464),(1553,12101501009351378804744),(1554,7822243730107432730708),(1556,1261054626988498963),(1557,51509349614293674749765282574907785220),(1558,1396149973036507155),(1560,16643514423),(1561,16644038719),(1562,117112082702493),(1563,1148536116574019785),(1565,99135643833552435346219033),(1566,140203236532443),(1567,1860056471401062422),(1568,62871559003799854209179781),(1569,119996218156275477900419097),(1573,562167407583662236450322718366854871064642),(1574,3137817),(1575,14130629332913430413334),(1577,13023973324872827199510),(1580,16644276285),(1581,1720444884831576111),(1582,532378595771699729860166623240),(1583,262470492148165809933201719312),(1584,1040453574143393993),(1586,63473212927221098099327446318045315116),(1587,3948067158065498464297),(1588,1396146124343336982),(1589,1612345298225864751),(1591,110514207334535),(1593,14906410433264178602025),(1595,210015244607582),(1596,1819512527466668073),(1597,69824827326495),(1599,684616968858673176),(1602,21475876923),(1603,936861435589664908),(1604,572010484828921881),(1605,1143997874745810968),(1606,8523395679379461947524),(1607,108312969494662),(1609,210015244632158),(1611,21475319839),(1612,3456759802610970293228846808983953707041439748),(1613,1333088032240345093),(1614,881501563282706316697627066372),(1616,7564011834922329342097),(1617,210015244501039),(1618,140203236311206),(1619,968391031027835037),(1620,423386198627786759),(1621,175925014814737),(1622,1603340297994674249),(1624,64382089111547529435299997),(1625,269902968788186869195566759980),(1626,936861435589664925),(1627,125908377247892),(1628,16644276309),(1629,1842030525804920878),(1630,1121512867729408024),(1631,14020912664082144206868),(1632,28412966823205623187103769),(1634,1396146124410314777),(1635,1148548762098712766),(1636,9150584977888808198276),(1637,968389382095954055),(1638,9408956488511255027847),(1639,572024230267813943),(1640,572024229194088508),(1641,279256163923705876),(1642,176473294143496),(1643,1860056472475123774),(1644,140204444147893),(1646,1116922946707988488),(1647,1819512527802261548),(1648,4686022494356817502246),(1649,89464311009554755215458329),(1651,1121506268646277172),(1652,906280312266797301755026128942),(1653,1040449725382860936),(1654,136354073288905),(1655,4685909874125201203225),(1656,1148541614467727495),(1659,176481749901320),(1660,279245718563225617),(1661,125358553464929),(1662,8191322758107861549202),(1663,116560447152182),(1664,17114800312),(1665,1121512867796861012),(1666,172881887584468717800025651669693069017118),(1667,1445703312832929799),(1668,138004683088038),(1670,2941239),(1671,122408425186410819356295234),(1672,14295474323),(1673,21475205137),(1675,1040455223410761924),(1676,140202431144134),(1677,1783483730783207455),(1679,1076486768202145926),(1680,1585320401457192977),(1681,175930383761463),(1683,9445746393866841956512),(1684,118211795460249),(1685,1035950524204638342),(1686,125907840303268),(1687,1153047412447191216),(1688,6789226075723727536263),(1689,9150157065546067288072),(1690,999917328870596761),(1691,8781690611767021191318),(1692,7785431311701242953865),(1693,69521167673658758919274630),(1694,828750302635262087),(1695,3984960646211910934569),(1696,125909249466541),(1698,1585320400987488287),(1699,129757876101284),(1701,118211795796118),(1706,262470492295739760873408970758),(1707,1153051262080065712),(1709,1144031959606542389),(1710,1153045214564786336),(1712,1031444175261311109),(1713,1387141674270367764),(1715,14295908485),(1716,3468379728164115685401),(1717,123708548612232),(1718,175925551824927),(1719,2576128492271751832382222111154184),(1721,175926021627933),(1722,117111478526085),(1724,8301863581822666064020),(1725,127008761307337),(1726,1148544913740783817),(1727,1153061709118496990),(1728,21475344437),(1730,1153061707440578750),(1731,1603336997177827369),(1732,1333156204310241297),(1733,2576128491667288976621953020477446),(1734,15033081886),(1735,720662262378037309),(1737,7859141737249454194841),(1738,1607818055877165076),(1739,3210102802479491235860),(1740,16711139395),(1741,3854113441943198152676959230550089),(1742,279256165937201174),(1743,954843394345042017),(1744,30240126787606),(1745,175926021529617),(1747,887310291930628229),(1748,1914069978505052168),(1750,17114800353),(1751,7416370328338242347144),(1752,279245719435616264),(1753,170978085101599),(1754,3468235600881009205267),(1756,2040033),(1757,120410818912409),(1758,1396149973305188390),(1759,1153045214564425881),(1760,1117003218775326857),(1764,1261048029516054545),(1765,1616862088905768998),(1766,262474118076966323544475885574),(1767,113812943962248),(1769,138003609215111),(1770,1153045214363123867),(1771,968373436022988947),(1772,1153061707440644304),(1773,14295400595),(1775,1071983719337238694),(1776,8191322730618124664967),(1778,9408879935014238273736),(1779,999917329071923353),(1780,549710364806472495737670254724),(1783,15033081923),(1784,1031448572972146821),(1785,1031427681043259561),(1787,8818579612809165349060),(1789,58492522448082074931991714695018258463),(1790,9187437916045448609949),(1791,1031424932129742981),(1792,15237433991081979469849),(1793,9408852905718818726041),(1795,270246217567690774),(1796,31133566520765789206003734),(1798,31133418915280303409061913),(1799,93997782959226897801060393),(1800,13134536697925339783204),(1801,77078171616918101954863252),(1802,1261030437329993745),(1803,950360688592978068),(1805,117111478493317),(1806,954832945830068284),(1810,14093884496543895789647),(1811,63473212966837898922990863073946206239),(1812,2287643985662028464145),(1813,76776050847000080879780026),(1814,15237474523479968129046),(1815,7859141725702904152197),(1816,11363505130768278126597),(1817,126034243319974085320417305),(1818,1071983718800367782),(1819,2213847999418284015624),(1820,968374535534575763),(1821,262463237744567271133242507268),(1823,124826276812127629019258942),(1824,1333121018059104264),(1825,269899643688726556959907684358),(1826,122406174390860263425384454),(1827,144295842289559089481199881114190740627465),(1828,1013431975439212689),(1830,15089828501747556081668),(1831,208914457518133),(1833,828762948898177174),(1834,1819524075560099884),(1836,123622995624126564679229460),(1837,10330568516986596392967),(1838,1261055727171215367),(1839,756652568838610967),(1840,208915397386285),(1841,6004321182253595136336352428212229),(1842,25502253115),(1843,1387164214124453908),(1846,14905446623357811671084),(1847,824258248752439446),(1848,262470492369558262365773406226),(1850,10920963408737201324040),(1851,140203236565190),(1852,1153045213155139737),(1853,1783483732259881026),(1854,14906410433264178659372),(1855,15089733919010300411908),(1856,1153061709118496958),(1857,15503483006),(1858,140203236565158),(1859,572008833749540902),(1861,1035947774888738918),(1862,117111746887813),(1864,99139185689483229163495449),(1865,828750302635261975),(1866,125907236135076),(1867,7748194942240954539450896461873196),(1868,981897982156013608),(1869,1819512527668027438),(1871,102266460979345),(1872,8264952076524132671509),(1873,12617964804669790478343),(1874,1603338098971279396),(1875,725163654659670032),(1876,1261055726500126740),(1877,10330933333846187515924),(1879,756652569845366807),(1880,101166009729078),(1881,1387164214124494893),(1883,1031444175731146949),(1884,15089819494548301324294),(1885,9445759900817433395399),(1886,55616491349508640773226512),(1887,29319919473868719998050324),(1888,2150158270771006118239079124811820),(1889,3468379729263627280404),(1890,8707800064226497896593),(1891,1116978479696093205),(1892,1387137825644060713),(1893,9150274191577006022788),(1894,136345952182359),(1895,1121520017173192864),(1896,1148554809278111897),(1897,1071983720075501775),(1898,71335072920924164893999236),(1899,1261048029516038161),(1900,936859236700463239),(1903,6161491774034134876168),(1904,8486074287140001980471),(1905,9150157084788662091801),(1906,11843233081519421972505),(1909,9150157069393687126036),(1910,3210003715043230949396),(1911,6247244631740855176926266120110086),(1912,125909249728645),(1915,8412152194057900466201),(1916,16711606324),(1917,1540300897656692758),(1920,1441221703438344221),(1923,11363649245956488470569),(1925,14698586308),(1926,1860039978256883743),(1927,1117002668414541833),(1928,238710573406298120),(1929,11474370266437979136041),(1931,10330568534579856269337),(1932,84633957858852359148658713),(1933,108202661339699891323461673),(1934,1022613434336321741398120587289),(1935,13134536697924534214661),(1936,28412966877251568299925529),(1937,14942245541958624911366),(1938,3800421132487614603289),(1939,14905469169393964777511),(1941,8486511133003174191143),(1942,3726481016211514793992),(1944,12618036865012607639574),(1945,4685864838128457687048),(1946,262470492037476332793191866409),(1948,175930383654953),(1949,262466865185996300688509943812),(1950,122060220833990),(1952,125908377288905),(1953,1261037035473543173),(1957,959350843268907036),(1958,1010191112170163810792387452994),(1959,25388807397082652290990086),(1961,527418074075512268288966066308),(1962,15089733919008555704326),(1964,125908377215139),(1965,99135717629532080812924953),(1966,1013431975908941969),(1967,1860056470931300383),(1968,122406174444903459155230726),(1969,12618036868861837647879),(1970,8781690634858846077128),(1971,69823804731726214642958471),(1972,279252317310844957),(1975,2150158270771006118226982751887364),(1976,16778936483),(1977,7342659925882862485639),(1978,1013428127752904905),(1979,89464237222577361268318233),(1980,13134568225872584286281),(1983,1148544913740849359),(1985,153933305790469),(1986,463918594066161671),(1987,15053020599039849775170),(1989,140203236565127),(1990,1031444175731179726),(1991,14295654548),(1992,64986994743195018181247073),(1994,69825498357791),(1995,1121512867729973332),(1997,269902968640612919904559448092),(1998,175925887459383),(1999,1035942826683719814),(2001,3691760066859960817737990987767833),(2002,1148541614467752086),(2005,3726634145196720463891),(2009,139654687866976),(2010,1144051206898827360),(2011,127008962699471),(2012,628943060570866151695617171481),(2014,238710573137821704),(2015,1144051204818452534),(2017,9371905340287721914396),(2018,117111142981785),(2019,572015430483746845),(2021,571990141716307988),(2022,671106167493550133),(2023,14130777965446639697951),(2025,1333088032240312328),(2026,1040449725718257799),(2028,7748474768760792842387),(2031,8523427206229543993549),(2032,3813571725788089097428966604677465285943738412),(2035,968375087236694163)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749861 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x358c0de8ed111dd 0xe261f38769149e 0x15cc2dd86c511dd 0x23c412589af03aa) (w 0xf9c3b389e70712 0x23bc76888f08497 0xf0412543899ebe 0xf9c1c487668497)) (q (w 0x95c47143898782 0x6f412588e10712 0xf9c3b48a4f1ac6 0x1da41bd88e50782) (w 0xf0441d83e70ece 0x158c16388e08497 0x122c2d788a10b56 0x2e4a12bcaab091e))) (q (q (w 0x79a09bc1bd026e 0x3404478437b91b6 0xcd444083931796 0xdec46c836b0612) (w 0x238c09b81bd0ad2 0x54441388d886f7 0x95c1bd4389827e 0xe2e587883a86f7)) (q (w 0x6f21bdc1bd06f6 0x1734452438b8716 0x61c51688df165e 0x2df41c583890aba) (w 0xdec3b3876b1386 0x23ac46d81bd026e 0x23a412b88e30936 0x13543f741378066)))) (q (q (q (w 0x236c597853b0f22 0x173421d849b11d6 0x1c0c0178da886f7 0x13540858a991c6e) (w 0x236c24487911c9a 0xe261d0849b11d6 0xe244d284db0469 0x237c2e6843b06f6)) (q (w 0x8d601988e9145a 0x220a1bdc4d51531 0x157411a438b8af6 0x60c7238186846b) (w 0xe540a28388872b 0x270c38387b90716 0x10ec2ae82350f5e 0x23ac46d8a2d11be))) (q (q (w 0x8d601988e90936 0x199c18082c11fc1 0x2e8c2ae8d8107da 0x293c4e1876f0636) (w 0xe8437f86fd0e0a 0x8d407c8eab0713 0xcc47488eb11b6 0x1afc1da42358936)) (q (w 0x175412588f111b2 0x109447388810aba 0x28b429788df0802 0x236c2b4885f0256) (w 0xcc474849b11d6 0x92e11a883b0742 0x15fc0e9881d0ff9 0x1bcc44081b701c2))))) (q (q (q (q (w 0x237c25780430876 0x634516852f0efa 0x122c01988e90362 0x14a428a851f091e) (w 0x845c9883b01f2 0x1e02010c2350496 0x15742ea846d1896 0x1004212843b11ce)) (q (w 0x140c516852f11be 0x23ac46d80f90a52 0x8401988e90936 0x95c09b88e30496) (w 0x4a40de40218a72 0xdd43a488808253 0x6de55588f0826f 0x4de2b188e1026e))) (q (q (w 0x2ffa11ac5650711 0x1afc1b583091692 0x124c2d184608497 0x4dc521853884af) (w 0xc3618681bc86eb 0x23621caca070cfd 0x15a433f836b03ce 0x6f41ca883b11b6)) (q (w 0x2b6472389b883cf 0xe261c48188876b 0x237c0218d750ef9 0x2e3424483b50dae) (w 0x41c085856510be 0x397c2ae8ad901fa 0xcc47488eb11b6 0xed625a83a10ae6)))) (q (q (q (w 0x81434485c50e7d 0xc0c18c829d1472 0x122437c871f022e 0xa761b88d30840b) (w 0xac3be8ac911b2 0x23ac46d8205003e 0x20ec1d0803311d2 0x2e8c760831a840b)) (q (w 0xfb41608205085b 0x1e9c3b886e507ce 0x14dc2b485650f5e 0xe8447588db0aba) (w 0xfb4160842c840b 0x34e424042c187ce 0x1d1c4e189a311be 0x228447588db0582))) (q (q (w 0x15cc471803311d2 0x10b629485150a06 0x35d469c83711ea5 0x268c6b188df11b2) (w 0x1d9c3b489c3149e 0xe8401988e91142 0x10b429485150a06 0x1574471856910be)) (q (w 0x10b62b285730742 0x1df414e8eaf11b1 0x15a437c8117003e 0x10b407085650912) (w 0x23ac46d82050aba 0x12d433a851f0ae6 0xed441d84c9099a 0x238c29485030a2a)))))) (q (q (q (q (q (w 0x79c29485131d32 0xdd447181370042 0x92c47840218a72 0xc2419a839318f6) (w 0x15a438a88d906d6 0x236c0de83951076 0x3e540db41179142 0x238c0108881022e)) (q (w 0x3a32010c13706ea 0xebc0de4117825e 0x6de10a81bc826f 0x6f20f3c2090379) (w 0xccc0de420586ee 0x85619b81bc8413 0x6f2125c9a90379 0xdac0de429d866a))) (q (q (w 0x4c609881bc8667 0x6f219ac3390379 0xc5409d43378676 0x4ce09981bc8277) (w 0x6f209ec3150279 0x4740de41218242 0x49609281bc823b 0x6f2096c12d0379)) (q (w 0x4e40de432d865a 0xcbe19781bc8273 0x6f2107c20f0379 0xc240de433986d2) (w 0xc2e18581bc8613 0x6f219dc3ad0379 0x85c0de42118422 0x86e10d81bc842f)))) (q (q (q (w 0x8721b4c31506fd 0xc54111421d862a 0xdae4fc81bc8447 0x6f21bacb310379) (w 0x2cec0de437796a6 0xe5656281bc86ff 0x6f21d6cb490379 0x2f7c0de4327864e)) (q (w 0xed65f881bc875f 0x6f2216c7a90379 0x329c0de445797ae 0x2a605481bc88b7) (w 0x6f222eccd90379 0x32c40de445f93e2 0x11ce37681bc88c3 0x6f20bbc1770379))) (q (q (w 0x19f40de44759bae 0x123e6c981bc891b 0x6f224dc3151279 0x1bdc0de44bf959e) (w 0x13366fe81bc8993 0x6f2267c8d30379 0x37fc0de44d3917e 0x13de73781bc89d3)) (q (w 0x6f227ec3151d41 0x119c0de450f9be6 0x146e70981bc88cf 0x6f229ccdf10379) (w 0x182c0de45539f22 0xe3e1c781bc8aab 0x6f22adca3d0379 0x35040de42db85b6))))) (q (q (q (q (w 0x168e40181bc8aef 0x6f201ec03d0379 0x394c0de45a99b76 0xc5618a84f28b57) (w 0x6f2279ce170379 0x28ac0de45b195ee 0x175647e81bc8ba3 0x6f21a9c3530379)) (q (w 0x2aec0de4485890a 0x182e47d81bc8bf7 0x6f212fc25f0379 0x30d40de435786ae) (w 0x259c0198960837b 0x190e0ae8da08c4b 0x108a23ec47d133d 0x130c2ca44238b8e))) (q (q (w 0x191e34286a3135e 0x1926058841b0965 0x187432d84a70bc9 0x1a4c18586768c9f) (w 0xc2c19d83348cbb 0x2ea455a85c08cd3 0x2c744ab467d9a4e 0x1a261cc8cba8d07)) (q (w 0xe02284cd750a11 0x273c65f46a38b36 0x3bac4cf46ab949e 0x2d0235ec3a10d63) (w 0x1b462888019143e 0x251236dc511143d 0x332c0f686dd9b72 0x150a0f6c6d10a22)))) (q (q (q (w 0x14cc0b8890d0932 0x2f6c00b44999eea 0x1262229c45313da 0x7b636d81ed0a22) (w 0x3a44f6890d0035 0x114a074c1ed0db6 0x20e429383f902d2 0x14440bd8e1b023e)) (q (w 0x144429480e90db6 0x7b63428e2681d3 0x3822229c5611a09 0x32ca299c15d0afe) (w 0x1a7471285650aba 0xc3424c46d18d0a 0x3c44e844998cea 0x1236362848c8db7))) (q (q (w 0x39d2370c16b0ba9 0x1f1c2ec46ed83e2 0x5a40c845d98812 0xe7c6ce408b8116) (w 0x107c18a46f185fe 0x107c29746f792b6 0x19c429346f992b6 0x19fc197870b953e)) (q (w 0x1be64ad841f0df2 0x1c2e4ad841f0e15 0x120c23f868b0bb9 0x3c2c29382750ce2) (w 0x107c33f870b062a 0xd5a13ac6f912b6 0x11c19488490d8a 0x356a18ac67f0cf2))))))) (q (q (q (q (q (q (w 0x1b144b583579556 0x9d633c8275062a 0x1e0c3dd8c850b4d 0x9d4574894d0ed2) (w 0xc8c424856312b6 0x25c40fc8989122a 0x238c019896f125a 0x1b144b58aab12ee)) (q (w 0x101a13ac6790742 0x1b5421f81051622 0x3ba18ac0810eee 0x3f418a8c7310ee) (w 0x3be0408e370216 0x1da44f389cf0da1 0x129430d43158ece 0x1efc26b443f9516))) (q (q (w 0x10fc40088050f0a 0x31cc642873d0fbe 0x3bc0f883151e72 0x3be1d086850102) (w 0x253218ac22d15d9 0x21242b180ef0dee 0x25b418a89150646 0x1b144bb896b04ea)) (q (w 0x25bc49689711556 0x9d647186790066 0x10fe1318025114d 0x1d443308dcb0bd9) (w 0x169e1168ce089af 0xb22f6caa912e9 0x271c52f8ad50772 0x34fc78386170e8e)))) (q (q (q (w 0x17b413a402d845a 0xca44ba427592ea 0x4a40cc427584ea 0x3d6469c881a8333) (w 0x131c11543b99442 0x107c2ee847f0952 0x3d6469c85130ce2 0xee67a083b91442)) (q (w 0x34e2df80d30cb1 0x19c428a8ef10275 0xee420f85270a5e 0x2346e780168277) (w 0x144c24d83fd0fea 0x149c5018d110ce2 0x4ee09d841f1eb2 0x11fe00b84eb15a1))) (q (q (w 0xe3c7ac83fd0a4d 0x6ea24dc41f0276 0x117a23fc47f09e2 0x126a22fc5390ce2) (w 0x4ec22f841f08fe 0x2e1c5c289148277 0x107c785813a88bf 0x1454289822a8277)) (q (w 0x18e0318f728457 0x107e30f82170bc9 0x8941168e851325 0x126e766897488ff) (w 0x2c92254c10915b1 0x3d52263c22d1862 0x23d2278ce591cba 0x1374067453995d6))))) (q (q (q (q (w 0x164c3d840cf8182 0x1b0c6c245bf8b16 0x4dc0db83348bdb 0x1a2e10b8334836f) (w 0x1b461e0815d0de1 0x2394362867911dd 0x17c2010c8ef0042 0x43c76b46f7966e)) (q (w 0x2cd426189988df3 0x164c244470b9966 0xa1c0f0458b8b16 0x1c7e1cf8fca8e2b) (w 0x252a390c6890b15 0xcc745472b9e4a 0x1664411472d9046 0x255465689868e67))) (q (q (w 0x132e2658ed28e7f 0x267c3a0c4051135 0xf0429289a08e9b 0x1d3e0a889b68a4b) (w 0xec297885d0ba9 0x279201dc5d10262 0x1b5463943cb8796 0x143c01045d59e86)) (q (w 0x1a5437485788a1f 0x1a5603f8db08af3 0x50e0a1814d0d91 0x179c0a6c5630c49) (w 0x446b08d2c8d93 0x1dde2828b548eeb 0x1de608580751c6d 0x1c1c39881050ba9)))) (q (q (q (w 0x3040e7477d8ee2 0x1c5c40947818b26 0x1ea662786a48f43 0x823d8c1d91461) (w 0x19cc14e42818502 0x84610880208f93 0x1f2e08e830d0429 0x1bd22facb950be9)) (q (w 0x5a44a247d79a1a 0xc2c1c8416982ca 0x1f76337829c8723 0x823efccbd12cd) (w 0x2e3c18f40898112 0x24641dc89108feb 0xd609580349003 0x17d213ec27d0041))) (q (q (w 0x2e722fac53103be 0x377a401c6b71492 0xce41da48058c6e 0x130c55c43b582d6) (w 0x2076019896e9037 0x30921f0c33307c1 0x59c00e885d1f8a 0x13d4643401d82c6)) (q (w 0x1b0c6ec40b5816a 0xfe46dc88d0903f 0x20ae2b187ea904f 0x14a2418c78f104e) (w 0x11c3c983a11f9a 0x302c3db867f1556 0x3d8463c48338a22 0x1fd45b383210606)))))) (q (q (q (q (q (w 0x1b94082839b03d6 0x229c0fc87cf0e62 0x1d9441980211dee 0x209c3f5840107de) (w 0x144401987c10efe 0xfe43ca88d11062 0xfe2082c3f91072 0x1df43e741eb9072)) (q (w 0x3be40fc88a71f56 0x1f043c987251152 0x1d9446880331556 0x1dfc1fc840107de) (w 0x41441387eb03d6 0x20c655588d48feb 0x3e8a41dc3f911a2 0x41441387eb1816))) (q (q (w 0x1f043fa802103d6 0x20ec1fc88d10066 0xdbc3268278820b 0x21fa0f5c8a90946) (w 0xfe441987950c86 0x177c1fc81e903d6 0x7a664783ff020a 0xfbc3b280ef1061)) (q (w 0x20e42e588270fd6 0x1e3428f80330f82 0x8408283f91eb2 0x1afc71540ef83d2) (w 0xa5c28886791ee2 0xccc45441e98066 0x3bc3c9828d0e4a 0x20e441387eb0d7e)))) (q (q (q (w 0x7a43ca80330f82 0x7ae1fc81051eb2 0x1edc0ba822d0041 0x20e414680db008e) (w 0x1f040f487950876 0xfe47ac878d0066 0x367c07781eb020a 0x3be4a288270fd6)) (q (w 0x4163db89cb1111 0x49a0f4c4730909 0x1b0c47c412783a6 0x4d609a818c83d7) (w 0x16c20c6c48b1fbd 0x1b0c56d42978672 0x11ce3018b3487f3 0xf3a242c0ef0aa5))) (q (q (w 0x180c65943cf8c56 0x154e1e189048947 0x1aaa277c57b09dd 0x3401c45b18742) (w 0xe62b184e6801b 0x109a273c6851265 0x1404069442783a6 0x177e1508cb281a7)) (q (w 0x180e19e8eb11191 0x240c3ee464d8612 0x82355c66f075a 0x1a6418b437986f2) (w 0x8405f85c51ef2 0x1eac3ea878704b2 0x1f9c23285cb0e7e 0x1ed43d387c71d4a))))) (q (q (q (q (w 0x8205fc4090a0a 0x82c010425985ea 0x79e0f380208417 0x8217ac36f0041) (w 0xbbc01042f985f2 0x9be137802085df 0x8204dc09b0041 0x284010409f813e)) (q (w 0x25604a80208143 0x82048c0910041 0x83c010408d811a 0xc5e1b68020841f) (w 0x821b3c3670041 0x8f4010423b8476 0x8fe11f8020847b 0x82122c2450041))) (q (q (w 0x83401042438486 0x84e1098020841b 0x8204cc0990041 0x9b4010426b84d6) (w 0x906120802084db 0x82023c0470041 0x9dc010427984f2 0x9fe13f802084ef)) (q (w 0x942010c27b0041 0x954126425184aa 0x93e12a824e849b 0x87210fc255043d) (w 0x954053421d84aa 0x9ee12a82fa814f 0x292051c2550145 0x9541b440a584aa)))) (q (q (q (w 0x95612a883c85f7 0x17821b4c60508dd 0xad410e436d8422 0x19fa1b7c5dd0bc2) (w 0x2984708446f86f2 0x19fa2eec5c517ea 0x932135c94504d6 0xce42aa42d585aa)) (q (w 0xde45d545e18612 0x1a662938d9e86f3 0x5ec41c80ef07fa 0x1c964a283790fd6) (w 0xdbc1d0802d0efd 0x3bc1b882050f6e 0x251401987c107fe 0x1a643f5402d8e4a))) (q (q (w 0x3bc01686810d8a 0x5ec4a2883907fa 0x36b45448792805b 0x1e342b187eb0d8a) (w 0x7e43d18601128a 0xdc601687e5021e 0x3bc1b8836f0efd 0xfec2fb437187fe)) (q (w 0x1e4c1ff86331d06 0x3de434d8e3287f7 0xbd408245f78f8e 0x158c3f586c50d02) (w 0x25141b8802d0fca 0x1e3c0778b46820b 0x344c73e4105820a 0x3224555879286e3)))))))) (q (q (q (q (q (q (q (w 0x1f9417a87b70c03 0x1e5436e87eb005a 0x175234cc67f020a 0x1e4c3b486ff1cba) (w 0x7e418e8aab15d2 0xfbc34c836f0efe 0x1e541ff80ef0eca 0xe8401687e5020a)) (q (w 0x34ac06943ef928a 0x120c6fb847901a7 0x1fac3f886c509f6 0x7e43c6856316ba) (w 0x1a641b7877f0f46 0x1e3c08789450066 0xffc077810507de 0x28a1b7c02d0fca))) (q (q (w 0x120c6fb847901a6 0x3bc33f84fb008e 0x1b14019836f005a 0x34e06d87b68147) (w 0xb43f2836f1e4a 0x14c4051878d0d8a 0x2fa1f7c0330f82 0x36c3bf87b702a2)) (q (w 0x28c3c683ef06da 0x1f941ff80ef0d8a 0xcc3e0836f005a 0x1f92077c82b0a62) (w 0x1a021f7c02d0c02 0x1e347928479808e 0xfbc3f586c50146 0x1f041b7802d0fca)))) (q (q (q (w 0x34c051c5310066 0x93c13540d386de 0x5841ae829306ee 0x125c33b86af0d2e) (w 0x34c35f828d07fa 0x28c3db83090666 0xcc1ff80ef0f1e 0x1faa051c36f128a)) (q (w 0x1e541b78db9090a 0x1b7a051c9450146 0x3be73080d398b6 0xbe40b0c1d717e5) (w 0x9f2146c0ad04d7 0x33aa149c3170142 0x4cc0db43ef89f6 0xcc4c741b78cde))) (q (q (w 0xbbc14c43fd932e 0x2c07a43ff84b2 0x120e050848081eb 0x28a242c59d0e65) (w 0x4600d80170022 0x5e30e84250bc9 0x6e2b981091371 0x15e06e805701b1)) (q (w 0x12cc15980370439 0xde27a861d0bc6 0x3664ba847d12cd 0x1d840cb81670145) (w 0x403c8e6282cf 0x3462000c7231792 0x3f6203ccd751476 0x2340514197834e))))) (q (q (q (q (w 0x293428c821d8132 0xb8401044978a86 0x115412285fc8a87 0x115669d8d4a848b) (w 0x178e2e382131731 0x59a2fec0470cfd 0x83c19b46019c5e 0xbd433f412d825a)) (q (w 0x35c15982228cdf 0xbe402f80650042 0x17e00584ff18de 0x352a032c51108a9) (w 0xeba02ec05900ba 0x153c13f42b38672 0xa6222ac36306c2 0x295c18783630476))) (q (q (w 0x964140454f9192 0x1a061d189168cef 0x1a0234bcaab1305 0x1a0655589830646) (w 0x260225fc211097d 0x90c13f46818d02 0x31e466f8dbc8d33 0x129423946af85ce)) (q (w 0x115622a827c8dbb 0x9e2391c241011a 0x1dca392c35d055a 0x1ffa399c3c70c56) (w 0x1352002c00501fa 0x2dbc72d473f8b9a 0x174a3b0c14f088a 0x185c5d9861703fa)))) (q (q (q (w 0x18cc12243a98752 0xa640f38280848b 0x196202dc23d00b6 0x9e211ec6391382) (w 0x12ac32b45d383ce 0x285215dc6210576 0xa5c37044ab847e 0x19441778640852f)) (q (w 0x1f1c7bc464194ca 0x187c12c865a8ca3 0x167c67883f68dc3 0x210c23d80a287ef) (w 0x2dc01b86e088f7 0x149c25981310ce2 0x2d4475b8cb70c3a 0x118c0ea84f5022e))) (q (q (w 0x12ce15782ce816f 0x301a293c6331276 0x86631182190852 0x9e208cc4ed0231) (w 0xf2c073405b80b6 0xf2e2cd85bc81cf 0x195a214c4ed0021 0xda310c4f50c42)) (q (w 0x351a01bc66b084a 0x166c00844258c3e 0x188e3d68d5d0b42 0xdbe044809506dd) (w 0x5bc2d547658622 0x25aa2d5c3670482 0x347c29f46818d02 0x1ae435d866d1ba6)))))) (q (q (q (q (q (w 0xa0404a80a28eff 0x119c33482ef00b6 0x84450387cb0252 0x1e360eb881680b7) (w 0x1e3e2cf86c31b7d 0x193c08cc1190021 0x28a3c9c6c30422 0x3e00c800f002a)) (q (w 0x3b5200ac0ad181d 0x32ac39d40198c3e 0x59e3e881668f2b 0x1e8e0ea80a1062e) (w 0x380a33bc1e70ced 0x1f8a14bc00f052e 0x7540cc47ad8b3e 0x1ede0508a070333))) (q (q (w 0x1f061ad82ad04ed 0x1a623e5c6811095 0x58c1eb836f07fe 0x275418b8d3706ba) (w 0x4234cc6330486 0x19ac2938f7f09ea 0x30f4361859f1afe 0xa6418582148fa3)) (q (w 0x182c10884ab1452 0x8223eec00f0b8e 0x8fc13f42098616 0x2e0c448427f85de) (w 0xa6418983fa8fcb 0x2fb421184ab1afa 0x1a7c2e3860b0422 0x9bc3ee4245848a)))) (q (q (q (w 0x3c7428793048a 0xffc2e94245987a 0x90c1ae83d714ae 0x3282137c30906ce) (w 0x197414c431383a6 0x1a445da801087f7 0x4dc34544238cda 0x19761858b228ba7)) (q (w 0x81a345c5650af1 0x326c0a1817d0e32 0x1a742b584728287 0x3a0425983f482fb) (w 0x81e27d86c30c66 0xb567428f8b05a9 0x42239c2ff1d91 0x1b0c2f686b90d22))) (q (q (w 0x2fac23d44b38b3e 0x1f7630f8d568e33 0x4622bcc3bb0af1 0x1b0c0eb86a3126e) (w 0x22d4008411985ee 0xbde31986c3187a 0x1f9e52580610a8d 0x164010c2110041)) (q (w 0x18622c854700c2 0x112a020c2130081 0x35d403c8a4114aa 0x8fc1fd444b801e) (w 0x3c74285c70c16 0xa142518e4e87f7 0x1a4c1ff823c850b 0x14441fb86390d6a))))) (q (q (q (q (w 0x8f600786c301d2 0x8f422cc00f0fa1 0x151e7e98824847b 0x2a92016c12f0059) (w 0x90c652412f8142 0x39607281a48d27 0x28e20d2c1d1039e 0xc921e9cbc307a6)) (q (w 0xcc44a43258602 0x39607281d08fa3 0xb02017c02f0829 0x1bfc3828a4f0ede) (w 0xb0c38b81a48583 0x18ac1e98be51026 0x399c01741a58506 0xbe5278a670642))) (q (q (w 0x28344f389b51689 0x3c3c2718c5c8507 0x14a2161c957105e 0x21e41e9c8550256) (w 0x381a20ac9670a22 0xbfc44d87eb8292 0x15a420a83a11242 0xb6466947f18ac6)) (q (w 0x5041bd875e85b3 0x1efc374879105b2 0x36043b5876f16fa 0x35c16142d98742) (w 0x12b41ff84af094e 0x134402e8063061e 0x4d45de8d4b00ca 0x95c2b98a090b4a)))) (q (q (q (w 0x359c6644065801e 0x226c16c83b700ca 0x250c4cb89570fe2 0x144443c855d0aca) (w 0x15a44cf841512ce 0x28b441140658ac6 0x333461b80790a12 0xd9209ac00f0a22)) (q (w 0x17e44ea8cc70a7a 0xf044908243194a 0x250c4cb82d9076e 0x19444d863312ae) (w 0x15944cf8415026a 0x21e42b189670aba 0x3e5444d40658ad2 0x2482032c065026b))) (q (q (w 0x28b45de80f91202 0x112c03c88231a96 0x14443a4899f186e 0x1e66ba889b001e) (w 0xfb2161c2ff0fd5 0x1da402e86110a86 0x3dc0918a4f020a 0xbd443d81af1246)) (q (w 0x359c33f8aab01f2 0x1761d085111486 0x223207bc2f51a01 0xe8407b8cff0586) (w 0x158c2b4805d12d2 0x4142378846820b 0x15a42b1806500ba 0x3e47e5888480bb))))))) (q (q (q (q (q (q (w 0xe84521867f05ea 0x1747ca888d1f2a 0x100a02ec56300ca 0x160c38389a71e86) (w 0x15e451c87c309b6 0x19616c83bb078a 0x296c09f82fd1191 0xa6c17381f11506)) (q (w 0xb641e0892100ca 0xbec4a189970742 0x208a082c00f02f6 0x282a0c6cfb7031a) (w 0x41444d429b83e2 0x4d609a899e820b 0x14441e98957020a 0xe844b3887900f2))) (q (q (w 0x7c46cc806480f3 0x4167ca80811f7a 0x25440fc8d95114d 0x256412b85a51d6e) (w 0x24044f4810512a6 0x100401983a11f2a 0x7e425185b0820b 0x38dc26d86ff03e2)) (q (w 0x221c0408ebf0312 0x15cc07c81051116 0xe841638b471486 0xa6c0324105801e) (w 0x24a44a5888d0102 0x157403c810512c6 0x1742b185690aca 0x48c66580a280cb)))) (q (q (q (w 0x3e54480887b1246 0x41607c85110742 0x229c4fe819f1d2d 0x225444388930d0a) (w 0x10045558105113a 0x290c6b388ab0ae6 0xcc28882c7168e 0x3e545174105801e)) (q (w 0x15a42b2855d020a 0x194082888d0ac6 0x15a42b2855d00f2 0x215a032c05d0ac6) (w 0x3d2c41a41059f86 0x290c55581051f2a 0x33fc130888c820b 0x1e403281050fbe))) (q (q (w 0x158c2b485650aba 0x74c543405d80ba 0x1e66dc895c80cb 0x15cc1d083d51121) (w 0x36e434b41059b72 0x290c07c81050247 0x17403c800f058e 0x4165bf8aee80f3)) (q (w 0x2044488cd51795 0x212c27e83a1129e 0x4160828e14833f 0x1da401789e703d9) (w 0x2f2c19285930ece 0x119444883c907aa 0x15ac2af83a1033e 0xcc4bd893112fa))))) (q (q (q (q (w 0x1b5a0cfc69709fa 0x216c5278a671c62 0x164c3b481470282 0xf241ea8bcb19a6) (w 0x24c41d0889115ca 0x245a0a0c84b09fa 0x260c44889cb01ee 0x1e4425819f0282)) (q (w 0xa140be40f780ba 0x1b9c27386850b26 0x1d9c409869708e6 0x1d747078a4f139e) (w 0x8b43848755138e 0xe844488323122e 0x11bc019897b1262 0x1742b5855f01ee))) (q (q (w 0x16fa03ccdb900f2 0xf245728cd1094a 0xe844a189971136 0x1e402e81b10d0a) (w 0x13d42118d7e81ef 0x20dc40f86c307ee 0x3dc4cf859f0283 0x26044b380e90a22)) (q (w 0x1a0a07bc05d00f2 0x255a0cfc3eb16fe 0x128c4c98e331012 0xc8431382a51786) (w 0x1da44f38a4f0ee6 0xc942b985930ece 0x1ac41e48ae51796 0x215408789431136)))) (q (q (q (w 0x15ac2af83a10d3e 0x3a52130c07901ee 0x183c4c581ef0802 0xfe41d085f71c6e) (w 0x11644c989cb1242 0x20bc78786f90dfe 0x43c3d6838112ae 0x226c007859f10aa)) (q (w 0x260407b8261133e 0xcfa07bc07900ba 0x15cc2cf899f0d0a 0x390a130c3a11136) (w 0x2c1466880510b26 0xbfc7e58a9507b6 0xf2428b8d351242 0x13d44cf88230d0a))) (q (q (w 0x16ec2dc86c309da 0x34a44b383a104c2 0x3dc44d81d51286 0x3de03c805d1302) (w 0xe7c2b9859f0d61 0x98643c8855020e 0x1122142c56d12cd 0x2f2c2a0876b027e)) (q (w 0x2154083839f1136 0x144402e898104c2 0x3dc43c856d12ce 0x5044cf429b80f2) (w 0x3a44ab80810536 0x21e42b689670a22 0x260407b826110aa 0x12220a0c07900ba)))))) (q (q (q (q (q (w 0xf242c98af91cfe 0x1dc037889b0d7a 0x8f44ab899f0536 0x15842b7896701d2) (w 0xe7c4a189970ada 0x98443c8855020e 0x1e402e898101ee 0x131479d41418282)) (q (w 0x279c0e7804d0d4e 0x4440d987670e22 0xf245ad8d730202 0xe7c4cb85731136) (w 0x21e42b7814102f6 0x2482026c07901ee 0x265c0268de71f8e 0x21e42b689670282))) (q (q (w 0x95a026c07901ee 0x13ec27a8011187a 0x267c07bc81f106e 0x17403c8981009a) (w 0x1762b18960809b 0x1e645380810f99 0x44626d8a051c49 0x5062cc859d04e1)) (q (w 0x5a20d9c5931471 0x3c14c41cf812a 0x95e007837e847b 0x1182130c00f14ad) (w 0x3c6464271801e 0xa6e00784d28533 0x119a161c00f1bd1 0x3c49342c7801e)))) (q (q (q (w 0xab600782ac85b3 0xb3a17ac00f17fd 0x3c43042cf801e 0xbf60078e9e85f7) (w 0x2e2187c00f084d 0x3c1fc40b9801e 0xd600780348643 0x1aaa192c00f1481)) (q (w 0x3c00e437b801e 0xee007803a803b 0x16a1bfc00f0769 0x3c34c405b801e) (w 0xf4e00787c0876b 0x149a1eac00f07fd 0x3c39243f9801e 0x100e007854e87ff))) (q (q (w 0x81a137c00f04dd 0x2334132400f801e 0xa046478d6a840f 0x80204cc0a30132) (w 0x18ec11e420188a2 0x5640a98b1884cb 0x5667cb891282a7 0x21c21cbc09f072d)) (q (w 0xa7c38188cd16d6 0x2db40c48b8b081a 0x2040fc80791c6e 0x105663d889a80f3) (w 0x190c44d44238742 0x12247aa8ad8884f 0x60a224cca9165e 0x3d541c4444b846a))))) (q (q (q (q (w 0x15ec2ba848909aa 0x13424d44618aba 0x1bf43338e2c88cf 0x52c1d08ea90ea6) (w 0x26ca239c04d12ea 0x1d1c22089c30b2e 0x126e1d08af316d2 0x14e2073c9c701cd)) (q (w 0x3b246e644a58aca 0x278439b8f77087a 0x270c5b5839b0a76 0x1bfc37e8703149e) (w 0x2a621cdc1f90102 0x39347aa8077046a 0x32a42b284890892 0xe84342857d0222))) (q (q (w 0x15742b28448846b 0xe8444d814b0afe 0x255c4ba89971286 0x10f642a8981009a) (w 0x3422224c0810fdd 0x18cc3618d7f0486 0x31ec239899f1326 0x41c77689211136)) (q (w 0x1344ab897510f2 0x15cc1d0843d10aa 0x216c150873c895b 0x1a743998c8507da) (w 0x1c144e789e70ede 0xa8634286ff0dfa 0x293c4e18f310635 0x13160c286ff0dfa)))) (q (q (q (w 0x8342f284d908d5 0x152c4c586e10c3e 0x3292235c9430876 0x90c3198c3d15f6) (w 0xbd412c846b1326 0x271c3c3892b1242 0x255c5dc86fd0e06 0x31ec4cf86c30296)) (q (w 0x1344ba83a110aa 0x1914787446b887a 0x31ec4cf86c308d6 0x1344ba84ad1136) (w 0x15cc1d0843d10aa 0x1a147cd869c88d7 0x134e7488c06895b 0x262c0f784251325))) (q (q (w 0x2047968f11073a 0x39c49082f50296 0x3c5c37e86ff149e 0x1b0c4cb895708d6) (w 0x31ec4cf8573087a 0x25d41d088551136 0x10944c5439d809a 0x11cc0f781f91326)) (q (w 0x248417a80811c6e 0x1bf437f8a4f01ce 0x265c4ab846b1e2e 0x267c2b9843d0d86) (w 0xe8442a889b18f6 0x208a073c04d12ea 0x1ae401b84258d22 0x12441db898b0bda))))))))) (q (q (q (q (q (q (q (q (w 0xe0441782eb07c6 0x21e4073810f12ce 0x1b0c5b5876f073a 0x3c5c4cf87030e0a) (w 0x11ac040889b18f6 0x1344ab89750ae6 0xde1d0843d10aa 0x1dbc5d18eef0db9)) (q (w 0x1bfc3828a4f0b62 0x2482073c3a10312 0x271c4c9892b0d26 0x267c37e84350876) (w 0x52c63d8bb91372 0x1344ab89751136 0xe7601b83a110aa 0x18ba235c3bd1c75))) (q (q (w 0x15c46498f5b090e 0x18644f38785082e 0x2c1c3b3876b13fa 0x1ecc63c8c731caa) (w 0x3d5436a87e10ef6 0x43c08580fd0d9a 0x33441e383bd01ce 0x39e34283a11952)) (q (w 0xe84026841512e9 0xe6c73b898a882f 0x26e421a843b1326 0x226c0a58f171982) (w 0x265c1ce8417133e 0x2154026895712ea 0x35a444d439b806e 0xdc026897510f2)))) (q (q (q (w 0x14842de403790aa 0xdc0eb84f9073b 0xbe420b899f0d86 0x1a478780810a02) (w 0x21544ab843d0736 0x1344618974806f 0x1bfc0178e548737 0xbe087818916ee)) (q (w 0x141a160c3a10581 0x60c7268023004a 0x43c1d0802f0582 0x15ac24487390a0a) (w 0x1ac7aa8f868047 0x119c3f18980804b 0xdc2b9839b133e 0x2c1c5278246805f))) (q (q (w 0x2ce41b882e90ed2 0xe840398b190daa 0x91e30e864880e7 0x215402684a912e9) (w 0x92160c3a1005e 0x267a012c7fd09be 0xe6e02689750846 0x90c2fc86710a51)) (q (w 0x944dc44178c66 0x15945c640258aba 0x10d434989930847 0x17c221ec55d132e) (w 0x1f5420b89930b8a 0x159462f84bb0092 0x1ff401280830f56 0x250c21e89b90a76))))) (q (q (q (q (w 0x42c07c8465132e 0xbc2ae839b01fa 0x43c4b3813b1316 0x24840a580370582) (w 0xe8442a889b178a 0x2642024c04d12ea 0x1bf452789c313c2 0x1fdc3dd40838dfe)) (q (w 0x10f63fb87a6882f 0x16cc21e84b71379 0x39742788489082e 0x52c02485650106) (w 0x265c4a1855d1136 0xbc232804d12ea 0x43c4b3813b1316 0xe8401b88550582))) (q (q (w 0x12629087e2805f 0xbc4c08083945a 0x3e408789670736 0xbe42a80370582) (w 0x1a9a01bcab70d41 0x1a344f386d51e4e 0x7fc0fe810100a2 0x3a1c3788cd10ece)) (q (w 0xe7c7808f690e3e 0x1152028c3c305fe 0xc5c12183610eca 0xb608f802c8203) (w 0x7f66908a1315dd 0x25d2047c08f1d95 0x7fe490804d084e 0x90e13b822512fd)))) (q (q (q (w 0x262c379840d1d49 0x5ec0f7820d063e 0x1b04121420d805e 0x14d412c8667041a) (w 0x1b943e389c30806 0x1ee409f815502b6 0x34843fe87c30f76 0xc5c1d0851f09c6)) (q (w 0x4d41da89930876 0x15a444d857f12ae 0x1344ba802f03fe 0x219c00a87fc82ab) (w 0x26c17c818f027e 0x15fc0aa882f03a6 0xc5c4c9889b0876 0x25d44ab8135076a))) (q (q (w 0x21e409581ff009a 0x2f2200ac02f0ad2 0xc647648d1b03ee 0x1dc437289c307ce) (w 0x5561d087c30f72 0x270c527893f1791 0xe2c3b387690f22 0x15740aa8dfb0aca)) (q (w 0x20aac3a10afe 0x1e444e18ac71346 0x37ec1c587670ed6 0x61d0857f0aba) (w 0xb8c17384371471 0x1dc44e183ed0a6a 0x159400087c30f72 0x15740aa86670602)))))) (q (q (q (q (q (w 0xe8400a889b0afe 0x25d44ab89971286 0x60ff833d009a 0x400ac56312cd) (w 0x654391802c8003 0xed418b80f510ce 0x4d40ff804d0142 0x262a07ac02f0002)) (q (w 0xe8407a813b15d2 0x219c0c841358002 0x74c04e84ff1882 0x2bbc1f6882f05c2) (w 0xe8409581350ed2 0x401780f5125e 0x226a000c01503fe 0x3d602689750da2))) (q (q (w 0x16ec2e084a70a41 0x40e0818966826b 0x24820adc63d1c69 0x1b0c09a40f581ea) (w 0x1d744098a7d133e 0x7547e2889b1256 0x1344ba80f510f2 0x24840008981005e)) (q (w 0x25d44cb89570206 0x115207ac921009a 0x65401681038482 0x4d601781ff062e) (w 0x15bc17487170339 0x29f42c88bef1026 0x109435c419d8792 0x82c13b835b0bda)))) (q (q (q (w 0x1b0c29082f504b2 0x219c08b819d133e 0x21e41cf8135027e 0x18040ec81d5105e) (w 0x1344ba89971286 0x26040ff889b062e 0x376a08bc02f0002 0xbc08b836f023e)) (q (w 0x1414198889a822f 0x264c21d811712ce 0x40c08d411f8202 0x15b443c81d5031e) (w 0x7fc18b80011302 0x40e08b8967005e 0xa04290825905e9 0x262c43c82130166))) (q (q (w 0xed44c980bf0ada 0x226c5fc899f0d86 0x2604081813f10ce 0xbc0ff83170002) (w 0x255c08b89670a0a 0x47a081c04d12ea 0x7fc081836f02c6 0x255c0268975005e)) (q (w 0x663278018823f 0x10c424a80b51045 0x21e408d81a90032 0xd8412c826d0ada) (w 0x47c4cf86c30806 0x22404a81630622 0x45c4b3810306de 0x7fc18b80011302))))) (q (q (q (q (w 0x2eb41114019805e 0xb4120829306c6 0x21e42b689670276 0xc5c6d381950f46) (w 0xbc0508d6b03fe 0xb600c80011302 0x100c3918259000d 0x134080802d0d86)) (q (w 0x13ec24181ff062e 0x44c0802f0032 0x219c2108284800f 0x1e8c6b58879000e) (w 0xbc0ff80190142 0x20ba003c0011302 0x1dda00cc52103c6 0x267c4ab89971286))) (q (q (w 0xb644d804d12ea 0x105205ac6270ee5 0x267c02689750756 0x2ba4394410190f2) (w 0x166c05b41038922 0x16ea05bc6c30a42 0x8ac2ac8529035a 0xbd427a828f1046)) (q (w 0x40c4c580b70b6e 0xe7c36180f5005e 0xbac4ab807f10f2 0x26040808837000e) (w 0x14840f140b78002 0x20bc0ec86c308c6 0x13b41fc8d7e8207 0x2dc4b341178b42)))) (q (q (q (w 0x40408188790ada 0x2de0008981005e 0x1344ba8acb1135 0xb44b34101800e) (w 0x406080899e805b 0x74688830f0a51 0x7540d88493001a 0x360958fc50a3e)) (q (w 0x4ac006852b0b59 0xbc05b80f505e6 0x44c08501009a 0x36080882f005a) (w 0x264c35c843b07d1 0x13644118c3d0d22 0x7ac36185bd126e 0x742318520803b))) (q (q (w 0x1c4ba807f05d6 0x1b0c02683a112ae 0x260405b81d5001a 0x20ba00ec02f0002) (w 0x1b0c017801d16a2 0x360008981001a 0x7602687f312e9 0x44c087e30019)) (q (w 0x287c09e402d8736 0xedc1af86750622 0x2de07c818b0e96 0x7e405b8a2d0509) (w 0x148420e8867073e 0x1c175801d005a 0x2604006839b1136 0x1e01788790002))))))) (q (q (q (q (q (q (w 0x262c20d82f711ed 0xb429085a1000e 0x1b0c00684fb009a 0x28c400089810736) (w 0x2604006839b0d86 0x1ec441740078002 0x1b0c017800d000e 0x39e400089810736)) (q (w 0x2604006839b0d86 0x1de2000c02f0002 0x9d4424400783ee 0x7663d8894801b) (w 0x3d32016c7d10001 0xb9459787fd1eaa 0xbe17f81510e9e 0xb9407e856508c1))) (q (q (w 0x2de1d082ff1dda 0x1bda07ac55d0845 0x1f8475982330c62 0x15d439a8a391632) (w 0x20fa080c5c505fe 0x273c256411b9002 0x4ae0a883da823f 0x126a02ec05d12f5)) (q (w 0x2f1400187470fda 0xcf417f8af302a2 0x157c2b585050742 0x4f60ac8846826b) (w 0x2088c5810221 0x423b804d06ae 0x81c18d4159809a 0x1c0c0f88a4f16d6)))) (q (q (q (w 0x1be45ae80070dfe 0x58e040810f05d6 0xba0c5c55d1f0d 0x260c21d80b70aba) (w 0xbe00189951336 0x1ca05bc6790001 0x4ac09a4073870e 0x158c28f891700ba)) (q (w 0x176000803302b2 0x564019812b1235 0x157411a41358002 0x15940398388831f) (w 0x15f428583bd078e 0x122425a822a80e7 0x1cc07c8f550a52 0x2a94021805f1042))) (q (q (w 0x35d4688821d0146 0x15742b289110276 0x245c2b4818f10c6 0xc0958913123a) (w 0x56405b86c500ba 0x1392021c1350002 0x4043cc87fd004a 0x3d425a85650e6a)) (q (w 0x28b4295898d0022 0x42c07e813b077e 0x256411b8d9d01f2 0x544017844b0aba) (w 0x26544cd83a105fe 0x10c4b489231306 0x1afc019800300ba 0x56400080b70d8a))))) (q (q (q (q (w 0xa1a012c0010cde 0x1dc440883ed1c4a 0x1ff429d87af15c2 0x112c08580fd171a) (w 0xe842b2855d0d0a 0xbe2be850b077a 0x2212021c04d11b9 0x95433f405d852a)) (q (w 0x17e012817b0002 0x2632039ce0d1109 0x31ca05bc9590276 0x3d624486d517a2) (w 0x401983a10039 0x27147ad401d82b2 0x31da080c3f10982 0x63c30286070bd6))) (q (q (w 0x1ce2080c57d0202 0x1dbc7ad8c73093a 0x61c38187050f0e 0x161c21d808113a6) (w 0x11ac5bb412b8b1a 0x41c1cf88ed000e 0x47c3b441078102 0x5140a785d5020e)) (q (w 0x161c2c6812b0542 0x41a08fc3a10202 0x32a44dc80e7028a 0x40421d8081023e) (w 0x1bb4273880a81cf 0x1cc437285b11022 0x1ebc3d38ae10ee2 0x147c07341078742)))) (q (q (q (w 0x47e0ac8025003a 0x4095cdb91261 0x4d40e3811e826b 0x56400080250202) (w 0x393407a4101803a 0x1c0a2814f0aca 0x941d0802f0aba 0xbe0ac8101003a)) (q (w 0x1e9c49a87c71b0d 0x3d649284c10276 0x15f407a8609005d 0xbe0808159004a) (w 0xfb42ea82e70009 0x201c3b886e51e72 0x13c4244856f095a 0x161c2c682a11cba))) (q (q (w 0x3b2002c3a1000e 0x36e44bc40ed8276 0x3d8c36a40f581da 0x33443be8e550f5e) (w 0xe840038005063a 0x7e40ac851f0d0a 0x3d42e280250752 0xbc342801d0202)) (q (w 0x3d4095879f0002 0x40128101005e 0x258c49480e6800b 0x14000803312c2) (w 0xb2017c02502b2 0xbc342850517ee 0x41c4d1402d82b2 0x225c1f885051b16)))))) (q (q (q (q (q (w 0x6fc3ce8761028a 0x43c3428bf7005a 0x564040802f0a0a 0xe8470e402d804a) (w 0xda002c00502b2 0xbe2c686290882 0xbc2af802d0045 0x142828685003a)) (q (w 0x2fdc44b888702b2 0x56400286850a0a 0x270c4f08154800b 0x52c2bf8f170dfa) (w 0x24e40128159112a 0x760008033131e 0x8e04084491371 0x15944e784a10911))) (q (q (w 0x39343bd84070f06 0x1574011800709de 0x10ec01280810742 0x2642003c159003a) (w 0x1cc43728e41119a 0x1f646118ce88047 0x1fa474d80230f16 0x8bc08586d70daa)) (q (w 0x319c03c831d0452 0x1c0fc85c50be6 0x10ec0128081000a 0x38344438159003a) (w 0x1e0128159003a 0xcc4ca8dad12f5 0x7600380050002 0x147d98dad1121)))) (q (q (q (w 0x17ba011c001000e 0x1ed41b486630592 0x270c52f8ba50f0e 0x1c0c2c7858901fa) (w 0x3c5c4dc84c50dfa 0x2041d080230296 0x56400e843b004a 0x1e0038135000a)) (q (w 0xc0c3078e711b2d 0x3c843a986ff0b12 0x263c44a814b1e2e 0x43c28280010066) (w 0x9400381590742 0x52c002889c803b 0x8e0128159037e 0x18e4016c2af04c1))) (q (q (w 0x187476240378bda 0x140435180370022 0x225c4498163102e 0x8c35f889110b2) (w 0x1e740a5840107e2 0x158c2b6801d037e 0x1c087863f0742 0x17c01281590002)) (q (w 0xcc5558994800f 0x1e9c252889c803b 0x2dc1d08ae90dfe 0x74012899b12d2) (w 0x5640008005000e 0x48a003c0011556 0x1e0038001000a 0x158c0028fb30001))))) (q (q (q (q (w 0x160008aab000e 0xbfc18d8f4f1591 0x55c0af8747000f 0xe841e18a6f1c7e) (w 0x14006857d0ad2 0x101448d4023809a 0x213c4ca88950646 0x8c44240258066)) (q (w 0x1463f83231f2a 0x2bf449140238002 0x8c42b889d0646 0x237400080250876) (w 0x8e0268005001a 0x3192012cfbf10ad 0x18543a3855d13ce 0x15f436582bd1322))) (q (q (w 0xe840268005001a 0xc045a5405f83f2 0x1b2c2e283a900be 0x18a43158685000a) (w 0x4555802280bf 0x211409d884c8047 0x39e337883e80f3 0x57c40986e5000d)) (q (w 0x14453786e702ae 0x1b2c428885700f2 0x134002800d0046 0x10c000846f0742) (w 0x3e541918884800f 0x4003802501ce 0x2c345374007800a 0x40038969027a)))) (q (q (q (w 0x2aac0268005001a 0x15344ca40078002 0x10fa021c0010066 0x2ba402987cf0e52) (w 0x2dc0fc8f070522 0x10c11683151336 0x14026800d0742 0x1460028c8a8087)) (q (w 0x14e01983231235 0x324a03cc3230235 0x14006857d00be 0x2034012879f009a) (w 0x144029807915d2 0x8c00080430742 0x45558007000a 0x4f418a89688047))) (q (q (w 0x40198961000a 0x400380231556 0x8e6dc87ca800f 0x1c000804d000a) (w 0x966ea8558800f 0x2021c5730b6d 0x158c3e540019b72 0x13400280070002)) (q (w 0x1611d835c8003 0x28a003c4f50851 0x164c251404d8656 0x14e2b5855f00a3) (w 0x13b4258803705a9 0x165201bc6c31bca 0xec40c1405f9ede 0x15ec5b985b280f3)))))))) (q (q (q (q (q (q (w 0x289c21080a2816f 0x76a073c21d1ad6 0x4431182f914aa 0x1b0c1fa80e7092a) (w 0x28e2073c13b187a 0x45c17b40b7816e 0x8ec1ef40f58d86 0x14647f3819706be)) (q (w 0x77c05140fd8622 0x8042fa4097812e 0x28a04bc7f9012e 0xf2c0084085810a) (w 0x40636188f908c6 0xaca083c1d916ad 0x4194410b82d6 0x45e2028894821f))) (q (q (w 0x8f408dc0010cb9 0x3edc255836d1d6e 0x47e00085c70c16 0x178c1fd85150cbd) (w 0x48e0008f8b1cee 0x10aa095c0010bf9 0x423c41358272 0x16c2bb83b2828b)) (q (w 0x4264414f8002 0x21543a0827502ab 0xcdc185814e82af 0x844503848f08ae) (w 0x62a0a7c0010262 0x2a5c1a641598d12 0x1324006415f9736 0x3cd41f541638002)))) (q (q (q (w 0x1ee424f8c970716 0x3c342bf855d0ece 0x14c419e80030d02 0x368c081418f8782) (w 0x8b401b89928207 0x40c3b389c7181a 0x63c4cf83c10a62 0x226c1dc899712ae)) (q (w 0x40e0ab814f02c6 0xd341a482271cd9 0x40e0818854829f 0x55e18681250429) (w 0x40a09ac0010269 0x2bc444d41639642 0x240108307044a 0x60c7c1806900de))) (q (q (w 0xc28f8163030e 0x40c09d8957067a 0x21e41a5866907aa 0x1b620cac0010422) (w 0x1ccc5318c851356 0x1c144e789e70ede 0xc0ca86ff0dfa 0x4441e18997067a)) (q (w 0x255c08f89930d0a 0x159460941958276 0x1dbc3998a6307ce 0x44437e870513ce) (w 0x15a40ca41978d0a 0x1843f341959302 0x10401080df128a 0x1a40378f0f0012))))) (q (q (q (q (w 0x147c0c381831f06 0x255c081833d0006 0xf5408f85110276 0x84443c834b0cd2) (w 0x8c44b940418002 0x2e0c4d0855d0dd2 0x226c2b2833d0006 0x1c1c4e3876f0f86)) (q (w 0x8dc02086fd0e0a 0x4ec4ab899702c6 0x5c504811f1326 0x10600081030422) (w 0x82030cdb31705 0x40348f0f05f2 0x267c2b480408043 0x2a02020c981032a))) (q (q (w 0xaa4018406f827e 0x8420080f9054a 0x2d1c294870b0dae 0x15bc42d82250466) (w 0x1bc16e834d0ac2 0x1db44e389e7185a 0x3344314862b0ece 0x1a141e18ccf07ce)) (q (w 0x4ec4cb80030b96 0x84400b84850a22 0x21e419e83a70206 0x47c4c9804105a6) (w 0xd4a018c00112ea 0x3cf44a28f9f05b2 0x267c36184b319e2 0x5c08f84850062)))) (q (q (q (w 0x4d4288813b0422 0xc600089750082 0x36d465480770011 0xc2bf89bb1d86) (w 0x147c44d8001067a 0x10ec2b4898112ae 0x267c29881231326 0x255c08180311912)) (q (w 0x55a020c9810276 0xf04144406f8002 0x14841c0889b105e 0x5444ab8741133e) (w 0x37e5cd8a9080ef 0x10ec0a8807718b2 0x40c09d803112ae 0x10410880171862))) (q (q (w 0x3d43a640178002 0x10401880171326 0x30ac571873e802f 0x61c7c181831672) (w 0x2e6c06f86fd074a 0x54411b833d0006 0x50454040318876 0x1abc2b28d0e8083)) (q (w 0x50c39389c7169e 0x26740cb8b610312 0x20419e8003045a 0xb4a03bc0010786) (w 0x8b466e411f8002 0x4ec00b89570102 0x14ac0c641238206 0x41a581231326)))))) (q (q (q (q (q (w 0x100422d412390f2 0x50600081490822 0x50e4ab808119b9 0x25d409181b1125d) (w 0x15242ef8b0482af 0x3a1c3b184c30ade 0xc1d383c30b4e 0x265c342822d067a)) (q (w 0x1ba0b1c9570102 0x2dac67181ef06fa 0x17b41db834d0eb2 0x5c4116817b067a) (w 0x3e9467883f7027e 0x172c2f38163133e 0x5c081817b067a 0x48c288813b12ae))) (q (q (w 0x48e4ba81571302 0x14a454d829b176d 0x48c4c98bb51f1a 0x25d428881571302) (w 0xb3c2ed41238002 0x197c1a1806f071e 0x39dc16a837d0996 0x3bc4644899f1f16)) (q (w 0x171c19e860b0c6a 0x255c00b8f251326 0x16bc65b852b0022 0x40c0bd81230a62) (w 0x55e000834b0276 0x58e0408f331135 0x26042988037133e 0x48c792899302ae)))) (q (q (q (w 0x4ec4ab80170206 0x40c0b18122806f 0x55e09d8957002e 0xdf414d88c50685) (w 0x267c7c58e7705aa 0x14c40bd833d02ae 0x40c0918f251326 0xdc09d8957002e)) (q (w 0x4c408540178002 0xab458140378002 0x9041b3827904fa 0x5bc05141038002) (w 0x106020813502da 0x267c2f083930829 0x4c428d803712ea 0x442a80171242))) (q (q (w 0x168c08189448217 0x8441b3850f00de 0x400b89210612 0x4d62c2833e8247) (w 0x69434441579136 0x15740c583990e1e 0x16141e481350aca 0x265c44d81638d0a)) (q (w 0x264c34281111286 0x1044c08957007a 0x409d80171242 0x5bc1d3815682df) (w 0x25d402089810d0a 0x1b5a0abc0171242 0x7245be86ef004e 0x160c0c580e1028e))))) (q (q (q (q (w 0xd44082876b0eda 0x9e2718aef03fa 0x386000834b0855 0x38e416b81b901a9) (w 0x2ef44a280a506ca 0x20bc17e80c501c2 0x8f41c9863b004e 0x250c4cb8669066a)) (q (w 0x2604091817b12ae 0x98409d810b0082 0x24841a583090ba6 0x782013c001002e) (w 0x15743748c971e6a 0x1e243df876d08e2 0x894131872f16d6 0x7bc10d8bbd06ca))) (q (q (w 0x2044a18997004e 0x4ec08589570246 0x174c13080411302 0x5c490834b0612) (w 0x2604497889b0002 0x267c00b89210082 0x226a013c97502ae 0xf44c9843b1376)) (q (w 0x9c08581230102 0x5c490813b12ae 0x20469940418002 0x9c21d810b0246) (w 0xf44c9813b12ae 0x29600080171242 0x1c0c60f878709a5 0x10ec0a58f170dfa)))) (q (w 0xbd410b861f1136 0x2944cf801b0d86 0x10ec08581230102 0x264c09d8957004e) (w 0x260400b8921007a 0xbc0010082 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,1491011),(2,7010591510958326538280),(3,15101280465),(4,207993875794555023565875363844),(6,14362001432),(7,1148544913673625790),(8,14631420108),(10,16644735073),(11,16644874453),(12,77380661411830275389988880),(13,9150589411110294855688),(14,16711139430),(16,74961850325703955430187017),(17,136903559741464),(18,9445881507354026590368),(22,9445881514500113817783),(23,4686022490507453284431),(24,144296839149701270809813592791957320704006),(25,2040039),(26,1013427026496037017),(27,1144032517147779225),(28,3911092594130207391760),(29,117110270533684),(30,127008962437172),(33,140752589553759),(34,28412966742127634680979463),(35,136901613223976),(36,1148554259522486473),(37,633902075390189448031666536649),(38,8523413693779380682884),(39,67704531803789759357329416),(40,2576135920818977133846715439611935),(41,314469716896847791909572542495),(42,123159664312405),(43,7674638256168252833927),(45,1031410636598706216),(46,55010810657312003787530248),(47,144295676237479095047708894060146988343300),(48,270246216762384409),(49,896320791733747847),(50,7416298266895443984529),(55,117110337732755),(56,12101455965657785245703),(57,450641307718793700367562776601),(59,2576128494085620285240322407342105),(60,1261126107458117654),(65,9408956494008813166740),(66,689131017068421252),(68,84121834545192),(69,7933005263191407755399),(70,110510113611816),(71,1116976830026489993),(72,79723788017704),(73,136904298438801),(74,84121834528808),(75,1040455223410761881),(76,68009493773199620575379496),(77,84122371432488),(79,110510650499112),(80,110511187370024),(81,9798992004),(83,900803498022608937),(84,14295392308),(89,1013422626637553797),(90,210022760964158),(91,32705024531957786492596703319439691634372833034284),(92,69823399128566814393950340),(93,4219246330294658315468693994274948),(95,3800484190580992712726),(97,4685909891718528237593),(100,16040190086),(103,82209870648138246358401032),(105,7748194942241065057763209997778960),(108,1144050659156983990),(109,140754199961652),(111,3210048754888265359382),(114,47525620721578902731620967330032607246),(115,77077544409621691337211944),(116,123709488275657),(117,1072094461327004662373212823577),(118,1121522215591608392),(119,63478344428852766693067362175996461072),(121,572024230267830320),(122,140203236565217),(123,17114603735),(125,262463237855234218180017823750),(126,5152264409161756918952342985007144),(127,32039670517597260249997318),(128,140202833739936),(129,851280945893924904),(131,140202833289361),(132,136345280520215),(135,2039961),(136,4686022490508124348489),(137,10367534088020646502422),(138,15717068780757343856017412),(139,1035897740129394743),(140,9408852909565431488657),(141,124259512541371),(142,84122639949876),(143,14430150813),(144,86321663205428),(146,117107988783156),(147,707149264204210309),(148,86321931657268),(149,2039848),(150,6936804518167793008680),(151,959379434061897768),(152,117108257234996),(153,86321663090740),(154,572024229395398687),(155,103915459944500),(156,117107988668468),(157,15369674953),(158,1121512861085384728),(160,4361245474695134940864766137278472),(161,9150485810724733239321),(162,17181909032),(166,14227914849),(167,1000349247404596392922376904726),(169,14647012062339440762884),(170,14430150809),(172,3911146635675663048750),(173,1148544912465666214),(175,8377402761072106501554490648748054),(176,8301827553025110147208),(177,314468810313172548730912759836),(179,60755311661700944420348040),(180,1117010915356762244),(185,963853893275656326),(186,3800421130838347137049),(187,1121500773101920308),(188,117659959222405),(190,940871305784118908812641288236),(192,125907840344228),(197,1837526928593633346),(199,554643382923552219650612076575),(204,8301863581822665949236),(207,74960779792986060580134932),(208,247718872306884616),(209,959379434061930649),(215,139649050722388),(217,21103644603739337658778825546034151455),(218,175926021431317),(219,1130498624762978356),(221,114362699776135),(222,117112082505780),(230,1022570511271587882051303555076),(231,9150553418602596343848),(238,846777896961876020),(240,792313664997628419433094840351),(242,17614360242809067532637432951517421589),(243,95118829191208),(244,671110017394835484),(246,7748194936497560645985243628929055),(249,24741763153925),(256,1040455223410761861),(257,10773348927599370633253),(258,136901614051380),(260,846779546632224820),(263,90718635196456),(264,125905154768936),(266,828760198978109492),(268,1130529414310109317),(269,125905155432500),(271,1026915284114505769),(272,797171222596337686),(277,117112150016204),(283,3959873558),(284,75264044950195159594098772),(285,100617059360808),(286,12483674284),(287,127005338427432),(288,100616522227752),(290,77077544427642687653838888),(291,8449545647194899718289),(293,828757449729155124),(294,819750800901324841),(295,1035923583015108649),(296,1035927981061619753),(297,123155772080213),(299,103915527053364),(301,3800308532600855928854),(302,8412670175095459225798),(303,117110337478708),(304,140200551833772),(306,140203773083820),(307,1771072098453726347272),(308,6308091860250353609142682482032660),(309,8301741978034784763944),(310,91820295004200),(311,1148544910853832744),(312,7859141735599918260276),(313,31133049917346786107006998),(314,14362550358),(315,6789194543930004275240),(316,828759099600830504),(317,797232803100098601),(319,1040432680737505320),(320,828759099466383400),(321,8458787381582317729345535205687316),(322,16644735005),(326,8301741978034516303912),(331,9408852905717811847220),(332,1040453574142902404),(334,846777896961998900),(337,3969679664935280474793129573946818689151483950),(339,69826370846768),(341,105015844151461),(342,12819341489),(348,15906668685),(349,77380034028856642444304548),(353,67103316016415098771914884),(355,6789185535630768283700),(357,4685909891718528180241),(358,136345280765975),(360,7933050311282242281606),(364,140751448563901),(365,828762946817654836),(366,486422848643457046),(375,11879702568),(378,1153061707239055532),(380,11879456808),(381,9408857406568660320428),(382,12483698833),(388,12282388532),(389,12550823988),(390,12013690932),(393,7564011833272793464977),(400,1148541614467506348),(401,16711606425),(402,968384434159108228),(403,7047484996355489955892),(404,16711360564),(406,103916265185332),(407,101715899752500),(409,136901614297140),(410,846774597487591476),(411,846777896022474804),(412,101717107744820),(413,103916399468596),(418,14228357217),(421,117108525670452),(423,841883854657747412419073966085),(428,100066027905078),(435,101717106917416),(436,446471402992775195278099527827597432135698),(437,117112082473012),(440,14906410433264178659345),(441,279245718563242001),(442,846777897297674292),(443,1121499673590530100),(444,136904298405928),(445,1130504673217904692),(446,1116994424628510761),(447,9408807852128613900340),(448,1148541614937055377),(449,15385156547615750807578),(450,4685689184548448026632),(454,16644833492),(456,9224227824150619832372),(458,1121496923536261172),(459,1013420430231478312),(462,77380661411830275658842272),(465,1008876141962518583),(470,828760199582089268),(471,9371774752391269875764),(486,29319661219451688064376857),(487,4686022490508392587311),(489,472950223541218124266982146088),(490,12483698728),(494,17047216310),(496,1148554809278128180),(503,1040455223410761864),(505,1860056471401062431),(506,1148544913673625776),(508,9445881521648483180752),(510,876646),(511,57128534202866953104949288),(513,9408668240540165390376),(519,1878057676241018957),(520,2951807851951399550984),(521,1261038134314082312),(522,136347965382716),(527,125907236134964),(534,828762948495392820),(535,1153045213423575185),(536,1026937276696404100),(537,1026937276964839556),(545,767554863178799545422083964932),(547,465523892287816603229916375061740881362950),(553,172881887584468717800025633649796330012701),(556,140203236532439),(558,140204444147764),(559,117659958190103),(561,140752589529248),(564,108210962383546307593183300),(567,16711360552),(570,968358592548855860),(571,136903559741526),(573,8449622213886123122834),(574,1144050657008476245),(575,9408956496197231910951),(577,936859236700463144),(578,1117016417613045964),(580,15053020595190753755202),(582,136904298405940),(586,140203035205839),(587,7933023300132925521960),(588,557138004968402315688916746292),(591,193520556818509),(597,127008761045032),(601,1148541614467678398),(607,8449437548705657290792),(611,9150048961561348087830),(614,9187437916044307701812),(615,6789122479187865673780),(616,126457260597391),(619,4685968447310246895654),(628,1031424930250530868),(631,436896997912944648),(633,950360687451996212),(635,824250001542791220),(636,7563957791726800871560),(647,1031427681042202664),(653,77078171616918100075774004),(654,9408879933364500881543),(656,1148554259522642124),(658,3210048753788417990678),(661,14698586260),(662,8781677114163687981231),(665,255046177048793809618980880415),(668,6937277362911205783907758458003481),(675,89467889997669974260629512),(677,2555838656236790269291253364604936),(680,572004987136368665),(681,4685909891718863839254),(682,7859159753297231028276),(683,1144038564260364443),(685,959370087072161844),(691,1265619802891370516),(709,123315119551120690450546719),(714,2150173131189928875084353894891550),(723,4686022494356817502249),(724,120410818682932),(725,968374534258720808),(740,15436906723),(742,12618036865012607426579),(743,2693503890926592098321),(744,959367336950964276),(745,8449410521610939695156),(748,15385039467770274095140),(750,31133566489239492302782500),(752,959370087005102132),(758,140202833731774),(765,959379434061897780),(767,56829324605287432133439569433671221335),(769,9408668240540568223894),(773,127008962355252),(774,4685968447312595968073),(781,1639370194458083372),(784,9445804946159421489325),(785,1153061707440529568),(786,14227914836),(790,4685896376522069377071),(792,1648386740299874350),(800,5192925803409894398109158735421480),(802,1153045214564425873),(803,63473212927221702562273282429651763230),(806,9408668240540165390388),(808,15385071002865149583433),(809,4685968444013389733913),(820,842263300809064500),(827,828757448319205416),(830,9445849982156366487712),(833,10331293683938851233812),(835,1265563178176782358),(836,224857241919534),(837,7139670653092861137406694479200287),(839,3468379745755899019284),(842,328796860410282001),(843,136904231075936),(849,1148541614735728785),(852,13208332683068297371689),(854,9187433413538822389784),(855,122112945239815046927032358),(868,15503884385),(869,548888),(871,572004987136565279),(873,129659803073003585993244677),(874,1823994134176776196),(877,61964717119177838510112915),(879,32038674262801896899411984),(880,1153047412648288296),(881,38387195238940657974698025),(883,210015244501047),(885,3318029),(887,3481873),(890,13208332681418425950249),(893,2629943),(896,3186971),(898,3514649),(899,3547417),(902,3318043),(904,3383583),(905,2048756128993477216217928327995414),(906,53171269989668312690467255199698731039),(907,3547423),(908,9408870925616027345049),(909,3252517),(912,314468810017930061361979965471),(917,524947026748403106550892535833),(918,119860593524838),(922,14499618272979467206722),(924,14942340130748496445506),(925,1819512527466643500),(926,1842030525603495980),(928,136347965382711),(930,11252991316006586122306),(936,38387896273771049448300582),(939,69952773394358380187960934883754450966),(942,3547447),(943,14647012049144898576388),(945,279249567927812104),(952,3547457),(953,210015244632126),(954,1031444175261040773),(959,77380661330763833568460990),(960,86442881931259165720920081),(962,3449161),(963,3481929),(966,1013398437380734992),(967,1148541614467293337),(968,14610298737421724516418),(969,77077470622648143599534120),(970,122113314174698170049880081),(971,13134536697925339521029),(976,3137823),(978,1076461478293684399),(980,38387896201690913341390870),(982,140202833797321),(986,12618036865013211799574),(987,8301940143016330559528),(990,2287666507508657471496),(991,3514721),(995,3416421),(996,1022420481855356980),(997,123159664394264),(1001,3449191),(1002,3481959),(1003,11474338738489728098345),(1006,9445764413762506719405),(1009,140202833854665),(1010,11437990184796702425113),(1025,11807069268883231588557),(1026,1040449724912885926),(1034,1013398437112283152),(1036,16644833365),(1037,4095636603756207259692),(1038,136903559790678),(1065,32644723813294625893433412),(1075,1116993323170717828),(1100,3209981193195327004680),(1103,9150490364358582894632),(1110,1396163716932059167),(1111,4685896380920115945494),(1112,572004986935042073),(1113,1148541614467260561),(1114,1153052361860325581),(1115,693271812246254257468029861894),(1116,1148541615004549255),(1117,1540282755445891091),(1122,9408969982263881269300),(1145,136892821962776),(1148,1153061707440578720),(1155,4685909891718998056985),(1167,572008835561480217),(1175,16644276321),(1184,109963377180735),(1230,4685936895723636596744),(1232,175925887426591),(1237,1711543788449021997),(1239,210015244501054),(1240,1720444882952577055),(1241,1540282755446382614),(1244,3468379737509561810952),(1246,12618009843414641926169),(1249,3383639),(1251,3383607),(1252,2287643984011888607252),(1255,3416445),(1259,1261055728110739476),(1260,1153061708313116883),(1263,12655038443398636167190),(1265,1126024165952250003),(1267,3383679),(1268,876598),(1275,1612349146651205702),(1277,12544240881519320178708),(1278,67076987658281),(1280,140752589668553),(1283,101715093651496),(1286,3416405),(1287,262463237633895815541051154436),(1299,1040455222470705287),(1302,117111747322004),(1303,136903425769556),(1306,1116976830227316788),(1307,9371617095063800545304),(1308,262470492037476332793191841836),(1311,26297272838396777641328665),(1313,14430150804),(1314,175930383663135),(1327,3383655),(1333,1153052361793077445),(1337,139653010145365),(1340,3121509),(1341,109961632555080),(1342,210015244443679),(1346,1121498015665127448),(1350,85772108308504),(1365,2089209),(1367,3449175),(1368,139652204839009),(1372,4095636594410358423596),(1375,38387896201690914952200230),(1376,83568722632727),(1377,122060220211335),(1381,572004984183578641),(1387,11437553330685045162015),(1390,14093997089282956124184),(1391,116558433886232),(1392,3514711),(1395,210564999929897),(1397,1540281106178498585),(1407,1153052361793077452),(1408,833265998501306502),(1410,67077457559612),(1413,1040457423105220809),(1417,3579060207452397428767),(1418,1720444883154165815),(1419,846763051944345621),(1420,1787965337157812228),(1421,1153052361792815276),(1423,1261030437330010129),(1426,279253416688271382),(1431,436896997912944662),(1433,32039670517597262464794668),(1436,1783483730447679532),(1439,1771072099553237975048),(1446,123151745278007),(1452,93695551328666361425813529),(1456,2287643984011888607240),(1458,11437553313091718209561),(1461,3481897),(1464,3210116313280386637844),(1467,279256163923689480),(1470,3449113),(1471,2629913),(1472,279249566853939220),(1473,1396146123605008409),(1474,117651435364375),(1475,100061396803607),(1478,262474421489161483201370275844),(1485,15237402456538739040278),(1487,4685720713594532995080),(1488,10920801280799883444249),(1491,8301940165559205372040),(1492,1153045214363574432),(1493,16711950520),(1496,117657945956485),(1500,1261055726500126728),(1501,118210789040275),(1502,1117010917370028164),(1503,900799093062967305),(1504,896317493198864519),(1509,175930383761439),(1510,123155503554584),(1511,9408879910273146044591),(1516,1153052361591693488),(1518,255041945254959779763485745174),(1520,12685009052),(1522,572017632124321840),(1534,100066027610166),(1536,126454307012669),(1537,109961632350269),(1538,93701196901639459355156502),(1540,1720444882482872351),(1542,1396163716931960863),(1548,10404368998033204142103),(1550,13208364209366676987945),(1552,614081131044552416204174696464),(1553,12101501009351378804744),(1556,1261054626988498963),(1558,1396149973036507155),(1560,16643514423),(1561,16644038719),(1565,99135643833552435346219033),(1566,140203236532443),(1567,1860056471401062422),(1569,119996218156275477900419097),(1574,3137817),(1577,13023973324872827199510),(1583,262470492148165809933201719312),(1584,1040453574143393993),(1586,63473212927221098099327446318045315116),(1588,1396146124343336982),(1589,1612345298225864751),(1596,1819512527466668073),(1597,69824827326495),(1602,21475876923),(1604,572010484828921881),(1611,21475319839),(1612,3456759802610970293228846808983953707041439748),(1614,881501563282706316697627066372),(1617,210015244501039),(1618,140203236311206),(1621,175925014814737),(1626,936861435589664925),(1628,16644276309),(1632,28412966823205623187103769),(1634,1396146124410314777),(1636,9150584977888808198276),(1638,9408956488511255027847),(1639,572024230267813943),(1640,572024229194088508),(1641,279256163923705876),(1643,1860056472475123774),(1646,1116922946707988488),(1651,1121506268646277172),(1654,136354073288905),(1655,4685909874125201203225),(1656,1148541614467727495),(1659,176481749901320),(1660,279245718563225617),(1661,125358553464929),(1662,8191322758107861549202),(1663,116560447152182),(1664,17114800312),(1665,1121512867796861012),(1667,1445703312832929799),(1670,2941239),(1672,14295474323),(1673,21475205137),(1675,1040455223410761924),(1680,1585320401457192977),(1681,175930383761463),(1687,1153047412447191216),(1694,828750302635262087),(1698,1585320400987488287),(1699,129757876101284),(1701,118211795796118),(1706,262470492295739760873408970758),(1715,14295908485),(1717,123708548612232),(1718,175925551824927),(1719,2576128492271751832382222111154184),(1722,117111478526085),(1724,8301863581822666064020),(1725,127008761307337),(1727,1153061709118496990),(1732,1333156204310241297),(1734,15033081886),(1735,720662262378037309),(1741,3854113441943198152676959230550089),(1742,279256165937201174),(1745,175926021529617),(1750,17114800353),(1751,7416370328338242347144),(1754,3468235600881009205267),(1756,2040033),(1759,1153045214564425881),(1760,1117003218775326857),(1764,1261048029516054545),(1776,8191322730618124664967),(1783,15033081923),(1792,15237433991081979469849),(1798,31133418915280303409061913),(1805,117111478493317),(1812,2287643985662028464145),(1824,1333121018059104264),(1826,122406174390860263425384454),(1828,1013431975439212689),(1830,15089828501747556081668),(1834,1819524075560099884),(1838,1261055727171215367),(1840,208915397386285),(1842,25502253115),(1852,1153045213155139737),(1853,1783483732259881026),(1856,1153061709118496958),(1859,572008833749540902),(1865,828750302635261975),(1867,7748194942240954539450896461873196),(1873,12617964804669790478343),(1875,725163654659670032),(1876,1261055726500126740),(1884,15089819494548301324294),(1885,9445759900817433395399),(1886,55616491349508640773226512),(1889,3468379729263627280404),(1891,1116978479696093205),(1895,1121520017173192864),(1899,1261048029516038161),(1900,936859236700463239),(1903,6161491774034134876168),(1904,8486074287140001980471),(1905,9150157084788662091801),(1906,11843233081519421972505),(1915,8412152194057900466201),(1916,16711606324),(1917,1540300897656692758),(1926,1860039978256883743),(1927,1117002668414541833),(1929,11474370266437979136041),(1932,84633957858852359148658713),(1933,108202661339699891323461673),(1934,1022613434336321741398120587289),(1935,13134536697924534214661),(1937,14942245541958624911366),(1938,3800421132487614603289),(1941,8486511133003174191143),(1948,175930383654953),(1966,1013431975908941969),(1970,8781690634858846077128),(1971,69823804731726214642958471),(1985,153933305790469),(1986,463918594066161671),(1991,14295654548),(1998,175925887459383),(2002,1148541614467752086),(2009,139654687866976),(2010,1144051206898827360),(2011,127008962699471),(2012,628943060570866151695617171481),(2023,14130777965446639697951),(2026,1040449725718257799)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749861 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19946a584350de9 0x1f4c1a68347027e 0x2b74409880f0eba 0x2a1442783c3045a) (w 0x4019867f0652 0x4ac6dc83291096 0x215a013c001002e 0x4020caab0652)) (q (w 0x9e00b800d004e 0x253c1168cef1115 0x18142d340a592a6 0x21ca03bc68500ee) (w 0x31603b811f0ad2 0x3144bd822d009d 0x2212027c0a50102 0x247400181b102c6))) (q (q (w 0x2ff409a8884814b 0x244448b8111014a 0xcc2e5804f1236 0x1a1400b812b0276) (w 0x2272027c0171b72 0x2654040822d0342 0xcc55589591246 0x13c00b812b0276)) (q (w 0x2960958016809f 0x25344bb807708ed 0x25bc2e5813b1556 0x245405280170066) (w 0x3af2013c027009e 0x2b5c42282051d4e 0x13e000822d0dc6 0x8140e98e93115d)))) (q (q (q (w 0xd2c027884f105a 0xb2c1e180330362 0x2c54409875d0afa 0x1b8c53d404f8002) (w 0x1dc6008d2280ef 0x2c544098771009e 0x40de404f8066 0x14c4027802280ef)) (q (w 0x13e07680168047 0xcc0278f25022d 0x29409d8023120e 0x8e1e18027002e) (w 0x1060008041002d 0x102027c43b04e5 0x1b472240418046 0x2d842bf8c791b6a))) (q (q (w 0x2504445825b1392 0x255411681510006 0x3c9407682371e4a 0x294020813b02a2) (w 0x5c00e8017004e 0x23cc00b40238046 0x3952020c0230002 0x39343448cd103e6)) (q (w 0x26e431587390912 0x1834088855d0aca 0x1a1421d80810afa 0x10ec040805c80db) (w 0x245a02ec0331236 0x1744918dad00e6 0x294013813b1222 0x5c01980231236))))) (q (q (q (q (w 0x400b8ef90082 0x45038854802f 0x9e00b80148047 0x19fa020c3250901) (w 0x158c00080170d5a 0x133c051405d804e 0x409481d31a7a 0x419d820880e7)) (q (w 0x8b4677888c814b 0x28bc00b86250256 0x33fa062c563002e 0x17401380c5002e) (w 0x5c3568baa804f 0x5c4ae89670002 0x409b40c5804e 0x386000821481ab))) (q (q (w 0xa72076c0010495 0x419a41058002 0x44600083368217 0x47208bc0010695) (w 0x4092411d8002 0x496000832c8247 0xcba09ac0010271 0x418641378002)) (q (w 0x4ee00083088273 0xcea0abc0010615 0x410141638002 0x636000821a82df) (w 0x28d20cac00106d5 0x41ba41978002 0x69600086ac833b 0x95a0d4c00106ed)))) (q (q (q (w 0x41ca41ad8002 0x36e00080da8373 0xc9a0dec0010759 0x421641bf8002) (w 0x72600088c4838f 0x1172054c0010151 0x400441d98002 0x77e0008ef68013)) (q (w 0x5da0f1c00104e1 0x40ee41778002 0x7ae000847483bb 0x13a20f8c0010999) (w 0x408a41f38002 0x7de00084f6822b 0xb1a0fcc001075d 0x428d41fd8002))) (q (q (w 0x80e0008a3683ff 0x156a103c0010aa9 0x416d42098002 0x8360008c9c8417) (w 0x339a01ec0010079 0x427942138002 0x85e00085d0842b 0x7a210dc0011df1)) (q (w 0x42fd41e98002 0x88e000860a843b 0x48211ac0010b51 0x419c41218002) (w 0x92e00083328487 0x4a2102c0010409 0x409841298002 0x956000825e8263)))))) (q (q (q (q (q (w 0x1262099c0010265 0x433442578002 0x97e000848c84b3 0x11a131c001083d) (w 0x410840478002 0x9c60008a068423 0xe42139c00106f5 0x43e4427d8002)) (q (w 0x83e000820e850f 0xea144c00107c1 0x4326403b8002 0xa46000837e851f) (w 0x79a149c00106cd 0x402d41e78002 0xa56000879280b7 0x12fa14dc0010a1d))) (q (q (w 0x42f0429d8002 0x4b6000812c8543 0x662152c0010f6d 0x433b41998002) (w 0xabe00085aa8553 0x174a0dbc001036d 0x414b42b38002 0x9be000826e852f)) (q (w 0x2152000c0010489 0x11bc4c042459b72 0xaf41bc8cb8857b 0x1e0202dc02700b6) (w 0x162c38680c101ca 0x32ac344873b1666 0x157c2b583a50732 0x39636281448183)))) (q (q (q (w 0x9c02d884b10aa 0x43c4c0405b818a 0xfcc3b34145804e 0x20bc2dc8da30ae6) (w 0x4740ea80651136 0x32e4032c3c302ca 0x1c6427d847b133e 0x49c042411d84be)) (q (w 0x372042c1290322 0x634056825905fa 0x4a4047808502d2 0x273c4d5817c810b) (w 0x204c40683050ee2 0x7144d88abf0726 0x134406885450ae6 0x64411e82fd05be))) (q (q (w 0x59412882b3034e 0x214009813903d6 0xf7434a882f0a02 0x1a1434f89570b96) (w 0x4a40ea825f0786 0x18ac65c825f1136 0x179c34285a70c4e 0x4e12f811d045a)) (q (w 0xbac03f83a70f79 0x1dfc4178879076e 0x1b0c459859f0f1e 0x4744ab8013133e) (w 0x4e11685e704be 0x226a042cfcf1811 0x8b41e1808504be 0x1b0c73c4085801a))))) (q (q (q (q (w 0xbac6978018811f 0x21e41d383e305c2 0x30344e38767011e 0x267c361889b0782) (w 0xb34027401984be 0x21400c825f12ae 0x514009800d045a 0x212a009c0c500b6)) (q (w 0x4e0138013048a 0x9c4bd80331301 0x5a47b340198026 0x192c2dc404f8146) (w 0x351c3ba84851752 0x3edc0ea818d0166 0x14642ab405b9b72 0x16c027813903d6))) (q (q (w 0x15b443c81d50252 0x36e44c985c701ea 0x264c07a847c809f 0x314027800d1b72) (w 0x215200cc0190026 0x4c00c884f0066 0x660a984428027 0xf0c5e586fb16b1)) (q (w 0x1d7435783e4809f 0x13c32388130ee2 0x18a439c84890d12 0x16e1e1822d0c56) (w 0x1dcc409875d0fc9 0x157c02d40858786 0xc042805b8ad6 0x14c44be801712ba)))) (q (q (q (w 0xcc4bd812b045a 0x4c0138981004e 0x2b60d08890810b 0x9c4c080850d2d) (w 0x9e40348ede810b 0x260c1ea83c30502 0x8440238d01014a 0x111407f40a582a2)) (q (w 0xd3451f82690882 0x2941168b4d018b 0xc2e5856d10de 0x544019897b12fa) (w 0x25ac00b802712ba 0x4c0138981010a 0x7b43d080c0810b 0x2962b58d1307ce))) (q (q (w 0x4cc090889f0081 0x279c05a86548083 0xf9c58287670c26 0x96408583d50726) (w 0x13ec0c082570082 0x36e4342821102f6 0x3064e789aa816b 0xf9432382ed101a)) (q (w 0x1d0c34489a106e2 0x18a439a87390912 0x34634283c30c56 0x5245b282310ead) (w 0x1c043ed40dd8786 0x39941c1861b1832 0x1b4a08ec9cf0732 0x1c6c20580ab02de))))))) (q (q (q (q (q (q (w 0x2ce464c86eb1dae 0xd0408e873b03ca 0x2ae11883c3185a 0xd240c2830503c9) (w 0x172c11280210156 0x5c4b389970786 0x26ac06e875112ae 0x20443ae8707139e)) (q (w 0x1dcc409880d101e 0xc2b5855f01a2 0x6c44cb8685004e 0x2d44ab801712ce) (w 0x36e400985310786 0x157c6aa40ab810a 0x8cc2f4802108da 0x259c0098997044a))) (q (q (w 0x191c5b28957002e 0x1dcc2b5855f0c52 0x271c4f38785185a 0x2d405587670ed6) (w 0x259c1e180270006 0x4c2988997002e 0x259c65c80851b72 0x860428db9002e)) (q (w 0x33c36a80290a45 0x344c599873b03ca 0x8cc1188149046e 0x1bbc37f8a0d0342) (w 0x199c382876f0e06 0x104c37e89c7198a 0x104c37e89c7185a 0x1914787882f1136)))) (q (q (q (w 0x259c2cf86c3132e 0x36e43d68957002e 0x32e46dc889b0782 0x5c0108967133e) (w 0x2146dc80130006 0x187408d872c8043 0x3edc2558d47047a 0x8444c985c70446)) (q (w 0x860428db90042 0x169a014c1330145 0x9c00180ab80b6 0x259c4cb86850a62) (w 0x2146dc8021002e 0x164c61f40b58026 0x89c17386fd1666 0x2e7c1c28413046e))) (q (q (w 0x30407540cf8292 0x191c409880d0ee2 0x15ac34283c3019e 0x14c401380030abe) (w 0x20400b8967132e 0x264c6dc8b0b12ae 0x2140108db9016a 0x1eb40a140b58026)) (q (w 0x8405a899f08fe 0x8600980851b72 0xd3422280ff04d1 0x36205ac151147e) (w 0x8434f80170256 0x189c11086588183 0xd343ae88130ee6 0x256c362822d02a2))))) (q (q (q (q (w 0x13ec1e189670c4a 0x2d611680b481a3 0x5c06cc69f01b1 0x2d6444740eb8042) (w 0xf0c37388130eba 0x2e14714882881ff 0x3fc2b98ecf03ae 0x21b207fc22d0786)) (q (w 0x2d207fc0ff0ada 0x1414367802f112e 0x3fe34283c301fe 0x21cc2b9878d1d9d) (w 0x15b43678373123e 0xcc07f896f02a2 0x5c2e580d101d6 0x4c04280210006))) (q (q (w 0x256a068c0c10786 0x25c405540eb8e56 0x3ac34280270006 0x2d207fc0170026) (w 0x1414792802f12aa 0x5c2e580eb01fe 0x1a141e180130006 0x25bc7708624805f)) (q (w 0x34406c8033005e 0xbe01080170182 0x2ce40f2834f1631 0xd2433083051356) (w 0x1e6c3d7875d185a 0x26cc3b387fb0dfa 0x8c428281511c02 0xe940f240b58466)))) (q (q (q (w 0x8dc1a48d9d04d2 0x8c459940c182a2 0x43430c8b8c81a3 0xe946698b0501be) (w 0x5442c4858f01a2 0x2d40608661060e 0x2d60a882370782 0x3e45ec825904c9)) (q (w 0xd34592826905c2 0x1b0c0a885cb016a 0x264c43c889b0782 0x1b0c000856d0dc2) (w 0x259c4cb8975133e 0x84400b84fb0256 0xbe43518294816b 0x1ebc3838dc9105e))) (q (q (w 0x15b44c988790f6a 0x267c0a885050002 0x3944b3897512ae 0x312000c017016a) (w 0x11fc07a89931862 0x265c4ba899f02a2 0x400b85cb12ce 0xc010802f1b72)) (q (w 0xa32000c0850026 0x36e449040138122 0x60008027122e 0x8f2010c073105d) (w 0x84c4ab402782ae 0x20744ba402f908a 0x3442208b7080e7 0x73c0c9408583ca)))))) (q (q (q (q (q (w 0x9c409481d50332 0x3941a2895c8123 0x40c0f481b112ce 0xa4c14e8211002e) (w 0x32e205ac0010536 0xffc11d80c1835a 0xa6c09d82930422 0x158c05a40c58002)) (q (w 0xffc11d81ad04a6 0x4ec1498211016a 0x2d206cc0010536 0x2d606c80e5018a) (w 0x86c062c01712cd 0x4a465c40d98002 0x90c433820b01eb 0x3fe00080d903e6))) (q (q (w 0x40e4c0856301b1 0x2ce40f68c4d1885 0x2c140288cd08237 0x27a42e5811b0732) (w 0x264c3428943067a 0x3fc42a8001007a 0x15ac05a82e705c6 0x14644d80d90abe)) (q (w 0x157c73d8c430b29 0x279c5be89af0ad6 0x3cc3b3876b0c52 0x14c44f4805107d6) (w 0x1a144a180d9067a 0x2154000803d1326 0x40c2d780b501fe 0x46465c40519866)))) (q (q (q (w 0xc842cf82eb105e 0x1444cf810301b2 0x3b1a07fc0b50002 0x409d80f90566) (w 0x2d407f819e8233 0xa5c190811910aa 0x1444cf80010206 0x2ef41b2411d81b2)) (q (w 0x1ae45d08219044a 0x1c0c1db8b6b0966 0x255c07f8683023a 0xc8442a81190f5a) (w 0x40c14b859f0d86 0x406c80b50276 0x2f32028c051133e 0x402880d90646))) (q (q (w 0x260c2b5811a81ff 0x36401e856312f6 0x1441258d0101fe 0xcf44f482e705c6) (w 0x2c12081c0b50002 0x40c1cc8cd100a6 0x158c4c186850792 0x37bc05a85cb05ce)) (q (w 0x364028824b1a02 0x18a415340538002 0x158c73d897b1306 0x29143b58b7d1886) (w 0x37bc0298a730792 0xcf44f4803d1a02 0x36402880010496 0x3646c680b501fe))))) (q (q (q (q (w 0x1f2a028c0511b72 0x412029c05100ba 0x31ec43c83930252 0x2154121813b0ada) (w 0x4028800d018a 0x267c07a81fe80bb 0x4062885500ba 0x5da029c0531b72)) (q (w 0x1444ba405d876e 0x14c00b89670aa2 0x34bc29082f4818b 0x3d636180010fba) (w 0x22d4123863b04f5 0x13ec05a82f50a42 0x3d607a80010d86 0x52c4ab81131e31))) (q (q (w 0x98c2b38ea881ff 0x32e407f80f50232 0x267c4c985631302 0x3144b389750a0a) (w 0x144000803d002e 0x2d605a805302f6 0x15943838aaf0a71 0x30244ae8813101e)) (q (w 0x25844ad867b0d8a 0x14401e801712c6 0x405a824b00a6 0x1b1402a403d8792) (w 0xf4000824b0cf6 0xf42a880b500a2 0x5c681403d80a6 0x3ed200bc0010496)))) (q (q (q (w 0x158c68080010496 0xf400b80010496 0xf644d8017816a 0x5c33d86c51b19) (w 0x364000803d0496 0x5e5f0824e8003 0x4201ec15510a9 0xf400640519af6)) (q (w 0x1bf403c403d92ce 0x226c0a48585187e 0xf44ba89671242 0x774051403d9302) (w 0x4d405140538412 0x83c07040558246 0x48c1054079826a 0xabc03c8bbd0146))) (q (q (w 0xdc42a81df0526 0x1a7c01e813b12ce 0xf64c089750002 0x2d62af856b0c8d) (w 0x16cc1f580cd030d 0x30fc62987670dfa 0x206401e40c58786 0x33611f8804807b)) (q (w 0x33ea014c1210051 0x4ac01e40d98002 0x203434d865081eb 0xf0c34286e719a2) (w 0x10e425c885281ff 0xe641d2869b1666 0x2d2081c4090b8a 0x185c4e389e701ba)))))))) (q (q (q (q (q (q (q (w 0xf9c58287670ed6 0xf3c1e180ff0206 0x77c54640b58d0a 0x3d433f8001040a) (w 0xd3206ec11f007a 0x14fc09f84350fae 0x2b7a07fc22d0a82 0x37407a820503be)) (q (w 0xf433f8001007a 0x40e087803c81bb 0x25f4498805b09ad 0x40c425811f12ba) (w 0x92c48b822d0786 0xf401980dd12f6 0x3ae45bb405b81ea 0x157c59984890732))) (q (q (w 0x16c33f41138ad6 0x1854229405b807a 0x2c1402784d71d0e 0x8b41e18685074e) (w 0x25f44988979009f 0x21bc01e803312f6 0x374081884b00b6 0x245a02dc00101ea)) (q (w 0x37402d81038436 0x77c424403d807a 0x3d401e827512d6 0x44c5403d8002) (w 0x8ac22780a280b7 0x386c24181950152 0x3aec00840dd825e 0x2840978ced0902)))) (q (q (q (w 0x348401040f58002 0x14ac07a89570152 0x20443df892f0262 0xf4011857d162a) (w 0x1b1c2b1885512ce 0x9c0f140218d3e 0x1d12013c27f0552 0xbb424f8efb0976)) (q (w 0xb1462989df0b66 0xf0c2a980c5053e 0x15f44cb80c30ca6 0x840a8833d0006) (w 0x1e9458d4021807a 0xbbc149813b037a 0x4ec08b81e30002 0x15a443c80150526))) (q (q (w 0x1a7c01086c71242 0x106402840218256 0x65429786710a26 0x87c01f852e80a3) (w 0x4ec1218217037a 0x21540cb87411242 0x84000851f007a 0x198c45b85d6807f)) (q (w 0x7bc58c853500ea 0x397445d85b3096e 0x1efc51c810b1672 0x1a6c38387c7155e) (w 0x20442ae83930732 0x3344409880d101e 0x15f42b2851f135e 0x250c619868513fa))))) (q (q (q (q (w 0x3224490813b132e 0x262c2b48879022e 0x328a03ac00108ca 0x2046b740c395ce) (w 0x27f4061807512ae 0x15f44a189971316 0xfc000803d0d0a 0x87a01fc0150042)) (q (w 0x2ec410f4075837a 0x20fa062c1f9037a 0x2b0207ac21b021e 0x3d41e188af021e) (w 0x3d601f803d0afa 0x466342815919a1 0x4641de873d0315 0x14ac4fe8011096a))) (q (q (w 0x246448e8117145a 0x3224342800306b2 0x86c000857d0186 0x1b448d4119807a) (w 0x32240018911123a 0x21cc43a806c8237 0x1b62b4886910ca 0x1b408b80c503e1)) (q (w 0x46408d813b0496 0x14c434f80f502f6 0xfc0198021007a 0x321405b403f8002) (w 0x1dc455787d30f7e 0x3a5c409880f1022 0x258c49486250aba 0x15944fe80c30ac6)))) (q (q (q (w 0x1a1401e857d01b2 0x275a010c03f0042 0x3e1437e823101f6 0x10ec5cd817501be) (w 0xe8c01e403f82a2 0x844c081030042 0x846dc898a8043 0x36e4010403d8002)) (q (w 0x2de138803480db 0x21e42b6815512cd 0x2eac01080918122 0x3082061c02104e2) (w 0x4fc12d82e105d6 0x264c6e080a30322 0x13ec04b808b00ca 0x754094825f0786))) (q (q (w 0x12147ae40658042 0x4a412f85010626 0x2ae438887808117 0x3cc3b3899d044e) (w 0xbac6d1807f0d2a 0x7040cd808b105e 0x754094825f0786 0x27f41c983990042)) (q (w 0x1944ab803d0d0a 0x5544b3856d10f2 0xb0a03fc02104be 0x64276813f003e) (w 0x271c6f085b9029e 0x15cc2c987390f22 0x33442af856b0ece 0x27f4032807f07ce)))))) (q (q (q (q (q (w 0x265c1e1803d0d0a 0x15b443c81d50252 0x8412f815512ce 0x84365825f1136) (w 0x4a46bc40198186 0x5ac12189671972 0x8434f8921006e 0x66010801904be)) (q (w 0x3400c806d10a9 0x14440548cfc8033 0x83c0b18110803f 0xa404c80a307aa) (w 0xdc0b680fc806f 0x19c402640378052 0x80422880b91776 0x1a7c01b404d89f6))) (q (q (w 0xde01082af0526 0x1ea41c9819b0385 0x184c15c8573160a 0x12c24586411402) (w 0x13ec07486850d3e 0x1b6a025c0010042 0x227c12e8497035a 0x11441f78d17019a)) (q (w 0x13ec02080e90402 0x66c6c740658002 0x15cc2da8cd10f52 0x2dfc052406d8042) (w 0xf0c19e80030306 0x79203fc149046e 0xc66e838505d2 0x226c0a48997067a)))) (q (q (q (w 0x83453c8e608117 0x3c8c200871d0e76 0x22c034806b1ad6 0x3924417807f021a) (w 0x52411b804b00da 0x265c19e80031136 0x13ec02081b10786 0x1944c983cf0b8a)) (q (w 0x8407489671972 0x16bc05540418d0a 0xcf400186850042 0xa6456182d08097) (w 0x2c5c0bf406598c2 0x1ea41c986fd0336 0x12bc2b98cd1187e 0x345c219806900ca))) (q (q (w 0x12c4c9820107de 0xcf4342889b0292 0x259c65c83c3132e 0x1040bd802101d2) (w 0x16bc05a40418002 0xcf4001803d0042 0xba4599404b8032 0x2e7c1c284dd057e)) (q (w 0xc4178f0f0822 0x52411b8997067a 0x255c4b384091136 0xe944f380d280cb) (w 0x2e040c18cd30dfa 0x6ac0e0406b8d0a 0x18d40d6823d0022 0xae405786550c6e))))) (q (q (q (q (w 0xbe4280826b09f2 0x3ba03fc00103ae 0x1bfc37e89cf13ce 0x1a1401e8413070a) (w 0x1a403f408b8292 0x32c03580f90116 0x259c025899300ca 0x255c4cb8021023e)) (q (w 0x8dc1e1803d0082 0x12e00c889b0292 0x158430b82c90365 0x1846678cd10ade) (w 0x12c43c83a7160a 0x6444d8149046e 0xcf4001803d0d0a 0x259a025c3c3132e))) (q (q (w 0x2044cb8003019e 0x206a032c89b067a 0x1846678cd1044e 0x47c43c83a7009e) (w 0x5244fe823700ca 0xf401085af1136 0xcf400186850032 0x283a030c3c3132e)) (q (w 0x18402540659c82 0xf400c804112ae 0x28a020c0211b72 0xa41498bbd01fa) (w 0x33dc0e3404b855e 0x3c3c1c981ad07ce 0x12c10780130222 0xabc01b8c330052)))) (q (q (q (w 0x4e010869f0526 0x1d9c4f38043135d 0x19f40eb882f1b46 0x44a01bc3c90042) (w 0x8a4117862900f6 0x1ec175876301e6 0x259c4a18e49105e 0x1a144fe8021023e)) (q (w 0x15c01440438792 0xb843af80b100da 0x29143cb8b39105e 0x1dc43e38f391b46) (w 0x3344409880d0732 0x15cc24285b50d4a 0x27f41e480370086 0x47c4b389430d0a))) (q (q (w 0x1344c985c50042 0x30ea01bc02109f6 0x1e14244804389ba 0x33e43b581471d72) (w 0x19144178da306e6 0x12e4a1855f0ad6 0x279c3c2804318c9 0x2f943b3876b0592)) (q (w 0xf417586951b46 0xa0c37e40438792 0x1364ab86830dfe 0x10c086859300bd) (w 0x842d7837319f2 0x1c82021c3c90032 0x2ddc0cf804d05c6 0xf244ab80811286))))))) (q (q (q (q (q (q (w 0x1a9c25d8c3a809b 0x1d9c3b589e70f0a 0x1d7c0898b39190a 0x1a144fe8081028e) (w 0x12ec66b40578792 0x61c20886fd0072 0x18b2030c03d0812 0x1d7c02b8e7b05c6)) (q (w 0xf24040803d00c2 0xe402f841080af 0x13408680570b26 0x16bc2af856b0086) (w 0x6404089430042 0x1a144fe89570812 0x259c0098037007a 0x27a400c803d023e))) (q (q (w 0x4e44d80411242 0x3f542b98e971325 0x14a46b380551992 0x1d9c4b389e70a22) (w 0x15bc2b0856d0c2e 0xf241d38b0507ce 0x21e201bc9430d0a 0xdc43c4039850a)) (q (w 0xf4490889b0026 0x4e0108db90082 0x8400980e512e9 0xbac0498828806f) (w 0x25d4010803704b6 0x117c1e8801300e6 0x4c4478019122a 0x10636280da806f)))) (q (q (q (w 0x840098975006e 0x10e0728020806f 0x10c01085af009d 0x24b401e803710da) (w 0x10448a807312e2 0x4c010801912ea 0x661d38c7a8027 0x8401a88791136)) (q (w 0x176201ac85504e2 0x31ec75181150056 0x2abc01789fb1366 0x203440782a5141a) (w 0x16442b68a7d10f2 0x215401e80211136 0xd44b380130a0a 0x1d04009402b8026))) (q (q (w 0xa4c01bc921006b 0x41408b88788083 0x4ec20a8393074e 0x10401a89210087) (w 0x141477140358026 0xac342803512ce 0x90c021402b8026 0x255c04e8166806b)) (q (w 0x7bc2ec88550486 0x20341c981290222 0x31ec4178879102a 0x84565856d14fa) (w 0xd44b38243007a 0xdc44d801310aa 0x6443c402b8056 0x1dc28188b08033))))) (q (q (q (q (w 0x259a00cc89b0032 0x6644d80190aa2 0xd6000807501c1 0x4e01580190025) (w 0x4a00cc687030d 0x372009c0211b72 0x5c029402189f6 0x4ec019817706ba)) (q (w 0x11c01140178496 0xae06380ba8047 0xde1388f8f040d 0x6d201ec2e11ad9) (w 0x15fc7868ec30ece 0x3e0c00440418782 0x3c3476186fd1b6a 0x1060a8857f0082))) (q (q (w 0x10e7c289811136 0x25d442a81550029 0x11c0488980808f 0x14a2023c85512ea) (w 0x25d42888ccd00aa 0xb72026c013133e 0x3e72027c617074a 0x13400a40538732)) (q (w 0x1343d68980809b 0x1360098975133e 0x196c06482b901ad 0x27c1cb82f914d6) (w 0x15e00084fb03b6 0x17e03e84e30281 0x1b7c6358d0d18d1 0x35b41d2805f00c3)))) (q (q (q (w 0x226c02981491342 0x255c4ba8921132e 0x14e023804d00b6 0x3e0c61682330011) (w 0x5241e08b830306 0x1dac4e38b7d1136 0xc28f80530ece 0x540d880471242)) (q (w 0x5ec00f4015925e 0x544c0859f008e 0x7e009899f12ea 0x104411984dd0225) (w 0x265c03e8cab0342 0x26841d283c10292 0x35b44d083a500c2 0x259c20489970006))) (q (q (w 0x1344ab805b003e 0x24840238149046e 0x11a473080d080a7 0x273c3c28b83180a) (w 0x1da43b589c714be 0x52411b80530ece 0x24844cb85c50006 0x102402389750b3e)) (q (w 0x255c02d801f12ce 0x26044cf86c3009a 0x5644d8013002a 0x14ac00884eb01b9) (w 0x7e49781170346 0x215400f80211301 0x32e2010c38d003f 0x7c4b38021054a)))))) (q (q (q (q (q (w 0x8c4151401f90aa 0x37c59787c50d36 0x3c34299855d046e 0x10ec2e2815d0782) (w 0x16c001889b0043 0x7c4ab8921132e 0xb3405f4047802a 0x11c4c080b712ce)) (q (w 0x2154490801500b6 0x1492023c01f12ae 0x10ec490889b02ba 0x255c0238879074e) (w 0x1f8a00fc015003e 0x45c0518a2d1172 0x6ea023cd751a22 0x188c02b85210832))) (q (q (w 0x11c36184fb0fc6 0x10a026c013133e 0x7c4cf8003008e 0x4c28f80151242) (w 0x15a402689808087 0x7c021887902f6 0x30a45758b8c8087 0x15ac3828ae11f06)) (q (w 0x2146068a3f0eb6 0xf040a88237009e 0x259c4cb8003009b 0x16c49080150086) (w 0xc2021c89b003e 0x3e140a880bf007e 0xf0421d81750462 0x5400f89970006)))) (q (q (q (w 0x248402d804312ae 0x7244f140159136 0xf64002401f8146 0x7a002c2930276) (w 0xf4c0ce401f80aa 0xd7402c826103ce 0x78c00f824106c2 0x14149813b00f2)) (q (w 0x83c5de8402803f 0x4c4cf829303ce 0xa40d681108063 0xc401fccb90053) (w 0x141498975055e 0x544cf801f12ce 0x400985e70b92 0x79c0fe8cb88063))) (q (q (w 0x141498867051e 0x179c2e4801f12ce 0x10e0008013133e 0x215402180c10259) (w 0x7c4b380050526 0x179c2e48015133e 0xa2021c0010026 0xa3c1b081e70482)) (q (w 0x14e00282930276 0x9840f383d504ed 0x904046835d07ae 0x2fc4ab82930276) (w 0x7c4b3898b0062 0x179c2e48015133e 0x8f202bc0010026 0x3c40f3826104fa))))) (q (q (q (q (w 0x5cc051802904e6 0x140d6805300ae 0x226c0a5817b0a62 0x10c00a8293133e) (w 0x259c65c80130062 0x172400a899f003e 0xa600080130bce 0xa4005820f007d)) (q (w 0x7c4b38293000a 0x179c2e48015133e 0x25d2002c0010026 0x2604497800b823e) (w 0x264c4cf897508b2 0x26043648013000a 0x25d4002899308b2 0x14200ac013133e))) (q (q (w 0x2c4a00fc8550262 0x9b4652889b086a 0x28c417806f09c6 0x9c04a80890136) (w 0x21540118921133e 0x144c9801f12ae 0x5344978013002a 0x114209401f800a)) (q (w 0x15fc0208f0d0dfa 0x147c014c89b004f 0xc4908015003e 0xda00fc005029a) (w 0x1b0c00386b705b2 0x72411a81310c66 0x8c42a80b70262 0x26040028993133e)))) (q (q (q (w 0x2262018c013003e 0x39c17082f91e1e 0x30f4003889b0cb2 0x264c49086330d86) (w 0x260400a899f000a 0x4c018817b003e 0xde0508d6a8063 0x1c4c143812910f1)) (q (w 0xb6401b89571eca 0xf046bf8e810ae6 0x29ac44d83f902ba 0x1b0c61e8007092a) (w 0x267c4c9898b0c66 0x189400f89811242 0x542988031000a 0x4c00088550046))) (q (q (w 0x200c2b98ee48047 0x30c457f83f90d6a 0x18cc3618c3d000e 0x7c4c0899f1326) (w 0x5400289210046 0x111a00ac0130002 0x270c5cd856b15d6 0x54428287671a0e)) (q (w 0x267c1378992803f 0x4ac0098005002a 0x215c087899e800b 0x69468040158026) (w 0xbac263402392ce 0xbf40154031800a 0x5e410f8259047a 0x74c04e8daf0322))))))))) (q (q (q (q (q (q (q (w 0x441668031105e 0x255c29581a319da 0x8c005811f022e 0x14b2005c001000a) (w 0x3b6401a824d1602 0x35ec0ad844d0ce6 0x18cc67680111aea 0x255c4c9852b0346)) (q (w 0x401181170016 0x2602005c855000a 0x54005802b925e 0x2e00a8aab1242) (w 0x4c412182550069 0x54011800b0276 0x2c10d8855000a 0x87424a80108017))) (q (q (w 0x540058235005e 0x19d401a400b8002 0x45c03b8d7506fa 0x2aac42a402f800a) (w 0x25a2005c0150016 0x4c00580238046 0x251c013889c8017 0x4c002800b03be)) (q (w 0x86c4cf40318002 0xc600980311246 0x4c0188fb3133d 0xde55589808063) (w 0x72c6a284bd18bd 0x270c2b287170f72 0x52c2ae85370f5e 0x400281df0afe)))) (q (q (q (w 0x3e0c004850d01c6 0x265c72e8b1f1d52 0x52c0188aab1286 0x4002800b03be) (w 0x127c25b87148013 0x26f464b8d450aba 0x1c1c4e1876f0f86 0x15fc00486fd0e0a)) (q (w 0x250c4cb800b03be 0x400280311556 0xc455581b11136 0x260188aab125e) (w 0x45c01a8bb10415 0xc40048036806b 0x92c09d80348013 0x3a44ba4035800a))) (q (q (w 0xfe5558082806f 0x21c37e8a271e39 0xfc07c80551d52 0x248444d81db0782) (w 0x2aac311802f006e 0xc4005817b0d86 0x20a017c0050012 0x106402440378512)) (q (w 0x1acc17e82ba807f 0x98409281370a42 0x18c5e087e307ae 0x154043803f174e) (w 0x188c02381db006e 0x4ec005817b0d86 0x24018802f0512 0x3e946788170805f))))) (q (q (q (q (w 0x9201bc0a90a22 0x23e423180070456 0x151a012c6c30202 0x1cd201fc005177e) (w 0xb8c31887e10ade 0x21a4601856107c6 0x3074354803f03ae 0x271c5b587d50ece)) (q (w 0x222c4a08c0d0eb2 0x2444116892512aa 0x4002801312a2 0x7401b894d004a) (w 0xc4005817b12ae 0x2e009802f0012 0xbc005828912ad 0x259a004c0310012))) (q (q (w 0x260098009145e 0x267c10282150329 0x4c0d788570406 0x3ee4019899e8017) (w 0x260c232800b03be 0x400280131246 0x15402e8b768017 0x6a40dc839301f2)) (q (w 0x85c42b8081133e 0x6bc00580050026 0x32005c0130012 0x248444d818f1486) (w 0x1408b8aab132e 0x34010884e803b 0x20d442a8a430066 0x2134428884b107e)))) (q (q (q (w 0x43658117003a 0x74555802a803b 0x21e200ec00b0012 0x264c2b48bcf035a) (w 0xa44006857f1b36 0x226c4c0898b04c2 0x90c1508aab0562 0x86000813b042e)) (q (w 0x7401081d910a9 0x248200ec00b0012 0x140ef80030052 0x3c9444a40218002) (w 0x400281df004e 0x24642a5891a804b 0x2e1c0108033004a 0xc004808103be))) (q (q (w 0x8600280010026 0x260405680331e55 0x240408021122e 0x782010c01d000a) (w 0x325c2ae868b05c6 0x2dac3b787c31c82 0x1c0c382870709c2 0x226c5dc83cd09de)) (q (w 0x2044cb898b1286 0x96000800503be 0x224c2ae836913ed 0x383421d85cd110e) (w 0x2ddc1f58c0105c6 0x1dbc37e8a5f1386 0x1c0c3c38c230e0a 0x4c04081df0312)))))) (q (q (q (q (q (w 0x6fc07c80050002 0x92c01a8017076e 0x4ec0bd80250066 0x400281df0a62) (w 0x5c0ec8980802f 0x2c004801d0042 0x5e00980228017 0x40028f2503bd)) (q (w 0x77a00bc625002e 0x244c09e82390a62 0x2c4b3895d002e 0x14000800908ca) (w 0x3607b800c8017 0x73200bcdad12cd 0x173c3b381f503f6 0xf0443c83a707c6))) (q (q (w 0x226c0ea82eb02ba 0x265c4c58921105e 0x36b408380070202 0x760008005046a) (w 0x1f643ae8c0d1069 0xcc427822d1e36 0x74426883f10aa 0x2400a8017001a)) (q (w 0x3600080050016 0x25a40d7821710ad 0xec42a40158026 0x3400a80170512) (w 0xedc0af400d8016 0x18cc6bf86bb0cd6 0x2c6dc899e802b 0x2040d040178026)))) (q (q (q (w 0x1cc4478005045a 0x760bd8037122a 0x1bf42b989c70029 0x264c44d81871982) (w 0x1479281510102 0x199478f8064802b 0x1f1c4e38b6b115a 0x2ee437f86fd0e06)) (q (w 0xcc44a89850342 0xff43618081002a 0x5600080051e4a 0x152a010c9c702bd) (w 0x2484019891b08be 0xdc00e80151232 0x14001808102f6 0x3c4a001c0010026))) (q (q (w 0x22344ec8b830c4e 0x167c3bf83b701fe 0x3ac01985c5045a 0x259c312895f1226) (w 0x3400484650006 0x1400580170d86 0xb8431040038002 0x264c084854a802b)) (q (w 0xa244c589430102 0x760098001000a 0x92459f801505f5 0x19ac33685ff044a) (w 0x1aec74080110ae6 0x18cc09d86c30bda 0x20ba00ac005187a 0x3541c0810b1b12))))) (q (q (q (q (w 0x42a011c005022e 0xad415b851d00aa 0xb8431086570022 0x8c43c83a707c6) (w 0x4ec3618d7f0cd6 0x30f400386330512 0xd5403380548023 0x29c0ce810b044a)) (q (w 0xbf415582ad167e 0x188421a80bd05c2 0x15cc290801b03a2 0xedc1eb82610022) (w 0x270c5b5876f002a 0x1bf438187050e22 0x18cc44d814b1772 0xa2407b8975003a))) (q (q (w 0x34040817b08ca 0x2c00b86c30012 0x2600280030276 0xc004828912cd) (w 0x147c001c00b002e 0x2e009899e8013 0x364c085630005 0x4600589570f5a)) (q (w 0x56001808f1971 0x264c00f803d07e9 0x250c4c58997009a 0x226c000800312ae) (w 0x255c00a88551862 0xe7200ac92112ea 0x28e200bc1d7085e 0x163c2c481f5081e)))) (q (q (q (w 0x99c37f83bb078a 0xbac58f83730032 0x14001814b00f6 0x71417881ac8037) (w 0x2c403480f902c2 0x15cc29080190d1e 0x6c41781d70702 0x52c4a1898b132e)) (q (w 0x23c42a89751136 0xb200cc0010006 0x1b0c27d800f0c66 0x264c00c8cb8801f) (w 0x344ab8015001e 0x3e001800b0022 0x262c4cb83c10095 0x226c00080050006))) (q (q (w 0x167c0078dbf10aa 0x2c490800d0d86 0x12a008c0031972 0x14001898b132e) (w 0x10c465a40158002 0x12cc35c84f5036e 0x400486c30b3e 0x641db80148033)) (q (w 0xc8442a80391136 0x11943618011052e 0x2c006859f001e 0x170c78f40118012) (w 0x271c01087c70886 0x5600287670ed2 0x546d18017105d 0x1b0c4c58997009e))))))) (q (q (q (w 0x264c61e80070c66 0x14141e0815d17ba 0x14000892112ea 0x2c008800f0006) (w 0x1772003c89b001a 0x7bc0fb8993044a 0x9cc0fe88671afe 0x262c17a828b01da)) (q (w 0x400181290486 0x219c65a8602802b 0x148427a80b30862 0x4ec2328243002a) (w 0x5600080090d86 0x325c4178f230f29 0x5c4fd8e4100e2 0x28345b587870ede))) (q (q (w 0x1bfc381870509b2 0x2040a58f190822 0x1b0c44d801510aa 0x10242328943132e) (w 0x1400189751316 0x2c00680070002 0xc65c800f0022 0x240098ab08003)) (w 0xe00080131f66 0x18aab0001 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h32 h44 h46 h52 h56 h58 h59 h62 h64 h79 h108 h116 h120 h122 h123 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R u1 Z3 1),(R u1 Z3 1)⟩,Z904,Z1712,Z2700⟩,⟨⟨Z161,(R Z3963 u79 79),Z161,Z161⟩,(R Z1041 u116 116),(R (R Z1869 u108 108) u116 116),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨Z465,Z4042,Z465,Z465⟩,(R u57 Z1242 57),(R u120 Z2057 120),Z3434⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4138 u60 60),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R u21 Z1449 21),Z2390,Z3652⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3902,(R u1 Z37 1),(R u1 Z37 1)⟩,Z933,Z1753,(R u120 Z2795 120)⟩,⟨⟨Z187,Z3982,Z187,Z187⟩,(R u21 Z1080 21),(R u46 (R u37 Z1910 37) 46),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z491,(R Z4062 u60 60),Z491,Z491⟩,(R (R Z1314 u28 28) u58 58),(R u46 Z2135 46),Z3500⟩,⟨(R Z640 u5 5),(R u62 (R u32 Z1513 32) 62),Z2416,Z3713⟩⟩,⟨⟨⟨Z87,Z3926,Z87,Z87⟩,Z970,Z1782,Z2858⟩,⟨⟨Z309,Z4000,Z309,Z309⟩,(R u21 Z1131 21),(R u37 Z1970 37),Z3296⟩,⟨⟨Z513,Z4093,Z513,Z513⟩,Z1355,(R (R Z2219 u108 108) u123 123),Z3545⟩,⟨(R Z720 u110 110),(R u32 Z1559 32),(R (R Z2487 u108 108) u110 110),Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3944,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1011 u28 28) u52 52),Z1814,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z408 1),Z4023,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1182,Z2022,Z3336⟩,⟨⟨Z533,Z4117,Z533,Z533⟩,(R Z1391 u123 123),(R u62 (R u46 Z2339 46) 62),Z3591⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1604 u79 79) u96 96),(R (R Z2591 u116 116) u122 122),Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3880,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z920,Z1726,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z175,(R Z3968 u79 79),Z175,Z175⟩,(R u21 (R Z1059 u5 5) 21),(R u37 (R Z1888 u5 5) 37),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z472,(R Z4047 u60 60),Z472,Z472⟩,(R u121 Z1265 121),(R u57 Z2074 57),Z3441⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4143,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u85 Z1482 85),Z2395,Z3658⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3908,(R u1 Z42 1),(R u1 Z42 1)⟩,Z943,Z1757,Z2823⟩,⟨⟨Z193,Z3986,Z193,Z193⟩,(R u21 Z1086 21),(R u101 Z1934 101),(R Z3237 u59 59)⟩,⟨⟨Z497,Z4081,Z497,Z497⟩,Z1319,(R (R (R Z2166 u108 108) u110 110) u122 122),Z3509⟩,⟨Z651,(R u62 Z1518 62),(R Z2430 u79 79),Z3719⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3930,(R u1 Z91 1),(R u1 Z91 1)⟩,Z980,Z1791,(R u120 Z2894 120)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4004,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1142 21),(R u101 Z1986 101),Z3317⟩,⟨⟨Z518,Z4102,Z518,Z518⟩,(R (R Z1364 u28 28) u59 59),(R u46 (R u37 Z2278 37) 46),Z3564⟩,⟨Z742,(R u32 Z1563 32),Z2537,Z3778⟩⟩,⟨⟨⟨Z141,Z3949,Z141,Z141⟩,Z1016,(R (R Z1839 u44 44) u52 52),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z434 65),Z4027,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1196 32),Z2042,Z3351⟩,⟨⟨Z547,Z4123,Z547,Z547⟩,Z1423,(R u62 (R u46 Z2345 46) 62),Z3615⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2613,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,Z924,Z1732,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z179,(R Z3972 u79 79),Z179,Z179⟩,(R u85 Z1064 85),(R u101 Z1892 101),(R u121 Z3143 121)⟩,⟨⟨Z476,Z4053,Z476,Z476⟩,(R u121 Z1277 121),(R u121 Z2093 121),Z3460⟩,⟨⟨(R Z613 u108 108),Z4149,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1496,Z2401,Z3665⟩⟩,⟨⟨⟨Z61,Z3917,Z61,Z61⟩,Z954,Z1762,(R Z2830 u56 56)⟩,⟨⟨Z288,Z3992,Z288,Z288⟩,(R u85 Z1107 85),(R u101 Z1941 101),Z3245⟩,⟨⟨Z501,Z4085,Z501,Z501⟩,Z1331,Z2170,Z3515⟩,⟨Z671,(R (R Z1549 u96 96) u126 126),(R u46 Z2437 46),Z3742⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3934,(R u1 Z102 1),(R u1 Z102 1)⟩,Z986,Z1799,(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z380,(R Z4012 u60 60),Z380,Z380⟩,(R u85 Z1157 85),(R u101 Z1997 101),Z3322⟩,⟨⟨Z522,Z4106,Z522,Z522⟩,Z1369,(R u101 Z2316 101),Z3570⟩,⟨(R Z749 u16 16),Z1572,(R (R Z2562 u52 52) u58 58),Z3784⟩⟩,⟨⟨⟨Z151,Z3953,Z151,Z151⟩,Z1023,(R (R Z1844 u44 44) u52 52),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z443 65),Z4033,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1218 120),(R u120 Z2049 120),Z3401⟩,⟨⟨(R Z559 u79 79),Z4127,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1430,(R u46 Z2351 46),Z3619⟩,⟨Z894,(R u37 (R u1 Z1666 1) 37),(R Z2620 u59 59),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3898,(R u65 Z31 65),(R u65 Z31 65)⟩,Z928,Z1749,(R u62 Z2773 62)⟩,⟨⟨Z183,(R Z3976 u79 79),Z183,Z183⟩,(R u85 (R Z1075 u69 69) 85),(R u101 (R Z1904 u69 69) 101),(R u62 (R u46 Z3166 46) 62)⟩,⟨⟨Z484,Z4057,Z484,Z484⟩,(R (R Z1310 u28 28) u58 58),(R u121 Z2106 121),Z3488⟩,⟨⟨(R Z617 u108 108),(R Z4157 u60 60),(R Z617 u108 108),(R Z617 u108 108)⟩,(R u62 (R u32 Z1504 32) 62),Z2409,Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3921,(R u65 Z68 65),(R u65 Z68 65)⟩,Z962,Z1771,(R u120 Z2840 120)⟩,⟨⟨(R Z295 u69 69),Z3996,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1112 85),(R u37 Z1960 37),(R Z3260 u123 123)⟩,⟨⟨Z505,Z4089,Z505,Z505⟩,(R Z1339 u122 122),(R (R Z2194 u44 44) u59 59),Z3522⟩,⟨Z700,(R u32 Z1554 32),(R (R Z2483 u108 108) u110 110),Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3940 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,Z992,Z1809,(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z403,Z4018,Z403,Z403⟩,(R u85 Z1168 85),Z2011,Z3328⟩,⟨⟨Z529,Z4113,Z529,Z529⟩,Z1378,(R Z2325 u110 110),Z3577⟩,⟨Z821,Z1597,(R (R Z2567 u52 52) u58 58),Z3792⟩⟩,⟨⟨⟨Z157,(R Z3958 u60 60),Z157,Z157⟩,(R Z1037 u116 116),(R (R Z1865 u108 108) u116 116),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z459,Z4038,Z459,Z459⟩,(R u120 Z1227 120),(R u120 Z2053 120),Z3420⟩,⟨⟨(R Z564 u79 79),Z4133,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1440,Z2386,Z3639⟩,⟨Z898,(R u101 (R u65 Z1692 65) 101),(R (R Z2642 u116 116) u123 123),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R u1 Z7 1),(R u1 Z7 1)⟩,Z905,Z1723,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z164,(R Z3964 u79 79),Z164,Z164⟩,(R u21 Z1044 21),(R (R Z1870 u108 108) u116 116),Z3105⟩,⟨⟨Z469,Z4043,Z469,Z469⟩,(R u57 Z1245 57),Z2064,Z3436⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4140,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1470,Z2391,Z3653⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3905,(R u1 Z38 1),(R u1 Z38 1)⟩,Z934,Z1754,Z2798⟩,⟨⟨Z188,Z3983,Z188,Z188⟩,(R u21 Z1081 21),(R u37 Z1911 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z492,Z4064,Z492,Z492⟩,Z1315,(R (R Z2141 u44 44) u58 58),Z3501⟩,⟨(R Z642 u5 5),(R u32 Z1514 32),Z2420,Z3715⟩⟩,⟨⟨⟨Z88,Z3927,Z88,Z88⟩,Z971,Z1783,(R u120 Z2887 120)⟩,⟨⟨(R Z323 u5 5),Z4001,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1132 21),(R u37 Z1972 37),(R u120 Z3298 120)⟩,⟨⟨Z515,(R Z4097 u60 60),Z515,Z515⟩,Z1358,(R (R Z2220 u108 108) u123 123),Z3546⟩,⟨(R Z722 u110 110),(R u32 Z1560 32),Z2488,Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3945,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1013 u28 28) u52 52),Z1817,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z411 1),Z4024,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1187 32),Z2029,Z3337⟩,⟨⟨Z541,Z4118,Z541,Z541⟩,(R Z1392 u123 123),(R u62 (R u46 Z2341 46) 62),Z3610⟩,⟨(R u21 (R u1 Z847 1) 21),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R Z2592 u122 122),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,Z921,Z1727,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z176,(R Z3969 u79 79),Z176,Z176⟩,(R u85 Z1060 85),(R u101 Z1889 101),(R u57 Z3117 57)⟩,⟨⟨Z473,Z4049,Z473,Z473⟩,(R u121 Z1268 121),(R u57 Z2076 57),Z3445⟩,⟨⟨Z603,(R Z4145 u60 60),Z603,Z603⟩,(R u85 Z1488 85),Z2398,Z3660⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3909,(R u1 Z43 1),(R u1 Z43 1)⟩,Z944,Z1758,Z2824⟩,⟨⟨(R Z271 u5 5),Z3989,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 Z1103 85),(R u101 Z1935 101),Z3239⟩,⟨⟨Z498,Z4082,Z498,Z498⟩,Z1325,(R (R Z2167 u108 108) u122 122),Z3510⟩,⟨Z654,(R u62 Z1519 62),(R Z2432 u79 79),Z3721⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3931,(R u1 Z92 1),(R u1 Z92 1)⟩,Z982,Z1796,(R u120 Z2899 120)⟩,⟨⟨Z353,Z4007,Z353,Z353⟩,(R u21 Z1144 21),(R u101 Z1987 101),Z3318⟩,⟨⟨Z519,Z4103,Z519,Z519⟩,(R (R Z1365 u28 28) u59 59),(R u37 Z2287 37),Z3566⟩,⟨(R Z746 u16 16),Z1565,Z2541,Z3780⟩⟩,⟨⟨⟨Z146,Z3950,Z146,Z146⟩,Z1017,(R Z1840 u44 44),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z437 65),Z4028,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1199 32),(R u120 Z2043 120),Z3378⟩,⟨⟨Z548,Z4124,Z548,Z548⟩,Z1424,(R u62 (R u46 Z2346 46) 62),Z3616⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R Z2615 u52 52) u59 59),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,Z925,Z1734,Z2753⟩,⟨⟨Z180,(R Z3973 u79 79),Z180,Z180⟩,(R u85 Z1066 85),(R u101 Z1895 101),(R u121 Z3144 121)⟩,⟨⟨Z479,Z4054,Z479,Z479⟩,(R u121 Z1280 121),(R u121 Z2096 121),Z3463⟩,⟨⟨(R Z614 u108 108),(R Z4151 u60 60),(R Z614 u108 108),(R Z614 u108 108)⟩,Z1500,Z2402,Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3918,(R u65 Z63 65),(R u65 Z63 65)⟩,Z956,Z1763,(R u120 Z2837 120)⟩,⟨⟨Z291,Z3993,Z291,Z291⟩,(R u85 Z1108 85),(R Z1957 u110 110),Z3257⟩,⟨⟨Z502,Z4086,Z502,Z502⟩,(R Z1336 u122 122),Z2183,Z3517⟩,⟨(R u46 Z678 46),(R (R Z1550 u96 96) u126 126),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3749⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3935,(R u1 Z103 1),(R u1 Z103 1)⟩,Z988,Z1800,(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z396,Z4015,Z396,Z396⟩,(R u85 Z1159 85),(R u101 Z1998 101),Z3323⟩,⟨⟨Z524,Z4107,Z524,Z524⟩,Z1372,(R u101 Z2317 101),Z3572⟩,⟨Z814,Z1573,(R (R Z2563 u52 52) u58 58),Z3787⟩⟩,⟨⟨⟨Z152,Z3954,Z152,Z152⟩,Z1026,Z1845,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z447 65),Z4034,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1220,Z2050,Z3412⟩,⟨⟨(R Z560 u79 79),Z4128,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1434,Z2382,Z3620⟩,⟨Z895,(R u37 (R u1 Z1672 1) 37),Z2636,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3899,(R u65 Z32 65),(R u65 Z32 65)⟩,Z929,Z1750,(R Z2776 u56 56)⟩,⟨⟨Z184,(R (R Z3978 u60 60) u79 79),Z184,Z184⟩,Z1076,Z1905,(R u62 (R u46 Z3178 46) 62)⟩,⟨⟨Z486,Z4058,Z486,Z486⟩,(R (R Z1311 u28 28) u58 58),(R u121 Z2109 121),Z3491⟩,⟨⟨Z618,Z4160,Z618,Z618⟩,(R u62 Z1507 62),Z2411,Z3707⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3922,(R u65 Z69 65),(R u65 Z69 65)⟩,Z967,Z1773,(R u120 Z2841 120)⟩,⟨⟨(R Z298 u69 69),Z3997,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1128,(R u37 Z1961 37),(R Z3262 u123 123)⟩,⟨⟨Z506,Z4090,Z506,Z506⟩,(R Z1340 u122 122),(R (R Z2195 u44 44) u59 59),Z3524⟩,⟨Z705,(R u32 Z1556 32),(R (R Z2484 u108 108) u110 110),Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3941,(R u65 Z117 65),(R u65 Z117 65)⟩,Z995,Z1810,(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z404,Z4020,Z404,Z404⟩,(R u85 Z1170 85),Z2016,Z3331⟩,⟨⟨Z530,Z4114,Z530,Z530⟩,Z1384,(R u46 Z2330 46),Z3578⟩,⟨(R (R Z824 u79 79) u96 96),(R (R Z1600 u79 79) u96 96),Z2586,Z3810⟩⟩,⟨⟨⟨Z158,Z3960,Z158,Z158⟩,(R Z1038 u116 116),(R Z1866 u108 108),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z460,Z4039,Z460,Z460⟩,(R Z1229 u96 96),(R u120 Z2054 120),Z3424⟩,⟨⟨Z565,Z4134,Z565,Z565⟩,(R Z1441 u96 96),Z2387,Z3641⟩,⟨Z899,(R u101 (R u65 Z1698 65) 101),(R (R Z2644 u116 116) u123 123),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3878,(R u1 Z9 1),(R u1 Z9 1)⟩,Z906,Z1724,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z172,(R Z3965 u79 79),Z172,Z172⟩,(R u21 Z1046 21),(R u37 Z1878 37),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z470,Z4044,Z470,Z470⟩,(R u57 Z1248 57),(R u57 Z2067 57),Z3437⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4141,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u85 Z1475 85),Z2392,Z3654⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3906,(R u1 Z39 1),(R u1 Z39 1)⟩,Z936,Z1755,(R Z2804 u126 126)⟩,⟨⟨Z191,Z3984,Z191,Z191⟩,(R u21 Z1083 21),(R u46 (R u37 Z1913 37) 46),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z495,Z4079,Z495,Z495⟩,Z1316,Z2152,Z3505⟩,⟨(R Z643 u5 5),(R u62 (R u32 Z1515 32) 62),Z2425,Z3716⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3928,(R u1 Z89 1),(R u1 Z89 1)⟩,Z972,Z1785,(R u120 Z2888 120)⟩,⟨⟨Z332,Z4002,Z332,Z332⟩,(R u21 Z1133 21),(R u37 Z1974 37),(R u120 Z3307 120)⟩,⟨⟨Z516,(R Z4098 u60 60),Z516,Z516⟩,(R Z1362 u28 28),(R (R Z2221 u108 108) u123 123),Z3551⟩,⟨(R Z723 u110 110),(R u32 Z1561 32),(R u57 Z2490 57),Z3775⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3947,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1014 u28 28) u52 52),Z1818,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z417 1),Z4025,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1190 32),(R Z2034 u56 56),Z3339⟩,⟨⟨Z542,Z4119,Z542,Z542⟩,(R Z1393 u123 123),(R u62 (R u46 Z2343 46) 62),Z3613⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z2593 u116 116) u122 122),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,Z922,Z1728,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z177,(R Z3970 u79 79),Z177,Z177⟩,(R u85 Z1061 85),(R u101 Z1890 101),(R u57 Z3118 57)⟩,⟨⟨Z474,Z4051,Z474,Z474⟩,(R u121 Z1271 121),(R u57 Z2080 57),Z3447⟩,⟨⟨Z605,Z4147,Z605,Z605⟩,(R u85 Z1490 85),Z2399,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3911,(R u1 Z44 1),(R u1 Z44 1)⟩,Z945,Z1760,Z2826⟩,⟨⟨Z284,Z3990,Z284,Z284⟩,(R u85 Z1104 85),(R u101 Z1937 101),Z3240⟩,⟨⟨Z499,Z4083,Z499,Z499⟩,Z1326,(R (R Z2168 u110 110) u122 122),Z3512⟩,⟨(R (R Z665 u69 69) u79 79),Z1532,(R Z2434 u79 79),Z3722⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3932,(R u1 Z99 1),(R u1 Z99 1)⟩,Z983,Z1797,(R u120 Z2900 120)⟩,⟨⟨Z372,Z4008,Z372,Z372⟩,Z1154,(R u101 Z1995 101),Z3319⟩,⟨⟨Z520,Z4104,Z520,Z520⟩,(R (R Z1366 u28 28) u59 59),(R u37 Z2291 37),Z3568⟩,⟨(R Z747 u16 16),Z1566,Z2551,Z3782⟩⟩,⟨⟨⟨Z149,Z3951,Z149,Z149⟩,Z1018,(R (R Z1842 u44 44) u52 52),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z440 65),Z4029,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1205 u56 56),(R u120 Z2045 120),Z3388⟩,⟨⟨Z554,Z4125,Z554,Z554⟩,Z1428,(R u62 (R u46 Z2348 46) 62),Z3617⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R Z2616 u52 52) u59 59),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3896,(R u65 Z26 65),(R u65 Z26 65)⟩,Z926,Z1735,(R u62 Z2770 62)⟩,⟨⟨Z181,(R Z3974 u79 79),Z181,Z181⟩,(R u85 Z1068 85),(R u101 Z1896 101),(R u121 Z3150 121)⟩,⟨⟨Z480,Z4055,Z480,Z480⟩,Z1288,(R u121 Z2100 121),Z3465⟩,⟨⟨(R Z615 u108 108),Z4153,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u32 Z1501 32),Z2404,Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3919 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,Z957,Z1765,(R u120 Z2838 120)⟩,⟨⟨Z293,Z3994,Z293,Z293⟩,(R u85 Z1109 85),Z1958,(R Z3258 u123 123)⟩,⟨⟨Z503,Z4087,Z503,Z503⟩,(R Z1337 u122 122),(R (R Z2191 u44 44) u59 59),Z3519⟩,⟨(R u46 Z690 46),(R (R Z1552 u96 96) u126 126),Z2471,Z3752⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3937 u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,Z989,Z1801,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z400,Z4016,Z400,Z400⟩,(R u85 Z1166 85),(R u101 Z2000 101),Z3325⟩,⟨⟨Z525,Z4108,Z525,Z525⟩,Z1373,(R u101 Z2320 101),Z3574⟩,⟨Z816,Z1579,(R (R Z2565 u52 52) u58 58),Z3789⟩⟩,⟨⟨⟨Z155,Z3955,Z155,Z155⟩,Z1029,Z1848,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z450 65),Z4036,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1221 120),(R u120 Z2051 120),Z3417⟩,⟨⟨(R Z561 u79 79),(R Z4130 u60 60),(R Z561 u79 79),(R Z561 u79 79)⟩,Z1435,Z2383,Z3632⟩,⟨Z896,(R u37 (R u1 Z1677 1) 37),Z2639,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3900,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z930,Z1751,(R u120 Z2791 120)⟩,⟨⟨Z185,(R Z3980 u79 79),Z185,Z185⟩,(R u21 Z1077 21),(R u37 Z1906 37),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨Z488,Z4059,Z488,Z488⟩,(R (R Z1312 u28 28) u58 58),Z2112,Z3495⟩,⟨⟨Z621,Z4161,Z621,Z621⟩,(R u32 Z1511 32),Z2413,Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3923,(R u65 Z70 65),(R u65 Z70 65)⟩,Z968,Z1774,Z2849⟩,⟨⟨Z300,Z3998,Z300,Z300⟩,Z1129,(R u37 Z1962 37),(R Z3263 u123 123)⟩,⟨⟨Z510,Z4091,Z510,Z510⟩,Z1341,Z2214,Z3525⟩,⟨Z708,(R u32 Z1557 32),(R Z2485 u110 110),Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3942,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1001,Z1811,(R u57 Z2923 57)⟩,⟨⟨Z405,Z4021,Z405,Z405⟩,(R u85 Z1171 85),Z2018,Z3333⟩,⟨⟨Z531,Z4115,Z531,Z531⟩,(R Z1389 u123 123),(R u62 (R u46 Z2332 46) 62),Z3579⟩,⟨Z830,(R (R Z1602 u79 79) u96 96),(R (R Z2588 u116 116) u122 122),Z3816⟩⟩,⟨⟨⟨Z159,(R Z3961 u79 79),Z159,Z159⟩,(R Z1039 u116 116),(R Z1867 u116 116),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z462,Z4040,Z462,Z462⟩,Z1235,Z2055,Z3432⟩,⟨⟨Z567,Z4135,Z567,Z567⟩,(R Z1445 u96 96),Z2388,Z3645⟩,⟨Z901,(R u101 (R u65 Z1703 65) 101),(R (R Z2645 u116 116) u123 123),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R u1 Z16 1),(R u1 Z16 1)⟩,Z908,Z1725,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z174,(R Z3967 u79 79),Z174,Z174⟩,(R u21 Z1052 21),(R u37 Z1879 37),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z471,Z4045,Z471,Z471⟩,(R u57 Z1251 57),(R u57 Z2070 57),Z3439⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4142,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R u85 Z1481 85),Z2394,Z3656⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3907,(R u1 Z40 1),(R u1 Z40 1)⟩,Z941,Z1756,Z2806⟩,⟨⟨Z192,Z3985,Z192,Z192⟩,(R u21 Z1085 21),(R u101 Z1932 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z496,Z4080,Z496,Z496⟩,Z1317,(R (R (R Z2164 u108 108) u110 110) u122 122),Z3508⟩,⟨Z650,(R u62 (R u32 Z1516 32) 62),Z2429,Z3718⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3929,(R u1 Z90 1),(R u1 Z90 1)⟩,Z979,Z1788,(R u120 Z2893 120)⟩,⟨⟨Z336,Z4003,Z336,Z336⟩,(R u21 Z1141 21),(R u101 Z1985 101),(R (R Z3313 u96 96) u126 126)⟩,⟨⟨Z517,Z4101,Z517,Z517⟩,(R (R Z1363 u28 28) u59 59),(R Z2222 u123 123),Z3563⟩,⟨Z740,(R u32 Z1562 32),(R u121 Z2516 121),Z3776⟩⟩,⟨⟨⟨Z139,Z3948,Z139,Z139⟩,(R (R Z1015 u28 28) u52 52),Z1822,(R u57 Z2928 57)⟩,⟨⟨Z429,Z4026,Z429,Z429⟩,(R u32 Z1193 32),(R Z2035 u56 56),Z3341⟩,⟨⟨Z546,(R Z4121 u60 60),Z546,Z546⟩,Z1422,(R u46 Z2344 46),Z3614⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2594,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,Z923,Z1729,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z178,(R Z3971 u79 79),Z178,Z178⟩,(R u85 Z1062 85),(R u101 Z1891 101),(R u57 Z3124 57)⟩,⟨⟨Z475,Z4052,Z475,Z475⟩,(R u121 Z1274 121),(R u57 Z2083 57),Z3449⟩,⟨⟨Z612,Z4148,Z612,Z612⟩,(R u85 Z1493 85),Z2400,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3915 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,Z946,Z1761,(R Z2829 u56 56)⟩,⟨⟨Z287,Z3991,Z287,Z287⟩,(R u85 Z1106 85),(R u101 Z1938 101),Z3241⟩,⟨⟨Z500,Z4084,Z500,Z500⟩,Z1328,(R (R (R Z2169 u108 108) u110 110) u122 122),Z3514⟩,⟨(R (R Z670 u69 69) u79 79),Z1543,Z2435,Z3724⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3933,(R u1 Z100 1),(R u1 Z100 1)⟩,Z985,Z1798,(R u120 Z2905 120)⟩,⟨⟨(R Z375 u16 16),(R Z4011 u60 60),(R Z375 u16 16),(R Z375 u16 16)⟩,(R u85 Z1156 85),(R u101 Z1996 101),Z3321⟩,⟨⟨Z521,Z4105,Z521,Z521⟩,(R Z1367 u59 59),(R u101 Z2313 101),Z3569⟩,⟨(R Z748 u16 16),Z1571,Z2560,Z3783⟩⟩,⟨⟨⟨Z150,Z3952,Z150,Z150⟩,Z1020,(R (R Z1843 u44 44) u52 52),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z441 65),(R Z4031 u60 60),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 Z1215 120),Z2048,Z3395⟩,⟨⟨Z558,Z4126,Z558,Z558⟩,Z1429,(R u62 (R u46 Z2349 46) 62),Z3618⟩,⟨Z883,Z1659,(R (R Z2618 u52 52) u59 59),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3897 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,Z927,Z1737,(R u62 Z2771 62)⟩,⟨⟨Z182,(R Z3975 u79 79),Z182,Z182⟩,(R u85 Z1069 85),(R u101 Z1898 101),(R Z3155 u126 126)⟩,⟨⟨Z481,Z4056,Z481,Z481⟩,Z1296,(R u121 Z2102 121),Z3467⟩,⟨⟨(R Z616 u108 108),(R Z4156 u60 60),(R Z616 u108 108),(R Z616 u108 108)⟩,(R u32 Z1503 32),Z2406,Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3920,(R u65 Z67 65),(R u65 Z67 65)⟩,Z959,Z1770,(R u120 Z2839 120)⟩,⟨⟨(R Z294 u69 69),Z3995,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1111 85),(R u37 Z1959 37),(R Z3259 u123 123)⟩,⟨⟨Z504,Z4088,Z504,Z504⟩,(R Z1338 u122 122),(R (R Z2193 u44 44) u59 59),Z3521⟩,⟨Z698,Z1553,(R (R Z2482 u108 108) u110 110),Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3939,(R u65 Z115 65),(R u65 Z115 65)⟩,Z990,Z1808,(R u120 Z2909 120)⟩,⟨⟨Z402,Z4017,Z402,Z402⟩,(R u85 Z1167 85),Z2009,Z3327⟩,⟨⟨Z528,(R Z4111 u60 60),Z528,Z528⟩,Z1375,(R u101 Z2322 101),Z3575⟩,⟨Z818,Z1592,(R Z2566 u58 58),Z3791⟩⟩,⟨⟨⟨Z156,Z3956,Z156,Z156⟩,Z1036,Z1857,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z455,Z4037,Z455,Z455⟩,(R u120 Z1224 120),Z2052,Z3418⟩,⟨⟨(R Z563 u79 79),Z4132,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1436,Z2385,Z3635⟩,⟨Z897,(R u37 (R u1 Z1678 1) 37),(R (R Z2641 u116 116) u123 123),Z3866⟩⟩⟩,⟨⟨⟨⟨Z35,Z3901,Z35,Z35⟩,Z932,Z1752,(R u120 Z2792 120)⟩,⟨⟨Z186,Z3981,Z186,Z186⟩,(R u21 Z1078 21),(R u46 (R u37 Z1907 37) 46),Z3211⟩,⟨⟨Z489,Z4060,Z489,Z489⟩,(R Z1313 u58 58),Z2117,Z3496⟩,⟨⟨Z622,(R Z4166 u60 60),Z622,Z622⟩,(R u32 Z1512 32),Z2414,Z3712⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3924,(R u65 Z71 65),(R u65 Z71 65)⟩,Z969,Z1775,Z2851⟩,⟨⟨Z308,Z3999,Z308,Z308⟩,(R u21 Z1130 21),(R u37 Z1969 37),(R u120 Z3295 120)⟩,⟨⟨Z512,Z4092,Z512,Z512⟩,Z1352,(R (R Z2217 u108 108) u123 123),Z3540⟩,⟨(R Z719 u110 110),(R u32 Z1558 32),(R Z2486 u108 108),Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3943,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1010 u28 28),Z1813,(R u57 Z2924 57)⟩,⟨⟨Z406,Z4022,Z406,Z406⟩,Z1180,Z2020,Z3334⟩,⟨⟨Z532,Z4116,Z532,Z532⟩,(R Z1390 u123 123),(R u62 (R u46 Z2335 46) 62),Z3589⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1603 u79 79) u96 96),(R (R Z2589 u116 116) u122 122),Z3817⟩⟩,⟨⟨⟨Z160,(R Z3962 u79 79),Z160,Z160⟩,(R Z1040 u116 116),(R (R Z1868 u108 108) u116 116),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z463,Z4041,Z463,Z463⟩,(R u57 Z1239 57),(R u120 Z2056 120),Z3433⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4136,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R Z1446 u96 96),Z2389,Z3649⟩,⟨Z903,(R u101 (R u65 Z1704 65) 101),(R Z2646 u123 123),Z3875⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
