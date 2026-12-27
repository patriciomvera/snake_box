import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s2507515 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906218125) (lf 1576329145188302926) (lf 3342703)) (node (lf 92919001325701) (lf 4094124083) (lf 132506789404841) (lf 11274977320)) (node (lf 12282159251) (lf 5436383241) (lf 811091) (lf 15435915366)) (node (lf 11611218085) (lf 101553901350691461298487312) (lf 3195173) (lf 11611218085))) (node (node (lf 2483101701) (lf 16040452263) (lf 1843297) (lf 9664692240)) (node (lf 26940249612297) (lf 1432213954964701230) (lf 16175177901) (lf 1925172)) (node (lf 84122707067016) (lf 1695939) (lf 2089087) (lf 139654083887216)) (node (lf 127005875314855) (lf 51132995625029) (lf 3211569) (lf 127005875314855))) (node (node (lf 4764803079) (lf 97318390276241) (lf 1153045214430691536) (lf 10201563160)) (node (lf 5570224147) (lf 17248542897) (lf 132507192058063) (lf 688195)) (node (lf 14832607387) (lf 14027432077) (lf 17249067233) (lf 14832607387)) (node (lf 128104984289447) (lf 15034163352) (lf 3227975) (lf 128104984289447))) (node (node (lf 1677795335) (lf 32988906012692) (lf 130857454854310) (lf 15436374118)) (node (lf 83572884127876) (lf 5704884293) (lf 508967238012370992) (lf 17047249022)) (node (lf 122058542596238) (lf 16040714439) (lf 3211543) (lf 122058542596238)) (node (lf 10994736881380318609442) (lf 68725718605909) (lf 3211615) (lf 10994736881380318609442)))) (node (node (node (lf 286739) (lf 4228259887) (lf 17114603743) (lf 83572547584016)) (node (lf 9731940485) (lf 104466222637210) (lf 893035) (lf 15771959336)) (node (lf 1253401) (lf 57179973926920) (lf 8523849851) (lf 15436054630)) (node (lf 30239724216359) (lf 132506252353741) (lf 3162407) (lf 30239724216359))) (node (node (lf 4630814725) (lf 1450033) (lf 53332555735073) (lf 92369177608216)) (node (lf 114908697059465) (lf 12819292335) (lf 1957999) (lf 17046683700)) (node (lf 118757524668552) (lf 1925339) (lf 69826438225983) (lf 118757524668552)) (node (lf 6715398561535624495238) (lf 50583239802900) (lf 3309885) (lf 6715398561535624495238))) (node (node (lf 10134560903) (lf 11879653521) (lf 61029808365639) (lf 426019)) (node (lf 1220629) (lf 17181425852) (lf 140203773255855) (lf 15435874371)) (node (lf 120958896783508) (lf 8707854109071898083468) (lf 3187075) (lf 120958896783508)) (node (lf 1044931881915957412) (lf 8255152219) (lf 3162443) (lf 1044931881915957412))) (node (node (lf 1677795333) (lf 34638307581975) (lf 66528037642343) (lf 16107044899)) (node (lf 1252013892092182534) (lf 112163408068740) (lf 141303419347153) (lf 1925204)) (node (lf 1335331) (lf 8781650092566125265038) (lf 3326231) (lf 1335331)) (node (lf 1433763) (lf 68725718556749) (lf 3195235) (lf 1433763)))) (node (node (node (lf 1597573) (lf 7449468967) (lf 17114603743) (lf 100065222246416)) (node (lf 13758734477) (lf 1423171021246464044) (lf 1941739) (lf 139649252048936)) (node (lf 18143619751945) (lf 745551) (lf 8523833403) (lf 983147)) (node (lf 56627600613383) (lf 1080987069898670284) (lf 3326247) (lf 56627600613383))) (node (node (lf 10000375941) (lf 62125695639569) (lf 53332488618016) (lf 13087473688)) (node (lf 936845489248256140) (lf 17114325167) (lf 69826572574799) (lf 123157516910646)) (node (lf 155037179789339) (lf 6241787981) (lf 69826371108926) (lf 155037179789339)) (node (lf 22542605918217) (lf 14564253847) (lf 3277119) (lf 22542605918217))) (node (node (lf 13355835527) (lf 8855234388183685070992) (lf 495453140528414790) (lf 1597475)) (node (lf 29138736029701) (lf 1597507) (lf 9372022478413690945710) (lf 1925315)) (node (lf 14966546575) (lf 6375989319) (lf 3260675) (lf 14966546575)) (node (lf 385069) (lf 6376087579) (lf 3293515) (lf 385069))) (node (node (lf 2751602697) (lf 34088551759894) (lf 66527500754985) (lf 1015843)) (node (lf 10268893331) (lf 6912794631) (lf 9445818464107210014896) (lf 17046683732)) (node (lf 811043) (lf 62128917192783) (lf 3293467) (lf 811043)) (node (lf 1417261) (lf 15101305051) (lf 3178861) (lf 1417261)))) (node (node (node (lf 1597587) (lf 11879702695) (lf 17114587343) (lf 126453501706256)) (node (lf 11745222791) (lf 1564735) (lf 68727060930605) (lf 688180)) (node (lf 17593863929864) (lf 1695949) (lf 68727664902236) (lf 17046683755)) (node (lf 88859811084653856798556166) (lf 1080987069898653840) (lf 3260715) (lf 88859811084653856798556166))) (node (node (lf 7231862348606289805445) (lf 11879702673) (lf 1013431976714764496) (lf 10201423896)) (node (lf 1543675923) (lf 12819292335) (lf 69826438291503) (lf 131953610063926)) (node (lf 10403094669) (lf 7315628109) (lf 140754602934462) (lf 10403094669)) (node (lf 468400752277372936) (lf 14497136790) (lf 3227973) (lf 468400752277372936))) (node (node (lf 7305658333200028598407) (lf 3959873587) (lf 131407277777095) (lf 1335380)) (node (lf 10182836929063844724740) (lf 811075) (lf 62129856716849) (lf 1597560)) (node (lf 104463940632718) (lf 14966989007) (lf 3350935) (lf 104463940632718)) (node (lf 483375) (lf 122060556427418) (lf 3277139) (lf 483375))) (node (node (lf 92918464454791) (lf 104465886920854) (lf 7584161833) (lf 11274715176)) (node (lf 100615582834823) (lf 15503777927) (lf 9445818463007429755056) (lf 131956428636256)) (node (lf 29140078370853) (lf 62128917192781) (lf 3244321) (lf 29140078370853)) (node (lf 4094009381) (lf 69825498701915) (lf 3211631) (lf 4094009381))))) (node (node (node (node (lf 155653) (lf 8707709976289488437388) (lf 15101321435) (lf 3252619)) (node (lf 92919001391241) (lf 8254890043) (lf 16175145129) (lf 123156577386536)) (node (lf 12282159239) (lf 57179973926980) (lf 811059) (lf 15772467302)) (node (lf 11342749829) (lf 132506252353743) (lf 3227941) (lf 11342749829))) (node (node (lf 4630585349) (lf 12819226767) (lf 53332690051153) (lf 139647641436176)) (node (lf 44533509529617) (lf 12819325111) (lf 132507057627309) (lf 16107044916)) (node (lf 972861642219094152) (lf 1794255) (lf 69827243663455) (lf 1015928)) (node (lf 127004935774343) (lf 46734814781461) (lf 3326257) (lf 127004935774343))) (node (node (lf 2617434119) (lf 11879686289) (lf 13060772241828601151522) (lf 139648178307096)) (node (lf 3025491222364862709779) (lf 17248526513) (lf 132507192058031) (lf 1597524)) (node (lf 12684796045) (lf 14832738501) (lf 17248952545) (lf 12684796045)) (node (lf 128104984289445) (lf 1794139) (lf 3260743) (lf 128104984289445))) (node (node (lf 2751537159) (lf 29140413874196) (lf 127558852591782) (lf 1925155)) (node (lf 1237015) (lf 5704818693) (lf 508966138500743216) (lf 15033172052)) (node (lf 53328528744465) (lf 13893165199) (lf 3227927) (lf 53328528744465)) (node (lf 1433773) (lf 53332555767885) (lf 3293535) (lf 1433773)))) (node (node (node (lf 9518817198302440767492) (lf 7449485359) (lf 1843423) (lf 10939924496)) (node (lf 11611021453) (lf 1548349) (lf 909419) (lf 131952670539816)) (node (lf 18143619768341) (lf 57179973910536) (lf 8389615707) (lf 139653412798566)) (node (lf 56628003282983) (lf 123709085556881) (lf 3211559) (lf 56628003282983))) (node (node (lf 10000343173) (lf 62125695688745) (lf 53332622934096) (lf 10200973336)) (node (lf 114910844559503) (lf 1564855) (lf 69826572574823) (lf 12214362166)) (node (lf 1269787) (lf 1053962173398220994) (lf 69827176546398) (lf 1269787)) (node (lf 8486285992611741450374) (lf 46734747664404) (lf 3326269) (lf 8486285992611741450374))) (node (node (lf 11208302727) (lf 16174686377) (lf 61029808365607) (lf 1335348)) (node (lf 29138736029715) (lf 140750240579760) (lf 9372026984762366017710) (lf 15436636262)) (node (lf 120958896783500) (lf 1695823) (lf 3195139) (lf 120958896783500)) (node (lf 8560081976655523119240) (lf 6241869851) (lf 3195211) (lf 8560081976655523119240))) (node (node (lf 2751537157) (lf 34088551858214) (lf 7584161895) (lf 16107462768)) (node (lf 1252030384766599174) (lf 1630279) (lf 141303419314353) (lf 16107044948)) (node (lf 303139) (lf 1712209) (lf 3195163) (lf 303139)) (node (lf 1925295) (lf 12839366271999406669900) (lf 3228003) (lf 1925295)))) (node (node (node (lf 1335431) (lf 4228243471) (lf 17114587355) (lf 13087408144)) (node (lf 9731956871) (lf 1423205656064114732) (lf 1958123) (lf 12214255668)) (node (lf 17593863946260) (lf 876623) (lf 68727732019261) (lf 1925240)) (node (lf 56628540203047) (lf 1008921229322190992) (lf 3162411) (lf 56628540203047))) (node (node (lf 13221601413) (lf 11215841098488869093392) (lf 123709890961617) (lf 10201235480)) (node (lf 936845489248256136) (lf 2089151) (lf 69826572574767) (lf 126456051843126)) (node (lf 1269907) (lf 7315529805) (lf 141304358887647) (lf 1269907)) (node (lf 26940786663433) (lf 14966907031) (lf 3309887) (lf 26940786663433))) (node (node (lf 11208417415) (lf 3691421747) (lf 495453140528414758) (lf 1335363)) (node (lf 46730922074117) (lf 565315) (lf 1974385) (lf 16107044931)) (node (lf 14966841499) (lf 7449731143) (lf 3293443) (lf 14966841499)) (node (lf 368675) (lf 4501428942933745877018) (lf 3342667) (lf 368675))) (node (node (lf 2751668233) (lf 12752183462) (lf 7047274537) (lf 1335420)) (node (lf 10268893319) (lf 12027736546106338197510) (lf 8892402629997261095088) (lf 126458870415456)) (node (lf 1351843) (lf 6510223437) (lf 3326235) (lf 1351843)) (node (lf 3288703013) (lf 15101305037) (lf 3195245) (lf 3288703013)))) (node (node (node (lf 873787397950718084) (lf 16040468655) (lf 1827023) (lf 15771762704)) (node (lf 13892706439) (lf 69823216705591) (lf 13429734148749316948012) (lf 15033172020)) (node (lf 119307280507029) (lf 1679555) (lf 68727664902204) (lf 17047576702)) (node (lf 100617059377319) (lf 6107603027) (lf 3309867) (lf 100617059377319))) (node (node (lf 1105927) (lf 16174686383) (lf 1153045214564942040) (lf 15771828248)) (node (lf 1812111379) (lf 17114325175) (lf 69826438094895) (lf 12214796342)) (node (lf 12684845205) (lf 14027432133) (lf 1153061708313116862) (lf 12684845205)) (node (lf 468400752277356552) (lf 122060287819926) (lf 3293509) (lf 468400752277356552))) (node (node (lf 1122313) (lf 3691405331) (lf 128108608413863) (lf 15033172003)) (node (lf 10182981044251920580612) (lf 1614019) (lf 62129722499121) (lf 1015875)) (node (lf 122056126677134) (lf 16040730831) (lf 3211529) (lf 122056126677134)) (node (lf 876591) (lf 1810525) (lf 3342675) (lf 876591))) (node (node (lf 92919001325703) (lf 104465886920854) (lf 8121032745) (lf 100066832859176)) (node (lf 10268893319) (lf 1035941177349128326) (lf 1007715) (lf 15033368672)) (node (lf 29139809902597) (lf 7584096337) (lf 3293473) (lf 29139809902597)) (node (lf 7315234853) (lf 69825498701903) (lf 3244399) (lf 7315234853))))) (node (node (node (node (lf 286727) (lf 1433647) (lf 15101321435) (lf 3187075)) (node (lf 684626317392527492) (lf 4501284810151336230938) (lf 131957033582760) (lf 126455112319016)) (node (lf 1237127) (lf 43985163288584) (lf 679987) (lf 131956831289446)) (node (lf 11611185285) (lf 123709085573265) (lf 3309861) (lf 11611185285))) (node (node (lf 2483200005) (lf 16040583343) (lf 53332690051105) (lf 10200834072)) (node (lf 79724190736521) (lf 1564859) (lf 15906480301) (lf 983092)) (node (lf 118757524684948) (lf 1925327) (lf 69827243663423) (lf 17046683768)) (node (lf 127005875364007) (lf 51132995510293) (lf 3178813) (lf 127005875364007))) (node (node (lf 4764917767) (lf 16174686381) (lf 129757942939812) (lf 11274616867)) (node (lf 10403094675) (lf 12752224432) (lf 140203773452495) (lf 15033172035)) (node (lf 103364428988556) (lf 13758931085) (lf 141304291786976) (lf 103364428988556)) (node (lf 128104447385737) (lf 6376104027) (lf 3293511) (lf 128104447385737))) (node (node (lf 1140924421) (lf 32988905898004) (lf 130857387475110) (lf 1335403)) (node (lf 30238247673875) (lf 11953868503918561476612) (lf 132507192107217) (lf 15435874388)) (node (lf 158331889188880) (lf 14966972559) (lf 3277079) (lf 158331889188880)) (node (lf 1532077) (lf 68725987057749) (lf 3318163) (lf 1532077)))) (node (node (node (lf 1106053) (lf 4228243495) (lf 140202833862863) (lf 92368640737296)) (node (lf 13758505101) (lf 68723570860085) (lf 876643) (lf 11275272232)) (node (lf 13745439023113) (lf 647245) (lf 8389615675) (lf 16107044971)) (node (lf 30239321546759) (lf 132505178579089) (lf 3227943) (lf 30239321546759))) (node (node (lf 11074084997) (lf 26941055115281) (lf 53332622934048) (lf 100065759117336)) (node (lf 792713258540826760) (lf 17114325175) (lf 62129856897103) (lf 13087719478)) (node (lf 155035032051730) (lf 1679437) (lf 69827176546366) (lf 155035032051730)) (node (lf 1384489) (lf 50583239688212) (lf 3211583) (lf 1384489))) (node (node (lf 13355786375) (lf 132503030800529) (lf 56631493189671) (lf 12214255651)) (node (lf 46730922074131) (lf 17181425840) (lf 8855513644349823500462) (lf 1925187)) (node (lf 120958896734348) (lf 6376005711) (lf 3227907) (lf 120958896734348)) (node (lf 1044931881915957384) (lf 6376087635) (lf 3244363) (lf 1044931881915957384))) (node (node (lf 22541666230281) (lf 34088551858198) (lf 62129454243881) (lf 983075)) (node (lf 10268893331) (lf 6912860231) (lf 141303419117745) (lf 983124)) (node (lf 319523) (lf 6510223439) (lf 3244315) (lf 319523)) (node (lf 1925307) (lf 12839492374438441861196) (lf 3309923) (lf 1925307)))) (node (node (node (lf 1597575) (lf 7449600047) (lf 1827035) (lf 9664364560)) (node (lf 11745239183) (lf 1548475) (lf 1941613) (lf 548916)) (node (lf 13745371906056) (lf 876635) (lf 68727731888189) (lf 1015915)) (node (lf 56628540137479) (lf 1080978823360118928) (lf 3195179) (lf 56628540137479))) (node (node (lf 11074183301) (lf 11216124826914795126800) (lf 141302345474257) (lf 123155503644696)) (node (lf 936845489248239752) (lf 12819325111) (lf 62129856700463) (lf 12214689846)) (node (lf 1532059) (lf 6241755205) (lf 140754603065566) (lf 1532059)) (node (lf 468400752277372964) (lf 14899937478) (lf 3326271) (lf 468400752277372964))) (node (node (lf 13355901063) (lf 3959857203) (lf 468430992672604198) (lf 1597603)) (node (lf 46732801155093) (lf 581699) (lf 62129856946257) (lf 16107724912)) (node (lf 12819030159) (lf 7449862223) (lf 3318163) (lf 12819030159)) (node (lf 483373) (lf 14967087323) (lf 3178833) (lf 483373))) (node (node (lf 79790579942186610048679940) (lf 12752183446) (lf 8121098345) (lf 17046683683)) (node (lf 12282175639) (lf 15503843527) (lf 9445818464107209818288) (lf 15033262176)) (node (lf 1368227) (lf 7583965261) (lf 3178785) (lf 1368227)) (node (lf 4094042157) (lf 123160135155916) (lf 3309933) (lf 4094042157)))) (node (node (node (lf 1089541) (lf 12819226791) (lf 2089183) (lf 131951059927056)) (node (lf 927837190414786694) (lf 69823216672815) (lf 13429788191944845393964) (lf 15435874356)) (node (lf 119307280507017) (lf 1794253) (lf 68727664771132) (lf 16107110512)) (node (lf 127005338443943) (lf 5704933395) (lf 3326251) (lf 127005338443943))) (node (node (lf 1543577607) (lf 132503030849681) (lf 1153045214564942032) (lf 131951596797976)) (node (lf 1812127763) (lf 17114325167) (lf 110620845065368920025317422) (lf 12214829110)) (node (lf 14832328853) (lf 14832771277) (lf 140203706269886) (lf 14832328853)) (node (lf 97318121824421) (lf 14899789974) (lf 3342661) (lf 97318121824421))) (node (node (lf 1140924423) (lf 33538661720085) (lf 131407143297191) (lf 15033720928)) (node (lf 10268876947) (lf 1630403) (lf 508967238281003088) (lf 1597564)) (node (lf 122058542629014) (lf 14027448463) (lf 3178773) (lf 122058542629014)) (node (lf 483363) (lf 53332555817045) (lf 3178845) (lf 483363))) (node (node (lf 84122371432581) (lf 1531963) (lf 16175145191) (lf 11274838056)) (node (lf 12282175639) (lf 4765294601) (lf 1007699) (lf 15033401440)) (node (lf 10773096719422698307588) (lf 6510223377) (lf 3326241) (lf 10773096719422698307588)) (node (lf 7315365933) (lf 1576312652513886286) (lf 3285391) (lf 7315365933))))) (node (node (node (node (lf 548871) (lf 3288719399) (lf 15101321423) (lf 3219847)) (node (lf 756688309476966532) (lf 12819341499) (lf 1925227) (lf 11275165736)) (node (lf 1499287) (lf 57179302821896) (lf 67076786634802) (lf 15436021862)) (node (lf 1368103) (lf 132505178595473) (lf 3326245) (lf 1368103))) (node (node (lf 4630683653) (lf 16040452239) (lf 53332689952801) (lf 10939990040)) (node (lf 114908697059469) (lf 17114325179) (lf 1080994218401956012) (lf 1015860)) (node (lf 118757524684936) (lf 1794243) (lf 69827243532351) (lf 17046683772)) (node (lf 127005875298439) (lf 50583239802948) (lf 3244349) (lf 127005875298439))) (node (node (lf 4765048839) (lf 132503030833297) (lf 1892455) (lf 11275624488)) (node (lf 84672462880915) (lf 140750240579760) (lf 140203773452463) (lf 15033983072)) (node (lf 120956615032972) (lf 15906480269) (lf 3162371) (lf 120956615032972)) (node (lf 792726454291169416) (lf 6241869907) (lf 3342663) (lf 792726454291169416))) (node (node (lf 22541666164741) (lf 1499191) (lf 1908841) (lf 1925283)) (node (lf 30238247673863) (lf 13758931077) (lf 141303419363537) (lf 876628)) (node (lf 158336117121040) (lf 16040714383) (lf 3293463) (lf 158336117121040)) (node (lf 1925293) (lf 68725987057741) (lf 3342687) (lf 1925293)))) (node (node (node (lf 1335429) (lf 3154436111) (lf 15101321423) (lf 9664102416)) (node (lf 13758472325) (lf 68723570810925) (lf 1007723) (lf 11275305000)) (node (lf 18143619768329) (lf 745549) (lf 8523833435) (lf 16108052592)) (node (lf 56628540153895) (lf 132506252353681) (lf 3309863) (lf 56628540153895))) (node (node (lf 13221568645) (lf 62125695672361) (lf 53332622835744) (lf 10201096216)) (node (lf 936828446616682632) (lf 1564847) (lf 62129856897071) (lf 12214501430)) (node (lf 155037179535378) (lf 5436448837) (lf 69827176415294) (lf 155037179535378)) (node (lf 26940786663461) (lf 14967054535) (lf 3244351) (lf 26940786663461))) (node (node (lf 11208351879) (lf 16174686353) (lf 61029808136231) (lf 12215148598)) (node (lf 46732801122323) (lf 17181409456) (lf 9372026984762365821102) (lf 1597547)) (node (lf 12819062927) (lf 7449747535) (lf 3252619) (lf 12819062927)) (node (lf 1044931881915941000) (lf 8255168603) (lf 3260747) (lf 1044931881915941000))) (node (node (lf 1677860873) (lf 30239925518358) (lf 8121032807) (lf 1335416)) (node (lf 100615582834835) (lf 5302181895) (lf 9445818464107210014928) (lf 1015892)) (node (lf 417827) (lf 7583965263) (lf 3277083) (lf 417827)) (node (lf 1053944579064430754) (lf 12839492372788973043788) (lf 3342691) (lf 1053944579064430754)))) (node (node (node (lf 1335443) (lf 4058562945784431820814) (lf 17114587355) (lf 123154966773776)) (node (lf 13892722831) (lf 1548461) (lf 68727060930637) (lf 1597492)) (node (lf 17593863946248) (lf 12175328519692063703106) (lf 68726792364093) (lf 1925244)) (node (lf 88858040197222780681601030) (lf 1080987069898670224) (lf 3244331) (lf 88858040197222780681601030))) (node (node (lf 13221666949) (lf 11879702697) (lf 141302345441489) (lf 126454038577176)) (node (lf 1204243) (lf 17114325179) (lf 69826438291535) (lf 15772074038)) (node (lf 1794203) (lf 7315497029) (lf 140754603065534) (lf 1794203)) (node (lf 468396903785332744) (lf 14899937430) (lf 3350935) (lf 468396903785332744))) (node (node (lf 13356032135) (lf 3557187603) (lf 495453140528185382) (lf 688163)) (node (lf 46732801122309) (lf 680003) (lf 62129856946225) (lf 983107)) (node (lf 14966841487) (lf 14027448519) (lf 3326211) (lf 14966841487)) (node (lf 385059) (lf 14832853147) (lf 3227987) (lf 385059))) (node (node (lf 84122371432583) (lf 12282282134) (lf 66528037642281) (lf 17046986878)) (node (lf 1253527) (lf 13893165191) (lf 9445818464106941382832) (lf 15772418144)) (node (lf 1351717) (lf 5436448785) (lf 3211553) (lf 1351717)) (node (lf 7315267629) (lf 1826911) (lf 3342701) (lf 7315267629)))) (node (node (node (lf 1409359877) (lf 11745419407) (lf 17114587343) (lf 9664659472)) (node (lf 1187857) (lf 1432179320012849198) (lf 16175177933) (lf 876596)) (node (lf 119307280490633) (lf 1925325) (lf 68726725247036) (lf 16107143280)) (node (lf 100616656707719) (lf 12470404363979179180050) (lf 3178801) (lf 100616656707719))) (node (node (lf 2617319431) (lf 11879686313) (lf 1153045214564909264) (lf 10201530392)) (node (lf 3422740499) (lf 17248542909) (lf 140203907735783) (lf 139650191573046)) (node (lf 12684845197) (lf 15906513101) (lf 17249067249) (lf 12684845197)) (node (lf 97318121824393) (lf 15101272217) (lf 3211591) (lf 97318121824393))) (node (node (lf 22541666164743) (lf 32988906012708) (lf 130857454854342) (lf 15435874339)) (node (lf 10268876933) (lf 1613893) (lf 508967238281003056) (lf 17046683715)) (node (lf 122058542629006) (lf 14966972615) (lf 3162391) (lf 122058542629006)) (node (lf 876603) (lf 68725987057755) (lf 3277149) (lf 876603))) (node (node (lf 92918464454789) (lf 4228358203) (lf 15638257833) (lf 13087604776)) (node (lf 1237139) (lf 5436399625) (lf 1007667) (lf 139653010145376)) (node (lf 10773132750418740527108) (lf 7583965201) (lf 3178789) (lf 10773132750418740527108)) (node (lf 12684992653) (lf 12913288357932669026382) (lf 3309935) (lf 12684992653))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ba394c0d50225 0x13f41d3472b8a12 0xac40f7472d8a32 0x13f429742a7854e) (w 0x1cc606a82608e5f 0x10641da473384a6 0xa740c4826a8e6b 0x15fc2cb817d03c2)) (q (w 0x151c2a685490a9e 0x6fc16247378016 0x1cee113809c8e73 0x45a39ec4ab0a59) (w 0x13fc136473f80de 0x103c202832a8e83 0x1d16129826c8e87 0x1d1e07680f30035))) (q (q (w 0x1d2615282af03dd 0x13823a5c6070b95 0xacc29c474d88d2 0x1d4615d82748e9f) (w 0x15aa3a9c40b076d 0x1584074456b8c0e 0x1d5e11f81ee8eab 0x83e109820f04d5)) (q (w 0x98a109c24b059d 0x15542b3475984a6 0x166c2f285d08aab 0xb322b3c1e1062e) (w 0x15642ce475b8566 0x67c13c459d83c2 0x180c2b1475d8556 0x15a22d7c5af0ac7)))) (q (q (q (w 0x1b6400d45698ab2 0x102c1dd46d98cde 0x1d86287852e8ebf 0x7823b1c5050755) (w 0x12ac298459b8b36 0xf541a1832a8ecb 0x1d9e21f844106be 0x1d1a3b4c24b0599)) (q (w 0x193a3a3c6c30cb2 0x14723b5c17504ee 0x37c094476d8a12 0x4e609c80ac8253) (w 0x9aa3b7c50504c1 0x38c0b0477184a6 0x1dd6129877384de 0x165c3bbc6030a99))) (q (q (w 0x1ddc2e647798016 0x6da3bbc3170016 0x61c137477b8052 0x1dfe129825e8efb) (w 0x155a3c0c13707b1 0xaac13a45578ab2 0xea405d812c8ab3 0x1e0e28485188177)) (q (w 0xfdc3c2c37b0855 0x1e261f2876c8f0f 0xb223c5c37b085d 0xdec218478d8546) (w 0x11e41bd83088f1f 0x9ba3c9c0730f23 0x11e40dc479584a6 0xb3414b87488f2f))))) (q (q (q (q (w 0x15340054799859e 0x14141d4454d8a9e 0x58c218454f84c6 0x1e7609a815c8f37) (w 0x14623cfc28b0a39 0x17c424d47a1866e 0x1e8e18b85c90a92 0x52a3d2c2990a59)) (q (w 0x3543ac47a7826a 0x1eae06a83ac8f53 0xc223bcc77903c1 0xdec3cd47ad80e6) (w 0x1ebe06a854e8f37 0xc0a3d8c25304c1 0x165c0f047b386f6 0x1ed6281826a8b2f))) (q (q (w 0x1ede1d484fd0a31 0x14722e6c5cd062d 0x1eee1d387b989fa 0x98a3dec4170f01) (w 0x2240a647bf81aa 0x1cc037860c8f83 0x1f1627f852e8f87 0x2a3e3c3e3074d)) (q (w 0x5722a3c5490a8e 0xaac16245498266 0x1f2e14582c48f93 0x1f360b5816f0f7d) (w 0xa7a3e7c0e7022d 0x4dc19547d18b5a 0x1f5606881188fa7 0x1e423ebc2bb0a79)))) (q (q (q (w 0x22c05847d985d6 0x98427f851c8fb7 0x91e12380b08fbb 0x14f23efc37d085d) (w 0x1f405747e1856e 0x1f9607181208fc7 0x14623f3c13302b1 0xa3c28d47e987b6)) (q (w 0x16c09047eb8932 0xc5c3a585e08fdb 0x2243f144018802 0x1f8e10f809c8e97) (w 0x1e3a3f7c13302b5 0xf9421847f187ca 0x5741b187d28fe7 0x1f4e16e874302c2))) (q (q (w 0x10e23cbc0730f2d 0x1cc0dc47f586ae 0x1fe61bf84e28fef 0x9d23fdc0730229) (w 0xcfc27847fd81ea 0xdfc18444f789ee 0x2006255852a8fff 0xed2401c4c703dd)) (q (w 0xa5c0f74805880e 0x12e42b34807852a 0x63c22b4809896e 0x20360c384529017) (w 0x201a407c04b024d 0x204616682cf0552 0x8ec0f788070f19 0x14aa409c811048a)))))) (q (q (q (q (q (w 0x1a843a148158a12 0x9143a447438d2e 0x10fa40bc2c9059e 0x10ea40cc383080e) (w 0x119240dc40307e2 0x207e254881d85d6 0x2086093802b0249 0x1d22411c37f0615)) (q (w 0x209616482cf0486 0xa22413c2a303dd 0xab41394289826a 0x1bac25586e49053) (w 0x20b623e84f09057 0x1212417c4ab1029 0x155c005448588ca 0x20c623e84628aaf))) (q (q (w 0xb22419c0710615 0x58241ac28b0532 0x12ac2704837812a 0x137a41dc37f1073) (w 0x12a429e483d8956 0x9e410f8160907f 0x86413c48418572 0x1192421c2a9059a)) (q (w 0xaac13c48458952 0x212607a8124908f 0x1cea425c5090a59 0x13c3f1473b86ce) (w 0x134624984d08fc7 0x132a266c4930999 0xb7417d44cb8926 0xba616d82e885f7)))) (q (q (q (w 0x6aa0d4c1750351 0x124c26741ab82ea 0x129e24884a6899f 0x126a24ec4890939) (w 0x5b40cb449b8912 0x6660b68198832f 0xb921cfc2d7073d 0xb5417942e585a6)) (q (w 0x12f624584bc85e7 0x5f2221c48d0885 0x5ac0bf417d82d6 0x1d76081875c82ff) (w 0x20223b3c2db0ecd 0x11ac41d48098916 0x1cde0b587369077 0x2a2a9c5530015))) (q (q (w 0x1544005454b8a96 0x15462c981e08017 0x7822c9c59503c1 0x172418b41e18b32) (w 0x16662e583168b2b 0xc5a2e4c5cf062d 0x174c18b45cb8ba2 0x173e2eb839e862f)) (q (w 0xe7a2e8c5d9073d 0x17ac221439f8bb6 0x175e2f784428ba7 0x110a2ecc5e90885) (w 0x18142af44438bda 0x162630285888abf 0x16522a8c6050aa1 0x181c2c045958c0a))))) (q (q (q (q (w 0x176e30385f28b03 0x164a2a5c6070a95 0x181c2cc45938c0e 0x176630385d88b33) (w 0x16322c1c6030b05 0x180c2dc458d8c06 0x170630185c08b73 0x174a2e7c6030b9d)) (q (w 0x17f42e145d38c06 0x2e2fe800a8b87 0x17220f0c5fd03c1 0x17942b845c98bfa) (w 0x15ee2f2857a8ae3 0x17122ddc5e50b75 0x17942f145c58bca 0x154e2f285528bc7))) (q (q (w 0x16d22e5c5e50b95 0x16dc2c345b58b6e 0x15ce2db85728b0f 0x16aa2c8c5b70b21) (w 0x16dc2be45ab8b6e 0x168e2db85a28afb 0x6a2dbc6d10035 0xb6c00d43218642)) (q (w 0x1796328801a85b7 0x6a2f4c6cf0035 0xb7400d42d185a2 0xc6e18d801a85bb) (w 0x6a193c3270035 0x1b0c00d45eb8cfe 0x17be36e801a8bdb 0x6a2f9c6e10035)))) (q (q (q (w 0x1ab400d45fd8daa 0x1816365801a8c07 0x6a303c6310035 0x1a5c00d46318d8e) (w 0x6e309801a8ca3 0xcaa00cc0190655 0x4419546138caa 0x5600a832a8023)) (q (w 0x16da195c6670c25 0x5a42f245b78cce 0x17a633285e88bcb 0x175a168c65305a1) (w 0x5c422145d782e2 0x17660b885d88887 0x17aa2e9c1710ba5 0x19642f645eb8c8e))) (q (q (w 0x17be33985ee8bdb 0x17f22f9c6770be5 0x193c30145fd8cd6 0x181633086048c07) (w 0x18c2303c6270c0d 0x192c32846138cba 0x6e305801a8c63 0x5ec12b82550ef1)) (q (w 0x1b62305c26504c2 0x1c4c00880150032 0x19460d084628c9f 0x195635184ab0d39) (w 0x118233fc4750ff1 0x10743a746978342 0x8e412188268d5b 0x14b2361c2cf0592))))))) (q (q (q (q (q (q (w 0xe6c3bb46c78952 0xdec18546cb873a 0x1b461fb83bc8d9f 0x7ba36ac76304c1) (w 0x153236ec2430472 0xa6416246e181ca 0x1d861fc87608ec7 0xdc61b88379062d)) (q (w 0x137a05ec0bd025d 0x6d23bbc4890916 0x31a3bcc16d02d6 0xf7418b47f981fe) (w 0x1c4c36e861e904f 0x2c2b2484d8cde 0x42c136484f81d6 0x172c2fa849c90a3))) (q (q (w 0x21561cd83a890a7 0x215e072825b04d9 0xe9a42cc1070ab1 0xfe4216485b87ba) (w 0xa41d6485d87ba 0xaac15986be90bf 0xea4282826c90c3 0x2196049816090c7)) (q (w 0x193a433c41d0769 0x2d2434c41b082a 0x12ac228486b8112 0x21be04580ac90db) (w 0x13721bcc3790861 0x1b82438c4890916 0x1cc08b46e181ce 0x21d625584dc90e7)))) (q (q (q (w 0x1224247851b0e29 0x21e62d2829090ef 0xb3c16282ad0a89 0xa840f085b090f7) (w 0xa64165487d84fe 0x2206247851890ff 0x1472441c2590a0d 0x41436c48858a1a)) (q (w 0x82c296488781fe 0x82c29848898412 0x15442cf488b8412 0x16542ea488d846a) (w 0x223e104826a8bab 0x147a440c4891101 0x11422a489183ea 0x19c06981189127))) (q (q (w 0x225e1aa8450912b 0x1c9a449c0431125 0x1cc0db4899883a 0x227614f852c9137) (w 0x227e247848b0a55 0x1c9a450c5110a5d 0x14aa451c71f0a7e 0x22961fd842f069e)) (q (w 0x1f3a453c0730231 0x7dc44848a980be 0x22ae1fb872a9123 0xeea456c10704f5) (w 0x22be07182eb07ee 0x1c82458c3fb0a5d 0x14b2459c623049e 0xe1c05848b58a22))))) (q (q (q (q (w 0xbd41b448b7812e 0x106c04b83870982 0xcbc199872c9173 0x22f629f874e9177) (w 0x12f245fc1fd0f45 0x142c28e46018c02 0x6960d284609183 0x61c0db48c38986)) (q (w 0x231e1cd83a6918b 0x232644388690775 0x172a465c2eb0775 0x1732466c3fb07f2) (w 0x216a467c3fb07f2 0x1074378485b8736 0x234e20e86de91a3 0x2356122823b03dd))) (q (q (w 0x235e24985350e35 0x38c46cc2eb0779 0x23761f286bc91b7 0x2c246fc1370289) (w 0x2b211ec23d012a 0xd4421748e18126 0x225a471c36d0606 0x107429e489785da)) (q (w 0x239e0ca826e91cb 0x166c2cb85530dc2 0x23ae20983b491d3 0xd8622c836105f5) (w 0x2723efc1630fbd 0x23b60ae815b0446 0x1d4a025c04b0355 0x11123a9c3bf01ee)))) (q (q (q (w 0x3f41db48ef892a 0x88422e81aa91e3 0x3f41dc445d80ae 0x23d61fb842a91e7) (w 0xee41db835f05f5 0x12b4176845086bf 0x23e6237868491ef 0x1a2a47dc53f0eb5)) (q (w 0x37c2f548fd88ea 0x1f409048ff81ba 0x864056490181be 0x6aa481c1a9012a) (w 0x1b743cc490580a6 0x12c42954907852a 0x242e2c185cc9213 0xb12412c9071049))) (q (q (w 0x1bc41149078dba 0x1ffe03787fe921b 0x243e1e283cd0751 0x24460b6816f04d5) (w 0xb4c16b80d50755 0x245612985069227 0x1eca48bc2d905ae 0x1ece16982d508ea)) (q (w 0x1d3e284874f0dbd 0x1b4a48cc38f0879 0x12fc29a491b8f66 0x247e1418882923b) (w 0x11823fac4070fe9 0x103429d41bd837a 0x248623d8306881b 0x10f2491c2d305aa)))))) (q (q (q (q (q (w 0x92c3ad49258a86 0x248e0398922924f 0x5f2494c4110a75 0x234c3a7492b8b06) (w 0x246c28486df0a7e 0x1504204874e91a7 0x142436f88d30d8a 0x1b6c16c82d70a0e)) (q (w 0x1b5c355869504a6 0xed402a83b68d57 0x1b6e17b83ba8d8b 0xb123a7c1050779) (w 0x248c31748d38e92 0x248e07981209237 0x1b6a496c4ab1095 0x80425346db81f6))) (q (q (w 0xb4c16a83068403 0x24be0bf81ba894f 0x2d21ecc3f107b1 0x24ce1c68931811a) (w 0xeda49ac0c90f61 0x61c0dc4937882a 0x24ee0d082769273 0x11bc23d86c90cfa)) (q (w 0xdac21e493d8d56 0x324090493f87ee 0x129c02d83ab1283 0x129e36082d305ae) (w 0x21b616c82d510d9 0x129a479c04d11e5 0x1aac07e86d7127a 0x24f62048534894f)))) (q (q (q (w 0x246a4a1c46f08a1 0x37c2f6491b894e 0x86c267494581ba 0x1d5e11b87568437) (w 0x251e19c83c5062d 0x252614d829d0acd 0x1ab247bc46b11ed 0x35c2ab494b8a82)) (q (w 0xf943dd494d819e 0x5400c86068f77 0x1c124a7c63b0022 0x7ba4a8c46f08ea) (w 0x3d413c4287850e 0x71a4aac7e312a7 0x14724abc0350056 0x7ec28f4959851e))) (q (q (w 0x89c1b384cc92b7 0xa3c4ad825e899b 0x208406e85e492b7 0x9bc32645e5824a) (w 0x38c0b7816d01ea 0x257e16f844492bb 0xfdc4b0c1070779 0x2596036811892c7)) (q (w 0x9ba4b3c8f3024d 0xb2a4b4c16f02da 0xa64488496b8452 0x25be19b830292db) (w 0x114a4b8c2290589 0xe6c283497388e2 0x191423d81b692eb 0x5b4090893b00b6))))) (q (q (q (q (w 0x60c222497782d6 0x25ee3e6862492f3 0xde23c6c78d0ead 0x5bc131437987c6) (w 0x1f724bec64902d6 0xa2c4b5497f87ca 0x1f3432b496b8532 0x198c0b488128f9b)) (q (w 0x25ac23d87789303 0x19144c0864d1222 0x5bc12f828b0426 0x84e324866d02d6) (w 0x210c40888070f19 0xb220b4c66302d2 0x20d412f46638516 0x5bc0b4864d1222))) (q (q (w 0xb3a0b4c64902d6 0x97c11487798516 0x5bc0b68477036a 0x84c334864902d6) (w 0x5a432242138cda 0x19244bd895d0426 0xacc16241698cae 0x1922334c28b0427)) (q (w 0x3a44b4478d8f9a 0xb123e6c009000a 0x24ec125864d12da 0x11bc23d865f0c8a) (w 0x114c179496b8cda 0x22ec21583030a52 0x176c2e1849b061a 0x24443e685610aca)))) (q (q (q (w 0x14640e9800502da 0x5c428383a307ca 0x74e4be816f0a12 0xdac241824b09e5) (w 0x6dc18584a90c8a 0x48432f805b08a6 0x25ac0e9864d12ee 0x14641d1828b092a)) (q (w 0x134c064850704be 0x1484284854512fa 0x5c40b5816f02da 0x18944ae86490cda) (w 0x196c33883e502d2 0x86439c804a82e3 0x21ec4bb812104f2 0x32412f828b055a))) (q (q (w 0x5ac324816f04c6 0x12e0b4866d0a7e 0x244407485af0541 0x14025864d12d2) (w 0x25740ee81d70012 0x195c0b886750c4a 0x163c68625077e 0x1409388f30bc9)) (q (w 0x1e34312400981fa 0x1d62004c0090097 0x49402541698192 0x5bc0b6826f01c6) (w 0x324004864d000a 0x129c317400592fa 0x12e16c84428013 0x175a0b5c2d90ba5)))))))) (q (q (q (q (q (q (q (w 0xb642ec416d85b2 0x5c61a3820082df 0x251a0e9c9130011 0x122442941d78912) (w 0xe6418c839683bb 0x8661f488ba8403 0x1b2c4a68827074d 0xc1c1b9836d00c6)) (q (w 0xc3600280d70606 0xd1e1ee83e3062d 0x6da1cbc47b11f1 0x23a21ccc19100be) (w 0x9bc136819304fe 0xa041354443800a 0x1ed422944a784fe 0xea22d7c20b0412))) (q (q (w 0x3c42f945c38a02 0x17841ff45d381f6 0x1e841d343ff8b32 0x157406c45d787d2) (w 0x5fa06cc0050a8e 0x131c29e45d983e6 0x119424988028bb7 0x4400c801a8bcb)) (q (w 0x10aa312c61b002a 0xb8c365462f87ca 0x145c24b83a9075a 0xfcc21e4645800a) (w 0x84427046498712 0x13f4484464d840e 0x13840fb81dc8caf 0xf342e8465b89ba)))) (q (q (q (w 0x88c0ff82868ba3 0x5740ad81470292 0x9ac02180e8828f 0x1341dd41ff84da) (w 0x1d0429640498092 0x197e12a8730850f 0x19b621783310859 0x182a338c0051011)) (q (w 0x142a3460b800a 0x2e002800a8a8f 0x1b2a2a5c0050a95 0x142ab4675800a) (w 0x1536002854c8aaf 0x166a2a9c0050aa5 0x142ce459b800a 0x165e00285968b3b))) (q (q (w 0x164a2a8c0050aa1 0x140f04593800a 0x1b2e002884e83c3 0x22322b3c0050acd) (w 0x1443e4731800a 0x1b8600286e08e73 0x25223a0c00511d1 0x144a6478d800a)) (q (w 0x37406f86d8800b 0x154c2c781988f6b 0x1f362a9859a8b1f 0x200e0d0847f08c1) (w 0x1612404c083038d 0x65a413c17d0aa6 0x1382427c5970b1a 0x54309485386f6))))) (q (q (q (q (w 0x21ee37b80190022 0x1ee243ec557062d 0x22361f283ad04ba 0x63c137850308a5) (w 0x23a624184f09177 0x23ce0c9829d0ee1 0xfaa47cc3bf0881 0xf2c484c5950bba)) (q (w 0x98401288268797 0x614222491184be 0x212c10887709227 0xfa41f0878d0ace) (w 0x13724a3c28f051a 0x2526258852b069a 0x19d24a6c0b901b1 0x82c25e495d86da))) (q (q (w 0x25ae170887c92d3 0x1ada40ec1871039 0x92c344496d8556 0x102438d49778e1e) (w 0x25ee21f83f70e56 0x25f6192831f072a 0x124c49cc93908c1 0x1a2423d898180e2)) (q (w 0x18944be847d0496 0xca4192831f0452 0xb0438b87130532 0x1eb440e879692fb) (w 0x1d4c31d49838926 0x8a41b586891306 0x1a24387847b12f6 0x1c5c4be8249049e)))) (q (q (q (w 0x25ee38982c10532 0x1db41fc828d0acd 0xd5436684870966 0x126421583f711ae) (w 0x11824bec3e5092e 0x25f438b4983830e 0x1c3c1bd885309c6 0x13ba4bec2c10452)) (q (w 0x25f4127839308fa 0x21ec16084910926 0x25f6194831f064a 0x261623d847512ed) (w 0x25ec4bec71312fa 0x186c127870e92f7 0x1ba24c3c37d06f6 0x1dc435b497b92f6))) (q (q (w 0x11fc2308803030e 0x18924c4c2990926 0x8a4127847d1302 0x26061948325063e) (w 0x10f246bc3af11ad 0x212c1fb84d50fd2 0xdac46b85090e56 0x124c23282eb0612)) (q (w 0x1fa60dc81870532 0x38c0d881690241 0x16c129826d0ee2 0x1fa4039863b12da) (w 0x8a44be89810e1e 0xb044bd89850532 0x1c5c38989890d12 0x1fa623e846082d3)))))) (q (q (q (q (q (w 0x6f20b4c1690dd1 0x117a0dec4930386 0x124c0e1c46100ae 0x25ee0b585cc91af) (w 0x1a823a7c2f90e9d 0x3f413b416982d2 0x94c0c7826a92fb 0x25b614c896d1303)) (q (w 0x16da4c4c7450d6d 0x1c0a4c5c0ef01f2 0x25b6350868912da 0xdfc15988390e35) (w 0x92412586250e1e 0xc9418f822912da 0x20e60b487030652 0x25b6234847112ed))) (q (q (w 0x5a438187131072 0x63c45686b682d3 0x1c40dc8839830e 0x189434481690452) (w 0xc7c1948325049e 0x4524b6c71312da 0x2636071897781aa 0xe9e1f2888d074d)) (q (w 0x15141f287870a79 0xbfc22b478790f6 0x150438d84ab09c2 0xc9418f84930f0e) (w 0x6e438b870f0652 0x5a411488390dd2 0x25b4344870f08da 0x2236331876c9073)))) (q (q (q (w 0x22344c7c5370e35 0x1c5c374849307ca 0x24a62498928911b 0xf6c28e8509131d) (w 0x1c5c164828b0926 0x138449f852a931f 0x24a438d84ab0a12 0x223437b8717131e)) (q (w 0x1c3c0b4822908da 0x20e641c868912da 0x159a446c4930a6d 0x63c3ca49298932) (w 0x25b60c781b8927f 0x9d24c7c28d0b35 0x1ec2482c273120a 0x124c4724991851a))) (q (q (w 0x20ea4cac1691327 0xc9412486250452 0x92c387831f0652 0x20e64ca871b1072) (w 0x186a41dc49308bd 0xc24344806f0492 0x265638989850f5a 0x257a3fbc7f70d11)) (q (w 0x6ec183895f82ee 0x186c124868900e6 0xdac277870f06fe 0x124c2488229132a) (w 0x117c389898505d6 0x253c24988390e06 0x13be18f83250652 0x1fda036c06d0371))))) (q (q (q (q (w 0x119c11481870382 0x265e23e87028fef 0x198c39949999072 0x5a435b86a10dd2) (w 0xc7c1928329129e 0xbac4c389948cc7 0x20e4381849308ca 0x1a844c686e89337)) (q (w 0x5a43fb807304f6 0xc94194894f0d12 0x198e33184ef063e 0x1894387837f1329) (w 0xbac33182490496 0x253c27787f708ca 0x124c18f83250652 0x9ca277c8390e06))) (q (q (w 0x1e5c344427382d2 0x8a413981870382 0x253c27784eb0e1e 0x70618f83250652) (w 0x59a01bc03705d1 0x46437085791336 0x1a840bd80d5022a 0x94404f86cd0dd2)) (q (w 0x1e5c0c381eb03ce 0x70435b84eb0e1e 0x253c27780730376 0x8a418f83250652) (w 0x1c0c23f84670d12 0xbac22f41c19072 0x1c3c1bf899504e7 0x124c124824b0c4a)))) (q (q (q (w 0x253c41c87030382 0x13ae18f83250652 0x13ac34480731271 0x1c4c2498229130a) (w 0xc7c1928329129e 0x7060e088390e06 0x6f624881bd0889 0x8a44c280711271)) (q (w 0x92c344824f0c4a 0xca441c87030e26 0x13ae249831f064a 0xc0a277c9850e25) (w 0x6f416f837f04e6 0x189441c87030926 0xc7c19483250492 0x6f6275870f09de))) (q (q (w 0x7ac46b87fd0351 0x5a424981bd08c2 0x6f60e088390e06 0x304139c16b0a0d) (w 0xa7414d87370b2e 0x9ac0bc817b00c6 0x94c0da81b904de 0x13be23e870e89d7)) (q (w 0x14941df885310f5 0x16c071812709d6 0xc7c0dc826f04d6 0x1b342438329064a) (w 0x482275c25308ce 0x1d64064852581ee 0x20e438784eb0362 0x1a244cc805b0452))))))) (q (q (q (q (q (q (w 0x21ea312c1c1037a 0x124c1df84650fb2 0x1c0c1948325063e 0x7040de89990e1e) (w 0x70407b81271072 0x173417083068cc7 0x141c1e685d105e6 0x22d4288852f0962)) (q (w 0x1cdc02585c70536 0x15342a985570016 0x1dc03e85b68fb3 0x5ec3ec80b70cc6) (w 0x63431281bb02f2 0x1b34243822909d6 0x1c3c12984671072 0x6f4344899904a2))) (q (q (w 0x9460e081eb03ce 0x16c28b89350241 0x261c3c884e30856 0xbac38b887b0766) (w 0x14f42f2854107ee 0x1c3c128871b0a6e 0x124c0f382291332 0xc9418f81ed0cce)) (q (w 0x20e438181690652 0x1a240de84670382 0x79c4a986b683cf 0x4820f3c1c102d2) (w 0x94607a81ed81be 0x7022f2c98b04e9 0x119c0dc805b04a2 0x179411481870d12)))) (q (q (q (w 0x5a40e081bd03ce 0x1c5c3c386e884a3 0x13ac38d85370a82 0xca4192831f0926) (w 0x94435b89990e1e 0x8a434481e7030e 0x6f40e0883902d2 0x20e438181bd08fe)) (q (w 0x14c40741698d42 0x7062498696837b 0x124c0f3c4090a79 0x13ae249893c84a3) (w 0xc60a580310291 0x1d522e3c5570b8d 0x3742db46258a96 0x142c1f085188cc7))) (q (q (w 0x1a5e03981ba8ccf 0x146a3aac4af0acd 0xf7c33847878a12 0x1fde15588ac8fb3) (w 0x214a407c27f0acd 0x14417d4839889e 0x124424988e891af 0xacc44648e982d2)) (q (w 0x124c416488d8a7e 0x20b60b484910e1e 0x24d606880cb0e81 0x168414d88570a95) (w 0x16bc11a80290e62 0x6dc18582f103e6 0x63c03987ad0372 0xe4c04f88e90d12))))) (q (q (q (q (w 0x1b342438325063e 0x119c38184f506d6 0x1244249816909e2 0x8d6387888d0e36) (w 0x1db4474c3e50dd1 0xaac16589398516 0x1bdc11a86b70e2e 0x5a4387888d0e36)) (q (w 0x5ec3708596846b 0x9bc2d7822d0536 0x63c4b68981036e 0x1a8412984830d12) (w 0x223438d86cd090e 0x1bc38184f108ce 0x124c27a838f0c36 0x982116c1690922))) (q (q (w 0x95c49ec2cb0516 0xb8c08a86cb0556 0xc2c17886e901aa 0x8b435b86a10612) (w 0x8d41c7861b00de 0x119c1b5882d0e06 0x124424984f109ea 0x18ec38781690d9a)) (q (w 0x5dc3d486e8845b 0x165a11ac491088a 0x1b843ac826103f2 0x1b342438069021a) (w 0xb7c11a44f184a6 0xa7414d84f1060a 0x11840c3877104de 0xdac24986a104a6)))) (q (q (q (w 0x5a4279883b05d6 0x223438d84910926 0x20b60728112860b 0x13c6086899109e1) (w 0x97c065828f0885 0x61c0e581770eb2 0x16c03484f104de 0x11bc11a82df0616)) (q (w 0x121c350825311e6 0x5a4279836b0d9a 0x223438d84910926 0x8d638983050e06) (w 0x1cc185895f036d 0x8d43448471031e 0xdac38983050e06 0x1244249816909e6))) (q (q (w 0x5a449c82c4846b 0x7ac48243058556 0x2234182871a8887 0x1bdc38b82350d6e) (w 0x21f211ac70f0a86 0x111c22143058196 0x19d41d444438556 0xf7c338852a89e3)) (q (w 0x1cda41dc5090846 0x5e40bd80e701ca 0x63c14d81b704de 0x110c35b82531302) (w 0x1c6c23386cd090e 0x120c3448073111a 0x97a221c6a10e1e 0x110c4cb488d84aa)))))) (q (q (q (q (q (w 0x14aa11ac70f046a 0x8b2221c3fb096e 0x231a116c63b046a 0x15442f8423587c2) (w 0x24e612b86ca920b 0x10c21c0c5d50701 0x17561b9830b066a 0x254e2b3827f1095)) (q (w 0xf842b3865f0d41 0x14744c2c6cd090e 0x12c425985090c76 0x3340964987845a) (w 0x15c41cd83a907a6 0x9fc28b859b0ace 0x126424b86e9130e 0x1cac366848709c6))) (q (q (w 0x142429584b10966 0x8b438984770c76 0x159c0fc8696931b 0xcc4366848707c2) (w 0x26562bd81669323 0x6ec0fc89978b36 0x146c13f80730cfe 0x14ac259898d09aa)) (q (w 0x1c5c28484870e56 0x1a24116871308ee 0xa3432f498d8c76 0x1a8406a890f0ace) (w 0x125c25984b10dd2 0x121c27184e10932 0x8b423b863b0d9a 0x83403649998e26)))) (q (q (q (w 0x15f4425898502ce 0x146c0eb849909aa 0xd3428486cd0eda 0x11dc31d87170432) (w 0x24ba036c713045a 0x15fc013811101aa 0x159c2a888c7121e 0x13c2497c6cd090e)) (q (w 0x6e4033805f0222 0x126428b892f041a 0x121c294827f09be 0x8b423b863b0d9a) (w 0x17841fe44f18e26 0x266e1e2892f8b32 0x212c26a899d8a32 0x121c10c806d09e2))) (q (q (w 0x26641a685090d9a 0x141a036c22d0e2e 0x1b437444f184b6 0x203a036c689131a) (w 0x146428d83e107d2 0x1cac29584b109ae 0x203e28486cd090e 0x75c4c6c57d02cd)) (q (w 0x1424366876d0a36 0x9fc4cb499f901e 0x263418b49a1890e 0x212c26b8519078a) (w 0x1b34243899f1342 0x8bc40782310a12 0x263611687170456 0x14624cfc3510f59))))) (q (q (q (q (w 0x26344d1c49707d2 0x1c5c284880f133e 0x8ac31d871308ee 0x2636374822d045e) (w 0x1b244dc18f1135 0x146a4c6c689131a 0x136426d884b1342 0x8c4115822f131a)) (q (w 0x8b438b850900da 0x261c295406d8d12 0xf4a4c3c7170a12 0x166c1cd85710176) (w 0x261c28b827f0ace 0x1cac36684870932 0x142429584b10966 0x264205dc22d0e2e))) (q (q (w 0x146428d84e304fe 0x1c4c11684770c76 0x15c424b80ba8ae3 0x1cac29584b30962) (w 0x2ee11687170a12 0x1b34243899b0ed9 0xa424c3c7170ae3 0x154448785a501aa)) (q (w 0x263636684870ace 0x12c2a988a90d6d 0x243c28380cd0f92 0x22540b486cd079a) (w 0x121c4c68281125e 0x225614585090d9a 0x126425584b3130e 0x11dc38b84e309c2)))) (q (q (q (w 0x2ec389863b045a 0x261410687969153 0x135442584990eda 0x261e31d822d0e2e) (w 0x263414e87c90d6d 0x212c4c3828b04fe 0x1c5c0b4849909aa 0x22a44ce863b045a)) (q (w 0x1c5c28486cd090e 0x12c427048a98176 0x268c4544987869a 0x1c5c28480bb130e) (w 0x1ba4116871308ee 0x1db205dc68900da 0x9fc4c648a9930a 0x212c4cf88a99152))) (q (q (w 0x203c26b84db092e 0x18ec38b822f0456 0x2616116871308ee 0xfa4454892d1129) (w 0x26144a485190a36 0x11dc38b8509101e 0x8bc115863b0e26 0x125c2b8480f845a)) (q (w 0x142405d84d70a56 0x5a43e5822d0e2e 0x2ec26b884b0532 0x14ac4cf822d0e2e) (w 0x1c5c28484d709b6 0x18ec116871308ee 0xc2a26dc6890176 0x1d8c395457180e6))))))))) (q (q (q (q (q (q (q (q (w 0x142428d828b02d2 0x121c48448958e2e 0xcc42b848a98d9a 0x22541e288a9066a) (w 0x203c26d89490a32 0x1c5c284806d0176 0x8b431d868908ee 0x1e14116406d8e26)) (q (w 0x136e10681b88177 0x203e2cb818d0a99 0x135444ac87f1095 0x14842a281691332) (w 0x1db414584d30842 0x22a611683e50176 0x22a411584d712a5 0x1db405d83f907f6))) (q (q (w 0x1264366848707ca 0x2ee374822d092e 0x142405d88e90a31 0x1b6344806d0e2e) (w 0x13aa05dc2bb03cd 0x14620f3c71b0a82 0x239226bc50b078a 0xacc4c944eb855a)) (q (w 0x1b603688a98e36 0x146a474c2b30a79 0x159c4a9c50d051a 0x11a40e08702930b) (w 0x200c38141c188ce 0x8b40e08712930f 0x7d42b341c180da 0x1c6c24980ba931b)))) (q (q (q (w 0x124c40089868177 0x1c6c284822d00da 0x1c5c37b829904a2 0x1bdc39580ba9323) (w 0x1e3205dc9910e2e 0x146c1f483e10932 0x142436684870eda 0x8b414c81690f96)) (q (w 0x14ac25886e91323 0x1adc38b822d0a12 0x94438d80bb1333 0x79a05dc6f70532) (w 0x2ec38b86f70e56 0x1b424988028177 0x13840fb84dc83cf 0x65c2c8837104a3))) (q (q (w 0x11441068047109e 0x13ec287851108a6 0x79c38188010956 0x1b40d686cd090e) (w 0x8b405d81c104ce 0x65e1f185668177 0x2ec0e0c8e50e35 0x1c6a05dc4930532)) (q (w 0x124c05d872b09d6 0xa640e089990e2e 0x1cac45440bb8926 0xfb205dc7170176) (w 0x10c20e0c5c90bbe 0x164c2c541e787c6 0x146419884dc87db 0xd4418144eb892e))))) (q (q (q (q (w 0x41c13a4591869a 0x261a2efc2990b93 0x1b424985df125a 0x5f22efc22d0e2e) (w 0x25242bf851710be 0x121c14e89910aa2 0x1424116806d035a 0xfb40cc48038e2e)) (q (w 0x9b402184b307db 0x200c3b8852d125a 0x1ea406a828f051a 0x6b431d84870e66) (w 0x8b438b850900da 0x1a842ef86b704a6 0x1e7c162406d8dd2 0x1b4474871a8bbf))) (q (q (w 0x11d405d83f70926 0x582036c713045a 0x1242db40bb8fc6 0x12603681271042) (w 0x8b62db80dd00d9 0x8b231dc5110e79 0x3dc036422d80f6 0x49406e80488e7b)) (q (w 0x1b41df840b0e7a 0x11ec38940498dee 0x1cf627d84528def 0x1792401c4ab1002) (w 0x3d40b089551202 0x179603683250556 0x16962a885a50525 0x165a0f6c08103d9)))) (q (q (q (w 0x85422948a99256 0x2c2b248e5841a 0x2e401288e983fe 0x1d143b8825f0086) (w 0x1b2495c2530f62 0x1f9c2db49558ffa 0xa742c947e7813a 0x1c6c4c3c5770536)) (q (w 0x424243899302ca 0x1ba24c8c29900da 0x1c4215830b074a 0x1a24024899106fa) (w 0x1c6c14d883a9323 0x13d4381853f0e2e 0x124424984f308fa 0xdac02481690d9a))) (q (q (w 0x20ec1bd870e9077 0x2644216842f0cda 0x1ec412f81790092 0x255435b86a104a6) (w 0x1ff2336c6890532 0x1f9a41dc06d0532 0x484040808300f6 0x324036832503d6)) (q (w 0x61c04081c683d7 0x3ec078826f0b6e 0x7ac036816901c6 0x94c3d8825f02ee) (w 0x19b414c883b0d6e 0x1e4427741eb8d42 0x1c0c232846105d6 0x1242498187031e)))))) (q (q (q (q (q (w 0x19b61f2851c89df 0x1b342ac892b0d6d 0x1b435081eb0212 0x38c07e89888fcf) (w 0x1a840f5806d0fce 0x1f9e17183ac83d7 0x5242a583db01ae 0x1b3407481330ac2)) (q (w 0x2de05b806d0212 0x7ac14581690f91 0xea4170895c8f93 0x1c5c1f283a70856) (w 0xec0bd86cd090e 0x98c06f80dd0b6e 0x1a8402482530192 0x7f427143a780da))) (q (q (w 0x1e341cd83d29077 0x1c3c29f871b0a12 0xdcc1bd836d0256 0xa3c1fa842b0292) (w 0xa64165871707ca 0x1b342438329063e 0x7ac145842102d2 0xca63508049074e)) (q (w 0xc341d283010855 0x6c4232875905d6 0x26040c384ef0e06 0x121c24983290ee2) (w 0x1243e486b70d9a 0xc3634486e90d42 0x1d640bb822d038d 0x1b40b480c912ae)))) (q (q (q (w 0x1ec05b85b6845b 0x10c11681210102 0xa643b8826d030e 0x94c0368169058a) (w 0x7ac14587c90d6e 0x2de374830d0d42 0xa2c0b4876304d9 0x1adc12980e303d6)) (q (w 0x1a8403680b701fa 0x1b406f8662816f 0xfdc249853c83d7 0xfdc2f2422d816e) (w 0xca60b482c4861b 0x6c413180cf11d1 0x1dc40c684ef00d6 0x1b408486cd0532))) (q (q (w 0x1e2438b43a784a6 0x8b4194871b0516 0x1a840248689074e 0x1ba405b830d0d6e) (w 0xc360c38770845b 0x5dc16281c70532 0x94c13087590516 0x7ac03d875d0d6e)) (q (w 0x7ae03681690192 0xdf4194c8d90611 0x48402d80830c36 0x2dc1fb86a103d6) (w 0x3dc116806d0092 0x11ec34440b780da 0x1532116c713016e 0x5dc3ac43a781ae))))) (q (q (q (q (w 0x11d4279870e890f 0x2da277c0830726 0xe4c27945b78dee 0x11d4090870f0106) (w 0xc7c24986a103d6 0x1c4c0b48491064a 0x2dc23380490842 0x7ae03685b70d12)) (q (w 0x16de03681831315 0x1a842db87950d6d 0x5a40e681cf030e 0x7ac07180b708ce) (w 0x124c11684ef045a 0x5a42488325063e 0x124210806d0e26 0x1382024c0b708ce))) (q (q (w 0x6ea036c355069a 0xf2428340b78052 0x7ae1a9881482d3 0x452116c3e11181) (w 0x12ac32d405f80be 0xc9626e870c863f 0xf260db85d90371 0xa82248c13502b1)) (q (w 0x16b42d4829103a2 0x992249c54b0aa6 0x161c0b644ef8a2e 0x176614185068b6f) (w 0x118a05bc023016d 0x5d40f741a7834e 0x9d413b82a30552 0x940dd42a38092)))) (q (q (q (w 0x123428342a9803e 0x1e0c38a45e5891e 0x7dc0dd461b8912 0x1a26004894c8cc7) (w 0x2282350c2ab0591 0x5e439b46b78536 0x24c02c46cd84a6 0x144413f852e80b3)) (q (w 0xd1c2d582928dd3 0x11f425f845e8def 0x12e02585068e07 0x1c3e117822b0b2d) (w 0x1c4e1f483e10b99 0x1d6238bc28d1119 0x1c8238dc0d702f6 0x12433b86bf1026))) (q (q (w 0x1f2601e83088f13 0x12a3f4c4bf0fd1 0x1a8a025c5230956 0x2236354869d0fd2) (w 0x7ba153c049054d 0x1243b341ef8092 0x1d2602487488ecf 0x201a3ccc0490f31)) (q (w 0x1243e948078092 0x204602488108fa7 0x4240bc049102d 0x12436140118092) (w 0x1b7602486dc8d87 0x6200ac0490029 0x12446a40198092 0x204e02488129143))))))) (q (q (q (q (q (q (w 0x209246ac049120d 0x1243ab48258092 0x51e02481468eaf 0x362024c04911a5) (w 0x220438a40d98012 0x19ac3f4866091a7 0x17ba483c1750cee 0x1434441492b81da)) (q (w 0x253600886309107 0x180a081c10304f1 0xf40dc49559052 0x844106884a92af) (w 0x21e62a8887892bb 0x1a8a1ffc78d07fd 0x143443c4927924e 0x253600a894c9313))) (q (q (w 0x8fc153498b8032 0xc224c8c2c9059e 0x8a4036405d80ba 0x266615982c89327) (w 0x120c0c084a10889 0x267611487989337 0x3c009817512a9 0x2040e74955802e)) (q (w 0x1d5c162499f85d2 0x642f549a18e92 0x1d5c16649a38022 0x35431649a5854e) (w 0x26a60448038934f 0x1a6a4d5c4ff04bd 0x14724d6c63501aa 0x35435149ab9356)))) (q (q (q (w 0xaf42ed49af8c7a 0xa5414b89a4857b 0x25405642959322 0x37406f86128bb7) (w 0x269609a81ee9323 0xae615c82b503dd 0xf4a4d8c133028d 0x544d149b38a16)) (q (w 0x26d610681989347 0x26860a481351341 0x248a062c0c502b9 0x3b44d8492380f6) (w 0xb3c11f87489363 0xb8c4b549b78592 0x334069855692d7 0x26ee259852c9373))) (q (q (w 0xc2a4d8c0171361 0x150c40947ed8fda 0xae43ce81ee9027 0x1f462c987d0937b) (w 0x25c24dfc1f902f9 0xcc418149c18532 0x68422987009387 0x2716246848b030e)) (q (w 0xe24e3c2530bc9 0x21e201cc44502e2 0x272610a817183fa 0xea24e5c3f7107d) (w 0x3cc36c49cd87ca 0x130c23049cf81da 0xe141c5864e8987 0xe2e0768602870b))))) (q (q (q (q (w 0x12be257819308a5 0x18c2494c4971251 0xfcc00c40ed81da 0x19342c749d187e2) (w 0x275609b864e93a7 0x25361f889d11299 0x24aa4ebc0610229 0xb7c477492b81e6)) (q (w 0x584266853c93b3 0xe2e079838a93b7 0x159a4eec22909c1 0x1d8a4efc3e907c2) (w 0x83439c47638516 0x126a4f1c26f13c3 0xdec3174905920a 0x279623f845e8c5f))) (q (q (w 0x1cca15bc2b70f39 0x6543e6479d8516 0x27564ea815c8f9b 0x16924f3c28b0299) (w 0xdf418449e983f2 0x7061ba81c093d7 0x572366c17b0d99 0xdf441949ed8e92)) (q (w 0x27be14c89809067 0x1fea4b2c16312c9 0xb4c4b547fb81aa 0xb2c14488a085a7) (w 0x27c604c81ee92d7 0x27ce35184770cf1 0x27d60a481371345 0x27de3d489bf0e65)))) (q (q (q (w 0x53409b80910c9d 0xae40b040918292 0x27ee15c827493f3 0x214a4fec0630f21) (w 0x12b43aa49ff88f2 0x28060bc825e8eab 0x6e23e0c0df0f81 0x104c1de4a0380c6)) (q (w 0xe2e07a838a940b 0x20f233ac2d70ce9 0x11c44b6483d88d2 0x24a6244892892db) (w 0x16ba3aac48b0ea9 0xa6c45a45af8326 0x124e13f8492940f 0x19124d8c0dd1361))) (q (q (w 0x1ac43e46458912 0x1bc08c487d86ea 0x282e0fe84de9413 0x20de15c88371379) (w 0x11e4181887d060d 0x283609b815c90fb 0x562507c17b04c5 0x4cc0a24a118276)) (q (w 0x23f623d88fc9427 0x1a7219dc33b05d1 0x11bc3594a1588de 0x1a8c234869c942f) (w 0x286e23a86b89433 0x3b250ec4750d45 0x95c13140ed81e6 0x288604b8160943f)))))) (q (q (q (q (q (w 0x105c4c5440f881e 0x194616e86509447 0x9821e9c50f07a5 0x11d426e4a2584aa) (w 0x22409985ec944f 0x1720a4c149029a 0x157406d405d86fe 0x2e605c80090a8e)) (q (w 0x36e14e81890ee1 0x1802077c0ef1275 0x1bc30f455d8b3a 0x1324158840c8c03) (w 0x103614d859a8563 0x21fa264c37d0c39 0x63c401487f8452 0x22ee25588ba9007))) (q (q (w 0x1f5249dc0770241 0x227c38c4a2980ce 0x14ac10a84bc9457 0x28be27e872f145b) (w 0x5cc0ba88090035 0x202600b800f0026 0xc96244848b0649 0xc24181802305c9)) (q (w 0x28ce012817c9463 0x28d606880cb0aad 0x1c2a51bc4750e41 0x11bc31b4a3988de) (w 0x28f60f9883c9477 0x167a436c86d0da5 0xf5c1fa459f8aa2 0x51419e8433147f)))) (q (q (q (w 0x14da520c0b5029a 0x14de156853f097e 0x290e29b84750e19 0x1504165828b10ed) (w 0x8a4156837b0dea 0x290c3868777064a 0x14dc35a87190e02 0x1c341bd83248a6f)) (q (w 0xb1e40382c6864b 0x1ad438c85370e01 0x41c35a45378e22 0x11bc40682789487) (w 0x1c64246848b055a 0x1c4429b86b51486 0x14de4bb86e6855b 0x582406c47108a1))) (q (q (w 0x1e943fe4a4386c6 0x1e9635a848b091e 0x1ff6246848b12e5 0x179a260c4c108bd) (w 0xc4c1fe829f0b6a 0x28ac18a81db03be 0x1484245848f0a5a 0x1c020edc2ad0842)) (q (w 0x77e0d089c508de 0xc4e246848b1285 0x77e08381df108d 0x28ac3d684230c35) (w 0x1a1c46c847b0a42 0x28ac1fb810703be 0x76c37a86390a42 0x76e35a82ad0f4a))))) (q (q (q (q (w 0xea20efc0d5114d 0x76c38842ad8ede 0x179e068854c83b7 0x126a30dc189101d) (w 0x1b84137476f866e 0x94c06580d10c36 0x203e16e83b88f4b 0x118422f80570351)) (q (w 0x1b1636282fa9287 0x236e08b88db0611 0xf403482531271 0x24e6089811904c2) (w 0x121617584a90909 0x25ce1ab801505f5 0x27161fd84b10a61 0x14e41ad84e70721))) (q (q (w 0xbd422f44e78a7a 0x126448844c5898a 0x1c0c02b87e8948b 0x28061478a0080af) (w 0x19d2523c3df062d 0xeb41d4803d0046 0xed2524c1130232 0x262428c4a4b85ba)) (q (w 0x17dc24e49898a3e 0x142c4944a4d8b3a 0x201c1644a4f8a1a 0x13841bf861694a3) (w 0x29560ba846294a7 0xc0a511c4191445 0x5cc1bd84dd13b2 0x270e19a89c293b3)))) (q (q (q (w 0x10fc21d833d0655 0x33c06b88e894af 0xd9c29e48e984a6 0x33c1d3436782c2) (w 0x35c178854c874f 0xb841d68303019e 0x16741a3842b119a 0x199432985970b36)) (q (w 0xdf43f6862694b3 0x65417884568fdb 0xeb406487ec94b7 0x297e1ce83a894bb) (w 0x29741698a61819e 0x10ac29483f914b6 0x19ca52ec37d0cca 0x11bc52e8a6387ca))) (q (q (w 0x58433b80970036 0x3c00b841b06ce 0x283252ec2990026 0xa6452e832b082a) (w 0xe6c472856694bb 0x299633286530a02 0x29941d483e50ded 0x1ec4131827f03f2)) (q (w 0x1bde12986650ca6 0x2741be88f502c1 0x4c00780170036 0x261c0b24a6583d2) (w 0xfdc20e842d0cee 0xe6c4d949878cca 0x10b40b285770b32 0x9ba4d9c6650ca6)))))))) (q (q (q (q (q (q (q (w 0x152c0ca82f10f92 0x1f260b284270aee 0xa2c29f876d0ced 0x17f412782c5059a) (w 0x26cc3e4843106f6 0x27c4c3815d0256 0x298c339895b14ca 0xc6414c82530ca6)) (q (w 0x11bc37b80d7019e 0x189c07b8a5d065a 0x4ae0098017001e 0x5841dd836305f5) (w 0x1bde00983bf0816 0x5640ae841b0139 0x19ba04ec1e90026 0xa6437b865d0256))) (q (q (w 0x4ae31380f7088e 0x19ac23588390611 0x1974114824b06fa 0x16c22386f7058a) (w 0xc220f4c627024e 0xdf433786f788de 0xbac17d87f50cba 0x4ec0f481530776)) (q (w 0x16c0098447027a 0x56a09ec627024e 0x54e1dd88ed06c6 0x19741be86b714b1) (w 0x7e40a983f70816 0x1b6423787b104c6 0x4f404e82b30cee 0x189c07b819304a6)))) (q (q (q (w 0x3c00b80130036 0x1ec43228672813b 0x8a4125866b0cfe 0x27408f86d9038e) (w 0x654329817502e6 0x3c00b801b0c4e 0x247c2a8409d8026 0xb840be86750afe)) (q (w 0x98c3f681f905c6 0xdf437b844d0f62 0x16c36c865d08de 0x2740928121077e) (w 0x65412986650036 0x189c07b86470326 0x27600b8013001e 0x27404f82491011))) (q (q (w 0x1dc4323819511d2 0x189c329812b1302 0x4c00780170bda 0x10ac1fb83b4813b) (w 0x4f61ab82fa8257 0x180c155838b04f1 0x4c0078017013a 0x276325862702ea)) (q (w 0x92c33584ad0e99 0x5d40b981c70452 0x14fc12782cc82a7 0x6c14c84ad0bfa) (w 0x17ac03889811016 0x11bc37b805b02a6 0x4c00780170db2 0x255404e82ed06da))))) (q (q (q (q (w 0x13ec221401b8c96 0x12dc176846f08a2 0x19bc04e801b0cee 0xfdc07b83ba8037) (w 0x10244758a5682a7 0x6c32e8541077e 0x2741a582fb0c4e 0x19ca0f4c4470026)) (q (w 0x12dc1df8153102a 0x197417d81e90cee 0x111c31380130036 0x22b200dc09d0696) (w 0x27630182ab02ea 0x54e009800f002e 0x17b20f4c29b0aa1 0xd5e0098017001e))) (q (q (w 0xdec1ab8a630855 0xe2e2cf823286af 0xc0a226ca630cb1 0xbac1ce806305a6) (w 0x11fc23288830bd6 0x5ac254892908c2 0x24b429689bb0cc2 0x126424b85cd0f1a)) (q (w 0x3c00b87830a12 0x199432981750026 0x125c396459f88ea 0x167c200466f85c2) (w 0x167e33786650ca6 0xed41de80f70781 0xacc29e83610def 0xd441fd89d90cee)))) (q (q (q (w 0xd5c1fb842106aa 0x5c00786d908ea 0xd841de47c98026 0x111431380f70a7a) (w 0x125416f81110566 0x135c42d890f0cee 0x19cc3e4859f07f2 0x3c00b86d90862)) (q (w 0x54c1bd81730026 0x113432c835707ee 0xd8603985ea82a7 0xbac1fb84210ded) (w 0x1b6423a81530612 0xdec0098017001e 0x1454130415386ae 0x11d436c435789fe))) (q (q (w 0x11360098017001e 0x14560a9894b0cb9 0x54c32e87530c4d 0x145c4a4894682a7) (w 0x113431886650ca6 0x14240098017001e 0x452226c5150cee 0x1cdc073826f007e)) (q (w 0xea41d6839d0052 0x1ea406a828d089a 0x94c33286530e66 0x18c433b85090fd6) (w 0x4c00b800f0a2a 0x5c00781530bda 0x180a0a9c6730026 0x4c0ba81530fee)))))) (q (q (q (q (q (w 0x20da0a9c00f002e 0x1194302444d820e 0x9c425484ab030e 0x38c0838603050e) (w 0xa1e0a982dd077a 0x14561df80f70ebd 0x14722cfc41d0779 0x1264527856707c2)) (q (w 0x196607b83bc8ca7 0x19ba32ec2dd10cd 0xb7432c466587d2 0x10ac1f285ee8cdf) (w 0xefc43d85ed06f6 0x54c18d83270642 0x54c407467787ee 0x3dc1de867701ee))) (q (q (w 0x8ca33bc15305ba 0x1eb418486f780de 0xffc2c983510b42 0x13743a6833903ee) (w 0x11a4255829d0536 0xdbc49743ff878a 0xffe1e283ff06ea 0x1d7e06680d30aa5)) (q (w 0x170c08a82fd08a1 0x35431842fd875a 0x75a17ec2fd08a3 0x1f263ef879b07f6) (w 0x1cc2b8877b0dc1 0x1f2411988bb031e 0x165c2c9859d0b42 0xdec42984dd03ee)))) (q (q (q (w 0x20bc2f7477b8956 0x17b407182fd07fe 0x1dec43d840b077a 0xb7416885e90956) (w 0x54c18d83270642 0xa7414d86770c0e 0xe941e0812a85fb 0x4ae08a85ed0842)) (q (w 0xb7407183c10771 0x1b3c095842102a6 0x1cc0a982dd06f6 0x17b2095c6770c0e) (w 0x102c1de43ff88a2 0xffc08a845181c6 0x17ac039812b10f6 0xc8416e846708fe))) (q (q (w 0x181c0a9831b064e 0x884267412b8cee 0x4ac1ffc46308be 0x54c19082dd09a6) (w 0x258c40a412b8a42 0xbf430185ef099f 0x54c16e86d908d2 0x4ae09586050956)) (q (w 0x201a17ec46d1005 0x7e40cb4469812a 0x94c228826c832f 0x3541b0811488a3) (w 0x119430380e30342 0x12a4302866f077a 0x1cac425892d07ee 0xb7422886030bde))))) (q (q (q (q (w 0xd86318812b02a6 0x982143c12b050d 0xea425987bf032e 0x1cbc29887c50a22) (w 0x35414383f70a5e 0x271431882d10bd2 0xc841b0887b0ec2 0x4ac0a983270636)) (q (w 0xa1e07e8558832f 0x1d9429888450c09 0x61c07183bd07ee 0x180c129877104da) (w 0x18c40cb894f050e 0xc6c19082dd064e 0x4ae2f6812b02a6 0x65e095841d0be5))) (q (q (w 0xb740cb83c10769 0xd86084842102a6 0xc841b080f7129d 0x65c1de831b064e) (w 0x21ea0cbc15305ba 0xc8418d81971296 0x4ac2f98153064e 0x224410589888257)) (q (w 0x65e28984dd09c6 0x20521b0c4790e39 0x152a228c06d0962 0xf94393446d8196) (w 0xdcc1f384308a27 0x130617a84c08cdf 0xd7605a835d0159 0x1d1233bc239100d)))) (q (q (q (w 0x6043a4477b93c6 0x12be25789288f93 0x236a2f3c0cb0bcd 0xbd440247ed80e6) (w 0x1f3e03087ce8feb 0x1a5a401c28d0c35 0xcbc172480588f6 0x7061b781c09013)) (q (w 0x203e0fa81f304c9 0x20e61f282190861 0xe2424f848309f1 0xd6419e898a908b) (w 0xe0c4a6435987aa 0x12c44ef485b8712 0x10bc1bc88ce90cf 0x41407f8a4a9107))) (q (q (w 0xe244c548bb876e 0x253421d494f8706 0x235a4aac8190c92 0x107445e436386c6) (w 0xa6c14e887891af 0x201a4c3c1fd12c7 0x8ee3cc88170476 0x8be23c822f09c5)) (q (w 0x19de40886770d85 0xeda361c8d70d51 0x3fc31848119446 0x1a4030854c9313) (w 0x18c407687ee9367 0xd64054807d00ee 0x1fbe083815c8153 0x10c24ecc3c1076d))))))) (q (q (q (q (q (q (w 0x1a6c1ed89e386d6 0xb14234815e9447 0x80c0c188ba9497 0x22c2a284e90782) (w 0x292c3a482b3057e 0x183c124864b104a 0xf5c511862b02c6 0x1a6c1ac833d07ea)) (q (w 0xafc23d8678857f 0x7b40778650857f 0x285417c847b0cf2 0xd6432580fd077a) (w 0x37406340ef88ce 0x1e7c52040c78c62 0x24c1db80c701be 0xe4c05480a70156))) (q (q (w 0xd641eb815b0a12 0xc8c1ed86a701ee 0x2ae15f833d07ea 0x37c044828b1481) (w 0x13fc40880c70a3a 0x61c138826b01c6 0x1fa402b829909da 0x285405484e7123a)) (q (w 0xd641ed83930722 0x3bc34983d70d4e 0xcf41fa8323057e 0x1a8a02bc0ab0d52) (w 0x15e02b847510b6 0xe44055c32307e9 0x2532077c33d018f 0xcf407784330fea)))) (q (q (q (w 0x6e40c3846481df 0x9c642d80ee83db 0x25e215fc53f1239 0x125416f867908fa) (w 0x1e0c18187ad1176 0x3dc31582bf0d52 0x192c1db83b505d6 0x37406f8326857f)) (q (w 0x56c17c80a7028a 0x1db414580f7077a 0xafc1e083d70c96 0xd64353805701de) (w 0xc8c1c9836b07b6 0x1196138833d07ea 0xb7c446899b1205 0xbac17c80a70606))) (q (q (w 0xaf4502815b03de 0x192c07b87e10fae 0x2a41eb84d3088e 0x1a9c02b82bf0782) (w 0xc8c1c9836b07b6 0xfd423286a9097e 0xd64077833d04e2 0x154049815a81df)) (q (w 0x3244314055827a 0xa2c0fe814512c6 0xc9c3b687830112 0x3fc08286a90d26) (w 0xeec475896101c6 0xf5c34c83c100aa 0x58c30783871316 0xd64325869f0212))))) (q (q (q (q (w 0x3bc2188421067a 0x9c61ed836b0d4e 0x166406482e10759 0x29c1fd88071482) (w 0x5741dd86a90446 0x1542bb8a0502b6 0x1a7c34a816501ee 0x3bc1ac83db0c96)) (q (w 0xf0c31580a9013e 0xe1c4c5869907ae 0x10c4215824f067a 0x15613883db06d6) (w 0x108402a80ab0725 0xbb41694055867a 0x10d42198954813f 0x1561ac80550d36))) (q (q (w 0x24b4145887f09c1 0x1cd4354876d0caa 0x10d41f8898b12e6 0x15c19e83db06d6) (w 0x3bc34e80550d46 0x15419e80c70d4e 0x21d44c3892c80af 0x10cc06340a78eda)) (q (w 0x1a9419e805500ae 0x15e44988e680ab 0xeaa054c08f0691 0x31e0bf82e3004a) (w 0x1302077c2e10f8d 0x28b4297422388fa 0x14ac1a9830284e3 0xbca15ec3fb06da)))) (q (q (q (w 0xafe181830b0082 0xd261fd836d0855 0x9fc28c89c91029 0xd66284872b0eda) (w 0x6f21c9c07f10d5 0x26da0dec69b077e 0x27a1ebc64b100e 0xeb422a839d0736)) (q (w 0x1a9a04fc5c30752 0x285404f843387ca 0x1a7c09080c90d32 0x14c0c3807b0076) (w 0x6f435281a30d3a 0xf5c11b879880a7 0x2844024409f8c96 0x3b449182af0132))) (q (q (w 0x3432581e3046e 0xb1414487568133 0x26604c864b100e 0x26416087c9038d) (w 0x192c04f805300f6 0x10fc02a843a80a7 0x13e429f84d08133 0xacc432409f89e6)) (q (w 0x58c307841d020a 0x78e0808276837b 0x262213bc24f0169 0x16e417242c1820a) (w 0x68452182fa87af 0xbee42382ab0eba 0xc1a21ac1630e7d 0x2c2232c3091012)))))) (q (q (q (q (q (w 0x201c3d344c18126 0x173211cc2390dba 0x1c40b244d19366 0x14f2273c1b90f2e) (w 0xd1417443af875e 0x34423640338066 0x3440108758868b 0xa94248446d8faa)) (q (w 0xbac0f642a58dba 0x11e42b8830709b2 0x1f8c0ac41ed80e6 0x45213dc13504f6) (w 0x4ac2fe44918f86 0x13b6039892089b3 0x19aa0d3c2f9034d 0xd8434644f982a6))) (q (q (w 0x9fc0b8436191fa 0x3ce079893a82e3 0x17f613689b504dd 0x270c3c1833312dd) (w 0x19ae10a88148ca3 0x2d239ac13502bd 0x54c483473f8472 0xac62a082b082a7)) (q (w 0x29321b3c41f06cd 0x3e44b3441f8912 0x1d5e15587ee81f3 0x15720b8c48902e1) (w 0x11c4405455d8916 0x1e7e239889a8ebb 0x23a23d3c0cb143d 0x21c40cb47c78012)))) (q (q (q (w 0x1f262378708832f 0x1f560c0899f1335 0x1f5e32080d50d4d 0x1c7a3f0c4950f0d) (w 0x4426c47e388ea 0x1fbe09b81330fd3 0x17962f2897b0a0d 0xa3c3c381fb0efd)) (q (w 0x142c1e2851c9023 0x45c07389b88a17 0xdcc0f348478232 0x155c4dc882c83cf) (w 0x20b6423806900c2 0x9b2423c88f0369 0x52a140c28104fe 0x1d24403885b8116))) (q (q (w 0x34c08a4863855e 0x243c497406780ce 0xda411284ca90d7 0x89608282f702c2) (w 0x20520f5c35103d5 0x115a17bc34f069a 0x28321a7c20d042a 0x1b141da4369882e)) (q (w 0xf6609b83d8882f 0x17ba265c1630c41 0xb4a362c07d00ee 0xeb41d4839b073a) (w 0xf4e1cd83d290ff 0xe061f083e90701 0xc5c3c6856903fd 0x15a6282839b073a))))) (q (q (q (q (w 0x223621589cb09c1 0xeda447c3db0f05 0xcfc222489b81c6 0x2ae18c80aa91cf) (w 0x17dc18b849b0ccd 0x1e0c0b8851c8633 0x11ec3d641718a12 0x91e04582468f5b)) (q (w 0x2582474c9950b09 0xe941ac48eb85d6 0x10ac19985189207 0x3f43a8433387ce) (w 0x241e4b888528ea3 0xef402782fb0355 0xaac0b082791082 0x8e248ec10705f7))) (q (q (w 0x192c05680af00aa 0x24861708570815f 0x10403580d90759 0xb84328839d0616) (w 0x11ec3d180ef06e6 0x258c45887610d2a 0x147428c81fd0d3e 0x1a4c284869907ca)) (q (w 0x1a9c26986a510b2 0x1ae34d88d70d52 0xfe43d183731241 0x1a7c23d834906b2) (w 0x147428c81fd0d2a 0x1a641f286a50a12 0xeb44b188509243 0x20e42eb83370a0a)))) (q (q (q (w 0xf9442c86930d3e 0x19e219bc1fd0a12 0x134c353806b1242 0x1a6c33c88d70d52) (w 0x58c2b4891e80d7 0x5ac2d4860f0522 0x233c466882503fa 0x1e0c1a4876d0856)) (q (w 0xf943328545014e 0x1a4c34a869f0c96 0x1a6c1bd852110b2 0x27cc34c86a70d46) (w 0x7fa053c06b0d4a 0xf222b4c505073a 0x160c2a6818d00c6 0xf2642c86930d2a))) (q (q (w 0x21f241cc2e11065 0xf2400082e305e6 0x148c2b485e504b6 0x196c41684ab0a52) (w 0xf942b185c1068e 0x79c218888307f6 0xdec053878b10ba 0x1a6434986950d3e)) (w 0x1a6c03586a313e6 0x29e35288590cf2 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(4,548888),(5,1805979735667294212),(8,119860593524869),(10,119860593524871),(12,119860593524883),(13,10939588632),(24,120958896783493),(25,1613965),(27,13691822229),(28,72544109348923648565641349),(36,103365905580194),(37,122106193763040056035655730),(41,92919001309236),(42,14832771124),(43,3837386691972967055367),(44,7305658333200229924999),(46,508963937195270151),(47,184661330094096391),(51,382828509992763397),(53,132506184908852),(54,508963938873499696),(72,8117495237321145090168),(76,1153045214564909108),(78,734167012603887670),(79,596758434119235748101247860910),(83,123156577640500),(84,8707854109071898083461),(85,15034196175),(87,653100020690649140),(91,468412297619251205),(92,3099161103420054618116),(93,8191282214715092287632),(94,155037179535383),(98,999903580948439187),(99,10773281390098171396133),(108,1918569481602930360324),(109,571987392802971689),(118,84122774044724),(119,53332018872397),(121,84122572824711),(124,118759537975431),(129,104465886920839),(148,118757524570245),(149,80273342496881),(156,6493952053811352813704),(158,126457864577158),(163,8191345249715840270484),(164,8117414150535740702804),(169,10939777126),(180,441403896880578610),(181,26643054691),(182,27381252195),(183,26374619235),(184,4686035995257410584622),(190,1315075283132653572),(191,1315079681447600132),(203,309522188459730804174412554292),(204,10847144907794660253702),(210,1071984270166646959),(211,127558852468871),(212,819750800968704134),(213,1035923583082487942),(222,9408447516871370219545),(224,307043285808320561773151920194),(225,130857454854279),(233,5704802357),(235,15053034108739421585474),(237,876598),(238,37480722203628425615786028),(239,382835108136353817),(240,1806001728584532012),(241,12282282131),(243,53332018831392),(244,117572721907933608275197996),(245,69827377619015),(246,71939609171800275059810329),(247,102266259734690),(255,10256668958399333072914),(256,131956429430928),(263,30239925592079),(265,17114300592),(268,68725181653069),(269,1144046262788145329),(273,16175128783),(274,628946083992652244786009456775),(278,68725584339004),(279,508966136889843753),(282,68725584339012),(284,990889235673391244),(285,17181843618),(286,1085481871150817420),(291,1085481871016599694),(296,508967238012370989),(312,110621398517234025747955790),(313,1787996129121157170),(315,1085481869137510536),(317,7600914345114155008144),(320,33539064520726),(323,1499289),(324,12752224443),(330,140754602500258),(337,12282331286),(338,797226204553945230),(339,140200551743650),(340,468400752277233669),(342,414377898989232148),(344,140202833731759),(347,140202632241302),(348,105015642783906),(350,4686022491057880162372),(351,12027745566500336549956),(352,10134519860),(355,1153025970024071330),(360,80273342496835),(361,32039855016569794759639046),(365,887298196832829572),(366,896305396087570564),(370,1459212463857246212),(372,13691822212),(379,69827377635407),(381,126458736861334),(382,4685981958111276490793),(386,17614096554156082120614521895129235460),(390,91813382119477),(393,66527634972742),(395,15053020595190753755202),(396,8275532637153536919841301003255852),(397,923326993851793540),(399,21104009731682277039721076163185573954),(400,932334193106534532),(402,131948576833633),(403,986377388634980484),(404,999881587628310536),(405,119860593524899),(409,563017030140936269),(411,2576175537620391124607273976365081),(413,14027366532),(418,14499438108649850052614),(419,123314344747336099095494722),(420,69825498677327),(423,468430990793498671),(427,563017579627978772),(428,4686036002956072681524),(430,932341889620869256),(431,126458333937798),(432,16107503721),(433,15436669071),(435,140201625632918),(436,140202430939286),(440,123314603042287727034376258),(444,508960089911697440),(448,20771459326487225480858085001590751248),(450,1013429776952729720),(453,32038674262801896899411984),(457,936845490858893445),(459,126455112474729),(460,3837386660635610390535),(463,1837518131628236818),(467,14647097636781151133702),(471,1148548761427435710),(484,14647183197476684447748),(485,262472305979644112343537303579),(489,4685896383670841417754),(491,1787975236655292420),(492,15101313243),(502,262474118076930293647676858374),(511,9372026980913873797318),(512,38085074455495893286748226),(518,122106193731488467680346156),(519,1013423728363749521),(523,126458737131726),(527,4575283464424686731308),(537,53332555767860),(538,53327991848977),(545,572024229798355023),(550,999899734134243473),(552,4686036006805034360880),(558,131404995559591),(562,11953958580309222031364),(564,103914721648783),(566,247727118711201797),(578,8855486586463879815239),(579,90713400713236),(584,756683903913345044),(585,311980839500503972109145391108),(589,1639371844329504812),(590,1639378441399271468),(595,33539064520742),(599,170159961016949863128051327580040140898359),(606,13503521126143398363182),(608,936845489248239751),(609,1085495069048692902),(610,140203303690447),(612,1080943082923106385),(613,648586522572103705),(614,131957436235919),(615,891813340057149550),(616,262470492037476332790977019913),(619,68726725271643),(620,131951194325124),(621,3837206520499544596488),(627,87046828444814711214882849),(629,4612235519711716900941),(630,544974042382540825),(631,4612176961917619044372),(632,549493036112338963),(635,9445818464106941358256),(636,1966243),(645,68725852823612),(649,1143983581094977621),(650,15101116569),(658,10268868744),(667,481914298864680968),(675,1751936540138848260),(676,122058542596243),(677,1769950938648330244),(678,1787965337157812228),(679,414377898519330836),(680,1751958533056086060),(681,1823994134176776196),(682,3318039),(683,1842008532686258180),(684,1499286),(686,33854018585804027250196524),(687,3186967),(689,3252503),(691,262470492037476332793191841836),(693,3219739),(696,468418346275381273),(697,3350811),(701,3318049),(702,3350817),(704,3219749),(705,3252517),(707,3350821),(708,3186983),(710,3252519),(711,252559716987521837668862312452),(712,57180980633668),(713,1769972931565568044),(714,14352044320389790793794),(715,1783483730447679532),(716,14499618272979467206722),(717,1819512527466643500),(718,1842030525603495980),(719,17114382486),(721,3350833),(722,4575269945379467411500),(725,3350845),(727,468430989786751023),(730,3350847),(731,19663732835),(732,3252549),(733,3318085),(736,3252551),(737,54432000286740),(738,3318087),(739,1472713363241877508),(740,1556663),(741,14942340130748496445506),(742,14610298737421724516418),(743,1787978535727161362),(744,1801492083388342290),(745,1143998428126150782),(746,468427692728123400),(747,563017029335531597),(748,441397847553171506),(749,792729751416569992),(751,855780694613246044),(753,3318111),(754,302088200514816231442559287346),(755,14647012061239526465542),(756,80273342496875),(757,756685010740740136),(758,80273342496852),(759,80273342496892),(761,1143994578694602878),(766,88859811125191751070040070),(768,79172890468361),(769,819735405523927094),(770,1035908187637710950),(771,684627416702812184),(773,2150098844208105591415721020260358),(777,1008886589873487968),(781,2150098843603716459575852614696964),(786,2435078316766309433348),(791,563012082338611285),(792,80273342496820),(797,572019281995743291),(802,2535581007851702181243768159764486),(804,1153054010859307213),(806,508963937866604583),(807,119860593524856),(808,572025879132741702),(809,170159961016954809447304348015367813546030),(810,1080990362929848372),(811,572019281391935567),(812,14899789977),(813,2515298598550982996049172416266306),(814,9408812344181624193156),(815,382838957635182617),(817,4021858607171692167176),(818,68727060734029),(819,68726725238869),(820,17114202173),(821,572025878461538351),(822,563017030140862524),(823,68725986926624),(824,314470321470415540720478142508),(826,32039670540121858879045636),(827,140749770604689),(831,544997684566949905),(836,1918569482702643314692),(843,468400752277356569),(848,17181409463),(853,1491011),(854,2097407),(859,69825297080375),(865,16174268468),(866,689131017068421244),(867,131400163344446),(869,2435213424755130548228),(870,21103644531929143198848045331077283846),(871,508963939007627272),(872,13288783967),(874,382843355748802580),(876,80273342496888),(877,999917878424838279),(878,102266460979345),(880,14647012062339038109700),(884,69825297096763),(891,91880170278820815613141001),(897,140203907670214),(903,14610330271413866733609),(905,119688268305299409180672066),(907,68723436593188),(909,382836208453361669),(916,382835107532316694),(917,69827377741886),(918,563009333223923780),(919,69825297276990),(920,33853833920188962826453008),(921,382838957366747161),(922,122058542899342),(923,172881056005563541084852520398541734068228),(924,4649056922774018572332),(925,131401304367238),(926,554003234286264358),(927,8117504230224869556360),(928,144296838723706290810476723457673614475268),(929,123710025072692),(930,34088551882774),(931,84122774044756),(932,12819202210),(933,936832844864536709),(934,4464621033075656753200),(935,15503966343),(936,17114259609),(937,1843353),(938,279808000370424893023302664236),(939,14899667098),(940,30240126828564),(941,17181958320),(942,4464607518426269147177),(943,14942245541958624911366),(944,69825498669118),(945,11811676221),(946,572019281996005438),(947,9445746394416664862917),(948,140753663148201),(949,10939973686),(950,69827377725500),(951,1639371844329447468),(952,34088551882790),(953,8191210130725258280998),(954,8191210130725258305574),(955,62129588469808),(956,17181311037),(957,311992928684886121060193632278),(958,91812912316438),(959,32989040255012),(960,14899970267),(961,69827377856604),(962,62128917299292),(963,69827377856572),(964,1153061151040208950),(965,62128917299232),(966,2576128490155799620174094440783916),(967,62128917282848),(968,508960088904769544),(969,508960088904769561),(970,30240126844950),(971,508933148923707417),(972,17181311138),(973,508960090381033489),(974,851227062508625945),(975,463901000940683289),(976,563017029805252677),(977,277331515939624790701357154348),(978,65965089389670053909351535265074847765),(979,29139474259987),(980,382836208453320729),(981,414377899526103065),(982,544979540074897433),(983,414377898519330841),(984,32989040254996),(985,66528037576771),(986,84122639843448),(987,563009333223923732),(988,68725651431484),(989,563003285440069692),(990,17114562779),(991,382835108740366361),(992,990895282383364229),(993,92368640614409),(994,69825297104947),(995,25691961310803128121204742),(996,126452159684713),(997,12752126013),(998,17614360195764928077432756408097587204),(999,30238717452295),(1000,3910993502292410744876),(1001,1013422079700615318),(1002,72846340839862701626040473),(1003,83571205906453),(1004,21104030009139818081447655068085469228),(1005,936845491127328910),(1006,563000534983155732),(1007,53332622385169),(1008,130300651741244),(1009,131949717823593),(1010,84122572750871),(1011,50583239294981),(1012,8855419053362740609158),(1013,563017031214342189),(1014,8190822787071504285721),(1015,1080977173958058118),(1016,563012082338537504),(1017,563003285440167968),(1018,127008694272207),(1019,1499302),(1020,10335977619),(1021,382835108136296470),(1022,544994385696464934),(1023,508963937195335697),(1024,572024230469492830),(1025,170158797070203461017491916287379673071620),(1026,544961945942655001),(1027,12685000866),(1028,1459212464192790532),(1029,4058752127206894788649),(1030,4464607518428148318249),(1031,29140346839060),(1032,572025875844210733),(1033,132506252140706),(1034,69827377872990),(1035,140753663131810),(1036,1153054010859258063),(1037,140752589643992),(1038,130857386434599),(1039,127004733988935),(1040,118757524684933),(1041,508963937061052424),(1042,17181196433),(1043,19948899517284195091136516),(1044,17114259622),(1045,1080990362929848404),(1046,15089819494550314680345),(1047,572025879736934494),(1048,132506654916774),(1049,468427692124217361),(1050,17180385341),(1051,8191178622027722571921),(1052,3837359663229853573137),(1053,4169432579004164341805),(1054,4686017992406793510960),(1055,140202632265839),(1056,122058073038998),(1057,140749770711190),(1058,9445818456958303600809),(1059,31434100677034289236590628),(1060,118759537975444),(1061,69827377872958),(1062,102266460635152),(1063,262460819745340580137078677510),(1065,508967238012510256),(1066,50583642480660),(1067,34088551653395),(1068,183),(1069,990895283725615249),(1070,572010485097603104),(1071,414377897445457925),(1072,12818825270),(1073,990896932254859409),(1074,999903580948406407),(1075,172884213875458018691234231915361341915180),(1076,14966947960),(1077,262472306053435592238002880532),(1078,1080933736537448515),(1079,792728651904958600),(1080,62129588469840),(1081,22542136057878),(1082,4685981960860727042128),(1083,876604),(1084,3910984495093021786156),(1085,1008926177124515936),(1087,3911124121526621863942),(1088,8389484636),(1090,68725651243067),(1091,10134519928),(1092,69827176046639),(1093,69825296998447),(1094,631406848181408223436445712432),(1095,121504558719084),(1096,68725651152941),(1097,468430992672219143),(1098,9445579739234783174766),(1099,468430992672809039),(1100,14966308988),(1101,14899937303),(1102,96114288681857373186736174),(1103,8523702366),(1104,132503634845858),(1105,141295700902000),(1106,572024229395554336),(1107,22542136057876),(1108,32038674249289998237212676),(1109,122604070346814),(1110,12752183462),(1111,118753631723543),(1112,572024229395554366),(1113,1144011620587798544),(1114,69826370846779),(1115,1085481321462112396),(1116,132506654990481),(1117,122060287524996),(1118,17114734814),(1119,277331515939624790701357154365),(1120,68725651497020),(1121,1085495069048758447),(1122,752158315127275528),(1123,50583642480708),(1124,972889682986696824),(1125,122060287426631),(1126,122408425186410819356295234),(1127,119688342092277903713206338),(1128,14966308948),(1129,876636),(1130,855787295776981137),(1131,2089201),(1132,14899396679),(1133,8190822787070900248584),(1134,819708464737198134),(1135,120409140920460),(1136,792713258406576263),(1137,468427692862636064),(1138,468430992672546863),(1139,1044950026273980580),(1140,161084896190480),(1141,14899667015),(1142,8191282194922742087814),(1143,127556503502957),(1144,122060287697049),(1145,572013781216305199),(1146,122602056810576),(1147,62129319985231),(1148,1153045214430625945),(1149,17114734768),(1150,131952670613609),(1151,756688860038086696),(1152,84122707042437),(1153,314474552821482675711360008213),(1154,33853944816841031409844268),(1155,7010609486869365063777),(1156,262472305979671137239970709570),(1157,10810269458237556883522),(1158,508963937061117969),(1159,52232909922324),(1160,163426221028544491710826299398),(1161,1062977068563013765),(1162,549493036112338997),(1163,67074706038837),(1164,9445818456959444811921),(1165,8120721449),(1166,15436857527),(1170,1085491220154384592),(1171,1153061703681703988),(1172,309519165997544756919495245870),(1173,84122774044796),(1174,572025879736934462),(1175,32040076422541273222185026),(1176,936861434247258248),(1177,1085480221950484616),(1178,144296838723706290810587421937615168020501),(1179,14698610838),(1180,2435240462846508867604),(1182,9445588746429071245332),(1183,463901001746030614),(1184,84122706968597),(1185,8781695141205104771240),(1186,84122639843412),(1187,21104029996757394931255398484823957557),(1188,4686022496006420889679),(1189,2089185),(1191,1085491219885858868),(1192,131956831363177),(1193,68726724976693),(1195,3837138962656239214599),(1196,563017029805056045),(1197,563000534513369133),(1198,69827377356839),(1199,129757941899301),(1200,14899790007),(1202,436871705521192977),(1204,13503521126143398363185),(1205,1153054008510218402),(1206,4464575966839121977352),(1210,549493036716564530),(1211,382835107062530056),(1214,12282282137),(1215,4612122914324513988628),(1216,463904850171043881),(1217,130857454854183),(1218,20771378196846996932004104412875571244),(1221,119860593524788),(1222,2150158270771006118243477641109550),(1223,122106119944511073196294188),(1224,1008890439170834528),(1225,797199263431647311),(1226,222657547345936),(1227,32040076255883895471611920),(1228,17181958332),(1230,17181196337),(1232,8117414163731491078292),(1233,981897982156013608),(1234,95669055668379),(1235,6715299436706505596949),(1236,7231862348606625349765),(1237,563000534983155748),(1238,1008889885857849365),(1239,1080947480969519125),(1240,122060555886739),(1241,1787965337627672585),(1244,15089819494548301324294),(1245,572024230469156911),(1246,8191178623127905386646),(1247,1315084628981489668),(1248,12616982577),(1250,572019281593229374),(1251,58829375463477),(1254,563003285440184340),(1255,84122774044792),(1256,123709890871443),(1257,18777455063624665444250617059949461508),(1258,8191282222413217185912),(1259,13745371906055),(1260,123160201724054),(1261,9408920467961177161878),(1262,797199263834374224),(1263,2535563671855448907461402672087084),(1264,4649056922774018555943),(1265,114905475416096),(1266,130857387475113),(1267,120956212314173),(1268,4575269945379467411493),(1269,468427692258238472),(1270,999893686149136534),(1271,860244157368016937),(1272,837764099563708551),(1273,1080956277666684980),(1274,66498521056200662296199208),(1275,88254721026087579625398276),(1276,8191178622027722571918),(1277,100616857993366),(1278,508960088904769543),(1279,508967237542346793),(1280,562979093835259945),(1281,468400752277372935),(1283,69826370822199),(1284,17593863929873),(1285,4169459613796068098093),(1286,122060489080982),(1287,238718270792957957),(1289,103364026327180),(1290,126451958226996),(1291,1035927977974374454),(1292,1080990362527146036),(1293,1080963974248079414),(1294,131949516365876),(1296,999912929481638033),(1298,32989308690452),(1299,544997684701659216),(1300,238713322386694149),(1301,17046528094),(1303,110621398472192531379150926),(1304,11953958580309893677126),(1305,1315075283132653589),(1306,15089733919008555704326),(1307,1144046255204147305),(1308,1144040757646008425),(1309,1035911485299957784),(1310,38387859393796452441759781),(1311,123160135041179),(1312,65591162482580255528812680),(1314,20771479616315401206964439781539463174),(1315,1010196854899879905402200621122),(1316,262471096758649569834780794900),(1317,8191210149424137453713),(1320,140750240465058),(1321,67705159069679700146913328),(1322,127558852591779),(1325,495453140528062471),(1327,50583239294995),(1328,50583239565331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507515,get4 s2507515 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507515 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ac2d4857b09cd 0x1a7c25388790522 0x1a2212dc8590d26 0x62443c82810216) (w 0x243c171825b031a 0x1a4c34f88c70a16 0xdec1f2842b0862 0x1a7c20042f390b2)) (q (w 0x164a273c42b0d2a 0x59433685770a1a 0xf94218869f04b6 0x1e4c18481b306f6) (w 0x1b41a882310456 0xf9421582f309ce 0x126411741b386f6 0x19941bd81b3045f))) (q (q (w 0x1a8c4f980a70d4e 0x1a9434d869900d6 0xa740b8406b8cf2 0x29e42c869307ca) (w 0x1e8a0d9c48300d5 0x7f41a486950d3e 0x96e284851d0f06 0x32419687d51341)) (q (w 0xb8419b83ad0c56 0x6cc279805504b6 0x1ac32584d30496 0x1e0c24a828b0d32) (w 0x12a434d85090a3a 0x11fc4c184a68367 0x1a8c32a84b31252 0x1e0c42584a90366)))) (q (q (q (w 0x1ac34a85090a3a 0x1a4c34d87610692 0x1a9a0d9c6a710b2 0x1a640d9869b014e) (w 0x6ce1fc8928814f 0x29c34c84330d35 0x96e29f8768814f 0x1aa4269853f124d)) (q (w 0xa52179c06b014e 0x152431842958a7e 0x18c40628120866f 0x1e1435140c581da) (w 0xacc353825b07ca 0x29c354806b0d36 0xb0419b425b8d32 0x10ce3f886a6866f))) (q (q (w 0x65a273c69b0d32 0xf9428c851f143a 0x134c35286990d4e 0x1a6c12d84e7084e) (w 0x96c1fb8336832f 0x80c4d2814a866f 0x1540578095100e 0x1fc0c183930112)) (q (w 0xacc0cb8495066e 0x183c12484e7037a 0x1aa4035864b0f36 0x1a9c1f2862b014e) (w 0x1a8a02ac69b0d32 0x1a8a02ac05505e6 0x1a6c32582950866 0x1a6405386a900d6))))) (q (q (q (q (w 0x65e50e86a4815f 0x6f607b82b306cd 0xacc09080df0189 0x14c12d83f701ee) (w 0x1ac05386a900aa 0xc2407688d880a7 0x65c029805b0102 0x109c02a83f700d6)) (q (w 0xbcc34d825b015e 0xc2a02ac3bf00a7 0x2494029406b80d2 0x240a053c0530816) (w 0x1b842f0811507fa 0xb8417185cd0b32 0x14c21086950d3e 0x1a6442c869300de))) (q (q (w 0xc2c18486a703d6 0x253c30783c300de 0x14c053836b071e 0x21143a140a78d86) (w 0x150c23d86790496 0xf6405386a500a6 0x92c42282231316 0x11ec33c80530a86)) (q (w 0x29e05386a5142a 0x205a057c0e713ad 0x1a9c284851d0516 0x1b0c02985430c96) (w 0x262053c0a707b6 0x14c2a180550816 0xa4204cc0a70c56 0xf2428e85a70502)))) (q (q (q (w 0x15c408a80cd074a 0x1a4c0398067045e 0x19e04c86a310b2 0x102429c82b30d51) (w 0x1aa42a086a900a6 0x7dc1c540a780a6 0xef2062c4dd09c2 0xe943c140ed81c6)) (q (w 0x7b4033811509aa 0x1a8c254850900e6 0x7b605386990132 0x3b40f689e50cf1) (w 0x14a076c4a90d4e 0x3b431541ed8a2a 0x2640cb40ed83da 0x65c20580ec832f))) (q (q (w 0xf242bc40ed80a6 0x4541bf8167019a 0xef40718067022e 0x1cc2848421003a) (w 0x20541fb85150c56 0x65c02980990d46 0x19e05386a701da 0xfdc03382c10779)) (q (w 0x1a9c05380ed102a 0x5c61f0817080cf 0x11fc1ff834b125e 0x1a5434f80670cf2) (w 0x142427585210842 0x2054029884b053a 0x29c04c86a3032e 0x216434980ed0d4e)))))) (q (q (q (q (q (w 0xa740b840678d32 0x3b605388590d26 0x8cc08a80a10225 0x164c2cd85a10ebe) (w 0x115c24c8269032a 0x7ac4a4806d0eba 0x145431580ed125e 0xa6c14e88150d32)) (q (w 0x195450c884b09d6 0x1a5434f80670d3a 0x14c21088590d26 0x142435280990d46) (w 0x48a033c0a70d4e 0x165a02ac05501ee 0x215c4d9810d0502 0x3b402a862a81db))) (q (q (w 0x1354064830900b6 0x199c487850b0932 0x108434a869f125e 0x1a4c25884b300a6) (w 0x1cac04c86a310b2 0xbac05386990ca2 0x223c21c405580ce 0xd62076c36b09aa)) (q (w 0x1a5434f849913be 0x1a8c05384b10966 0xefc31541958132 0x138c0b380ed105a) (w 0x159c2be81f50cfe 0x6543c38667062e 0x108434a869f0816 0x216434984b10966)))) (q (q (q (w 0x194402980990d46 0x19c17580a70d4a 0x154294829b0d32 0x287405388590d26) (w 0x1a6202ac0990d4a 0x1a4c425829d02e2 0x3b602a80a710b2 0x1bda0b8c75300a5)) (q (w 0x16840b8862b00e6 0x1b418484990b26 0x3b449782f71292 0x13ac14d829d102a) (w 0x1a7c28480551096 0x108442c86930d2a 0x26435180a700a6 0x14e0cb806705d6))) (q (q (w 0x1a9a02ac6750755 0x4d446a405380a6 0x6244234067828a 0x29e19a87a08133) (w 0x144412c829b0509 0x201c11c85da81db 0x656157880682e3 0x65e39786570f19)) (q (w 0x1b7412187490e69 0x8be06a897e83db 0x1b343ac810d036d 0x24fc14d80e501ce) (w 0xf62086c18f0ee2 0xccc3c6425b880a 0xa5628488110e56 0x12e40c985af042d))))) (q (q (q (q (w 0x1b820c9c29d041e 0xa34442420f88da 0xa0410689e8842f 0x1f32140c26f04da) (w 0x94c3a2826f041a 0xbce4218a508583 0xcd60ae836502b1 0xcde32189770de1)) (q (w 0xd6621f83d50881 0xcaa1b2c49512bd 0xe6c3d1435986b2 0x7f41d483ad014e) (w 0xe2e28487b70a3a 0x3d415182450589 0x12ec40a40f58556 0x7ec132439387f6))) (q (q (w 0x1db21e4c28f0f0e 0x1f621eac72b0ec6 0x1f4439543d987ce 0xc160688304880b) (w 0x10ce13080cb1221 0x4221fc35b0721 0xd0421f444185ce 0x10fe51f81448683)) (q (w 0x261225dc41d1175 0x10c3e344d58fd6 0x139e129826d04d6 0x99c355828f1005) (w 0x1fa2291c25f09e7 0xfcc4e883f1002a 0x143e287892e8a73 0x9ba2b4c4b11251)))) (q (q (q (w 0x26ea137c2530a46 0x1e942cb4523853a 0x99c3558a010f62 0xcc43aa457184a6) (w 0x268a198c4df09c6 0x100c4d145a18706 0x154c2c289f68bb7 0x183e45e868a8b0b)) (q (w 0x183a315c24f1261 0x3fc2a4460f883a 0x1a0207fc2b3083a 0x1ccc029454987ca) (w 0x8e416246318516 0x2d44c984008c97 0x19c064802b121e 0x1a04318864b067a))) (q (q (w 0x23c32386870cfa 0x17ac15985490856 0x134c47e832d01fe 0x1a44307837b0d1e) (w 0x1e6c30640678d1a 0x183c347854900ce 0x1441de40678d22 0xacc20e810502c2)) (q (w 0x14f2028c69100ce 0x2240f680b106b6 0x191c21a860d012e 0x3fc2f580e30832) (w 0x268c1598367020a 0x12643bd873280cf 0x27343db80530a0a 0x1cec04481450192))))))) (q (q (q (q (q (q (w 0x4140af86310bd6 0x1a041ed80ff01c6 0x1ef41b481370a7a 0x14403384130566) (w 0x1a44307868f0d0e 0x201c47e890680a3 0x191c29e84a9044e 0x3dc0b0860f09a6)) (q (w 0x144314841d0566 0x1dc2028c68d0d22 0x1d444ec40678e72 0x19ec210841d020e) (w 0x452028c69100a2 0xb32047c06901a2 0x14ec25488fd13ba 0x134c20885410566))) (q (q (w 0x1a3434880510d06 0xac4403899882bf 0x57c1b5843d0a72 0x1a0c2a086470822) (w 0x57e269869100a2 0x14434184091179 0x1460af868b0d22 0x1eac0fe80a70f45)) (q (w 0x12cc44584e082bf 0x2b4026813c83db 0x1361b1808b0fb6 0x194433688bf0f05) (w 0xfec1fc850907ca 0x249432485a0827b 0x222427042278a86 0x95421942b18966)))) (q (q (q (w 0xb3628487eb051a 0x218a1adc1fb1079 0x1d2412187db029e 0x29c1ba830a829f) (w 0xeac28287be8487 0x6ea011c0230042 0x17a204c4770462 0x150c11d405f81ce)) (q (w 0x1cac1aa892e8823 0xc2220cc5090a5a 0x452219c2f703d6 0x159407445398dc2) (w 0x61c24284448a77 0x5dc24a84e10612 0x19fc1bf81b905be 0x8c403888230812))) (q (q (w 0x10260d6847509a6 0x12160dc881d0611 0x13522a0c0df1351 0x135628486671292) (w 0x1b322a4c17904c9 0x34450745658536 0x9fc444898c8b43 0x1e1c4a484df09ae)) (q (w 0x142427588151096 0x17ae3c6884a89bf 0x1e1a209c4130a69 0x5e414781b503ee) (w 0xa7442c86bc8a6b 0xe741b784d08c1b 0xeac183830307c2 0x15e40b344d1875a))))) (q (q (q (q (w 0x2134437460f8a9a 0x198a0f2c1e50c3e 0x37418d464982f2 0xce424d464b81be) (w 0x6ce15881b28cab 0xa343c183490856 0x14241bd84750eda 0x84410a87708caf)) (q (w 0x256c28688a88423 0x16c415046638a3a 0x84427045b183c2 0x254a33cc4770456) (w 0x1af232ac1d50caa 0x132c320467f8eb2 0x1a262a282ca8997 0x155a349c0cb0a99))) (q (q (w 0x148402846958082 0x233433587608d33 0x17c42fa87a30aa2 0x126e28b849b0692) (w 0x126a335c2110a59 0x20bc347469b83fa 0x101c1c189248d3b 0x20641c485da8d3f)) (q (w 0x150c1df88f90876 0x26e405f84908bb7 0x19d418b82d30a0e 0xb8c17082f10892) (w 0x1f0c1e1830b0612 0xdac1c4838f1346 0x2fe340867d0d0e 0x1a7c05f840b1249)))) (q (q (q (w 0x205425b85db0c52 0x111c1cb868f0a12 0x2fe346869d0d16 0x1e0c199827f0d35) (w 0x1424395866d07ca 0xcce341868f05a7 0x19f4343869d017e 0x10ea05fc0510d02)) (q (w 0x277c4604397877e 0x1a6e32f84918ace 0x1ba428b88550ad1 0x12cc25884d50d36) (w 0x35440a86650792 0x19f434380530d1e 0x1e1a2b4c6810c52 0x15a434846538ca6))) (q (q (w 0x15a634583610d32 0x19f434382d300a1 0xec405d469b8d02 0xa64254845f08c2) (w 0x10f41c7872b102a 0x102c02885430876 0x134c34d86830446 0x1a142b4847d0d1e)) (q (w 0xccc2ed80bb817e 0x134c340867d0d0e 0x1d4c34140bf80a2 0x2fc34580bb0c5e) (w 0x1dca05dc68f0d02 0x129c2b380ef0a0a 0x694157821f0cf6 0x7f433e8687040a)))))) (q (q (q (q (q (w 0xf943c185090cda 0x2fe0c3868100a2 0x57c34580f50c51 0x19f434380530cae) (w 0x19b414583e50f06 0x1a0434680510a12 0x118405f894282bf 0x3244fa40bf82be)) (q (w 0xb8434583ad0446 0xa743c68929065a 0x2fc254884b140e 0xa2c0fe815f0cf6) (w 0xfe41fd87830cda 0x1a3c1f280510a12 0x2ec1fb867d0d0e 0xdec51340bf8d02))) (q (q (w 0x137c25984d482bf 0xdbc26e41a58ca2 0x10ee1df88f08667 0x10f606a84ef0f5d) (w 0x69421e836509a1 0xd8433286990d22 0x35433e86870d16 0x204c0d2c6810c52)) (q (w 0x2ec1fb86470876 0x117c17580bf0d06 0x1dd21b0c0530d1e 0x19ec0d4821d043e) (w 0x11840c3805306c2 0x70e05d83f70386 0xe6c0d2835107f9 0x1d4c12d8915044e)))) (q (q (q (w 0x165c2c9816b0bc2 0x19ec5038811053a 0x111c05d83f70d0e 0x142402980bf0d06) (w 0x1a3c0e184a91096 0x117445640bf8d02 0x212c14c80bf12c2 0x70c25480bb07ee)) (q (w 0x258205fc0510d1e 0xfdc155827908b6 0x69605f80bb020e 0x199c3c183e50831) (w 0x19f434388790932 0x1a0428489bb0cca 0x19ec12c865304b2 0x2ec4258355034a))) (q (q (w 0x14433285091376 0x1a0405f847d0d16 0x16620e1c6870cfa 0x6642c5816f12ea) (w 0x5be135826d0086 0xd540b782530385 0x1994284884b1376 0x111c05d867d0d0e)) (q (w 0x1a0405f847d0d16 0x5be0d2867b00a2 0x1a3a0e1c0d509cd 0xb8c2c8416f82de) (w 0x1ec43ac86450e6e 0x87e4088253074e 0x87c31480d5015d 0x5ac48a839d0ea6))))) (q (q (q (q (w 0x1a3c26f88110b2e 0x19ec340867d0d0e 0x89e1ce84f0843f 0x119c223821f00a5) (w 0x14a405f847d0d16 0xa6c14e80bb0a4e 0x69433d805102de 0xb842df82be843f)) (q (w 0x24a40fb865b0b26 0xfe41fd815f10a6 0xa6c10f868306f6 0x19ec0b78529053a) (w 0x11f43458051034a 0x111c34680bf08ce 0x2ec340867d0d0e 0x2841788074817f))) (q (q (w 0x1b3c1818111003e 0xb840f3855b075a 0x7dc32d859307c6 0x1a340af88531252) (w 0x1a1c1bd83f907f6 0x12ac23586810cfa 0x7dc2c940758d0a 0xdd42f084e109ba)) (q (w 0x10e20b7c92f07fa 0x1a1c0b741a5877e 0x5be255846b0cfa 0x69431480d500a5) (w 0x2ec48783f706d6 0x1f2c24841a58d02 0x137411481f7083e 0x14b414c81a509c2)))) (q (q (q (w 0x1a1c0b7830f079e 0x1a0c255846b0cfa 0x2fc34280bb00ea 0xe9c06140758d02) (w 0x15bc13480530262 0x7842cb884f0a9a 0x13740fb803f0a5a 0xb8c28184fb0a02)) (q (w 0xdbc03684570612 0xc441a88591112e 0x1a0433e868700ea 0x1a14255846b0176) (w 0x18ec3424075817e 0xa6c48e867a8187 0x1cf2061c3f70186 0xdec098c2b10c9a))) (q (q (w 0x5be34284ab08d6 0x24ba098c4ab0261 0x4c41a68375034a 0x1a14235867d0d0e) (w 0x30c03a816f0d06 0x1a3a03ac0bb017e 0x23ac33d40c39096 0xfdc061829d069e)) (q (w 0x2fc34280bb0972 0xb841b983028187 0x696273867a82df 0xc2c1a882e1125d) (w 0x268c3e183c30612 0x24941b58389071e 0x19f434386290d3e 0x1a3423780bb07ee)))))))) (q (q (q (q (q (q (q (w 0x2fc34280750d16 0xfdc1cb84210d02 0x263c06c41f78176 0xe7400f81110aa6) (w 0xdcc2eb81e70616 0x7f443f87a305c2 0x19b409e878305e2 0x11bc1fc83fb07ca)) (q (w 0x150c0fb40d98a12 0x30c34780d90d06 0x1d4345868d08de 0x2ec340867d0d0e) (w 0x1e5203ac0bf0d0a 0x81c39e40bb808a 0x1d402840bf9112 0x30e01d887e80eb))) (q (q (w 0x242a0fbc1010779 0xa40be839b05c2 0x3543d783a9075a 0x1a1c10fc053040f) (w 0x142428e81fd0cfa 0x14403a83db0f06 0x1fd434242598d02 0x21fc1d3859711e6)) (q (w 0x1d41ed867d0d0e 0x1d1212dc34b0d02 0x1f4a135c7710086 0x9ac14c851501ee) (w 0x19ec029828d04b6 0xefc36d88ff1092 0x7f420382590c52 0x144284851d0f06)))) (q (q (q (w 0xfc434789a30696 0x96603a83db07e6 0x283414c82ab0349 0xb8407b83f5075a) (w 0xb4c24d83f7065a 0x1e0c32b81fd051a 0x19f434380510eda 0x1a3403a868107b6)) (q (w 0x69631482590d06 0x96e0198343087d 0x87a0d2c1a500a5 0x1db43c181fd0692) (w 0x1a041ed867d0d0e 0x69412c868300ea 0x35c2e3405180a2 0x1b3c15f839d0082))) (q (q (w 0xb84077816f075a 0xe9c43f407586f6 0x146028868e81df 0x280a0b7c37b0381) (w 0xa7433541a588f6 0xc8c18e83948383 0x9663178632843f 0xc2c181801f0d29)) (q (w 0xd861f287b6863b 0x39e07280e70a8d 0x1e544bb803f0bf9 0x27dc2bf858901ce) (w 0xa74408840c807f 0xe5e46e86ae871f 0xfa0a6c25b0299 0x1b1c27a403f84a6))))) (q (q (q (q (w 0x73e0e7805084b7 0x13221e7c01b0cc1 0xdec35c43f186f6 0x214a1fac12101fa) (w 0x103637886eb1056 0x107e0f384010859 0x23e203dc07b00a1 0x22d21f9c3f30712)) (q (w 0x105443d443b84fe 0x914101443f8836 0x14fc15382ca848b 0x11761aa855c88b7) (w 0x21d224cc60d1375 0x9405c449b892e 0x11ac23a87068173 0xed422c853c88d7))) (q (q (w 0xfdc35f8861088a 0xeb4215865705be 0x1edc3d7849502ee 0xdec355805301aa) (w 0x1fea22cc3970d5e 0x23dc103887f1126 0x1ebc15685c303f2 0x132623a86ab01aa)) (q (w 0x21fc4d988930229 0x23dc1ce82e10b9a 0x170c1d483ad121e 0x132402944d188ea) (w 0x116435e44c98d6a 0xe5c35784c90d66 0x1aec21081090782 0x139c135887e88b3)))) (q (q (q (w 0x100c203832a8993 0x1b541a189e68657 0xcc17480d501c2 0xb7c08480530bda) (w 0x20c419d876685d3 0x189c1e783bf0a86 0xb6c0ba84d905d2 0xb6e33982da85d3)) (q (w 0xa2c06480330299 0xf9419dc7bb075a 0x184c16f85ed05b6 0xc0421742db85d2) (w 0xd0e07b859e85d3 0x18aa201c40b087d 0x1f42a04407871a 0x13562448904887f))) (q (q (w 0x2fa273c4890f45 0xad413d40bf8416 0x9ee1f283808417 0x8a112c09b0449) (w 0x24312402381a6 0xad606a87c681a7 0x1420cbc2d7032d 0x904028423f847e)) (q (w 0x8de11b80508483 0x142124c24900a1 0x120c028424b8496 0xe0623f805085af) (w 0x14223fc48100a1 0x6fc028424d849a 0x20e0418050837f 0x142040c08100a1)))))) (q (q (q (q (q (w 0x1e4028407f80fe 0x66e0cd805080f3 0x1420cec19d00a1 0x68402841a38346) (w 0x6060c080508343 0x1420c1c18300a1 0x67c02841c5838a 0x7260e48050833f)) (q (w 0x1420e3c1c700a1 0x72c02841cd839a 0x6a60d681a880a3 0x21a0d5c1ad0355) (w 0xb4c2014087835a 0x17cc20b81ad87ee 0x4ac16885e90cba 0x72e2f783210636))) (q (q (w 0x17cc16980db01b1 0x17a428a834310f6 0xb742f7812b05a2 0xc8619083270636) (w 0x136419084110781 0x14c30185ed0db2 0x11f430282d70396 0x17ca0e5c4d90bda)) (q (w 0x72c4b0841d035a 0xb7409582d10bd2 0x72e2f685ef0636 0xc9e14786490f0d) (w 0x17b4399810d00cd 0x25b40f985af00a6 0xb442f4818f0f3e 0x102c1e0406780e6)))) (q (q (q (w 0x180c08389610772 0x19e16e860700ce 0x17a44b081ad0bd9 0xc6c2f7812b05a2) (w 0x4ae16e83430be6 0x4ac301832100a5 0x6a2033c0670bda 0x17cc2548221099e)) (q (w 0x1364381846308be 0x4ae0e582dd0bde 0x19e09580670c09 0x1e0c145845b0be5) (w 0x26ac14580488257 0x92c2f781770302 0x4ac28f41a989b2 0x6a422284950942))) (q (q (w 0x14c26c83e50496 0x72c2f685ef05b6 0x12843a4896a8257 0xa2c0bb84450a86) (w 0x94c06a82610eb2 0x258430386030bda 0x4ac30984030a2a 0x136416d806700a6)) (q (w 0x19e0e5831b05ba 0x17b4071808f007d 0x11bc23d8053077a 0x14544b086070c06) (w 0xb7416886130806 0x19c23d812b0636 0x92c0e640678db2 0x6a60d084628257))))) (q (q (q (q (w 0x6b625c88e50a59 0x54c23e88ef0f05 0x19c0b9801b079e 0x42416d84d907ca) (w 0xd6200dc5ed0bde 0x1114230849f09ca 0xf3c23e82230a86 0x19c1df817302ea)) (q (w 0xb6c26c801b0c26 0x14fc164401b8212 0x4344c085f30532 0xb4436c8471013a) (w 0x6c30384d90bd2 0x2720e5c28b00ce 0x19c0e5826104a6 0x72e00d860701aa))) (q (q (w 0x54c0f9c7e10889 0x17bc033847d02e6 0x88630282db09b2 0x2744a3834d0f59) (w 0x12542548783102a 0x2954222846105d6 0x8840b9817502a6 0x181436c806708fa)) (q (w 0x13642f482d10396 0x17bc00d860705b6 0xcac48c8084813b 0x92c30980510a86) (w 0x3543db83db07ca 0x111424a849f02ea 0xb5c16d806702e6 0x6c30384d9013a)))) (q (q (q (w 0x66c40340518bde 0xaac3b58279058a 0x17b2042c267020e 0x1de4399409d80a2) (w 0x5ce04e805282a7 0x34408a802104c5 0xb40f1817282eb 0x72e12480848337)) (q (w 0x154a110c0e70501 0xd1a168c75f14be 0xb6e218842f07f6 0xfec21182b10acd) (w 0x276a16ec50907ce 0x20a218dc0f7083a 0x92405a43218342 0xcce25683328657))) (q (q (w 0x17342de836f1461 0x1a403089b30aae 0xd3601580868687 0xa521acc40b13d9) (w 0x28cc13043b987be 0x164c14682550e2e 0x60c0e443cf8b02 0x3e406e81728823)) (q (w 0x3e607e88491042 0x452081c19f0205 0xc6a020c041008a 0xd8c0b0404593de) (w 0x277a20bc3bb033f 0x8740d5445b896e 0x87608081e304ea 0x4cc09a89f10db1))))))) (q (q (q (q (q (q (w 0x173213ac15d02c2 0x11fc0e644818666 0x9c3ac44838342 0xa3451240278052) (w 0x133e125875a895b 0x209a26cc07911c1 0x121c0e344e585c6 0x11fc0ce84c2890f)) (q (w 0x6400a809c8987 0x440b944ef8022 0xe0c008c019002a 0x206c1f98010802b) (w 0x130c16340199032 0xd0405643838496 0x13343a682290166 0x20404e43418952))) (q (q (w 0x1164316407b80f6 0x276a040c6b10d72 0xeda15dc41d0576 0xe9418e43f3883a) (w 0x7d441d4459819e 0x13c614c81c2899b 0x841cd816f0615 0x9c3ac83ad0756)) (q (w 0x5be13386ab01ae 0x13d64fb82210afd 0xeec4ed804d054d 0x42153c41d09f2) (w 0xcea1b3c36706d2 0x5a216fc3e505be 0x232c4f54169878e 0x10d403783f701c6)))) (q (q (q (w 0x13ec02b433b8fbe 0xd841b283ac80af 0x145c2e143658f5e 0xcc2199c8f70666) (w 0xccc322887f0cce 0xda613386ab015e 0x5ca1e3c0970021 0x3e00b800f0026)) (q (w 0x33c1d38a450901 0x4e129822d0f62 0x94c00980570cd9 0xb14114888c8027) (w 0x15e159831a802f 0x8b602b88590101 0x22641dd82b3033d 0xc9414080e30a42))) (q (q (w 0x94c39987a912a2 0x8b432086fd00a6 0x12ba0cfc0570782 0xd842e1890f0666) (w 0xc6e1f282670d56 0x34c39c821114b5 0x33c06b81c30582 0x1994009828d0636)) (q (w 0xc94355863d04b2 0x94c13383e512b6 0xdb444b842a8027 0x35410382598b86) (w 0xc941f2895b0026 0x4e12982670d56 0x21fc1b485af13bd 0x12b40578333051e))))) (q (q (q (q (w 0x1be431a89ad0e66 0x99c35580130dea 0x84a009c52100a6 0x1e6c30c82490c62) (w 0x1bcc382863707ca 0x15c0cf822d0026 0x14fc267401392a2 0x13d2009c013033f)) (q (w 0x1ccc12982670d56 0x5be0b782138f52 0x4a032c0651045 0x20fc42940139296) (w 0x1d62160c2c50452 0x9c3678021003e 0x5c403f809c803f 0x292c0a0813f09b2))) (q (q (w 0x14f2010c249058a 0x41404e807f0682 0x234415980ff054e 0x18cc19d86150492) (w 0x1bac1bd80570782 0x1b9423786e30a42 0x252c029819f0026 0x1aac10781128027)) (q (w 0x145c198409d84ce 0x1ee44e6413f87c2 0x3c400d414187ca 0x1af41cb8364841f) (w 0x5dc334877e854f 0x924162431b839e 0x23415983668663 0x12b414788a88683)))) (q (q (q (w 0xe421b2c7b10eb2 0x2d41ae8203067e 0x7425d433f8116 0x6844be4369807e) (w 0x4c19086bc886b 0xebc1d981268903 0x201c16281bf0a7a 0x676230845f033a)) (q (w 0x6742638807002d 0x2041bd83810566 0x4c00786b91436 0x4c190848107ca) (w 0x5c19086b0802f 0xdec4e940178026 0x6fe13386ab003e 0x1ea190c3810025))) (q (q (w 0xb0e161831b01fe 0x1ab416182b30581 0x5c23a8321083a 0x84c32042c38e3e) (w 0x5c23a801f064a 0x2232161c71f0586 0x1dfc0e186630412 0x94c160828b0282)) (q (w 0x18bc1fb801f11a6 0x5061f2847506f6 0x9ac15a8a5f037d 0x5020dfc4750ee2) (w 0x4c22381bf0532 0x3dc15b414187ca 0xb2411f853303de 0x6742638807058a)))))) (q (q (q (q (q (w 0xfa0dfc3810566 0x18f44d787bf10be 0x1aac1298447037e 0x3c0a083e504ce) (w 0x50616180170026 0xb14198822914a5 0x67425484c7100e 0x67623a82b30702)) (q (w 0x6741e083690c69 0x99c35581410df2 0x4c223800f002e 0x50623a863c802f) (w 0x14fc20984c50021 0x3541b0419d897e 0x11fc27b819c837f 0x5c125853f097e))) (q (q (w 0x1f8c0b740178026 0x5be320871f0e2a 0x2d200bc94b002d 0x14a0cec08b0482) (w 0x41402c4017802e 0x16617c81a300f2 0x16e42e082e5057d 0x4ec09040798b9a)) (q (w 0x3fc160815d00f6 0x148446882b301ee 0x1e61bd8078820b 0x1bac23a81050dc5) (w 0x25143f24105802e 0x9060c381a30f2a 0xd409a833f03dd 0xcf440381490296)))) (q (q (q (w 0x2d40568391012a 0x12ec044807f06ba 0xcec30a824900b2 0x18cc009800f0782) (w 0x11d400b86e3020a 0x252c0cf80170dd6 0x6440d2401380a6 0x41617889fc802f)) (q (w 0x67e1fb862f1131 0x2041e0810707e5 0xaee08382ba8583 0x114290819f13b1) (w 0x8b4009893f01c6 0x166c25a89fe808b 0x125c16886750452 0x12b402f89cd058a))) (q (q (w 0x35431881bf0b42 0x280415980570c6e 0x114380870907ca 0x8b4129801303a6) (w 0x41400f80d2808b 0x1b2a02fc477127e 0x1fec2e1817b1126 0x15c31e89af0f5e)) (q (w 0x1c7c1f28a610da6 0x114009870508e2 0x107402b89d8820b 0x1c14082893f01c6) (w 0x1e5a022c013008a 0x18d439987390456 0x260437e8a0100ae 0xaec3588253031e))))) (q (q (q (q (w 0x11437a86f30df2 0x1164a580130a42 0x7bc0b98185087d 0xadc0b080950126) (w 0x184443080ff01ee 0x3c29082df0812 0x41600986bd0d62 0x1af408283f70c5d)) (q (w 0xbbc18441058d62 0x4120cfc36f00c6 0x201c52041058ea2 0x1b1436e80950246) (w 0x32420486210682 0x3dc009800f0f62 0x207c3c8412381fe 0x1d640d781b113fe))) (q (q (w 0x1dc413582b5030e 0xaee2668738845b 0x8b415d82b70245 0x3dc0b0837b0cf2) (w 0x11429087150566 0x116082801308ee 0x48e146850d0cd9 0x16c4069822b12ad)) (q (w 0x48c30d87710f2a 0x28041f2888114c2 0x11dc0e98521008a 0x41438d82530212) (w 0x85c2cb40458026 0x4160e98a610a9a 0xb9c03e81851351 0x24c0f7899100a2)))) (q (q (q (w 0xd9c2048617012a 0x3dc15b816101fe 0x4c00780450566 0x1461608045883a) (w 0x38c15982b711a9 0x2594140828b0c42 0x226438a867f0e66 0x3c29086410fae)) (q (w 0x114028826704a6 0x8ac4ff422d8026 0x1dc42d882110577 0x28044408a610c36) (w 0x148411683e50246 0x14438d825303a6 0x394279422d8026 0x8a4160c7fb0f2e))) (q (q (w 0xa2c37e82b3058a 0x8b437a86350e66 0x4c02280510e36 0x692028c71f008b) (w 0x1e542d880d30412 0x48c4ad861b0ee2 0x1d4435c82530e36 0x4c290810914c2)) (q (w 0x1441f2870d0da6 0x226a028c0450df2 0x6961e087fb083a 0x4c02280510c7a) (w 0x1b8438740459296 0x99c35587fb0582 0x116022805280a3 0xcfa116c063036d))))))))) (q (q (q (q (q (q (q (q (w 0x7bc00d818500fa 0xadc07f88070dba 0xacc0b08093012a 0x102430a807d81ee) (w 0x1bac29088d1001e 0xed2049c013008a 0x23441e0879305d6 0x1bac37180930c66)) (q (w 0x252c29080450026 0x1d1c432801a8027 0x11602781aa8037 0x147a009c8d70025) (w 0x24e1f287bb0ede 0x1c6c01e807301a5 0x11ec0dc403d94c2 0x280430d8795007a))) (q (q (w 0x1c6c129812314c2 0xf9446982670d56 0x161c0638098807b 0x14342f885f70aa2) (w 0x147404987b909fe 0xa42049c3e511a6 0x6d40bf85830b4e 0x9fc1f288d313c2)) (q (w 0xaa41d640938126 0xf40494099816e 0x10c2049c3e50132 0x2de180807102ca) (w 0xa842d9857b05a2 0x7ec0da81bb031a 0x99c35587bb0a3e 0x7440ea83e50132)))) (q (q (q (w 0x3342bd80b6818f 0x63415084930b66 0x6d40dd83610e5a 0x1aac06381f903fa) (w 0x7541f2809904ce 0x11ec01e809303a2 0x146c1f484d4807b 0x298430d40938a3a)) (q (w 0x99c35587710246 0x280204cc3e511a6 0x8242d840b784a6 0x234c38d81230132) (w 0x165a063c3e51122 0x5440a240cd8a72 0x546007881281a7 0x1e520bfc1631411))) (q (q (w 0xf6c3c041858dc2 0xdec3c5843107ee 0x267420641ab8e3e 0x15141bd843107ca) (w 0x139a0e8c00f0842 0xd240fec78312b2 0x1bac39083e50a12 0x4c0d5866f03a2)) (q (w 0x53c47641ab8786 0x3dc09b874f141a 0x1e2c21883f707b6 0x1c7c007832306f6) (w 0x25140a342098356 0xf9407b81370e9e 0x1e2c21883f707b6 0xfc20a3c00f06f6))))) (q (q (q (q (w 0x1bac1f28431104a 0x6ac1048545028e 0x51e00784210026 0x10c40d5c3e50c81) (w 0x18cc31e837b0413 0x10841918391028e 0x37c2f941478012 0xbac0fb427f81ba)) (q (w 0x7de02d807b0612 0x804152813902b5 0x37c03382250136 0x3dc4d8807b0a4a) (w 0x10c41ed83f70842 0x4c3c5837b0273 0xfdc32c4201801e 0x80417a878b0523))) (q (q (w 0x80410486328403 0x4c09c420186f6 0x6743a44139801e 0xdac1f880831442) (w 0x3c1fb80f70272 0x25c3a580668273 0x4c20d89b1044a 0xf6c1b583f1001e)) (q (w 0x4e609c842d085e 0x1d643d882e3137d 0x6762188459057e 0x1c7a104c2f50521) (w 0x10d435c8209052a 0x1c34390885d0272 0x4c10086eb0c7a 0x51c008834b0012)))) (q (q (q (w 0x51e3f987268273 0x4c39086f106f6 0x26cc0be87a68403 0x233c2c38023099a) (w 0xde416d81191272 0x1e2c3d9837b01aa 0x236c03082cc8413 0x1bbc28487eb05ba)) (q (w 0xf141fb87b306f6 0x896104878f0f16 0x75c2d1833b0465 0x20ac05f815f04a2) (w 0xdec009840d0dca 0x1e2c1fd878f0f66 0xc94112415f8412 0x1e9a0ebc1390402))) (q (q (w 0x233c2c189b3137e 0xc0402a42258046 0x89402ac42f06da 0x46449c802300c2) (w 0x1b4c4d781e70047 0x42410081d70dd6 0x1afa09cc139064a 0x161c0be8759010a)) (q (w 0x1374128849d0bee 0xd5411482e3074a 0xcb4200806d11c6 0x10c41f283dd0e32) (w 0x1bc43c5801306f6 0x75e00481390026 0x1acc100c2ab0205 0x5f2119c37b063e)))))) (q (q (q (q (q (w 0x7c3d88759099a 0xcb4292864b0466 0x3c4d8807b06f6 0x155c01d864a8467) (w 0x196c02582570242 0x111c15f82e30742 0x3dc4d8807b0466 0x160c46683db07ee)) (q (w 0x11641f288cf0b82 0xfe418b837b0862 0x243c583fb065a 0x10c41f28641001e) (w 0x4e40eb832506f6 0x3243d886ae8097 0xa340e88121086a 0x14243f582dd00f6))) (q (q (w 0x18cc1f780f71362 0xc942ca85dd0096 0xfdc1fd83f907b6 0xdec0eb878b0862) (w 0x2409c832d0026 0x74622582268097 0x10ec0748511094e 0x1ec414081f90526)) (q (w 0x80435c82530eb2 0x18f4292864b0076 0x16a400987210e1a 0x10d435c41d7801e) (w 0x1ec0eb8705033a 0xf6c1f284591362 0x23341fb863d0862 0x158c42e83fb062e)))) (q (q (q (w 0x2446785c10b06 0xcb400987210e1a 0x20c046832a833b 0x18f40ce836b07e2) (w 0x10b41f2871e833b 0x4e402586eb033a 0x4c0a386f08097 0x7403c419d86f6)) (q (w 0x8241fd84471176 0xfdc1e2819d02be 0xcb43d9878b0f1e 0x108408483c10272) (w 0x1e6007804b064a 0x1b4c39089af0045 0x42419280790dd6 0x4e419680130096))) (q (q (w 0x12e00981468047 0x107c04b83c30021 0x20c12689330166 0xdf41b684230c46) (w 0x4c38c804b06d6 0xdb413d87268097 0x12c217842d06fa 0x4c38c86f10c86)) (q (w 0x12e004802309a6 0x7fc13581d10331 0x76428884a7140e 0x1ec40fc82930f1a) (w 0x1e600482530eb2 0x4e612580850d79 0x16a422c815f80f2 0x233418b85630b1a))))) (q (q (q (q (w 0x79c42e8009119e 0x1c5421883e507f6 0x4820ccc43107ca 0xfec0af419d81fa) (w 0x16a4467858d0ac6 0x13f40fe8009119a 0xfec00484d30752 0x4cc05588ec82bf)) (q (w 0x20c03d80f71362 0xec0af80c90a4a 0x2421088cf01de 0xfec1fb81e710ba) (w 0x108c46981990846 0xf9403c40ab8332 0x2418b843108b2 0x190203cc1e710ba))) (q (q (w 0x1e421184c9071e 0x16a412580850c5a 0x233c46685630b1a 0x8c1fd80ab0c72) (w 0x1e602581e70012 0x2ae3ac89e90f61 0x13c15c84870d79 0x3740a180670662)) (q (w 0x22c49581210192 0x20c13b80b30112 0x13e007824b0c42 0x9ec320842f06d6) (w 0x10bc216837d06da 0x134c00980791456 0x2ca03cc0090046 0xa3407640b3878e)))) (q (q (q (w 0x15cc2b38745017a 0x204418b81c10f1a 0x1bbc357866f0a12 0xfec1fc824b010a) (w 0x48205ec6e70012 0xa6407b83310286 0x93405a86ef0e56 0xdac1be86150106)) (q (w 0x1e431980bd085e 0x51a025c0230096 0x1004174407986da 0x292433a83dd0756) (w 0x74c009871900f2 0x18403481e701aa 0xc4c01f81da80f3 0xeec49c82eb044a))) (q (q (w 0x38c0f381d307ee 0x35408c80690e52 0x2f45158054817b 0x464034806100f2) (w 0x15600980d503ce 0x1f3c23686930139 0x233c12580850d5e 0x1bc436086e70cde)) (q (w 0x2ca03cc0550026 0x1e437740b39266 0x108408483c100aa 0x1bba03cc0230096) (w 0x93404286af0772 0x1f7c216836d0c2a 0x1b9c3608079085e 0x4241e080550de2))))))) (q (q (q (q (q (q (w 0x8c21080130096 0xfec28481fc8047 0x80413f404b87f2 0x9fa02ac1f7033a) (w 0x149403cc0c90186 0xa640ae813300f6 0x3dc02a86bf0992 0x4c32183f70e32)) (q (w 0x8a42a2879880ab 0x1084390805500da 0x3c21384250026 0x1e638c8078817b) (w 0x14940bb80c90a9d 0xc2416b805b039e 0x2f4125805506a2 0x4c3218425084e))) (q (q (w 0x2cc1c3801080ab 0x144a05ec24d1266 0x1c841bd842b0026 0x2242e941438026) (w 0x1e404182770242 0xdac1be836d0c46 0x50c39383e50856 0x156009864300aa)) (q (w 0x37c43f803b00cd 0x19e00780c901ba 0x23720a1c13300f5 0xa4a0a3c0f70ab2) (w 0x11643d8875903f2 0xe94367415f8b56 0x138406280ab0142 0x10a44e284b1053a)))) (q (q (q (w 0x66621286b707ca 0x67614e82110a61 0x66438f41d18156 0x51c35b815f068e) (w 0x28ac1f284290012 0x8c02a8013084a 0x51c1f28138828f 0x2c29d8794828f)) (q (w 0xc0c17682ef0b1e 0x2ac06780d7074a 0x1adc0af8347033a 0x10941f28a2b028e) (w 0x15400480130852 0x16c194400b8046 0xfdc213852501ee 0xfc404183f481af))) (q (q (w 0x92c1ea804e828f 0x10ac1b5837d028e 0xd240ed806701ae 0xb8436740d780aa) (w 0x1384062878d0142 0x28614d829d04a2 0x3dc292814302b9 0x19c1fb84c90532)) (q (w 0x22410741438692 0x92405a812101e6 0x10ac1b583f10106 0xd2403380d70286) (w 0xe8c2f2406780aa 0x1418e8a5b05c2 0x171415f400584a6 0x12c1c780d905c2))))) (q (q (q (q (w 0x13a025c29d0692 0x13240b2857b071e 0x50c215836b06fa 0x35c02a834900ce) (w 0x2e011800b11a6 0x13e11f81070545 0x19e31682ab058a 0x35e145876d0c81)) (q (w 0xfe426485290141 0xd24004837b0856 0x132402586408143 0xd2431c8009084e) (w 0x166409683d28097 0xdcc0b285770ad6 0x12c21586b706fa 0xd2406b80670142))) (q (q (w 0x2c31c81ab14c2 0x2e004802300aa 0x15841d680270a95 0x2413581ff0386) (w 0x1afa025ca6104a6 0x197a02ac6230396 0x1f1413040678dd2 0x16d42b3829f099a)) (q (w 0xf740e980d5068e 0x12c40f6806707c6 0x19e03381ed018a 0x1ebc15681f9040d) (w 0x72c04040a18692 0xf9403381390c3a 0x4242108429084a 0x2c0b1805503b6)))) (q (q (q (w 0x15405080130046 0x8c0b1801303b6 0x15600581d301aa 0x43c18582e30425) (w 0x94c21483e50502 0xeb2033c7a90e66 0x2060e98a6109ca 0x2042128a2b00cd)) (q (w 0x1ccc3d480af03f2 0x354011801300aa 0x1adc0e8400b8016 0x4aa02ac42507ca) (w 0x1bac02d847f0482 0x19c425883090dca 0xa540f58811102a 0x1adc37783e707be))) (q (q (w 0x1b043738429084a 0x73a033c0130de2 0x16c16b80490302 0x29c375830b0496) (w 0x70414585671252 0x1db43c182171022 0x109c1fc86ef0a12 0x3c1a486c10dce)) (q (w 0x15dc1e185988143 0x5943758083017a 0xdf41bd83730c2a 0x19c1a480a10856) (w 0x8c31982870d5e 0x2c37886c10dce 0x1842fe40678026 0x162c01383090dc2)))))) (q (q (q (q (q (w 0x164c2cb82bd06a6 0x204440a83d9052a 0x674377850907be 0x1b9c21484250d6e) (w 0x94c00986f10d82 0x185412480850d5e 0x4441b2408382c6 0x159c053830b00d2)) (q (w 0x142410b88110382 0x1b9c21383f90dde 0x92404286af0d82 0x20c1a481630c2a) (w 0x1bba050c0130de2 0x92404180a107aa 0x1bc403381630c2a 0x2e01180130016))) (q (q (w 0x60412280330889 0x201c02480238942 0x20e12580678986 0x3c2338a1b142e) (w 0x722050c00b050e 0x68424180bd8336 0x50451d81030496 0x119c050862d0556)) (q (w 0x119c15340a18016 0x28605080d50016 0x92c09581a70179 0x3160d087f6817b) (w 0x92c04240d792a2 0x2c05080d701b3 0xb1414c804a8143 0x92c1f284c3100e)))) (q (q (q (w 0x4c51c8a370e4e 0x20d402540d7801e 0x1f8c2a283e50eda 0x12a088c4210026) (w 0x1f241f2876d0ec6 0x119c033404b8496 0x444025800f0496 0x12e050800b01ae)) (q (w 0x35405785130101 0x1ccc12987bf03f2 0x1adc0e085a480cf 0x10941f284fd1456) (w 0x9c23683ad0756 0x94c3df81f901aa 0x11bc01f40d78e66 0x19c06b82670d56))) (q (q (w 0x28400580130096 0x1b9404186ea8097 0x12c23a846f001e 0x1882005c00b08ce) (w 0x151438f84090cee 0x2c00984210d7a 0x6cc317404b801e 0x1ae2033c50906f6)) (q (w 0x1e0c1a480670d42 0xf943b6828b0246 0x12e02580838a8a 0xbca050c43b0b49) (w 0x10842a2810710c2 0x35e00780130d7e 0x12a088c57d062d 0x2c48d84210026))))) (q (q (q (q (w 0x1084041404b81ae 0x91c20d89f88107 0x3c0838387012e 0x10ac17586d0812f) (w 0x3f4038837d13d6 0x17ca06bc0130d7e 0x96403c412b843a 0x240409580f30192)) (q (w 0x3f438580d70c46 0x1e61f280130d7e 0x4840f1805b1189 0x69c0bb827f0be6) (w 0x11f42508913088a 0x228c16f807913f6 0x134c21080fd0f12 0x4c005804b0d7e))) (q (q (w 0x11f41af4079801e 0x10f42608177088a 0x2341c682df037e 0x24dc0088727093e) (w 0x41c31188b3012e 0x190c1e080d512ca 0x108400986bf00f2 0x1e602584d30016)) (q (w 0xfdc09e80f711b1 0x2c48d86bd05a6 0x1e402584d303b6 0xe5c1a4838a812f) (w 0x246c04b89a70d7a 0x12c26981db0016 0x13ec406404b80f2 0x1e622184b705da)))) (q (q (q (w 0x25e0318191036d 0x3d2025c8590095 0xd4c0ee40d7900e 0x6bc3c889ff09c6) (w 0x2ac26684a70362 0xdec33c87b10eb2 0x9ac33a85e481fb 0x144414d88a51302)) (q (w 0x1c6c12980ab00aa 0x36c1f183dd07ca 0x155c0c6822c80ab 0xf743c6834702f2) (w 0xe9c2bc412b87c6 0x238c185816500c6 0xe94419812b06da 0x15406a80cf0386))) (q (q (w 0xf9439387150e36 0x12c005891b0026 0x243c17080fc80ab 0x3f61bd842b075a) (w 0x262095c0130e4d 0x4ac10b80b70b62 0x1c6c390837b0cf2 0x262096c0130e32)) (q (w 0x1c9c05b80c7007a 0x1c6c009812d09a6 0x196c02f8074807b 0x3f406a81c30a52) (w 0x10ac1fc834914c2 0x85c033405f86f6 0x17e1a4805f0f06 0x2ac43f818d094d)))))))) (q (q (q (q (q (q (w 0x1418b40678f62 0x10ac1fc85290a4e 0x17c38f40058692 0x1d648d803d064a) (w 0x4f408284f30175 0x2663b6881105a6 0x1c6c192805f00ea 0x246c01e80db14c2)) (q (w 0xdf4170800480bf 0x1b1405940059066 0x2ca03ac1370266 0x10544038145014a) (w 0x1d40ac815d012a 0x1d6007824f01ee 0x10ac00883f71419 0x1d41b58387071a))) (q (q (w 0x143eb862101ee 0x19c06481c30532 0xf406d834914c2 0x36c530871b0132) (w 0x17c46984d3007a 0x12c005891b00aa 0xf625982ba800b 0x151408382ab05e5)) (q (w 0x1435780130842 0x7ac518404b801e 0x166c2b385bb06da 0x6a02ac4ad0792) (w 0x185431989b10f82 0x14ac038807307ee 0x222410a88070372 0xa6402a8205041a)))) (q (q (q (w 0x6e00785090dce 0x229c10280d70c65 0x1cac45884250ace 0x1b9c1e484ad0036) (w 0xf9c28483db0d5e 0xaf200dc00f07be 0x5ec27385bb05ca 0x254c32a87170bea)) (q (w 0xf7c1f3850903aa 0x14d40c387f680ab 0x139c12e851a80bf 0xe4c1068889036a) (w 0x2c48d805f0fa2 0x1bc428486af0dce 0xb92033c013000a 0x19c44b482bf0552))) (q (q (w 0x17c2ff85b90b82 0x22c421188cd119e 0x154033872b1096 0x14241f383df0036) (w 0x246c02584d30dde 0x4c37886e70016 0x3aa00dc0050d5e 0x4cc36c404b9126)) (q (w 0x19e036892e80bf 0x9e4420804502c1 0xaac03ac107008b 0x210411f89bc8133) (w 0x159a052c107010a 0x2ce3d884ad051e 0xc1205dc28f0a91 0xb92063c2ed05e2))))) (q (q (q (q (w 0x209430f40298052 0x3f6007823a81af 0x98a096c29710b5 0x4e6172802901a2) (w 0x1bec39183e50dd9 0x16c2038600827b 0xc63ce80308287 0x12ac26e85170e65)) (q (w 0x566391871d028f 0x1c4c23186e10ef9 0x57e129834b05ea 0xa34147886709b9) (w 0x111424a851b0a46 0x57c01881370882 0x60c0ac87070702 0x1b5c38883db003a))) (q (q (w 0x1bb4391871d0a12 0xd8c1de41598e4a 0xbd41de415b82b6 0xd6409688ec8303) (w 0xbe436c8133025b 0xe040c0c18107fe 0x56444381470e0e 0x1bb438e872307b6)) (q (w 0x17a0a3c00f0e4a 0x38c370815d003a 0x59c383811300b2 0x24bc0a7857d105e) (w 0xdbc30f8713062e 0xf6c0a3836b06fe 0x1c7436b87110842 0x1bb41f483e101aa)))) (q (q (q (w 0x16600787230e4a 0x3c02c80a50d75 0xe5422088e680b3 0x5c40a5405f843e) (w 0xe14044807f026e 0x17e007818300be 0x7bc14582370589 0x1254252851b0e92)) (q (w 0x4dc3f784410152 0x4b4007800d026a 0xffc02f84390762 0x142436b871102be) (w 0x119c39286ed0e46 0x16438e83db08d6 0x17e007801d001a 0x1aec02f88870301))) (q (q (w 0x1c741ed846b018a 0x4f431f805908ce 0x86c2084059801e 0x78c23082f502e6) (w 0x17e0d081a9034e 0x16609e840b00b1 0x17a035c2e300d5 0x252c02c405f8702)) (q (w 0x1b8449f4059827a 0x2dc2d0829b0b2e 0x29612988f31302 0x242054c0e305f5) (w 0x26e14b809b01c2 0x1aec37680a90ff5 0x18fc36b8711014a 0x29638380590e46)))))) (w 0x35425984b10165 0x2052054c3e907c2 0x19e23c823100ce 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,544992736026730549),(4,548888),(5,66526963474472),(7,163),(8,14631420108),(9,2089081),(10,1085491219885859020),(11,544992182982221831),(12,1153054010859258009),(13,4464580493531513536565),(15,4169432588349610565637),(16,67102393481023342539874344),(17,1085495066162995240),(19,37936842579973),(20,1459212463857246245),(24,66496602275004790526615577),(25,1613965),(27,13691822229),(28,72544109348923648565641349),(30,572019281592967209),(31,252565460123102331798292733956),(32,39034340671495),(34,8486502177489556783145),(36,103365905580194),(37,84024181849908700541804562),(38,1035937327514755217),(39,12282372136),(40,170159960956055579900406468738516590469124),(41,52),(42,172884213855158275206949467531050299596841),(43,140203840553113),(44,8855121768500884316200),(46,508963937195270151),(47,1144046262251085864),(50,508963937061052421),(51,172884213875455542811266364142750032797713),(53,468421095859625989),(54,508963938873499696),(58,1035949972838080553),(60,4686017986908496977961),(61,689131016530862120),(62,77077876446516363666858129),(63,79723788017704),(64,227806658857729833640933883910),(65,42207856958950508113306831719412187189),(66,12282363944),(67,684622468900487209),(71,29138736037893),(72,8117495237321145090168),(73,309521886191296826383117172780),(75,468430988847120391),(76,126458736861225),(77,544745908935733456244862648440),(78,14646962521644095184916),(79,596758434119235748101247860910),(80,38387970060748993486766124),(82,594280740282649358826568654901),(83,68727664648261),(84,172884213875458018691234231915361140645913),(85,37480611379036149355233300),(87,30238247649287),(91,562980193548214313),(92,3099219650765100589062),(93,562979093499682836),(94,8892375605647429124136),(95,572014334193311791),(97,4981098332045319979028),(98,15503646760),(99,2150190460838805019495259122638869),(102,17613609726801645310645864016870703108),(105,1004406080929915020),(107,140748360974352),(108,16174735400),(109,571987392802971689),(115,14351864157159685283844),(118,571990141984759834),(119,982956431121395484359301439494),(121,84122572824711),(122,132503769112729),(124,14497013913),(126,2097393),(127,2089107),(129,104465886666792),(130,2535563671553217339956758638018564),(134,2576128494387962280986937770975257),(136,10662695505647880470594),(145,563003285439995957),(148,118757524570245),(149,8456732793),(152,4685981958661636489263),(156,97926090784100854744367129),(158,15033368669),(159,170159960915535336206920132221527258431532),(160,1080947481573662744),(161,1085480218191405065),(164,8117414150535740702804),(166,1008914631044006028),(167,990906280049918097),(168,16175079607),(169,9445525646006643236889),(173,126458736623766),(180,53882311630898),(181,26643054691),(182,27381252195),(183,594257162613465400428034695208),(185,9798992004),(186,238718269719232517),(190,1315075283132653572),(191,53327991832593),(193,11074052136),(194,119988322814696794364256260),(201,4685941425712012869679),(202,12819341474),(203,2576145826152643252826559937437740),(207,508963937799446535),(208,127005875298344),(209,127004801294376),(210,77077285826371507928244249),(214,4686022491058282971183),(222,17114456217),(223,4612172460519162552345),(224,572024226576769071),(225,382840056878374933),(226,128104178720808),(227,792724804889280552),(230,1044931881714384936),(231,1044931881580167208),(233,5704802357),(237,876598),(239,382835108136353817),(240,1806001728584532012),(242,779200809988456464),(244,117572721907933608275197996),(245,69827377619015),(247,102266259734690),(249,8560172045896673894460),(255,10256668958399333072914),(261,927844339857670288),(264,61026586763311),(267,68725651234869),(268,68725181653069),(272,64636226576295624982354949887632809988),(273,16175128783),(275,549493036313665555),(279,4612122914324513988633),(282,68725584339012),(283,11879702568),(284,990889235673391244),(286,1085481871150817420),(287,11879686184),(289,4612235519711314026504),(290,8892393596405767504012),(293,16174686248),(296,508967238012370989),(301,633898146602546530435076145214),(309,34088551882759),(311,2535563660369472862852026797801476),(312,110621398517234025747955790),(313,1787996129121157170),(314,67102393526068135242793080),(324,12752224443),(337,12282331286),(344,4686022496006152257583),(346,3136225745947647451142),(351,12027745566500336549956),(355,1153025970024071330),(358,2576175538828173128982547298197510),(363,16175145000),(367,1008914626815729749),(370,1459212463857246212),(379,69827377635407),(382,4685981958111276490793),(390,91813382119477),(393,66527634972742),(396,8275532637153536919841301003255852),(402,131948576833633),(403,38388006927186405009727496),(409,309519165813135866826718683156),(410,113812205420694),(411,9371630605860602036232),(417,153825244228801788997852822837379920445449),(418,14499438108649850052614),(420,69825498677327),(422,684629066171596841),(423,468430990793498671),(427,563017579627978772),(429,38387859393793699971702821),(434,309517048384945420577664040964),(440,123314603042287727034376258),(448,15638257704),(449,9445818460255831736360),(450,1013429776952729720),(453,2576175538527417562241169208393748),(455,122106193817080500637327413),(460,3837386660635610390535),(463,1837518131628236818),(467,14647097636781151133702),(484,572025875709927444),(485,262472305979644112343537303579),(487,118781573940566444449562664),(490,792703361794949212),(491,1787975236655292420),(502,262474118076930293647676858374),(512,38085074455495893286748226),(513,14966947936),(514,314474552821482660866946351148),(515,132504909652104),(516,66528037117969),(519,1013423728363749521),(523,1035949974582968470),(524,314474552821491685659863695422),(537,572025879132758024),(545,572024229798355023),(550,999899734134243473),(552,4686036006805034360880),(557,172884213834880819176843672553745967071276),(558,33854018585813373099032620),(562,11953958580309222031364),(564,103914721648783),(566,247727118711201797),(575,132506789404712),(578,71939609131250834641068040),(584,20771337580030681127386425495774412844),(588,572025330585182255),(589,38388006967746843095203917),(598,68723436593172),(606,13503521126143398363182),(608,936845489248239751),(609,132506654728232),(613,684626316519809057),(616,20106865611006486890079434710205014036),(618,4132561606655657492524),(619,68726725271643),(621,3837206520499544596488),(623,314474553079809162984198832194),(627,33853944744784538091667500),(629,4612235519711716900941),(630,544974042382540825),(631,119860593524789),(632,860234261763366933),(645,68725852823612),(647,314473948358581881094189711426),(658,10268868744),(667,481914298864680968),(675,1751936540138848260),(680,1751958533056086060),(681,1823994134176776196),(682,3318039),(684,1499286),(687,3186967),(689,3252503),(690,21103644531930654356122563617545666566),(691,262470492037476332793191841836),(696,2535563661880814667870792604524569),(701,3318049),(702,3350817),(704,3219749),(705,3252517),(706,1724168241020263210962497606565892),(710,3252519),(711,252559716987521837668862312452),(712,57180980633668),(713,1769972931565568044),(715,1783483730447679532),(717,1819512527466643500),(718,1842030525603495980),(720,238718270792998917),(722,4575269945379467411500),(727,468430989786751023),(728,4649056922773817245740),(731,19663732835),(732,3252549),(733,3318085),(736,3252551),(740,1556663),(741,14942340130748496445506),(743,1787978535727161362),(744,1801492083388342290),(746,468427692728123400),(748,441397847553171506),(751,855780694613246044),(753,3318111),(755,14647012061239526465542),(757,21104030006664844438919634463823945772),(766,88859811125191751070040070),(768,79172890468361),(773,2150098844208105591415721020260358),(774,69827310379055),(775,29016654789597514235428868),(781,2150098843603716459575852614696964),(791,563012082338611285),(792,103909553528857),(806,508963937866604583),(807,119860593524856),(808,572025879132741702),(810,13429792697192867651637),(815,382838957635182617),(818,68727060734029),(823,68725986926624),(826,32039670540121858879045636),(836,9372026976513075675312),(843,468400752277356569),(853,1491011),(859,69825297080375),(869,2435213424755130548228),(870,21103644531929143198848045331077283846),(871,508963939007627272),(876,80273342496888),(880,14647012062339038109700),(884,69825297096763),(905,119688268305299409180672066),(907,68723436593188),(909,382836208453361669),(917,69827377741886),(920,33853833920188962826453008),(921,382838957366747161),(923,172881056005563541084852520398541734068228),(925,131401304367238),(927,8117504230224869556360),(928,144296838723706290810476723457673614475268),(930,34088551882774),(932,12819202210),(935,15503966343),(936,17114259609),(937,1843353),(939,14899667098),(940,30240126828564),(946,572019281996005438),(951,1639371844329447468),(952,34088551882790),(955,62129588469808),(959,32989040255012),(961,69827377856604),(962,62128917299292),(965,62128917299232),(966,2576128490155799620174094440783916),(967,62128917282848),(969,508960088904769561),(970,30240126844950),(971,508933148923707417),(972,17181311138),(978,65965089389670053909351535265074847765),(979,29139474259987),(980,382836208453320729),(982,544979540074897433),(984,32989040254996),(986,84122639843448),(991,382835108740366361),(997,12752126013),(999,30238717452295),(1000,3910993502292410744876),(1006,563000534983155732),(1011,50583239294981),(1013,563017031214342189),(1014,8190822787071504285721),(1020,10335977619),(1021,382835108136296470),(1022,544994385696464934),(1023,508963937195335697),(1024,572024230469492830),(1026,544961945942655001),(1027,12685000866),(1028,1459212464192790532),(1029,4058752127206894788649),(1031,29140346839060),(1032,572025875844210733),(1034,69827377872990),(1035,140753663131810),(1042,17181196433),(1047,572025879736934494),(1049,468427692124217361),(1051,8191178622027722571921),(1052,3837359663229853573137),(1061,69827377872958),(1062,102266460635152),(1063,262460819745340580137078677510),(1065,508967238012510256),(1068,183),(1072,12818825270),(1076,14966947960),(1077,262472306053435592238002880532),(1078,1080933736537448515),(1080,62129588469840),(1081,22542136057878),(1083,876604),(1087,3911124121526621863942),(1088,8389484636),(1091,10134519928),(1092,69827176046639),(1097,468430992672219143),(1098,9445579739234783174766),(1102,96114288681857373186736174),(1103,8523702366),(1104,132503634845858),(1106,572024229395554336),(1107,22542136057876),(1109,122604070346814),(1111,118753631723543),(1115,1085481321462112396),(1116,132506654990481),(1117,122060287524996),(1121,1085495069048758447),(1124,972889682986696824),(1126,122408425186410819356295234),(1127,119688342092277903713206338),(1131,2089201),(1135,120409140920460),(1138,468430992672546863),(1140,161084896190480),(1142,8191282194922742087814),(1145,572013781216305199),(1146,122602056810576),(1149,17114734768),(1152,84122707042437),(1156,262472305979671137239970709570),(1158,508963937061117969),(1159,52232909922324),(1162,549493036112338997),(1163,67074706038837),(1165,8120721449),(1174,572025879736934462),(1175,32040076422541273222185026),(1177,1085480221950484616),(1178,144296838723706290810587421937615168020501),(1179,14698610838),(1182,9445588746429071245332),(1183,463901001746030614),(1184,84122706968597),(1189,2089185),(1193,68726724976693),(1198,69827377356839),(1200,14899790007),(1202,436871705521192977),(1206,4464575966839121977352),(1216,463904850171043881),(1224,1008890439170834528),(1226,222657547345936),(1227,32040076255883895471611920),(1238,1008889885857849365),(1241,1787965337627672585),(1245,572024230469156911),(1248,12616982577),(1251,58829375463477),(1255,84122774044792),(1258,8191282222413217185912),(1263,2535563671855448907461402672087084),(1265,114905475416096),(1275,88254721026087579625398276),(1279,508967237542346793),(1280,562979093835259945),(1283,69826370822199),(1285,4169459613796068098093),(1286,122060489080982),(1289,103364026327180),(1300,238713322386694149),(1303,110621398472192531379150926),(1306,15089733919008555704326),(1310,38387859393796452441759781),(1315,1010196854899879905402200621122),(1325,495453140528062471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2507515 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x53c16284690161 0xc2059c00f0472 0x2240598385026e 0xf6c05480670c3e) (w 0xf8436b87110842 0x19a018c72307d2 0x19e1f483e10152 0x2cc0a7808b04e9)) (q (w 0x19c30f8825086e 0xf6c01888871176 0x18fc36b87110842 0x4f402c871d0e46) (w 0xdfc2424031801e 0x1cc30f873b0462 0xac39f406788f2 0x103c1c282970122))) (q (q (w 0x34033844d0112 0x41c155816107b6 0x3c35d8757026e 0x9d404d86d8801b) (w 0x1d5c0b08133001a 0x1c741ed82ab020e 0xc435d813d00b2 0x29400786ed0c7e)) (q (w 0x252c09e840b0e4a 0x150c07e400d827a 0x3609e800d0057 0x661df85430031) (w 0x3600687530279 0x1aec018c04f0109 0x1e3c0b180d6809f 0x1c7400685210a8a)))) (q (q (q (w 0x166007863f0df6 0x19e006878f0e39 0x107415980ff0041 0x1c9403381630c3e) (w 0x3c37d863f00b2 0x10b433788cc8043 0x1ec4146828f0b36 0x1fc0aa81e480b3)) (q (w 0x1d2443488c90776 0x462033c00f0c3e 0x50c08c40858c02 0x23cc36b80588123) (w 0x1c94388800d0e0e 0x92c162405991ae 0x27c0e282028137 0x19c203838d0946))) (q (q (w 0x1d24026808b116e 0x58c30f809b055e 0xa2c12583c100b2 0x18fc37d80210f62) (w 0x2d2026c00f0e46 0x22ec044807f13c6 0xf04048800f10d2 0x18fc37d80850496)) (q (w 0x111202cc021001a 0xd40aa82cb09d2 0x51405680b5006e 0x4dc1db808900fe) (w 0x92c43480111176 0xd600788b908fe 0x1fc45d81570589 0xe34203808d0162))))) (q (q (q (q (w 0x58c30f83c1006a 0x1ec4145824b00b2 0x84026863f0df6 0xa3c2cb4021801e) (w 0x3543764035851a 0x86027863f0042 0x8406a896501ad 0x3c37d863f0dda)) (q (w 0x69401040378a8a 0xde01b863f0dda 0x14641cd82e109cd 0x7ba026c3a9075a) (w 0x5140168135048a 0x130411e834d010e 0x101c1c6808d093e 0x42016c00f049e))) (q (q (w 0x1d2404588b7126e 0x1fec071802d058a 0x93c391822f0516 0xf040ef81630c3e) (w 0x1bb437d80370042 0x27da010c00f0c7e 0x3540ba811311d2 0x1f9c2c2402d84a6)) (q (w 0x2bc016803781ca 0xdc08a402d81aa 0x2bc210802d00de 0x3436b802101aa) (w 0xb602786ed0c7e 0x1ea201bc94b0e49 0x1fec05780e50d9a 0x13e06a87dd051a)))) (q (q (q (w 0x1aec3fd80e30ab1 0x18fc36b8711009e 0xdc39186ed001a 0x7ba010c02d0042) (w 0x3c3a4402d801e 0x13e0078798806f 0x205a02cc00f100d 0x3c4504067801e)) (q (w 0x216007882480ff 0x20da024c00f0091 0x3c45d4087801e 0x24600781948113) (w 0xe0a04dc00f04e9 0x3c163409f801e 0x3e007807c814b 0x27fa03ec8d70e49))) (q (q (w 0x3dc01040a98956 0x3dc099815a815b 0x16401b82c88167 0x15140278237047e) (w 0x2a611880a8809f 0x213404a80590d11 0x57409a80a90c3e 0x10ac14c83f702c2)) (q (w 0xdec00686bb1302 0x1c7437d8725015a 0xaac47a8044812b 0x2b41bd800d012a) (w 0x1c7437d8707009e 0x32406187b4808b 0x37403d40958e22 0x4a2054c127024a)))))) (q (q (q (q (q (w 0x2a407889cf00f6 0x11402b8020815b 0x1ec45580b2808b 0x110c37680950a4a) (w 0x1c1c01087230a12 0xa642ef4057801a 0x1c8c284824b00ae 0x2b40104057801a)) (q (w 0x15c47d8724812b 0x20e446640578496 0x2b61be842b08e6 0x26a05ac86913a9) (w 0xb1414b842d07ee 0x187c0b2824f1202 0x164c2cd8577015a 0x23cc4c082990536))) (q (q (w 0x1c4436b82531402 0x1aea056c7230212 0x3dc05680c390b2 0x1bb402b8707001a) (w 0x1b6202bc07d0042 0x11203ec0f31202 0x252022c6fb00ae 0x15e0108045077e)) (q (w 0xa6407b840b082d 0xefc07c86bb1302 0x1c1c02b8021008a 0x26c11f82c4808b) (w 0x1ec29280df0276 0x107415980ff02ba 0x53202bc04f0042 0xe4263803300b2)))) (q (q (q (w 0xec41c0818308be 0x15c08d811d139e 0x1140108095009e 0x1ed40d181cc8067) (w 0x4cc3fc4039823e 0x92c01c812100f6 0x84022847f012a 0xce019802101ee)) (q (w 0xfe410b86650acd 0x280406d862f07f6 0x1b5c006872304a6 0x1c94376871d0e22) (w 0x100201cc6fb0186 0x70c317890f00da 0x85c2d8405788f2 0x6ec0c4817900ae))) (q (q (w 0x187c03882310372 0x193c35d832d001e 0xacc3918751141a 0x3407b841d037a) (w 0x11e437d87110dae 0x148401086ed0e3a 0x98a007c0330072 0x125422281770386)) (q (w 0x142412982df0a32 0x3dc05a403988fa 0xcb4466842a80af 0xa7414d859b00ae) (w 0xdf411180390532 0x1bec02287110dae 0x28043768021001e 0x34391803304a6))))) (q (q (q (q (w 0x22c3da88de801b 0x15c04880370e9e 0x284a019c8690c9e 0x47c11e807d00b2) (w 0xcc499838d011a 0xe607b88b9049e 0x11f407a88c300b1 0x15c00686ba80af)) (q (w 0x11401080390c3e 0xe600788d70e4a 0x2c43da805901a5 0xe340468077047a) (w 0x93c01983b71266 0x187a019c0f71172 0x3e435d8033001a 0x11446b87250072))) (q (q (w 0x843a98021001e 0x3e01886b2801b 0x1ac2010c0310d71 0x2fc0dc40338062) (w 0x64422b40398316 0x15e14c8416808b 0xdc424d406d8816 0x82a03bc3f9119a)) (q (w 0x93c03f8135066a 0x1dfa03ec0a50556 0x11c232407f82fa 0x165c1f68184811b) (w 0x3204ac2670d56 0xe6c0cb409b8016 0x2241d5837507ee 0xfc00e802700d6)))) (q (q (q (w 0x11d439987bf03f2 0x1b8c37f89ad0dea 0x1aac129809b0df2 0x22600683c104ce) (w 0x18d4052c0050c65 0x22600680890282 0x1d1409786e10ad9 0x1adc14d828507f2)) (q (w 0x9413386ab0a22 0x94c13080cb0efe 0x1b842ea88ce815b 0x8442d788528163) (w 0x28f205ac00d08de 0x94065874103f6 0x34129877f04c2 0x2aa061c2670d56))) (q (q (w 0x281c129846f0326 0x4e2055c00d0956 0x13ac28b890d09a2 0x142441784df02ce) (w 0x99c355809d0156 0x15ec2cb85b90186 0x64c2558a070b36 0x179c006825308de)) (q (w 0x64c13386ab0b2e 0x281c2378a5b04a6 0x282a055c00d0956 0x30c05580d383ea) (w 0x1bd42558193140e 0x94c04d86f90dfe 0x30e006808908de 0x1fa06bc077105d))))))) (q (q (q (q (q (q (w 0x165c2c1801f0b4a 0x18e4503837b04a2 0x281c2cd859d01ae 0xdec25580b504a2) (w 0x18f431c86350c86 0x1aac044846f0186 0x14aa03fc00d04ce 0xc22044c4b107f6)) (q (w 0x1ae2020c0610082 0x18418440b580be 0x216435840c385e2 0x18b203fc07f0136) (w 0x2c43c540d790b2 0x1cc48d847b10e6 0x151404284ca8163 0x11ec192801f0162))) (q (q (w 0x15c2058c00d00fe 0x1441eb40dd815a 0x90c06e828d006a 0xc9400f80b10a12) (w 0xf4039847b0d9e 0x184200fc00d00fe 0x7c2a280850812 0x169200fc00d00fe)) (q (w 0x6c3c2403d8dd2 0xbac23d896107ee 0x1fc133800d0f26 0x14378401b803e) (w 0x1024311401f801a 0x3403f8545010a 0x1e944b2401b8036 0x21414680350c3a)))) (q (q (q (w 0x1ae406d881101ba 0x99c04186ea8163 0x1c8438f85450162 0x11ec192891b0036) (w 0x1ea200dc00d00fe 0x94c38d87330442 0x185a041c00d1236 0x1be400680850812)) (q (w 0x154c04681b68163 0x14742cd825d0b76 0x3448d847b042e 0x8ac26d89ba811b) (w 0x354256899681bb 0x1cc28480dd0fd6 0x1eb206fc00d08f6 0xf14063890905ee))) (q (q (w 0x229c06a80cb011a 0x34039891b1452 0x151405840e18a12 0x3200dc07f0036) (w 0xa438b40a5814a 0x16e42e0859b057e 0x10c446788cd07ca 0xa61bd866f0f16)) (q (w 0x18f400684090c11 0x6c03f8545010a 0xc075808e8037 0x34009801a80ff) (w 0x1c2402f86bc8037 0x340b786ee810b 0x15d40b34085810a 0x20e06a88a70106))))) (q (q (q (q (w 0x38c04185590d79 0x102421086ef0ff6 0x3400d8715010a 0x70416680948107) (w 0x14243f587cf08da 0x2c602f86be810b 0x15ec013806502cd 0x12b4057859b012a)) (q (w 0x14240e0881108ea 0x1744ca40e5801a 0x9b42c7838f008e 0x344065810b0f2a) (w 0x11d428481c101ca 0x141a023c00d04a6 0x1e9c1ce817d0b6e 0x18403486cb04ae))) (q (q (w 0x1fac06a81130232 0x314357405d8a12 0x214007805d00c3 0x74c360405d8106) (w 0x2c202ec05d010b 0x35408c8069007e 0x21402e870b0de2 0x7ac4ef810480bb)) (q (w 0x1ffc03582b10082 0x14243f5847506fe 0x10600680d5095a 0x12cc228886b1029) (w 0x59c2bb83cf1112 0x11d406a86650082 0x18400685090fd6 0x1740428047001e)))) (q (q (q (w 0x3e041801b0842 0x8d40b3836f0221 0xfc013806500d6 0x1bc4332805f0d7e) (w 0x108402e800f0e16 0x6c041808508ea 0x5a41f5400f801a 0x39c51a85dd02da)) (q (w 0xfe06a82530f9e 0xec04382970291 0x1abc07186cb0816 0x185404683db007e) (w 0x102406e87eb0486 0x35406586f10a12 0x28a445381170192 0x3448d84750842))) (q (q (w 0x12b4066403b80e6 0x9bc0c68564807f 0x32c085879504da 0x11e12985a1007e) (w 0x37a02ec8590d5d 0x106006891b0082 0x11c00d842100ba 0x11d428480dd0fd6)) (q (w 0x176006891b00e6 0x12b438d80510e65 0x95c139405181aa 0x1b2c389867506ae) (w 0x1934021836f10fe 0x8ac402879702f6 0x246c23a8409132e 0x35425680bb0cca)))))) (q (q (q (q (q (w 0x1bc419b8051001a 0x6c210803b00ba 0x3e00780730106 0x1ddc425828b1381) (w 0x3c245871910ee 0x3e00684750106 0xdbc1ba850f0ec9 0x11d4098860d0932)) (q (w 0x203c1ad82648077 0x1f442964043801a 0x28413084ff04aa 0x108401d84ab0156) (w 0x354377403b801a 0x10a01dc03b00a3 0x11d401d80d300a2 0x119201dc4ab001a))) (q (q (w 0x1762a9804385e2 0x11d4436803b0035 0xee393800f001a 0x1f4409882ff069d) (w 0x11d425681190156 0x3428487eb125a 0xbdc1a1830880c3 0x13ac417892f018e)) (q (w 0x3423a84ab0a12 0x45a032c0cb01aa 0xd3c17882ff0d96 0x142c14687d10262) (w 0x34406580ab00ca 0x20bc496847500c2 0x18600685090fd6 0x157c034c07f02f9)))) (q (q (q (w 0x98c2bb85750b02 0xdfc28182f102ce 0x1f4409888e5069e 0x14243f5892d0156) (w 0x34256847500c2 0xdfc178860e80d7 0xa343e88131069e 0x34406580650a16)) (q (w 0x1fac03080ab00d6 0x21b4496882f0a12 0x1bc2030c00d08ea 0x16bc09f406b81aa) (w 0x1bc4199887f13be 0x11d43d880af051e 0x1fe00684ad0dbe 0x1fc35f88610b91))) (q (q (w 0x108401d806100d6 0x112030c00f0036 0x12b43e8404585e2 0x1941e2808c8107) (w 0x10404180d10196 0x1fac06e84eb01c2 0x20bc08685090956 0x1cc48d8475125a)) (q (w 0x1d435f4041801a 0x111c03f88610816 0x18401d804100d6 0xee007801b0842) (w 0x114c17f82690a6d 0x1c6443883130a5a 0x123c245848d03b6 0x3423a800f0076))))) (q (q (q (q (w 0x1c7c007c01b1296 0x4cc3a781728077 0x1dc4071829902ba 0xfb4205801d011e) (w 0x1c3405781c1012a 0x3400987210e0a 0x3400980b4803b 0x1424256801c8083)) (q (w 0x1c8438280411022 0x1baa00ec00d0026 0xec00e804181aa 0x11a00ec00f0036) (w 0x1174425403b81b6 0x1ae2023c7d10e56 0x454071803b0ab2 0x1c3436988a70176))) (q (q (w 0x1cc00680130e42 0x3c00e80410e3e 0xbb410c8318803b 0x9c183830b0dd6) (w 0x15ec0b3806f007e 0x165c2cd859d013a 0x1b4c21082530326 0xf24256846f0e1a)) (q (w 0x3400987210e3e 0x6c0208021007f 0x262010c01d001e 0x111c01f86b90816) (w 0x3c00e80210082 0x3a42fe400f8036 0xd94000c0030002 0xd42c6856304a6)))) (q (q (q (w 0x70400786390f62 0x7600786410a12 0x86290805f0c59 0x760078637003a) (w 0x6c00e894b0c85 0x7a40e1401d801e 0x940be86330afe 0x4c32186390efe)) (q (w 0x16440cb4025801a 0x19941cd83a30ace 0xd40b58633122a 0x5040048025051a) (w 0x7043f5801d0c72 0x142431e86370042 0x190400680130c86 0x3c320401d801e))) (q (q (w 0x21ac19987b08043 0x296c2cb8633074e 0x10841298193140e 0x1fac41784eb0036) (w 0x50431c80090a12 0x3400986430956 0x18b200dc00f0c7a 0x3c010801b0062)) (q (w 0x67c3c6401d803a 0x141c39b81ff0736 0xd42b1816b044e 0x243d88759095a) (w 0x36c12985090fd6 0x1242012c71b0cca 0x18c0cf81b704ba 0xe3c14d85530c36)))))))) (q (q (q (q (q (q (q (w 0x1c6c01280cf0386 0x2406d86330cca 0x14243f586390282 0x7401080130c86) (w 0x35c007863d001a 0xfdc03a403f801e 0x18b432182ab105e 0x3c31e801b0026)) (q (w 0x3401f8447003a 0x2c379400f8042 0x2c371401b801a 0x26c37e401d801a) (w 0xb2c01180368043 0x1bbc399828b007f 0x1c2423f85430496 0x10635e8021001e))) (q (q (w 0x1bfa02fc0130e15 0x3400986f1000a 0x18e00986be80c3 0x1960d0847f0179) (w 0x106020800f0e12 0x1be00680050dc9 0x1fe00680050ddd 0x10423d80838dfa)) (q (w 0x1ccc3774085801a 0x1af42a180670516 0x150c155807c80cf 0x230c37787fb01c6) (w 0x214007806708fa 0x3a020c0410e12 0xfe42f5402b8056 0x19bc4528271097a)))) (q (q (q (w 0xc4451740678a12 0x27203ec5cf0ba2 0x1f3c2fc85fb068a 0x14240e0881100ce) (w 0xf940578080810b 0x204400e80d50f52 0x130c144802c8103 0xfb43b880230532)) (q (w 0x35431884ad015e 0x70404086f5003a 0x6c23f85091022 0x1ac200dc00f0082) (w 0x13200dc01b0136 0x3541f283c90692 0x13628484d3003a 0x13602680650d91))) (q (q (w 0x6c02680650de5 0x21200dc041001e 0x1cc193891b0076 0x1fb2026c00d08f6) (w 0x227c1fb84250846 0x3423d804d1102 0x20600286ae809b 0x10400784d3009a)) (q (w 0x136006801b08f6 0xec45380d50dc5 0x246c02686f50d62 0x11ec0208073064e) (w 0x6e201dc00d0036 0x136284888912ba 0x11c10b812300a9 0x1cc02683271236))))) (q (q (q (q (w 0x1b8a042c00d08f6 0xc9c023828d0cbe 0x3423d8073009a 0x10413384d3010a) (w 0xec13381db001e 0xfa00dc02b0036 0x1bfc2a186f10c62 0x92c03280630136)) (q (w 0xee006801308fe 0x11ec01fc013003d 0x1bfa01dc00d0076 0x3c009803b0056) (w 0x6e006801b00be 0x1bba015c0130dfd 0xee125854302a6 0x3c01d81510d79))) (q (q (w 0xa3405640218042 0x10612989348077 0x245c020808f06c9 0x11bc0c988110a12) (w 0x1e0a023c00d04a6 0xc2c1b9842909aa 0x11c370810f004e 0x64c2cb8041013a)) (q (w 0x245c408825308de 0xee006803b0a12 0x32c51a81bf073d 0x114c21282690226) (w 0x227c4e3884b14b6 0xc54245848d1102 0x245c237803b0912 0x5a201dc00d0a12)))) (q (q (q (w 0x135c3c188150892 0xbb41bb85cb09aa 0x59c01383070616 0x15ec04e86e1021e) (w 0x12b42cd8597008e 0x2044129846f0326 0x9e0068509122e 0x3b419c84b70795)) (q (w 0xa344a98217140e 0x1bd401380d50082 0x64c40889170076 0x1424006846f04a6) (w 0xdcc06180688077 0x15542c1872b119a 0x11bc2cd85970fa2 0x341e484ad03b6))) (q (q (w 0x26cc02581148083 0x6b42cd85970aaa 0x11bc3d382630a06 0x982023c1db001a) (w 0x212c28182990f96 0x11c02084b9035a 0xec125850908de 0xf24256800f09a6)) (q (w 0x10600680210036 0xb6422a81ad109d 0xf2402082d5000e 0x1424006846f095a) (w 0x6c010803b03b6 0x72003c00f09a6 0xec019800701aa 0x3c010801b09a6)))))) (q (q (q (q (q (w 0xa2c2458894800f 0x106200ec7b1004e 0x3b435b833907a2 0xa344a982170536) (w 0x34406586e70e82 0x204448b801d01aa 0x11bc26982530326 0x10841258509001a)) (q (w 0xe2400a401d8a86 0xf0c26b849504b6 0x1cac2f184b707fa 0x14243e8859b1096) (w 0x24f200ac1db0842 0x212c14c88e50a06 0x12b42a180150972 0x92c006846f0792))) (q (q (w 0x5443574015803a 0x1c00e801501aa 0x1e010801b001e 0x26c37f8543059d) (w 0x4c12587b10516 0xc40314015801a 0x4c035800d002a 0x1e006800f000e)) (q (w 0x1c6200ac5bb00b9 0x1ff4086401d8026 0x1692010c00d031e 0x99412a80bf101e) (w 0x11bc0bd85a10d2e 0x11242ec4027801a 0x9840bc80a10b4a 0x1b2c12b87a70182)))) (q (q (q (w 0x840ed8115004e 0x11bc03980391236 0x212a013c2f1001a 0x1cc43e881b9089e) (w 0x76c01384ad0176 0x1cc01c891b0042 0xc6006817f08de 0x1cc428186e904c1)) (q (w 0x3423780171126 0x5c01e860a802f 0x5e44078696802f 0x5c25684048067) (w 0x5fc01887ad084e 0x76c0198115114e 0x1cc01c891b0042 0x224a00bc00d08de))) (q (q (w 0xc630582610a06 0x112c0b380a30371 0xf342de85070afa 0x1684435892f1012) (w 0x12dc12a82830dd2 0x5c45380a10b4a 0x840ed80390062 0x246c03981150066)) (q (w 0x13b43d6832f08de 0x135a013c00d004e 0x12dc1fe830f09aa 0x1f44297852d0bc6) (w 0x9c14685090b36 0x76c01c80170062 0x1cc08a891b0042 0x5e006846f0066))))) (q (q (q (q (w 0x26044b685af0b61 0x11bc01f4027801a 0xc600684d3002e 0x18c430840b00e9) (w 0x12b401886ff004e 0x1cc22380130256 0x5c00e846f0066 0x6c007800d09a6)) (q (w 0x542cd4017800e 0x1cc006891b08de 0x5606580d101aa 0x17d42a385bb0085) (w 0x14410b86550be2 0x34406a84d3002a 0x76c03980390196 0x34237891b0042))) (q (q (w 0x1194227889c802b 0x97c2de85ad09fe 0x6dc0fa8a35068a 0x7540bc86970732) (w 0x8406880d5002a 0x11bc03980391236 0x4c3784015801a 0x5c006801501aa)) (q (w 0x1e003801b001e 0x160c2c6800102f9 0x14240e080350ac6 0x18e43ac87b10c82) (w 0x94c00680130c86 0x18dc03280070c5a 0x1902000c00f000e 0x400380159022)))) (q (q (q (w 0x18dc00780650c5a 0x3400380130c86 0x1cac13e845c8003 0x8c14c802d1096) (w 0x26b402c8543013e 0x134c0e086330016 0x194316800108fe 0x18dc32085090986)) (q (w 0x340098643001e 0x1943168015000e 0x4c3218637001e 0x1902000c007001a) (w 0x1c0524015800e 0x5e006800108de 0x9ac25b89df01dd 0xb2c31982991096))) (q (q (w 0x12b43d885970516 0x190c47986390012 0x150c00680070026 0x12dc18c401b801e) (w 0xbc452d8651003b 0x165c2ce8633074e 0x18e4004800f09a6 0x1c009864311e6)) (q (w 0x2e2010c00d08de 0x1c5c136826b056a 0x18d400d80210536 0x92c0098643002e) (w 0x94c00a800f000e 0x3a000c00d0002 0x4003862d01b2 0x5e08082a28003))))))) (q (q (q (q (q (q (w 0x60c0e7802f03e5 0x40c00b817305ae 0xa3c408862d0556 0x190c007824b002a) (w 0x7c4003800d0026 0x3f400740018002 0x15410b40158a86 0x18d200bc00d08f6)) (q (w 0x11ec00780a5002a 0x6003800d0002 0x202a003c3e7148d 0x3e17e893f115e) (w 0x3ec03d812902e5 0x200ac0a901e2 0x54000401b81ee 0x561df80148043))) (q (q (w 0x8c02440278002 0x1be4261824b00b2 0x8e01386f30702 0x134c0068013009d) (w 0x8e0138023005b 0x2e00684470016 0x9e14c830d038d 0x401083bf0df9)) (q (w 0x5dc01382c4805f 0x25043d882630516 0xf52013c00104a6 0xfdc40a86b708b6) (w 0x92c013807b0166 0x6c371802d0df2 0x204401083bf0dea 0x4240048193005e)))) (q (q (q (w 0x8c12980010016 0x2e006802308de 0x26c00580150055 0x1ac2005c00d0002) (w 0x4005809b002a 0x12ac007800b90b2 0x1bf40368980801f 0x3dc005807f0e12)) (q (w 0x1bc37940158002 0x41df80828037 0x135200ac0150043 0x1c2778783065a) (w 0x105c2ce841b082a 0x110c3fe82990536 0x424004818f1302 0x2c06d800d016e))) (q (q (w 0x8e00080f70a12 0x1ba013c83302c9 0xcb400e402b8046 0x102c20188150dc6) (w 0xa6c20b859d07ee 0x63c4c087fd0532 0x3405b81090012 0x407b800b01b6)) (q (w 0x7400c86f2803b 0xae26980010056 0x13543b780270cdd 0x15ec2f880070f06) (w 0x1b9c2cd85510b3a 0x1bc0028079002e 0x2dc00081090012 0x9e00580db001a))))) (q (q (q (q (w 0x2c0f584b71015 0x3bc12e8096805b 0x24c01689df0716 0x1bcc4c0829b0b2e) (w 0xefc01386e30dea 0x2406d85090056 0x2dc26980010212 0x18200ac00b002a)) (q (w 0x182015c4170816 0x38c14c802b077e 0xae385893f1302 0x2c0098001002a) (w 0x3c38f4015801a 0x72017c0150e12 0x105a007c00f0046 0x1bcc205802509e2))) (q (q (w 0x1c04382806f0dca 0x42401780f7001e 0x3e00a800b0002 0x6e00083bf0035) (w 0x2401380771001 0x14241c780010212 0x63c3fe80b70b3a 0x36c4c0829b001a)) (q (w 0x114077401d8016 0x1b8c37c89df0956 0x2dc0168597003a 0x260401087fd0536) (w 0x3c1df801b031e 0x4084800901b6 0xac006800b002a 0x3400580130002)))) (q (q (q (w 0x56040800c801f 0x400a80190d61 0x7600786bc8037 0x1ae420580571259) (w 0x7400a801b0d62 0x1acc00680130d7e 0x6e00080f7001e 0x6c1df80150d61)) (q (w 0xb92007c001001e 0x5940018833014e 0x17e4283806700fa 0x7842dc816b0af6) (w 0x5c2cb859b0b26 0x111c00081090012 0x1b9c06d8253001e 0x1fc28480b7000a))) (q (q (w 0x340058013003e 0x164c00382168007 0xa40b285770afa 0x142400180890812) (w 0x36c373807f016e 0x424004801f000a 0x3400580130002 0x1bf2001c00f088e)) (q (w 0x1600080030ea6 0x67c48a839b0f19 0xe3c2cb855302d6 0x1baa003c0cf0536) (w 0x21aa00bc6e30032 0x1cac42581c306aa 0x6600081090012 0x16c03884070c2d)))))) (q (q (q (w 0x6c21983188037 0xcb400c829b0b3a 0x2dc00081090012 0x1bfc06d86f90dea) (w 0x6e006800b0026 0x2644476808b11bd 0x28343a780370122 0x100c07b8011026e)) (q (w 0x5c37c801b0446 0x14000800f0006 0x1b8a008c0010ea6 0x6200bc0010ea6) (w 0x1c6c3328025000e 0x1bfc37a80db0a12 0x111c00081090012 0x1405b8011002e))) (q (w 0x4c005800f0006 0xe0008753001a 0x1d4c3584005802a 0x21640008003000a) (w 0x14c006800b08f6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h44 h58 h59 h64 h78 h79 h92 h96 h100 h107 h114 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2507515 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1112 85),(R (R Z2408 u15 15) u43 43),Z3825⟩,⟨Z181,(R u21 Z1452 21),Z2680,(R Z4023 u106 106)⟩,⟨(R u107 Z554 107),(R u36 Z1831 36),(R u57 Z2926 57),Z4148⟩,⟨(R u114 Z922 114),Z2035,Z3489,(R u114 Z922 114)⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1168 85),Z2435,(R Z3916 u126 126)⟩,⟨Z370,(R (R Z1577 u15 15) u32 32),(R u114 Z2792 114),(R Z4045 u90 90)⟩,⟨(R (R Z612 u80 80) u92 92),(R u101 Z1894 101),Z3211,Z4164⟩,⟨Z971,Z2122,Z3546,Z971⟩⟩,⟨⟨(R u1 Z92 1),Z1220,(R Z2487 u80 80),(R Z3938 u126 126)⟩,⟨(R u1 Z421 1),(R u96 Z1641 96),Z2838,(R Z4081 u106 106)⟩,⟨(R u78 Z707 78),(R u101 Z1935 101),(R u96 Z3300 96),(R u78 Z707 78)⟩,⟨Z1022,(R (R (R Z2275 u100 100) u106 106) u124 124),Z3645,Z1022⟩⟩,⟨⟨(R u36 Z150 36),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2642 u113 113) u123 123),Z4004⟩,⟨(R (R Z509 u90 90) u106 106),(R u36 Z1723 36),(R (R Z2884 u64 64) u184 184),Z4102⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 Z1996 101),Z3424,(R (R u79 Z775 79) u80 80)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2335,Z3752,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u21 Z1131 21),(R u107 Z2414 107),Z3895⟩,⟨(R u78 Z284 78),(R (R Z1496 u89 89) u125 125),(R u37 (R u21 Z2710 21) 37),Z4029⟩,⟨Z565,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u57 Z3106 57),(R Z4152 u126 126)⟩,⟨Z941,Z2051,Z3498,Z941⟩⟩,⟨⟨(R u1 Z45 1),Z1182,Z2450,Z3922⟩,⟨Z386,(R u96 Z1584 96),Z2806,(R Z4049 u90 90)⟩,⟨(R (R Z617 u80 80) u92 92),(R u101 Z1901 101),Z3231,(R (R Z617 u80 80) u92 92)⟩,⟨Z983,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3603,Z983⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1225 96),Z2606,(R Z3983 u90 90)⟩,⟨Z459,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2852,Z4089⟩,⟨(R (R u78 Z720 78) u80 80),Z1957,Z3318,(R (R u78 Z720 78) u80 80)⟩,⟨(R Z1037 u92 92),(R u37 Z2284 37),Z3661,(R Z1037 u92 92)⟩⟩,⟨⟨(R u36 Z156 36),Z1358,Z2652,Z4009⟩,⟨(R (R Z534 u15 15) u43 43),(R (R Z1760 u100 100) u106 106),Z2899,(R Z4119 u106 106)⟩,⟨Z830,Z2009,Z3430,Z830⟩,⟨(R u85 Z1065 85),Z2346,Z3767,(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1142 21),(R u79 Z2418 79),Z3902⟩,⟨(R u78 Z293 78),(R (R Z1521 u14 14) u32 32),(R u101 (R u85 Z2736 85) 101),Z4033⟩,⟨Z576,(R u37 Z1879 37),(R u57 Z3118 57),(R Z4156 u124 124)⟩,⟨Z946,(R Z2058 u100 100),Z3506,Z946⟩⟩,⟨⟨(R u65 Z66 65),Z1201,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3927⟩,⟨(R Z403 u80 80),(R u96 Z1588 96),Z2814,Z4056⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 Z1907 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z992,(R u107 Z2205 107),Z3610,Z992⟩⟩,⟨⟨(R u65 Z127 65),Z1231,(R (R Z2615 u59 59) u179 179),Z3990⟩,⟨Z473,Z1659,Z2858,Z4094⟩,⟨(R u79 Z765 79),(R u37 Z1969 37),Z3323,(R u79 Z765 79)⟩,⟨(R u21 Z1044 21),(R u37 Z2291 37),Z3668,(R u21 Z1044 21)⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2656,(R Z4013 u126 126)⟩,⟨(R u107 Z542 107),(R u36 Z1775 36),Z2907,(R Z4123 u106 106)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2019,Z3447,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1076,(R u78 Z2359 78),Z3810,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1156 85),(R u107 Z2425 107),Z3911⟩,⟨(R u79 Z343 79),Z1553,Z2768,(R (R Z4039 u90 90) u106 106)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 Z1889 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4160⟩,⟨Z959,(R Z2063 u100 100),Z3522,Z959⟩⟩,⟨⟨Z87,(R u96 Z1216 96),(R Z2483 u80 80),Z3934⟩,⟨(R u1 Z408 1),(R u79 Z1596 79),Z2824,Z4061⟩,⟨(R u78 Z702 78),(R u37 Z1913 37),(R (R Z3260 u123 123) u125 125),(R u78 Z702 78)⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3635,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨Z139,(R u57 Z1248 57),Z2626,(R Z3996 u106 106)⟩,⟨(R Z480 u14 14),(R u37 (R u1 Z1678 1) 37),Z2869,(R Z4098 u124 124)⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 Z1986 101),Z3328,(R (R u79 Z771 79) u80 80)⟩,⟨(R u21 Z1050 21),(R (R Z2325 u105 105) u125 125),Z3703,(R u21 Z1050 21)⟩⟩,⟨⟨Z173,(R (R Z1392 u92 92) u123 123),(R u36 Z2666 36),(R Z4017 u90 90)⟩,⟨Z546,(R u107 Z1811 107),Z2911,Z4137⟩,⟨Z894,Z2025,Z3471,Z894⟩,⟨(R u21 Z1081 21),Z2385,Z3820,(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1128,(R u107 Z2409 107),Z3854⟩,⟨Z184,(R u21 Z1456 21),(R u114 Z2686 114),Z4025⟩,⟨(R u79 Z555 79),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u57 Z2927 57),Z4149⟩,⟨(R u114 Z925 114),Z2045,Z3491,(R u114 Z925 114)⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1169 85),Z2437,Z3917⟩,⟨Z373,(R u96 Z1580 96),Z2795,(R Z4046 u90 90)⟩,⟨(R Z613 u80 80),(R u101 Z1895 101),Z3225,(R (R Z4165 u124 124) u126 126)⟩,⟨Z972,Z2126,Z3551,Z972⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1222 96),(R Z2511 u50 50),Z3939⟩,⟨(R Z429 u137 137),(R u96 Z1647 96),Z2839,(R Z4082 u106 106)⟩,⟨(R u78 Z714 78),(R u101 Z1936 101),(R u96 Z3310 96),(R u78 Z714 78)⟩,⟨Z1028,Z2276,Z3647,Z1028⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2644 u113 113) u123 123),Z4006⟩,⟨Z512,(R u36 Z1727 36),(R (R Z2885 u64 64) u184 184),(R Z4115 u106 106)⟩,⟨Z795,(R u101 Z1997 101),Z3425,Z795⟩,⟨(R u85 Z1060 85),Z2340,Z3755,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1133 21),(R u107 (R u79 Z2415 79) 107),Z3899⟩,⟨(R u78 Z287 78),Z1500,(R u37 (R u21 Z2716 21) 37),Z4030⟩,⟨Z566,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u57 Z3111 57),Z4153⟩,⟨Z943,Z2052,Z3500,Z943⟩⟩,⟨⟨(R u65 Z63 65),Z1189,(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3923 u90 90)⟩,⟨Z389,(R u96 (R u79 Z1585 79) 96),Z2811,Z4051⟩,⟨Z618,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z618⟩,⟨Z985,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3604,Z985⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1226 96),Z2607,(R Z3984 u90 90)⟩,⟨Z462,(R u96 (R Z1656 u80 80) 96),Z2854,Z4090⟩,⟨(R (R u78 Z721 78) u80 80),Z1958,Z3319,(R (R u78 Z721 78) u80 80)⟩,⟨Z1038,(R u37 Z2285 37),Z3663,Z1038⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u36 Z2653 36),Z4010⟩,⟨(R (R Z538 u15 15) u43 43),Z1765,Z2903,(R Z4120 u106 106)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2011,Z3443,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1068 85),(R Z2351 u14 14),Z3769,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1143 21),(R u107 Z2420 107),Z3905⟩,⟨(R u79 Z331 79),(R (R Z1524 u14 14) u32 32),(R u101 (R u85 Z2742 85) 101),(R Z4034 u90 90)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 Z1880 37),Z3167,(R Z4157 u124 124)⟩,⟨Z954,(R Z2059 u100 100),Z3517,Z954⟩⟩,⟨⟨(R u65 Z68 65),(R Z1203 u32 32),Z2472,(R Z3929 u106 106)⟩,⟨(R Z404 u80 80),(R u96 (R u79 Z1589 79) 96),Z2815,Z4058⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z1908 37),Z3245,(R u79 (R u78 Z645 78) 79)⟩,⟨Z995,(R u107 Z2214 107),Z3611,Z995⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1239 57),(R (R Z2616 u59 59) u179 179),Z3991⟩,⟨Z474,(R u37 (R u1 Z1666 1) 37),Z2859,Z4095⟩,⟨(R u79 Z766 79),(R u37 Z1970 37),Z3325,(R u79 Z766 79)⟩,⟨(R u21 Z1045 21),(R Z2299 u173 173),Z3670,(R u21 Z1045 21)⟩⟩,⟨⟨(R u36 Z161 36),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u36 Z2657 36),(R Z4014 u126 126)⟩,⟨(R u79 Z543 79),(R Z1791 u43 43),Z2908,Z4134⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z2022 36),Z3449,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1077 21),(R u78 Z2370 78),Z3811,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1159 85),(R u107 (R u79 Z2426 79) 107),Z3913⟩,⟨(R u79 Z344 79),Z1566,(R Z2776 u50 50),(R Z4041 u90 90)⟩,⟨Z595,(R u101 Z1890 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4161⟩,⟨Z967,(R u57 Z2070 57),Z3524,Z967⟩⟩,⟨⟨Z88,(R u96 Z1217 96),(R Z2484 u80 80),Z3935⟩,⟨(R u1 Z411 1),(R u79 Z1598 79),Z2826,(R Z4062 u124 124)⟩,⟨(R u78 Z703 78),(R u101 Z1932 101),(R Z3262 u123 123),(R u78 Z703 78)⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R u107 Z2221 107) u123 123),Z3639,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z141,(R u57 Z1251 57),Z2630,Z3999⟩,⟨(R Z481 u14 14),(R u101 (R u65 Z1692 65) 101),Z2875,(R Z4099 u126 126)⟩,⟨(R (R u79 Z772 79) u80 80),(R u101 Z1987 101),Z3352,(R (R u79 Z772 79) u80 80)⟩,⟨(R u21 Z1052 21),Z2329,Z3706,(R u21 Z1052 21)⟩⟩,⟨⟨Z175,(R (R Z1393 u89 89) u123 123),(R u36 Z2667 36),Z4018⟩,⟨(R u107 Z547 107),(R Z1814 u100 100),(R u57 Z2923 57),(R Z4138 u124 124)⟩,⟨Z897,(R u36 Z2028 36),Z3473,Z897⟩,⟨(R u21 Z1083 21),Z2390,Z3821,(R u21 Z1083 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1129,(R u79 Z2412 79),Z3866⟩,⟨(R Z189 u100 100),(R Z1470 u157 157),(R (R Z2698 u100 100) u124 124),Z4027⟩,⟨(R u107 (R u79 Z556 79) 107),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u57 Z2928 57),Z4150⟩,⟨(R u114 Z928 114),Z2046,Z3495,(R u114 Z928 114)⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1170 85),Z2439,Z3920⟩,⟨Z380,(R u96 (R u79 Z1582 79) 96),(R u114 Z2798 114),(R (R Z4047 u90 90) u124 124)⟩,⟨(R (R Z614 u80 80) u92 92),(R u101 Z1896 101),Z3226,(R Z4166 u124 124)⟩,⟨Z980,Z2135,Z3598,Z980⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1223 96),(R u114 (R Z2590 u113 113) 114),Z3981⟩,⟨(R u65 Z437 65),(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2849,Z4085⟩,⟨(R (R u78 Z718 78) u80 80),(R u101 Z1938 101),(R (R Z3311 u124 124) u126 126),(R (R u78 Z718 78) u80 80)⟩,⟨Z1031,(R u37 Z2278 37),Z3649,Z1031⟩⟩,⟨⟨(R u36 Z154 36),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2646 u113 113) u123 123),Z4007⟩,⟨Z515,(R Z1737 u50 50),Z2888,(R Z4117 u106 106)⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u101 Z1999 101),Z3427,(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1062 85),Z2341,Z3756,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1140 21),Z2416,Z3900⟩,⟨(R u78 Z288 78),Z1507,(R u37 (R u21 Z2719 21) 37),(R Z4031 u124 124)⟩,⟨Z567,(R u37 Z1873 37),(R u57 Z3112 57),Z4154⟩,⟨Z944,Z2053,Z3501,Z944⟩⟩,⟨⟨(R u65 Z64 65),Z1194,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3924⟩,⟨(R Z400 u80 80),(R u96 Z1586 96),Z2812,Z4052⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1905,(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨Z989,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3608,Z989⟩⟩,⟨⟨(R u65 Z118 65),Z1227,Z2610,Z3985⟩,⟨Z463,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2855,Z4092⟩,⟨(R (R u78 Z723 78) u80 80),(R u37 Z1960 37),Z3321,(R (R u78 Z723 78) u80 80)⟩,⟨(R Z1040 u92 92),(R u37 Z2287 37),Z3665,(R Z1040 u92 92)⟩⟩,⟨⟨Z158,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2654,(R Z4011 u124 124)⟩,⟨(R u79 Z539 79),(R u36 Z1771 36),Z2905,(R (R Z4121 u106 106) u124 124)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z2016 36),Z3445,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1073 85),(R Z2353 u14 14),Z3773,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1144 21),(R u107 (R u79 Z2421 79) 107),(R Z3907 u106 106)⟩,⟨(R u79 Z334 79),(R u96 (R u78 Z1529 78) 96),Z2753,(R Z4036 u90 90)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 Z1885 37),Z3168,(R Z4158 u126 126)⟩,⟨Z956,(R Z2060 u100 100),Z3519,Z956⟩⟩,⟨⟨(R u65 Z69 65),(R Z1206 u32 32),Z2475,Z3931⟩,⟨(R Z405 u80 80),(R u79 Z1591 79),Z2816,Z4059⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z1910 37),(R (R Z3258 u123 123) u125 125),(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3612,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1242 57),(R (R Z2618 u59 59) u179 179),Z3992⟩,⟨Z475,(R u37 (R u1 Z1672 1) 37),Z2862,Z4096⟩,⟨(R u79 Z767 79),(R u37 Z1972 37),Z3326,(R u79 Z767 79)⟩,⟨(R u21 Z1046 21),(R u101 Z2304 101),Z3689,(R u21 Z1046 21)⟩⟩,⟨⟨Z162,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u36 Z2664 36),Z4015⟩,⟨(R u79 Z544 79),(R u107 Z1808 107),Z2909,Z4135⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z2023 36),Z3469,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1078 21),(R (R Z2376 u106 106) u126 126),Z3816,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1166 85),(R u107 (R u79 Z2427 79) 107),Z3914⟩,⟨(R Z349 u69 69),Z1571,(R Z2778 u50 50),(R Z4043 u90 90)⟩,⟨Z600,(R u101 Z1891 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z4162 u124 124)⟩,⟨Z969,(R u57 Z2074 57),Z3525,Z969⟩⟩,⟨⟨(R u1 Z90 1),Z1218,(R Z2485 u80 80),Z3936⟩,⟨(R u1 Z417 1),(R u79 Z1599 79),Z2829,(R Z4063 u126 126)⟩,⟨(R u78 Z704 78),(R u101 Z1933 101),(R (R Z3263 u123 123) u125 125),(R u78 Z704 78)⟩,⟨Z1016,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3641,Z1016⟩⟩,⟨⟨(R u36 Z148 36),Z1305,Z2639,Z4000⟩,⟨(R u78 Z486 78),(R u101 (R u65 Z1698 65) 101),(R (R Z2880 u64 64) u184 184),(R Z4100 u126 126)⟩,⟨(R (R u79 Z773 79) u80 80),(R u101 Z1988 101),Z3412,(R (R u79 Z773 79) u80 80)⟩,⟨(R u21 Z1053 21),Z2330,Z3742,(R u21 Z1053 21)⟩⟩,⟨⟨Z178,Z1447,(R u114 Z2674 114),Z4020⟩,⟨(R u107 Z548 107),(R u36 Z1822 36),(R u57 Z2924 57),(R Z4139 u126 126)⟩,⟨(R Z906 u50 50),(R u36 Z2029 36),Z3475,(R Z906 u50 50)⟩,⟨(R u21 Z1085 21),(R (R Z2404 u15 15) u43 43),Z3823,(R u21 Z1085 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u21 Z1130 21),(R u107 Z2413 107),Z3868⟩,⟨(R Z191 u100 100),(R u85 Z1475 85),Z2700,Z4028⟩,⟨(R u107 (R u79 Z557 79) 107),(R (R (R u36 Z1842 36) u44 44) u164 164),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4151 u124 124)⟩,⟨Z936,Z2047,Z3496,Z936⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1171 85),Z2444,Z3921⟩,⟨Z383,(R u96 Z1583 96),(R Z2803 u126 126),(R (R Z4048 u90 90) u126 126)⟩,⟨(R (R Z616 u80 80) u92 92),(R u101 Z1898 101),Z3227,(R Z4167 u126 126)⟩,⟨Z982,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3601,Z982⟩⟩,⟨⟨(R u1 Z104 1),Z1224,Z2594,Z3982⟩,⟨(R (R Z455 u89 89) u105 105),(R u96 (R Z1654 u92 92) 96),Z2850,Z4086⟩,⟨(R (R u78 Z719 78) u80 80),(R u101 Z1941 101),Z3317,(R (R u78 Z719 78) u80 80)⟩,⟨(R Z1036 u92 92),(R u37 Z2281 37),Z3651,(R Z1036 u92 92)⟩⟩,⟨⟨Z155,Z1341,Z2647,Z4008⟩,⟨Z520,(R u114 Z1757 114),Z2893,(R Z4118 u106 106)⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u101 Z2000 101),Z3428,(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1064 85),Z2343,Z3757,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1141 21),(R u79 Z2417 79),(R Z3901 u90 90)⟩,⟨(R u78 Z291 78),Z1518,(R u37 (R u21 Z2720 21) 37),(R Z4032 u126 126)⟩,⟨Z570,(R u37 Z1875 37),(R u57 Z3117 57),Z4155⟩,⟨Z945,Z2057,Z3505,Z945⟩⟩,⟨⟨(R u65 Z65 65),Z1195,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3926⟩,⟨(R Z401 u80 80),(R u96 (R u79 Z1587 79) 96),Z2813,(R Z4054 u106 106)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 Z1906 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z990,(R u107 Z2201 107),Z3609,Z990⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1228 96),Z2613,Z3986⟩,⟨Z469,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2856,Z4093⟩,⟨(R u79 Z764 79),(R u37 Z1961 37),Z3322,(R u79 Z764 79)⟩,⟨(R Z1041 u92 92),(R u37 Z2290 37),Z3666,(R Z1041 u92 92)⟩⟩,⟨⟨(R u36 Z159 36),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u36 Z2655 36),(R Z4012 u124 124)⟩,⟨Z541,(R u36 Z1772 36),Z2906,(R (R Z4122 u106 106) u126 126)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z2017 36),Z3446,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2354 u14 14),Z3774,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1154 u151 151),(R u79 Z2424 79),Z3909⟩,⟨(R u79 Z335 79),(R u96 (R u78 Z1540 78) 96),Z2767,(R Z4037 u90 90)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 (R Z1888 u5 5) 37),Z3178,(R Z4159 u126 126)⟩,⟨Z957,(R Z2062 u100 100),Z3521,Z957⟩⟩,⟨⟨(R u65 Z70 65),(R u96 Z1213 96),Z2478,Z3933⟩,⟨Z406,(R u79 Z1595 79),Z2823,Z4060⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z1911 37),(R (R Z3259 u123 123) u125 125),(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3613,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1245 57),(R (R Z2619 u59 59) u179 179),(R Z3995 u106 106)⟩,⟨Z479,(R u37 (R u1 Z1677 1) 37),Z2863,(R Z4097 u124 124)⟩,⟨(R u79 Z770 79),(R u101 Z1985 101),Z3327,(R u79 Z770 79)⟩,⟨(R u21 Z1049 21),(R u101 Z2311 101),Z3701,(R u21 Z1049 21)⟩⟩,⟨⟨Z172,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2665,Z4016⟩,⟨(R u107 (R u79 Z545 79) 107),(R u107 Z1809 107),Z2910,Z4136⟩,⟨Z883,(R u36 Z2024 36),Z3470,Z883⟩,⟨(R u21 Z1080 21),Z2382,Z3817,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1167 85),(R u79 Z2428 79),(R Z3915 u124 124)⟩,⟨Z353,(R (R Z1574 u15 15) u32 32),(R u114 Z2791 114),(R Z4044 u90 90)⟩,⟨Z606,(R u101 Z1892 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4163 u126 126)⟩,⟨Z970,(R Z2086 u43 43),Z3545,Z970⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1219 96),(R Z2486 u80 80),(R Z3937 u124 124)⟩,⟨(R u1 Z420 1),(R u96 Z1636 96),Z2837,Z4064⟩,⟨(R u78 Z705 78),(R u101 Z1934 101),(R u96 Z3299 96),(R u78 Z705 78)⟩,⟨Z1021,(R u107 Z2256 107),Z3644,Z1021⟩⟩,⟨⟨Z149,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2641 u113 113) u123 123),Z4003⟩,⟨(R u78 Z496 78),Z1712,(R (R Z2881 u64 64) u184 184),Z4101⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 Z1995 101),Z3422,(R (R u79 Z774 79) u80 80)⟩,⟨(R u21 Z1057 21),Z2332,Z3746,(R u21 Z1057 21)⟩⟩,⟨⟨Z179,(R u21 Z1449 21),(R u114 Z2677 114),Z4021⟩,⟨(R u107 (R u79 Z551 79) 107),(R u36 Z1825 36),(R u57 Z2925 57),Z4140⟩,⟨(R Z908 u50 50),(R u36 Z2030 36),Z3488,(R Z908 u50 50)⟩,⟨(R u85 Z1110 85),(R Z2406 u15 15),Z3824,(R u85 Z1110 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
