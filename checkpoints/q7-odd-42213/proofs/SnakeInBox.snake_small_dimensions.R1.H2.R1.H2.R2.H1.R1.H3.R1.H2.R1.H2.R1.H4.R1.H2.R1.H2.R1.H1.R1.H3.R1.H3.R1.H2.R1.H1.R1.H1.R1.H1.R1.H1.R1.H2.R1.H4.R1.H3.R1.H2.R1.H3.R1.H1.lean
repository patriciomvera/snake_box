import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s2596307 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11275624488) (lf 57349) (lf 57349)) (lf 7315234853) (lf 6241755149) (lf 4169459615997977296944)) (node (node (lf 1187977) (lf 136352327729216) (lf 1187977) (lf 1187977)) (lf 3959857203) (lf 1744981) (lf 9372081034554964132026)) (node (node (lf 12349259912) (lf 138555109113976) (lf 12349259912) (lf 12349259912)) (lf 11658900734477227950124) (lf 139103053717709) (lf 3350935)) (node (lf 12148056197) (lf 1630403) (lf 56631493189671) (lf 3211591))) (node (node (node (lf 1597587) (lf 876579) (lf 1597587) (lf 1597587)) (lf 4228259887) (lf 6375989319) (lf 2056439)) (node (node (lf 13892706439) (lf 1597552) (lf 13892706439) (lf 13892706439)) (lf 846777897163571364) (lf 51682885648454) (lf 9445872513900345000124)) (node (lf 14765211788) (lf 16980091061) (lf 123710025195735) (lf 3326231)) (node (lf 783718705347707014) (lf 56630687948871) (lf 62129454243881) (lf 3342685))) (node (node (node (lf 1105927) (lf 116559507521576) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 16040714383) (lf 16980549845)) (node (node (lf 3422724115) (lf 123159664394326) (lf 3422724115) (lf 3422724115)) (lf 136902151184565) (lf 6376087579) (lf 141304358887615)) (node (lf 122058542629014) (lf 17114341567) (lf 9371954918371161194702) (lf 3326245)) (node (lf 101716705222821) (lf 13356277897) (lf 62129722466349) (lf 3309933))) (node (node (node (lf 13356032135) (lf 126455917625396) (lf 13356032135) (lf 13356032135)) (lf 62125695639569) (lf 123709085556881) (lf 1153058410315284664)) (node (node (lf 1243039680132456452) (lf 15772467302) (lf 1243039680132456452) (lf 1243039680132456452)) (lf 12819341499) (lf 68725987057741) (lf 141304224555201)) (node (lf 1859747) (lf 141300197744817) (lf 140752589652176) (lf 3244349)) (node (lf 1433773) (lf 1794253) (lf 110621361578709332567834702) (lf 10939924496)))) (node (node (node (node (lf 155655) (lf 12886237248) (lf 155655) (lf 155655)) (lf 12685025453) (lf 14027432077) (lf 1007715)) (node (node (lf 9731940485) (lf 14228676692) (lf 9731940485) (lf 9731940485)) (lf 12550840499) (lf 50583239802900) (lf 68727731888189)) (node (lf 155037179535378) (lf 139101174472891) (lf 9298167940976811344076) (lf 3178765)) (node (lf 56628003282983) (lf 46734412128261) (lf 468430992672604198) (lf 3342663))) (node (node (node (lf 2483101701) (lf 917539) (lf 2483101701) (lf 2483101701)) (lf 7449468967) (lf 6375989263) (lf 2056419)) (node (node (lf 44532435656713) (lf 16913031292) (lf 44532435656713) (lf 44532435656713)) (lf 1098981675319574692) (lf 122609976631495) (lf 2089087)) (node (lf 14765490316) (lf 4362592315) (lf 140202833862871) (lf 3326235)) (node (lf 22542605918217) (lf 12027736546106338197510) (lf 1925227) (lf 3293535))) (node (node (node (lf 2617434119) (lf 11275165736) (lf 2617434119) (lf 2617434119)) (lf 35737416622121) (lf 62127843434513) (lf 16443416757)) (node (node (lf 5570224147) (lf 14362214486) (lf 5570224147) (lf 5570224147)) (lf 12953526441) (lf 16846135515) (lf 9445881521099733975230)) (node (lf 53330676293649) (lf 1581121) (lf 53332689952801) (lf 3309863)) (node (lf 828759099802173604) (lf 114362498449544) (lf 16980484301) (lf 3260783))) (node (node (node (lf 1188959098322862084) (lf 136351522422836) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 106114751783081) (lf 5839167571) (lf 2056315)) (node (node (lf 1252047976952643590) (lf 139653412798566) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 16845856923) (lf 123709890978005) (lf 1157564759124213952)) (node (lf 29140078338053) (lf 141300197695665) (lf 15906414757) (lf 3162431)) (node (lf 1433763) (lf 1925327) (lf 140203773452495) (lf 9664225296)))) (node (node (node (node (lf 1106053) (lf 1597603) (lf 1106053) (lf 1106053)) (lf 11611185293) (lf 15906611405) (lf 811059)) (node (node (lf 13758472325) (lf 15033983072) (lf 13758472325) (lf 13758472325)) (lf 1482805) (lf 120960574963908) (lf 68727664771132)) (node (lf 1794203) (lf 106115557138605) (lf 53332690001999) (lf 3178773)) (node (lf 3154436103) (lf 13758931077) (lf 131407143297191) (lf 3260747))) (node (node (node (lf 4630814725) (lf 16912449571) (lf 4630814725) (lf 4630814725)) (lf 11879702695) (lf 14966989007) (lf 1859763)) (node (node (lf 2951695242168969052172) (lf 123159530176596) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 3422871575) (lf 1108003719927611542) (lf 69827176546398)) (node (lf 12819062927) (lf 69823350956079) (lf 17114603743) (lf 3277089)) (node (lf 468400752277372964) (lf 15503909063) (lf 1007723) (lf 3195235))) (node (node (node (lf 10134560903) (lf 138549740404776) (lf 10134560903) (lf 10134560903)) (lf 62125695688721) (lf 62128917192721) (lf 17114783975)) (node (node (lf 14161207443) (lf 126458870415456) (lf 14161207443) (lf 14161207443)) (lf 1116998273120764072) (lf 14698569883) (lf 141304359002361)) (node (lf 1335331) (lf 35738221944865) (lf 53332622835744) (lf 3244331)) (node (lf 828759099802157192) (lf 13960249480) (lf 1957999) (lf 3252619))) (node (node (node (lf 11342520455) (lf 13087801408) (lf 11342520455) (lf 11342520455)) (lf 97318390276241) (lf 5839151123) (lf 8523833435)) (node (node (lf 1761431) (lf 16644923512) (lf 1761431) (lf 1761431)) (lf 68723839311931) (lf 14832853205) (lf 3187075)) (node (lf 95119098552453) (lf 1153027620231119024) (lf 134155586797732) (lf 3350935)) (node (lf 1925307) (lf 1679437) (lf 1144045712696983758) (lf 123154966773776)))) (node (node (node (node (lf 1204359) (lf 14362632278) (lf 1204359) (lf 1204359)) (lf 15906218125) (lf 1695823) (lf 2056437)) (node (node (lf 9731956871) (lf 1925187) (lf 9731956871) (lf 9731956871)) (lf 29140413874196) (lf 134155184283844) (lf 141304224653501)) (node (lf 14698373275) (lf 139101174472877) (lf 69825364418639) (lf 3326229)) (node (lf 96218610196615) (lf 14295867589) (lf 1108012517094375590) (lf 3342673))) (node (node (node (lf 11074117765) (lf 98967321215016) (lf 11074117765) (lf 11074117765)) (lf 12819226791) (lf 16040714439) (lf 2040053)) (node (node (lf 936828446616682632) (lf 14227996756) (lf 936828446616682632) (lf 936828446616682632)) (lf 3355754518) (lf 6376104027) (lf 572024230268092478)) (node (lf 14966841495) (lf 12953575611) (lf 140202699579599) (lf 3195173)) (node (lf 97318121824421) (lf 118211393151111) (lf 2056427) (lf 3342697))) (node (node (node (lf 11208351879) (lf 13087703092) (lf 11208351879) (lf 11208351879)) (lf 62126769446957) (lf 14027448465) (lf 141303956299961)) (node (node (lf 46732801122323) (lf 136354475212896) (lf 46732801122323) (lf 46732801122323)) (lf 8254890043) (lf 68725987057755) (lf 141304358969537)) (node (lf 811043) (lf 35738154827808) (lf 123709958095056) (lf 3178801)) (node (lf 385059) (lf 876635) (lf 69826572574799) (lf 3277179))) (node (node (node (lf 11342520453) (lf 126456722931776) (lf 11342520453) (lf 11342520453)) (lf 797232803100295312) (lf 14698602707) (lf 16980599003)) (node (node (lf 12416376969) (lf 17047576702) (lf 12416376969) (lf 12416376969)) (lf 68723839311917) (lf 15101305045) (lf 3260675)) (node (lf 11342749829) (lf 581699) (lf 61029942616135) (lf 3260741)) (node (lf 4094042157) (lf 6241755205) (lf 62129856946225) (lf 136349106503696))))) (node (node (node (node (node (lf 155653) (lf 12080021539) (lf 155653) (lf 155653)) (lf 4094009357) (lf 14027432133) (lf 508967238280806448)) (node (node (lf 11342585993) (lf 138551351017536) (lf 11342585993) (lf 11342585993)) (lf 3557187603) (lf 51132995624981) (lf 2072701)) (node (node (lf 12349259912) (lf 139654620758136) (lf 12349259912) (lf 12349259912)) (lf 11658900736126696718380) (lf 14832804045) (lf 3178761)) (node (lf 6641602578041397330052) (lf 1728707) (lf 61029808136231) (lf 3227975))) (node (node (node (lf 873787397950718084) (lf 1925155) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449485359) (lf 7449731143) (lf 2023651)) (node (node (lf 13892968591) (lf 16643981379) (lf 13892968591) (lf 13892968591)) (lf 9002857885867424759972) (lf 51682885648406) (lf 9445872513899808129212)) (node (lf 14765490330) (lf 16980091053) (lf 140202833862875) (lf 3162395)) (node (lf 1035923583015338118) (lf 56630151012359) (lf 66527500754985) (lf 3211615))) (node (node (node (lf 1543577607) (lf 117659019165736) (lf 1543577607) (lf 1543577607)) (lf 16040452239) (lf 8781650092566125265038) (lf 16980549813)) (node (node (lf 5570207763) (lf 126458199326806) (lf 5570207763) (lf 5570207763)) (lf 12416622761) (lf 4501428942933745877018) (lf 141304358756543)) (node (lf 122058542629006) (lf 17114325179) (lf 1843297) (lf 3211559)) (node (lf 97318121808009) (lf 14027382921) (lf 68726792233005) (lf 3342701))) (node (node (node (lf 7305658333200028598407) (lf 12080472116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446929) (lf 15101206673) (lf 136905708437688)) (node (node (lf 1237015) (lf 15435956326) (lf 1237015) (lf 1237015)) (lf 12685107355) (lf 68725718556749) (lf 141303956119745)) (node (lf 1351717) (lf 106115557171377) (lf 1859683) (lf 3277117)) (node (lf 1417379) (lf 1925325) (lf 110620845065368920025317422) (lf 92368640737296)))) (node (node (node (node (lf 286739) (lf 548899) (lf 286739) (lf 286739)) (lf 11879686285) (lf 14832738501) (lf 1007699)) (node (node (lf 11611021453) (lf 14362001475) (lf 11611021453) (lf 11611021453)) (lf 12148170899) (lf 46734747664404) (lf 68726792364093)) (node (lf 155037179789339) (lf 12685107381) (lf 1826911) (lf 3244301)) (node (lf 2751782919) (lf 1459208065340948484) (lf 495453140528185382) (lf 3162443))) (node (node (node (lf 4630585349) (lf 1335408) (lf 4630585349) (lf 4630585349)) (lf 4228243471) (lf 7449731087) (lf 2056403)) (node (node (lf 44533509398537) (lf 17046683715) (lf 44533509398537) (lf 44533509398537)) (lf 1098981675520925860) (lf 1108007568553951430) (lf 69827243663455)) (node (lf 10403111055) (lf 69823350956091) (lf 15101321431) (lf 3178785)) (node (lf 57727112241189) (lf 14430101703) (lf 893035) (lf 3318163))) (node (node (node (lf 4764917767) (lf 15771959336) (lf 4764917767) (lf 4764917767)) (lf 26941189333009) (lf 62128917192781) (lf 17114800375)) (node (node (lf 3025491222364862709779) (lf 136353804124246) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 136902151184553) (lf 14832853147) (lf 9445881521099197104318)) (node (lf 158333969637392) (lf 35738356260913) (lf 53332555735073) (lf 3326247)) (node (lf 792726454291169416) (lf 114362498449544) (lf 16980484269) (lf 3285391))) (node (node (node (lf 1188972292462395396) (lf 138550545711156) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 97318524493969) (lf 6107603027) (lf 8523849851)) (node (node (lf 1237139) (lf 917611) (lf 1237139) (lf 1237139)) (lf 9224227824150620029082) (lf 139103322218715) (lf 1157564758855778496)) (node (lf 10773096719422698307588) (lf 869299194305118384) (lf 134156258132164) (lf 3211583)) (node (lf 1532079) (lf 1794243) (lf 140203773452463) (lf 13087408144)))) (node (node (node (node (lf 1204357) (lf 14227767331) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 14832738445) (lf 679987)) (node (node (lf 13758734477) (lf 15435874371) (lf 13758734477) (lf 13758734477)) (lf 33538661720085) (lf 134155184283858) (lf 68726725247036)) (node (lf 14698111123) (lf 12953559221) (lf 69825498701911) (lf 3227925)) (node (lf 6912598055) (lf 1745093) (lf 1108016365720846534) (lf 3293515))) (node (node (node (lf 9463472261) (lf 16912769148) (lf 9463472261) (lf 9463472261)) (lf 12819243183) (lf 16040730831) (lf 1728691)) (node (node (lf 97316511015053) (lf 126458065109076) (lf 97316511015053) (lf 97316511015053)) (lf 4228177943) (lf 1108007568553853078) (lf 69827176546366)) (node (lf 14966546575) (lf 8523341883) (lf 140202699612375) (lf 3293473)) (node (lf 468396903785332744) (lf 14430036103) (lf 1941739) (lf 3228003))) (node (node (node (lf 11208302727) (lf 139649252048936) (lf 11208302727) (lf 11208302727)) (lf 35737416605737) (lf 12396716473473078771788) (lf 17114783959)) (node (node (lf 12013756563) (lf 15033262176) (lf 12013756563) (lf 12013756563)) (lf 1531963) (lf 9224371956933029675162) (lf 141304359002337)) (node (lf 303139) (lf 35738289143856) (lf 53332488618016) (lf 3260715)) (node (lf 385069) (lf 647245) (lf 69826572574823) (lf 3187075))) (node (node (node (lf 1122439) (lf 116561118134336) (lf 1122439) (lf 1122439)) (lf 106114751766673) (lf 14430150867) (lf 8523833403)) (node (node (lf 14429642887) (lf 16912449643) (lf 14429642887) (lf 14429642887)) (lf 68723570860085) (lf 16980353243) (lf 3195139)) (node (lf 11611218085) (lf 1153027620096901296) (lf 1099008066618687652) (lf 3178821)) (node (lf 1053944579064430754) (lf 5436448837) (lf 1076488969238724782) (lf 126453501706256)))) (node (node (node (node (lf 1335431) (lf 15033172003) (lf 1335431) (lf 1335431)) (lf 8707709976289488437388) (lf 5436465223) (lf 2007267)) (node (node (lf 11745239183) (lf 1597547) (lf 11745239183) (lf 11745239183)) (lf 32988905898004) (lf 1761367) (lf 141304224522429)) (node (lf 12684845197) (lf 16980123837) (lf 12913153249393756520526) (lf 3211543)) (node (lf 127005338443943) (lf 13758931077) (lf 1108016365720617126) (lf 3178845))) (node (node (node (lf 13221601413) (lf 105564391079976) (lf 13221601413) (lf 13221601413)) (lf 11745419407) (lf 13893165199) (lf 16712114389)) (node (node (lf 936845489248256136) (lf 136353669906516) (lf 936845489248256136) (lf 936845489248256136)) (lf 4161060886) (lf 8255152219) (lf 141304358985967)) (node (lf 14966841487) (lf 140200686117051) (lf 14967038159) (lf 3227941)) (node (lf 101716705222823) (lf 127008023044231) (lf 1941613) (lf 3178861))) (node (node (node (lf 13355835527) (lf 116560312827956) (lf 13355835527) (lf 13355835527)) (lf 62125695672337) (lf 123709085573265) (lf 141303956283577)) (node (node (lf 46732801122309) (lf 138553498501216) (lf 46732801122309) (lf 46732801122309)) (lf 4228341787) (lf 68725718605909) (lf 141304358772929)) (node (lf 1351843) (lf 106115691421873) (lf 140752589668572) (lf 3211569)) (node (lf 483375) (lf 12175328519692063703106) (lf 69826572574767) (lf 3309947))) (node (node (node (lf 1122437) (lf 12885778496) (lf 1122437) (lf 1122437)) (lf 864788446912544912) (lf 14430134419) (lf 16980598971)) (node (node (lf 12349259912) (lf 16643981424) (lf 12349259912) (lf 12349259912)) (lf 68723570810925) (lf 139103322218701) (lf 3293443)) (node (lf 99517413499013) (lf 680003) (lf 57731273252903) (lf 3293509)) (node (lf 7315267629) (lf 7315497029) (lf 62129722499121) (lf 138548129792016))))) (node (node (node (node (node (lf 286725) (lf 12080930868) (lf 286725) (lf 286725)) (lf 7315365933) (lf 14832771277) (lf 508967238012370992)) (node (node (lf 1384585) (lf 139650862661696) (lf 1384585) (lf 1384585)) (lf 483379) (lf 51132995510293) (lf 68727732019293)) (node (node (lf 1507464) (lf 139654889193596) (lf 1507464) (lf 1507464)) (lf 106115557187765) (lf 16980353237) (lf 3211529)) (node (lf 1368103) (lf 1859779) (lf 495453140528414790) (lf 3260743))) (node (node (node (lf 1089541) (lf 1335403) (lf 1089541) (lf 1089541)) (lf 4228243495) (lf 5302181903) (lf 2023635)) (node (node (lf 927837190414786694) (lf 16644595832) (lf 927837190414786694) (lf 927837190414786694)) (lf 1098981675520925874) (lf 47834259308566) (lf 9335178535360133824700)) (node (lf 120958896783500) (lf 9298023808194401697964) (lf 15101321435) (lf 3277083)) (node (lf 1384489) (lf 56630687883271) (lf 66528037642281) (lf 3244383))) (node (node (node (lf 2617319431) (lf 123156577386536) (lf 2617319431) (lf 2617319431)) (lf 8781505959783715618958) (lf 1712209) (lf 2007253)) (node (node (lf 1812127763) (lf 14362173526) (lf 1812127763) (lf 1812127763)) (lf 136901614280873) (lf 14967087323) (lf 9445881521099734106334)) (node (lf 122058542596238) (lf 17114325167) (lf 53332690051153) (lf 3227943)) (node (lf 101716168319113) (lf 14027366537) (lf 13429734148749316948012) (lf 3211631))) (node (node (node (lf 1122313) (lf 15772057652) (lf 1122313) (lf 1122313)) (lf 91880723694654925561987088) (lf 1008921229322190992) (lf 140754200477880)) (node (node (lf 5838659603) (lf 136354877866086) (lf 5838659603) (lf 5838659603)) (lf 12819325083) (lf 12839366271999406669900) (lf 1157564759124410592)) (node (lf 29140078370853) (lf 141300197728441) (lf 13060772241828601151522) (lf 3309885)) (node (lf 1532077) (lf 1695939) (lf 110621361578709332567638062) (lf 98965710602256)))) (node (node (node (node (lf 548883) (lf 1597475) (lf 548883) (lf 548883)) (lf 15906250925) (lf 15906480325) (lf 1007667)) (node (node (lf 13758505101) (lf 14362894422) (lf 13758505101) (lf 13758505101)) (lf 12550824083) (lf 50583239688212) (lf 68727664902236)) (node (lf 1269907) (lf 139100906021045) (lf 53332690034775) (lf 3211535)) (node (lf 6912548903) (lf 14295867589) (lf 495452590436827174) (lf 3195211))) (node (node (node (lf 2483200005) (lf 16643981347) (lf 2483200005) (lf 2483200005)) (lf 7449600047) (lf 4058707078566841466894) (lf 2056371)) (node (node (lf 2951623176328392572936) (lf 17047249022) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 4228276263) (lf 999917328870719638) (lf 69827243532351)) (node (lf 12819062935) (lf 4362592303) (lf 140202833862863) (lf 3211553)) (node (lf 26940786647049) (lf 15503843527) (lf 909419) (lf 3342687))) (node (node (node (lf 4765048839) (lf 11275206696) (lf 4765048839) (lf 4765048839)) (lf 62125695688745) (lf 53331750395921) (lf 16712130791)) (node (node (lf 10403111059) (lf 138552827412566) (lf 10403111059) (lf 10403111059)) (lf 16711688377) (lf 16846151899) (lf 9445881518900173848766)) (node (lf 158336117121040) (lf 35738356260897) (lf 53332622934096) (lf 3162411)) (node (lf 828755251310133384) (lf 13289160840) (lf 15906480301) (lf 3309935))) (node (node (node (lf 9731907719) (lf 139650057355316) (lf 9731907719) (lf 9731907719)) (lf 106114751783057) (lf 5704933395) (lf 8389615707)) (node (node (lf 14429642899) (lf 1925232) (lf 14429642899) (lf 14429642899)) (lf 1548349) (lf 15101305051) (lf 1157563659344150720)) (node (lf 10773132750418740527108) (lf 1153027620231151800) (lf 134156258132132) (lf 3277119)) (node (lf 1925295) (lf 1925339) (lf 131407143362735) (lf 116557896908816)))) (node (node (node (node (lf 1335429) (lf 14228414548) (lf 1335429) (lf 1335429)) (lf 12684992653) (lf 15906480269) (lf 67076786634802)) (node (node (lf 918828891648401540) (lf 15436636262) (lf 918828891648401540) (lf 918828891648401540)) (lf 32988906012708) (lf 134154714497220) (lf 141304224719037)) (node (lf 12550627475) (lf 139101174472885) (lf 69825498701903) (lf 3277077)) (node (lf 6912532487) (lf 14295801989) (lf 1108016365720846502) (lf 3342667))) (node (node (node (lf 11074084997) (lf 17046683683) (lf 11074084997) (lf 11074084997)) (lf 11879702671) (lf 14027448463) (lf 9224480056518695862450)) (node (node (lf 114910844559501) (lf 14227955796) (lf 114910844559501) (lf 114910844559501)) (lf 4161159206) (lf 9076798001593970114710) (lf 69827176415294)) (node (lf 14966841499) (lf 8523341871) (lf 14967070935) (lf 3326241)) (node (lf 468400752277372936) (lf 15503777927) (lf 1958123) (lf 3309923))) (node (node (node (lf 13355786375) (lf 105565196386356) (lf 13355786375) (lf 13355786375)) (lf 26941055115281) (lf 12396644407632502292496) (lf 16577781975)) (node (node (lf 14161240211) (lf 15772418144) (lf 14161240211) (lf 14161240211)) (lf 4228358203) (lf 1810525) (lf 141304359002305)) (node (lf 319523) (lf 35738289143840) (lf 141302345490641) (lf 3309867)) (node (lf 368675) (lf 745549) (lf 62129856897103) (lf 3195259))) (node (node (node (lf 9731907717) (lf 117660629778496) (lf 9731907717) (lf 9731907717)) (lf 106114751733905) (lf 14698586323) (lf 114248139091603012690067514)) (node (node (lf 14429642899) (lf 16913358972) (lf 14429642899) (lf 14429642899)) (lf 35738221977645) (lf 123709890928845) (lf 3227907)) (node (lf 99517145063557) (lf 1597507) (lf 134156257886372) (lf 3195205)) (node (lf 1417261) (lf 6241787981) (lf 1144045712696787118) (lf 15771762704)))) (node (node (node (node (lf 1597575) (lf 15033720928) (lf 1597575) (lf 1597575)) (lf 1433647) (lf 6376005711) (lf 2007251)) (node (node (lf 13892722831) (lf 1925315) (lf 13892722831) (lf 13892722831)) (lf 101716973740197) (lf 52232641470487) (lf 9445872513900345131228)) (node (lf 14832607387) (lf 12685058221) (lf 12913288357932669026382) (lf 3277079)) (node (lf 127004935774343) (lf 14295801989) (lf 9076870067985174806694) (lf 3244381))) (node (node (node (lf 13221798021) (lf 11274838056) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 16040845519) (lf 16712114357)) (node (node (lf 936845489248239752) (lf 138552693194836) (lf 936845489248239752) (lf 936845489248239752)) (lf 106115288703145) (lf 6376087635) (lf 141304358985951)) (node (lf 104463940632718) (lf 12953575599) (lf 17114587351) (lf 3260709)) (node (lf 97318121824393) (lf 8486466157489704943750) (lf 68727060930637) (lf 3244397))) (node (node (node (lf 11208417415) (lf 117659824472116) (lf 11208417415) (lf 11208417415)) (lf 35737416572945) (lf 15101206733) (lf 140754200477940)) (node (node (lf 1243022085866012676) (lf 139653010145376) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 8254906427) (lf 53332555767885) (lf 141304224751841)) (node (lf 1368227) (lf 106115691389105) (lf 1153045214564942032) (lf 3244337)) (node (lf 483363) (lf 1695949) (lf 69826438291535) (lf 3342715))) (node (node (node (lf 11342520453) (lf 15772155968) (lf 11342520453) (lf 11342520453)) (lf 1466419) (lf 14698569875) (lf 17114816731)) (node (node (lf 1228936) (lf 16912449648) (lf 1228936) (lf 1228936)) (lf 11658630518499585720364) (lf 15101305037) (lf 3318163)) (node (lf 12148121765) (lf 811075) (lf 61029808365639) (lf 3342661)) (node (lf 4094009381) (lf 5167947789) (lf 508967238281003088) (lf 139647641436176))))) (node (node (node (node (node (lf 548869) (lf 12885426211) (lf 548869) (lf 548869)) (lf 11879686309) (lf 15906513101) (lf 508966138500743216)) (node (node (lf 1207006484530044932) (lf 14227767363) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 417811) (lf 50583239802948) (lf 68727732019261)) (node (lf 155035032051730) (lf 12953559227) (lf 16980353229) (lf 3293449)) (node (lf 3154452519) (lf 1613893) (lf 495453140528414758) (lf 3293511))) (node (node (node (lf 1409359877) (lf 1925283) (lf 1409359877) (lf 1409359877)) (lf 3154436111) (lf 7449862223) (lf 2023603)) (node (node (lf 1187857) (lf 16912449603) (lf 1187857) (lf 1187857)) (lf 1098979476296319140) (lf 51682885550102) (lf 9445872510601273245884)) (node (lf 120958896783500) (lf 1564735) (lf 123710025162959) (lf 3293467)) (node (lf 26940786663461) (lf 12027664488512300269574) (lf 1621361843598311464) (lf 3277151))) (node (node (node (lf 4764803079) (lf 126455112319016) (lf 4764803079) (lf 4764803079)) (lf 1450033) (lf 62128917192783) (lf 2007221)) (node (node (lf 3422740499) (lf 15772336214) (lf 3422740499) (lf 3422740499)) (lf 16711622837) (lf 14832853203) (lf 9445881521099734106302)) (node (lf 999903581216882830) (lf 1144019871287689390) (lf 53332690051105) (lf 3260711)) (node (lf 6789194545579406164104) (lf 13960265924) (lf 13429788191944845393964) (lf 3244399))) (node (node (node (lf 22541129293829) (lf 12080513076) (lf 22541129293829) (lf 22541129293829)) (lf 91882494649641645491191824) (lf 1728595) (lf 140754200461496)) (node (node (lf 5838659591) (lf 138553901154406) (lf 5838659591) (lf 5838659591)) (lf 12550824091) (lf 12839492374438441861196) (lf 1157564759124410560)) (node (lf 29139809902597) (lf 141300197728433) (lf 1892579) (lf 3326269)) (node (lf 1925293) (lf 1794255) (lf 110621361574202983892762670) (lf 105562780467216)))) (node (node (node (node (lf 9518817198302440767492) (lf 1335363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992677) (lf 13758931085) (lf 811091)) (node (node (lf 11610988677) (lf 15033172035) (lf 11610988677) (lf 11610988677)) (lf 837768498751226002) (lf 1098999269653364932) (lf 68727664902204)) (node (lf 1532059) (lf 16980091067) (lf 69825498701915) (lf 3244303)) (node (lf 56627600613383) (lf 1679557) (lf 127008828350631) (lf 3244363))) (node (node (node (lf 4630683653) (lf 16644333688) (lf 4630683653) (lf 4630683653)) (lf 4058562945784431820814) (lf 14027448519) (lf 1859795)) (node (node (lf 2951695233922430500872) (lf 117661971955796) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 4228276247) (lf 1108007568553951382) (lf 69826438225983)) (node (lf 14966546583) (lf 8523358271) (lf 15101321423) (lf 3244321)) (node (lf 216195324652584968) (lf 13893165191) (lf 876643) (lf 3162467))) (node (node (node (lf 9597689991) (lf 136350717116456) (lf 9597689991) (lf 9597689991)) (lf 62126769446959) (lf 62127843418129) (lf 16712130775)) (node (node (lf 12013723795) (lf 139652339056726) (lf 12013723795) (lf 12013723795)) (lf 16711622825) (lf 14967070875) (lf 9408965512754617893054)) (node (lf 158336117375009) (lf 35738356162593) (lf 53332622934048) (lf 3195179)) (node (lf 828759099802173576) (lf 13960265864) (lf 1135037413930401964) (lf 3342703))) (node (node (node (lf 9731907719) (lf 12885450816) (lf 9731907719) (lf 9731907719)) (lf 106114751766697) (lf 6107619411) (lf 8389615675)) (node (node (lf 1237127) (lf 16643981419) (lf 1237127) (lf 1237127)) (lf 35738222026805) (lf 139103053766869) (lf 3162371)) (node (lf 99517413531813) (lf 1153027620231151792) (lf 129757540286628) (lf 3326271)) (node (lf 1532067) (lf 1053962173398220994) (lf 140203773255855) (lf 117657408552976)))) (node (node (node (node (lf 1597573) (lf 14362001443) (lf 1597573) (lf 1597573)) (lf 15906349229) (lf 8707854109071898083468) (lf 2023669)) (node (node (lf 1216014783430647814) (lf 876611) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 32988906012692) (lf 1098999269653364932) (lf 141304224653533)) (node (lf 14698111123) (lf 12953559213) (lf 69825364451415) (lf 3293461)) (node (lf 88859811084653856798556166) (lf 1613957) (lf 1071983720075411622) (lf 3211601))) (node (node (node (lf 13221568645) (lf 17046986878) (lf 13221568645) (lf 13221568645)) (lf 16040468655) (lf 14966972615) (lf 16980582645)) (node (node (lf 792713258540826760) (lf 15772319828) (lf 792713258540826760) (lf 792713258540826760)) (lf 4161159190) (lf 1794139) (lf 69826371108926)) (node (lf 12819030159) (lf 11732696719620923932718) (lf 17114587355) (lf 3178789)) (node (lf 468400752277356552) (lf 127008023109831) (lf 1925347) (lf 3342691))) (node (node (node (lf 10134610055) (lf 12080144436) (lf 10134610055) (lf 10134610055)) (lf 62125695672361) (lf 15101206735) (lf 2039929)) (node (node (lf 945853788618670227) (lf 15033303136) (lf 945853788618670227) (lf 945853788618670227)) (lf 4094124083) (lf 53332555817045) (lf 141304358969569)) (node (lf 417827) (lf 35738289045536) (lf 141302345474257) (lf 3326251)) (node (lf 483373) (lf 745551) (lf 62129856897071) (lf 3219847))) (node (node (node (lf 9731907717) (lf 123158187999296) (lf 9731907717) (lf 9731907717)) (lf 864788446912544936) (lf 14295916691) (lf 17114833147)) (node (node (lf 14429642887) (lf 17046683755) (lf 14429642887) (lf 14429642887)) (lf 68723839311925) (lf 139103322218709) (lf 3252619)) (node (lf 12148088997) (lf 565315) (lf 1892455) (lf 3227973)) (node (lf 3288703013) (lf 7315529805) (lf 62129856946281) (lf 9664593936)))) (node (node (node (node (lf 1335443) (lf 15436374118) (lf 1335443) (lf 1335443)) (lf 3288719399) (lf 7449747535) (lf 2007219)) (node (node (lf 11745222791) (lf 917571) (lf 11745222791) (lf 11745222791)) (lf 103916265447589) (lf 52232641372183) (lf 9445872513900345131196)) (node (lf 12617728140) (lf 139100905971885) (lf 12913288357382577635406) (lf 3293463)) (node (lf 127005338427527) (lf 1630279) (lf 66528037642343) (lf 3277149))) (node (node (node (lf 882795696314450053) (lf 13087604776) (lf 882795696314450053) (lf 882795696314450053)) (lf 12819226767) (lf 14966972559) (lf 2072821)) (node (node (lf 1543675923) (lf 139652204838996) (lf 1543675923) (lf 1543675923)) (lf 12953526453) (lf 8255168603) (lf 141304358887647)) (node (lf 122056126677134) (lf 140200686117039) (lf 17114587343) (lf 3309861)) (node (lf 101716168335497) (lf 14027382981) (lf 68727060930605) (lf 3260781))) (node (node (node (lf 13355901063) (lf 123157382692916) (lf 13355901063) (lf 13355901063)) (lf 62126769446953) (lf 14027432081) (lf 1153058410315284664)) (node (node (lf 1243039678052057092) (lf 15435915366) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 4501284810151336230938) (lf 68725987057749) (lf 141304224751809)) (node (lf 1466531) (lf 141300197744825) (lf 140752589668560) (lf 3178813)) (node (lf 10994736881380318609442) (lf 1679555) (lf 69826438291503) (lf 9663963152))) (node (node (node (lf 11342585993) (lf 12885819456) (lf 11342585993) (lf 11342585993)) (lf 434227) (lf 8043744303020015894674) (lf 17114816699)) (node (node (lf 1507478) (lf 17046683760) (lf 1507478) (lf 1507478)) (lf 11658900736126696767532) (lf 16980386013) (lf 3326211)) (node (lf 11611185285) (lf 1614019) (lf 61029808365607) (lf 3162439)) (node (lf 3020201997) (lf 7315628109) (lf 508967238281003056) (lf 11274616867))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x128233ac5b10ce9 0x1a92483c3a10a22 0x187c15549098a0a 0x5ec18e82a18542) (w 0x24360ba82a09217 0x128a487c66b0d69 0x84408f491188d2 0x182c2434913841e)) (q (w 0xcfc0f949158d1a 0x182c35a433b8676 0x1cc03d8022922f 0x246e20780949233) (w 0x1a8e35386190d45 0xc4c353c2bf0549 0x194c29c84aa923b 0x162430882b8923f))) (q (q (w 0x15bc30d85749243 0x15d60c382b48adf 0x1d440b581df066a 0x1bd437886f70e6e) (w 0x292491c00f0dde 0x13141f749258486 0x249e08f81230826 0x1b12494c5d30d65)) (q (w 0xada495c6250c56 0x14941f7492d8c1a 0x184c251492f8a5e 0x126430e84909263) (w 0x126613f82b68923 0x1222499c6770d39 0x194c257493588d2 0x47a49cc0f1126f)))) (q (q (q (w 0x3bc011493b821a 0x1894259493d81d6 0x149c1d584ad895a 0x24fe1ca84948967) (w 0x20ea3a3c7cb0e8d 0x24ca4a0c881059e 0x2402499c6370da2 0x21da4a1c63d0c86)) (q (w 0x220a4a2c6df0dba 0x251e4a288db0dc6 0x252616182bf1075 0x252e19c833d03e5) (w 0x253633b86d50d41 0x220a4a7c2cd1281 0x22124a8c6d90da2 0x254e4a889050dbe))) (q (q (w 0x199633386170cc9 0x213a333c7d70f19 0x25064a0894f0592 0x1a823dfc7cb0f7d) (w 0x190c4a6494f8cee 0x11a42504955862a 0x256631b865c92af 0x14c44adc6db0ab5)) (q (w 0xb0c163884e92bb 0x25862cf860492bf 0x22024b1c3b300c5 0x254c48089030daa) (w 0x259e1d8859892cb 0x12ba4b4c3b10961 0x182c358496b8a56 0x21a24b7c4a112db))))) (q (q (q (q (w 0x25c64af8839059e 0x124a4b9c6770d3d 0xecc25649758c92 0x25e619786b492ef) (w 0xa924bdc6d3129d 0x1c6c074497d8c4e 0x260613781f292ff 0x89e11582270569)) (q (w 0xa624c1c38d0921 0x16ec352498584fe 0x193c467498789aa 0x18dc43549898c96) (w 0x14f4256498b8c7a 0x1bf637e871e931b 0x22ea38fc1850569 0x20e24c7c6370c82))) (q (q (w 0x26464a488550592 0xf6c3aa87ab0f25 0x18dc434499383be 0xa2c15249958c86) (w 0x1094215896e932f 0x25be1d980228857 0x190c4ccc3150d41 0x26761a083709337)) (q (w 0x267e26a82ed0d41 0x1d5e0ef87010ead 0x5124d0c9170941 0x190c35049a38682) (w 0x19ec0f949a58642 0x26a61938356934f 0x124a49cc53d1271 0xfba4d5c5050c82)))) (q (q (q (w 0xf3a4d6c4f10a06 0x1c824d7c3cd0806 0x81c0f947218e02 0x20bc45280229363) (w 0x26ce234848a914b 0x197a24bc633092d 0xe044b749b58da2 0x56c0ae81cc92df)) (q (w 0xce410681f2936f 0x14ac2564339867a 0x26e633886b4867b 0x77a4ddc6130915) (w 0x192c33047558eaa 0x26fe298855e937b 0x270642282cf11b1 0x26924e1c4cb0ab5))) (q (q (w 0x102c1f749c589fe 0x157c2b08437098a 0x11f408984d2938f 0x268e29889a28227) (w 0x24f24e4c9170945 0x272e0788819111a 0x24f644488151279 0x124a4e6c31b06e5)) (q (w 0x140c4c149ad935a 0x26b423a83ef139f 0xf442028490935b 0x11dc1f78919071a) (w 0xe4c24a49d188ea 0x27461c089d113a7 0x40a4eac08101f9 0x1af434049d78102)))))) (q (q (q (q (q (w 0x13360f681eb099a 0x14f449c862b0d9d 0x276633586908d7b 0x100c4edc4070ad5) (w 0x277e19782b493bb 0xa524f0c6390cc5 0x133c2a049e384fe 0x27960a2813d086e)) (q (w 0x27460ae83ad13a1 0x77c38887d30e99 0x18cc17549e781be 0x27ae1c9857093d3) (w 0x178c1ed86670f89 0x6c40b1856c93db 0x27c6306897893df 0x27d628989f393be))) (q (q (w 0x1bd24fbc6770d89 0x3c3a889f98fa2 0x27f61c3856a93f7 0x84c2e749ff8b76) (w 0x7ca500c56b0ae2 0x1e3a186c30d063e 0x27e61ed800f13f2 0x1282501c0310365)) (q (w 0x16ec2b54a058a26 0x121c4ff868c940f 0x2826197835693ff 0x134a505c11109a5) (w 0x15aa506c11109e6 0x19ec31a4a0f8b92 0x9fc15a4a11851a 0xc3c19181f29427)))) (q (q (q (w 0x285e0bb856c942b 0x51409f82e5068d 0x1bfe38086fe9433 0x18d2380c28b01ad) (w 0x406e4a1b8cfa 0x27f64fe8486943b 0xe2a50fc07707a1 0x1e2c510c6f10ee6)) (q (w 0x19a435a4a2387b6 0x1a32513c327144b 0xcbc5094a298cd6 0x28b628584a09457) (w 0x281e3358a070d19 0x1a42517c3270569 0x18e432e4a318cd2 0x28d61d8885c9467))) (q (q (w 0x7ca51bc6390cbd 0x16fc3474a398cfe 0xdc418b894a9477 0x1bd40074a3d86e6) (w 0x18e42b546f58dee 0x28fe08781408def 0x60a520c4691409 0xfec3464a43807a)) (q (w 0x1bc43dd85c4948b 0x7ca523c3db0f16 0x27ec0ef4a498336 0x1d463a881de93f7) (w 0x1a32525c6110569 0xf6a526c4890c16 0xc140f9478f8f1e 0xc7418581f2860b))))) (q (q (q (q (w 0x29463058690949f 0x1b4447e4a53890e 0x14dc5054a5591fe 0x17342b64a0b8cfa) (w 0x296623d8a1094af 0x4a2069c0d3051d 0x172c3524a5b8112 0x297e2e5856c94bb)) (q (w 0x1ad2530c3870915 0x1bbc0074a638c1a 0x4340a046f18de2 0x3c51086ee94cb) (w 0x2886176836a8ddf 0x1bdc533c387090d 0x28e62dc8a3894d3 0x27fa535c4df0a9d))) (q (q (w 0x14dc36749ff8cd2 0x18d2537c67d14db 0x182c5344a7188fa 0x29a634986910b76) (w 0x1292539c11107dd 0x19dc3634a7588d2 0x29e613f82b894ef 0x29ee25286130571)) (q (w 0x129253ec39d0ae1 0x97c1ac4a7f8c26 0xc9c07189e49503 0x48a541c2b50572) (w 0x18343484a85821a 0x1f4c3914a87852e 0x2a2607182b88e47 0x123a545c39d0921)))) (q (q (q (w 0x144c4294a8d8726 0x43406b4a8f9086 0x2a4e1a186ce9523 0x1b4443689f51469) (w 0xb1c166886b10aa 0x262c3268663030a 0x28d64c5864d0cba 0x3ea54ac0750171)) (q (w 0x18ec3314a9781c6 0x150c13f8a829533 0x2a6e08881229507 0x5740d0823b1505) (w 0x198c16786d100c2 0x28d41d8864d0cba 0x43409e4a35830a 0x38c07e8919153b))) (q (q (w 0x26b445e8469094a 0xe0447a839f075a 0x68411d823902ba 0x1840ae8663059e) (w 0x28d41d888cd0c9a 0x28d61678664935b 0x12ba4d6c6391359 0xb9c31a4a9f88e6)) (q (w 0xbec34742e985d2 0x133431a4aa18b7e 0x4f40a280d30952 0x2a0c254c1eb01e2) (w 0xa442c7815d030a 0xb3c0d082390476 0x1a0c030864d02ba 0x18e43318639135a))))))) (q (q (q (q (q (q (w 0x199c3d144cd8c9a 0x147e28f866787b6 0x29a2541c0891529 0x29a626f887505ee) (w 0x82454ac2e30649 0x19fc5494aa38242 0x43403c80229527 0x1294071813f01f6)) (q (w 0xe7c11c81a1059e 0x2a960ae838100c2 0x2a92518ca310d9d 0x1845188239014a) (w 0x8ec0524a3185ee 0x2a9e0428104954b 0x43448c4aa9859e 0xc94071892701fa))) (q (q (w 0x6840f081eb094a 0x1fd41d68a311552 0xe041cf864d02ba 0x26b4341859100c2) (w 0xfba48cc1490522 0x8e405d845f14de 0x2040f682310476 0x57455481a0924f)) (q (w 0x29ba555c06114df 0xe0432683ad124e 0x2464537c59100c2 0x1b64534846909be) (w 0x24664d6858f099a 0xd62556ca6f0999 0x142c5184aaf84ba 0xeb423484df0a9e)))) (q (q (q (w 0x29a42c88919155a 0x163c4d684cd0db2 0x8e455549198c9a 0x1b3c30c89fe9463) (w 0x16442c7864d1462 0x29a423489ad09be 0x133436c858f135a 0x1f9c228854c93ff)) (q (w 0x21fc4ff850b14de 0x1b644d684df1232 0x18ec4e84919899a 0x1b6443e887313ff) (w 0xfba518c919099a 0x29ea534c571071e 0x8ec11c814501c6 0x5740c282cf0342))) (q (q (w 0x19344f08061073e 0x22bc46389fe94df 0x29a248cc91914de 0x7b44f181630a6e) (w 0x574167865b0342 0x26b451882f70b1e 0xe0448c8437099a 0x246632689e100c2)) (q (w 0xb3c0d082390d79 0x1840ae86390cc6 0x164432684cd1232 0x1af631e8662899b) (w 0x8e42544919858e 0xb3c32d81a10476 0x2784341806102ba 0x26b42c7864d1232))))) (q (q (q (q (w 0x274643289d08953 0x11444ffc1490aa5 0x1f92534c4df1463 0xeb45348927924e) (w 0x21b443389d110b6 0x21740d0885513ea 0xb1c16782cd0cb6 0xe04326815d030a)) (q (w 0x13344d6859100c2 0x52449349d18952 0x1864367850b0a9e 0xe0411c83ad0cc6) (w 0x290443684df0b22 0x19344e88a9910b6 0xe7c254885d135a 0x21b22c8caab099a))) (q (q (w 0x164442a86d9140a 0xe7c42e885b08d2 0x274454c84a9099a 0xc4418244a98c9a) (w 0x13360c082a6860b 0x28cc32689190951 0x193451944a98c9a 0x50421d8a728b23)) (q (w 0x249e1c0892f028a 0x60a4d6c52b0ab1 0x1bdc2b880350b9a 0x18e422e838f07a2) (w 0x274633182cf0522 0x173c5008a430ad9 0x6840f089d113eb 0x1840ae8663059e)))) (q (q (q (w 0x18e414886dd11f2 0x12a446e858f0c9a 0x16ec2ff49d18b22 0x274448c886c9487) (w 0x1ec1e849d18c9a 0x1bdc0c1840714df 0x27d431c838f0ae2 0x69446a815d0c72)) (q (w 0x5740d081e11232 0x1b442c780610c9a 0x274436b84a9034a 0x2704331458f8b22) (w 0x1b5c254864d0cae 0x163e2c7859113a2 0x163a4e0c53d095d 0x183c2c2458f8c72))) (q (q (w 0x172c19d49d1894a 0x19dc18a869f06da 0x18b410382a293eb 0x252a539c20d0d3e) (w 0x28c0a14aab82fa 0x2ac604d80ba955b 0x1662559c5d30d61 0x4a255ac64d0ace)) (q (w 0x17ac0f94ab78116 0x11e429084aa9573 0xdcc10382a09577 0x2afe32382a4957b) (w 0x2b0618a88f50609 0xc1e183831703e5 0x1dd218bc5310d91 0x10e42fa47758fae)))))) (q (q (q (q (q (w 0x2b1610881289587 0x2b1e2ee85df1325 0x21a2564c60f0b11 0x6342c54acb8c72) (w 0x1612567c5d3159b 0x11742b04ad18c12 0x19ac3584ad389f6 0x2164432892e95ab)) (q (w 0x2b5e276855a925f 0x278256cc07b0209 0x2b242524adb8c9a 0x2b7627f86a09593) (w 0x48a56fc10f05d5 0x16ec2b94ae1821e 0x8e402e81a095c7 0x22e42e988b28473))) (q (q (w 0x22cc23488c295cb 0x26c611989b095cf 0x26c2574c0550b31 0xdcc15282ab0512) (w 0x186c31882a28557 0x2bb6328859895d7 0x2bbe30d8631054d 0x165237fc6ff001d)) (q (w 0x14a42564af18ca2 0x2bd632384cc95e7 0x1b1a57bc1810541 0xf3a57cc3270ba2) (w 0x14a449b4afb876a 0x2bfe2e985fe95fb 0x1fda580c5d10d9d 0x9da581c25f04ba)))) (q (q (q (w 0x2742214b05840e 0x1fb413088b88887 0x2c264a58370960f 0x2c2e18c830903e5) (w 0x181a586c63f0d3d 0xf42587c5bb088a 0xdc24a4b11885e 0x2c56130887e9627)) (q (w 0x19ac3594b178fce 0xadc19386c89633 0x288a58dc60d0cd2 0x18a42b94b1d8b7a) (w 0x7cc1a186c8963f 0x16cc34f4b219472 0xdb415282ab0c5a 0x188436642ab862a))) (q (q (w 0x110449246cb8d96 0x246e01d891a8d9b 0x8e2492c0591549 0x57c147423982ba) (w 0x1a062dc8680851f 0xef22f8c5b50be1 0x16d42f943bd8702 0x11fe1c1847e8be7)) (q (w 0x68a0d0c15d0341 0x16d42fa41a382ba 0x173e2d985ce8beb 0x34a0c1c15b0305) (w 0x56c4d840d385ce 0x26c62da8ac285cf 0x17122e3c5ab0b8d 0x5540cb45c58b56))))) (q (q (q (q (w 0xe2e1bb838a832f 0xea21d3c379074d 0x16b42f243a986f2 0x179e2d685e68bcb) (w 0x178a2f0c5ad0bc1 0x16bc2b245e38b5a 0x5ae0a9816a8acb 0x27aa0b6c15302d9)) (q (w 0x18fc52f49eb8c8a 0x29f63228a7c94bf 0x271a18fc31f14e5 0x146421549c786fe) (w 0x29ce2d58b1c8857 0x27d2552c5ad158d 0x168456749f58c7e 0x248e0a989229587))) (q (q (w 0x3a37dc6fb001d 0x1be400746f38de6 0x1be63a681de801f 0x77a3a6c74f03bd) (w 0x1e2c1ed41df8ea6 0x1d4e3c683da8e9f 0xf6a3c5c79107b5 0x1e541ed478d8f26)) (q (w 0x1e463d9856487b7 0x15923c9c7b70ac9 0x1ed42b247958f62 0x15963d785648f63) (w 0x19d23d7c7d90ce9 0x1f5433a47b38fba 0x19d63ed86748f6b 0x1dfa3b4c7d30ed1)))) (q (q (q (w 0x1f4c37c477f8fa6 0x1d3e3e9874e8df3 0x1ce22b2c7d30ac9 0x1f5c37947398fae) (w 0x1d363eb874c8de7 0x1e523a9c7d70ea5 0x1f5c3da47958fae 0x1c4e3e887128f6b)) (q (w 0x1d1239dc7d10e75 0x1f443bb47458fa2 0x1e0e3e887828eef 0x1cf23c8c7d10f21) (w 0x1f2c3e4473d8f96 0x1de63e587788f6f 0x3a3c2c7cb0f09 0x1f2c0ef400f8f96))) (q (q (w 0x1e2e3e5878a83bf 0x1c5a383c7ab0e0d 0x1eac39347178f56 0x1cce3d587328e4f) (w 0x1e1a3bdc7ab0ef5 0x1eac3d447878f56 0x1bee3d586fa8f53 0x1dba3c6c7ab0f19)) (q (w 0x1dc43a0476f8ee2 0x1ca63b887288e83 0x1c623a5c7710e95 0x1dc43b347198ee2) (w 0x1cd63b887348ecf 0x8a3b8c89d0045 0xe0c01143e587ca 0xdfe1bf80228707)))))))) (q (q (q (q (q (q (q (w 0x8a3d5c80d0045 0xdd401147c99136 0xe061c0802286eb 0x8a1c2c3850045) (w 0xfac01143df87be 0x1f2e41f802287d7 0x8a3e8c8890045 0x22a401147d390e2)) (q (w 0x1f5e45680228fab 0x8a3ecc8a10045 0x225401147db911a 0x203644880228fbb) (w 0x8a41fc8590045 0x841f740238fd6 0x1fae40883ee8043 0xfba00bc01707dd))) (q (q (w 0x209c3f5401d803a 0x1dc6413877087df 0x1eaa069c15f01a5 0x20943e447ab82a2) (w 0xdd640783748f93 0x1e4a1c2c1610709 0x5643d8479382b2 0x15960ac85648f63)) (q (w 0x1e423cac1590f29 0x20043e5479182b2 0x1f4640a87d08f97 0x1f523e9c8090fa5) (w 0x20dc3eb47d59066 0x1f6641587d88faf 0x1f723edc8190fb5 0x207440647dd903e)))) (q (q (q (w 0x2036402883e8fd7 0xc7a011c7e10045 0xddc539431f8c86 0x204636a89f48fc3) (w 0x13543178ae30d25 0x20fe3228491092a 0x2166141828113f5 0x5c00e80211149)) (q (w 0xe5c1e8487191e2 0x148c296801c9113 0x224613f8296911b 0x225643385d310c1) (w 0xdfa44dc26306ad 0x12444ba889d88ee 0x22a628286a29143 0x2f219fc33f06e1))) (q (q (w 0x11ac4fc48ad88be 0x26ec14b49f588da 0x1a8410689a69377 0x63c4fd49a78d46) (w 0x19dc36449f98312 0x58c0c281b094e7 0x9cc13681f2958f 0x2b3e193836a84db)) (q (w 0xf6a4dcc50f1371 0x42258ec4470896 0x261c30340c5818a 0xa2456f49878aa6) (w 0x16ac2d685fe9647 0x5540a981b0964b 0x14d423c8a0c964f 0x3d406b4a0d8cf2))))) (q (q (q (q (w 0x434594c28b08f6 0x2cb61d8859c9657 0x2cbe3c687c10b8d 0x121a598c287056d) (w 0x194c5394b3389ae 0xc040ef8762966b 0x2cde04c81448ec7 0x1b5429e83411669)) (q (w 0x2ce60c68588966b 0x1f4a59dc3ab123d 0x2cf600b801d0042 0x264a59fc60d0569) (w 0x15342ec867309ba 0x2d064dc86b70d6a 0x1f5a5a1c18b0571 0x2d1647c8017003a))) (q (q (w 0x2d1e04480770179 0x17f25a4c4d50911 0xd041b74b4b8b76 0x2d3e22c80bc969b) (w 0x2d460448077002e 0x17f25a9c44b0aa5 0x17f25aac5ab0b5a 0x3dc4bb4b578ba6)) (q (w 0x16c434788f296b3 0x1d7c17e4b5b8b56 0x2d7e16c86f916bb 0x2d725b0c66d1639) (w 0x77c3b64b638e9e 0x2d7a5b2c2d5066e 0x2d7e349868d0b62 0x18525b3c5b10d19)))) (q (q (q (w 0x14ec2564b69850a 0x2db6337869096d7 0x24fa5b7c6530d9d 0x6242c34b718c92) (w 0x88c35941898bae 0xddc2434b738442 0x88c35b4b7586f6 0x1b544b94b778442)) (q (w 0x16c42d686b296f3 0x87c59f8b7296f7 0x1be43ac4b3f8442 0xec4255475984ce) (w 0x8f41864b7d8caa 0x16225bfc15d0b6a 0x87c15d4b818c22 0x16ac5b34b838442))) (q (q (w 0x5540a981b296cf 0x2e1e0fc8692970b 0x16225c4c2f116d9 0x109c2c24b8b8096) (w 0x1245c54b8d8842 0x2e3e29e89049717 0x1ac25c8c2dd066d 0x1ad25c9c5b10b5a)) (q (w 0x2e5e1958b958ce6 0x23cc43d895511ed 0x23fc36a887e9733 0x192445e4b9b91fa) (w 0x2e7e1d88592973b 0x2e8632484730925 0x6ca5d1c03d06fd 0x7ec5c34ba5805a)))))) (q (q (q (q (q (w 0x2e9e37686c8970f 0x2b025cec6431739 0x2e8a560c3151066 0x142c2564ba382b6) (w 0x2cf643e8b3c9753 0x2ea6071839f1751 0xfa5d5c6730d65 0x841c04bad8816)) (q (w 0xfcc1fb8914975f 0x2ece3e785e29763 0x27ea5dac7830f1d 0x94c3aa4bb785f2) (w 0x743ed4bb98492 0x2eee4638021002e 0x121a5dec64913a5 0x13cc4384bbf88d6))) (q (q (w 0x27c415b4bc18a0e 0x2f0e1a086ca93e3 0x2df25e2c3f110e1 0xe7c2564b7d88e6) (w 0x745d14bc781c6 0x1454287878c9747 0x1454287878e9793 0x2cce2358b329797)) (q (w 0x2d1647c80211689 0x1ada5e6c53d117d 0x179c2ff4bcf8ba2 0x1136226855297a3) (w 0x2f4e2dc86c511f1 0x2f560af815b0545 0xa9a5e9c5b517a5 0xe7c25a4bd78c5a)))) (q (q (q (w 0xc4c5ea4bd981c6 0xeac1d98bae97b7 0x8400e87d8975f 0xe441e84bdd91da) (w 0xbe41ac4bdf88be 0x2f8e22c83ce97c3 0x6824f8c32f13e1 0x2f962cc8593047a)) (q (w 0x11925efc07717bd 0xf3a5f3c3cf135e 0x2f9e5f38be98862 0x2fae1e78037078d) (w 0x6c258ac25d1629 0x2fbe0b18bed831a 0xf225f8c2410be5 0x1dc1c88bf388be))) (q (q (w 0x2fd623d83828723 0x21c25fbc4330be9 0x2dd44434bf9813a 0x2ff629e86ce97f7) (w 0xe9a5c6cb8d0aa1 0x1dec3e04bff809a 0x30062e287c18716 0x300e2448205005e)) (q (w 0x301619681930569 0x1612603c1950571 0x2e365c6841f0836 0x12aa604c5bb0d25) (w 0x17442c34c0b8a66 0x1a4433486090d9e 0x164c2c78594981b 0x303e32586a90b1f))))) (q (q (q (q (w 0x65a608c2f70d1d 0x115c2af4c1381ce 0x29260bc52f182b 0x30660a0813f047e) (w 0x11740108c1b8a4a 0xf9c60d4c1d88ae 0x307e2e98ad49837 0x12524dec6d71379)) (q (w 0xc4455e4c218c76 0xaaa188c6db0676 0x2af637082ab8c86 0x308e07580ef0f95) (w 0x25aa612c47f0c69 0x16ec2b7496b81e2 0x2ba60298ae8984f 0x29da614c0ed0f95))) (q (q (w 0x1d40824c2b8daa 0x18dc36f8660985b 0xdb419c869e8cc3 0x181a19cca3d0636) (w 0x1cc1c14c2f88a2 0x30ce323891c9863 0x3ac07780750f95 0x1b40778102986b)) (q (w 0x30e62e986b6986f 0x2d6261dc0eb0f95 0xbb46044c3d8a16 0x3fc02881049813) (w 0x310607880fe987f 0xea2621caef0ae1 0x188c2b84c458846 0x19cc4c94c478c2e)))) (q (q (q (w 0x1adc35a84230bb6 0x12a42ca4c498942 0x159c2b644a98b26 0x31362b386f69897) (w 0x2532627c3930921 0x12a2628c31b0a0a 0x10b2629c64d0ace 0x8dc183442b8856)) (q (w 0x28f41a0836d0d96 0x3156136836a885b 0x315e17c8b8706b1 0x12f625c84bd0911) (w 0x31660aa81570569 0x316e31c85670c69 0x41262ec6e30ab5 0x3c42574c5f80f2))) (q (q (w 0x318e26f8b7498c3 0x1852632c31b0d41 0xdf41bd8c6784fe 0x1b2c121814498d3) (w 0x31b6322849298d7 0xbb4637c63f0d41 0x31ce0ef87ae98e3 0x164a63ac07501f9)) (q (w 0x31de32885e9075a 0x31e61a280a30289 0x31ee16181770541 0x31f61bd83791409) (w 0x151c5c3821f13cd 0xd541a982970cde 0x9fc17b8a130c2a 0x1c44b880b06f6))))))) (q (q (q (q (q (q (w 0x2da2003c37d001a 0x11cc49c400d85b2 0x279e6318887112f 0x156263fc07b01f9) (w 0x19545cf4c8188ae 0x1292641c567173f 0x1a72642c37b06f2 0x6e42ca4c878c7e)) (q (w 0x8400b83749913 0x323626a8b749917 0x221a647c3970791 0xdd2646cc8d09f2) (w 0x19144e94c9198fe 0x60a649c47313a7 0xe4c41f4c958426 0x326618d86a2992f))) (q (q (w 0x31b264dc2c901fd 0x2140804c9d88e6 0x32861648aa6993f 0x38c07884a51115) (w 0x3242651c37b06f2 0x19544b44c91821a 0xdf41bc8b3892d3 0x1b5431f8c64994b)) (q (w 0x32466518c9098cb 0x329e0bb82bd0541 0xf32654c5310d95 0x19044844cab8762) (w 0x19dc18c869e9213 0x5aa656c5cb0c7e 0x19dc4e24caf8e76 0x32ce2b389ea9963)))) (q (q (q (w 0x198a65ac5c90d49 0xb1c1524cb7859e 0x4a401980fc9973 0x32f619783529977) (w 0x3ea56ec6dd15b9 0x193432e4cbf80fe 0x124c20584949983 0x331612e83569987)) (q (w 0x25e2663c63d1971 0x1b8c3324cc98cd6 0x33244554ccb859a 0x1562666c50b0a62) (w 0x12ba667c44509aa 0x12b2668c4ab00be 0x193c65b43b98772 0x10f42fa4cd38c6e))) (q (q (w 0x33562cc8593033e 0x12b421884790039 0x193c1e789af0962 0x60a66bc05300ba) (w 0xf3a2e6c5710b9a 0x5dc1534cd997ee 0x3376077814499b7 0x2fc63628bf10d91)) (q (w 0x19ac66fc32f1251 0xde42e9858c99c3 0x28ca2c6c18d06fa 0xe4c2b54ce38c96) (w 0x339e2898cc899cb 0x20fa674c639196d 0x329241fc29502c6 0x38c07e4ca58b42))))) (q (q (q (q (w 0x1cc676cc8519d7 0xe341e34cef9922 0x33c603980fc871b 0xafc07f4cf381e6) (w 0x33de4a5836a99eb 0x32446778cf31115 0x33be07780fc9923 0xafc1554cf980e6)) (q (w 0x159c0ce8aec99f7 0x1b842ad4cfd876a 0x3cc295897699ff 0x3cc642888a92ef) (w 0x133c4e14d0181c6 0x270e22e8558899f 0x502681c5d31631 0x13546434d0581c6))) (q (q (w 0x341e23b8492990f 0x322e44c801d1915 0x3f21dcc0f30771 0x173a680c0731a02) (w 0x342e2b78d098432 0x134a686c45707a1 0x15c4685862909d6 0x14841ba8181007e)) (q (w 0x191c6488b2908f2 0x342e6808d0d1916 0xdd423e852509a5 0x28040c084eb0cf2) (w 0x342c1de85670ae2 0x324444c8c8b079a 0x342e6808d0d0c8e 0x342c686c45d07a1)))) (q (q (q (w 0x2ca4676888a9a17 0x3244685839706ea 0x11dc4e94ced9a02 0x38c60e85589a17) (w 0x255c64284d50a16 0x222c685888717f6 0x20403d83751652 0x22641bc8d0119da)) (q (w 0x159c2b84b299922 0x33b62978558983b 0x266255ec2bf1579 0x148444549998dc2) (w 0x102421884a11916 0xde42ad85610a16 0x328c07e4d0186f6 0x322a651c0950066))) (q (q (w 0x128444585210a4e 0x328c23185590a16 0x22aa687c37b06f2 0x1fa42988263197a) (w 0x343c204808d0ab2 0x484091821505da 0x227c6488bfb09aa 0x22ac36d8d008fd3)) (q (w 0xc6c4538c690cd6 0x2fee64881230242 0x1fa44378b2910ae 0x190462847e9991a) (w 0x2fee27c8bfa98a3 0x484191840f1a1d 0x13e464884910246 0x85448d4c8d8fd2)))))) (q (q (q (q (q (w 0x118c24881230242 0x32344538ccd0ab2 0x215c6488bfb10de 0x1fa63f484f91652) (w 0x2ca6291867d09a5 0x2fee21884330d95 0x101c247862b0d39 0x28ea646c6410806)) (q (w 0xcbc15b4a3b85f2 0x85c2e74ccd84fe 0x343e27684d29a03 0x316a688c6dd12b1) (w 0x16344494c5b8c9a 0x1974325864d1156 0x1812689ca35107a 0xb343324d1584be))) (q (q (w 0x344e31c8d129a2f 0x34661bd83790941 0x31f63f48c7d111d 0x31345008411189d) (w 0x226463188870726 0x223c31c8567114e 0x31f445586d10fd2 0xbdc14a4d1b9a26)) (q (w 0x32dc652883c9a3b 0x18e463e88ab0c96 0x31f468d889298fb 0x329632789e098fb) (w 0x223a68dcc7d1116 0x1ba463e888b13ce 0xb3468987e90d06 0x335c5f249e79a36)))) (q (q (q (w 0x11ec4b44cd7956a 0xec43278cd69a37 0x32dc68fc56719af 0x229c31b864f1132) (w 0x348663e888b13ce 0x224c2c68cd31079 0x344c36888ab1a42 0x31f444589e7114e)) (q (w 0x279e07182b68b1b 0x15aa2c6c58d113d 0x1cc1f24c7d8ace 0x10c431383cf01ae) (w 0x334e1d584ad0962 0x344e07980ed06e9 0x12c406b83b306e9 0x21ba690cc911a26))) (q (q (w 0x225c4454007800e 0x348e1bd83790942 0x194c257893f1a25 0x1a692c64508e6) (w 0x1fa444783270682 0x222c64280e30282 0x3244691850b1a4a 0x31a433588ab0902)) (q (w 0x2ef2003c505114e 0x1cc1ba4bbd88e6 0x12845de888a98d3 0x1c02691c37b06f2) (w 0x1ec1ba8d2588ee 0x38c09f80fd009e 0x32445de888b190a 0x1c42b8d230a16))))) (q (q (q (q (w 0x13e1898ca6800f 0x13540038487110d 0x121a003c37706f6 0x1c6274bbd89be) (w 0x223c4538c63110e 0x28540914ca78fd2 0x22644078141068a 0x22ac65380071922)) (q (w 0x142c64280e3140a 0x1fa444783790942 0xc8409147e986f6 0x1c64881229a47) (w 0x328c0448d209a4f 0x15c42e486230c62 0xa540b181210ade 0x9fc64882ed0646))) (q (q (w 0x1fa44458ca70c7e 0x215a651cd27000e 0x329c6488ca31a46 0x14cc49b4007800e) (w 0x174c66988ab1916 0x25a4449859f0b0a 0x1c1cb838f1a26 0x32441be880f06f2)) (q (w 0x222c2c688a3113e 0x2fa425640078fd2 0xdd45d78c8b00e6 0x203c1cb838f1a26) (w 0x1c23c847b1132 0x31a21bac7e91116 0x322c1d583cd00f6 0x11e41ba856b0b92)))) (q (q (q (w 0x18fc003862f08f6 0x1e65387e91116 0xdd623c8535095d 0x226a2c6c479095d) (w 0x32542b547e98292 0x224e30e862f0ae2 0x181a5f4c0730205 0xd62634c6a50b76)) (q (w 0x11142ae4c8b8292 0x18dc4da4c918a16 0x325636c89b0936b 0x1b12651c64719b5) (w 0x8440c14ca78a52 0x344e49882b899a7 0x7400b80210fa1 0xd0c5914d21916e))) (q (q (w 0x12bc1dd8bf49647 0x27ea5fac655095a 0x301415c8329017e 0x8dc2fa49fb856a) (w 0x5dc14482a29a47 0x260613489809a4f 0x34a632686370cc5 0xf6a695c6510b25)) (q (w 0x264a696c3ff0972 0x60a697c333066a 0x11642214d31807a 0x36406d86fe8887) (w 0x34d626f8a529a67 0x18ac31286d3062d 0x115c22e801c9a6f 0x34ee17081f29a73))))))))) (q (q (q (q (q (q (q (q (w 0x34f6350869d042e 0x2f76476801717b9 0x1a3c01686ff1a59 0x34fe14a8691052e) (w 0xce01c8033038d 0x302a42cc859052d 0x1a42605c65308f2 0x12144484d4185f6)) (q (w 0x39c5a1816a9a87 0x1d543a886fb0e76 0x34cc25f87b29a8b 0x160430a82971222) (w 0x8043494d4788d2 0xf6c3aa84e31a93 0x36c06c8d330df6 0x10846a38297052a))) (q (q (w 0x29d42c08615097e 0x31ca6a3c91108d2 0x12fc6a382f505ee 0x29d423485810c2a) (w 0x11042f94c739222 0x352414a4d478486 0x7ac1924d4985f6 0x1342524d4b83c2)) (q (w 0xea26a6c0e70572 0x144c4e44d4f8836 0x55c68e49c9865e 0x1e3433a4d5182a6) (w 0x355628989109aa7 0x38c0ab81550571 0xb346acc0ff1aaf 0x55c0aa89de9ab7)))) (q (q (q (w 0x357e23486149abb 0x97c3ef807f0ffd 0x357440347df84c6 0x35444014d619ab6) (w 0xb3c0d787fe9ac7 0x1f7c07f815302aa 0x20a46ad880700ca 0x4041638d628fbf)) (q (w 0x20c43ef8d5b100e 0x355c6b088350da2 0x35861cf84a68fbf 0x2c9a6b2c25f164d) (w 0x142c2514b2784c2 0x19ac41a4d678d9e 0x25b42514d698c2a 0x35962d28d6492db))) (q (q (w 0xa9a6b5c6dd0cc9 0x38c07f4d6d8c66 0x35c62d288289adf 0x20a26b9c9df1069) (w 0x20b43ff88071aca 0x356416382c3057e 0x35de16386649aeb 0x31ea6bcc17d14bd)) (q (w 0xbb43524d7b8642 0x181c1ac84d50b76 0x98c22881490aa6 0x35fe11e85989afb) (w 0x20d26c0c4d50a99 0x18ac25a4d5d9aba 0x12ba6c2c6cf1b07 0x193c35e4d878c56))))) (q (q (q (q (w 0x55c6af46bd858e 0x144c5594d5f82b2 0x144c3584d898cd6 0x137c49a4d8b8cd6) (w 0x11dc08687009b1b 0x363e2e2868e8e03 0x364607e80850ffd 0x1b226c9c2c3197d)) (q (w 0x1940d94d958ca2 0x36662a6881a9b2f 0x204a6cdc0e319e9 0x56430a846713a6) (w 0x35d46b14d9d82ae 0x1da419b8c589ac7 0x55c14c80df0e22 0x7640a9800b000a))) (q (q (w 0x19ac6ba880303ba 0xf42005cd9d1ac6 0x367e2b58d9d880e 0x5640ab864b1ad1) (w 0x28da6b4c00b08d2 0x357c33588350db2 0x35a40058d63100e 0xb346a88806946f)) (q (w 0x28de6ba8803146e 0x36626b4ca2b1069 0xdbc2c486db093e 0x181c2fe82470bce) (w 0x20d40ec815902aa 0xe2c1e98bb11052 0x1dac3b687750f6e 0x1a243438337090e)))) (q (q (q (w 0xa54335880705da 0x140ab8d5f1ac6 0x200c0ee81d902a6 0xc9c00584691aea) (w 0x358c1648806800b 0x16943ff808501f6 0x38c62c80051052 0x55451b882d0572)) (q (w 0x1354533400582ae 0x55c63882948017 0x1dd66ba880302a6 0x1b843698d69100d) (w 0x20c40aa84ff0eea 0x55c30a8669000a 0x11a46ba880302b2 0x1ede3c083a88eeb))) (q (q (w 0x2c9c41ac14b0aa1 0x19c441485a5163a 0x1da439983370a26 0xbfc3af87650ece) (w 0x1ffc1688c590692 0x202c0ee81d903aa 0x56430a80051042 0x206c6ac8153052a)) (q (w 0x1dd42348d751006 0x354a0eac157105a 0x154425d84dd088e 0x208440581dd0a9e) (w 0x1da626e8b5283b3 0x144428687af0f16 0x208440581dd03b2 0x3164515834d1052)))))) (q (q (q (q (q (w 0xa540ea82c9100e 0x140a981551ab2 0x206c0ac81570c2a 0x11a46ba88030eea) (w 0x197c310833882b3 0x56431b882302a2 0x56416680051062 0x19743258d6883ab)) (q (w 0x201c0ac863702aa 0x20c46ba880303aa 0x5660ac87df000a 0x20c40eac6df1a2d) (w 0x192c6b941d9800a 0x764403815702aa 0x56440986410cba 0x35720eec0051062))) (q (q (w 0x1441881dd0da2 0xdb2002c1d9100e 0x14c42ad41d98592 0x11dc08a80d683bb) (w 0x1c44c087ab051a 0xb2407d836b00f2 0x3f208ac82302a2 0x16945c2815180ca)) (q (w 0xa5417681150ffe 0x204c0a981571052 0x200c002882d02b2 0x9ac55841159aea) (w 0x56604280fc82a7 0x201c4148d651b21 0xae419380e3022a 0x20b40ab815518b2)))) (q (q (q (w 0x10c42b04005800a 0x5566a88830822b 0x19820abc39f0799 0x18dc0aa4339859a) (w 0x356c40387df0cba 0x205c6ba88030c9e 0xb2462f4005800a 0xe5c03d83cc82ab)) (q (w 0x1dd60768d1a8cc3 0x164a3d5c5070d39 0x1a0431a47af8bda 0xba617480d30222) (w 0x20b2340cd5702b1 0x1a043ff80051ae2 0x1946ab80fc800b 0x1434087ff170a))) (q (q (w 0x1a061be87b0800b 0x1e4a3c8c37d0f21 0xdf42b2479386fa 0xdf61be87948acb) (w 0x32b23cac4151a11 0x192c4da47b18daa 0x12a632684a88fbf 0x32323ffc64d0cc5)) (q (w 0x190c4cc4803880a 0x202e1898122900f 0x349a409c5ab1a59 0xb0c65148178c8e) (w 0x20862d58b2e9037 0x2e9a411c25917c1 0x188c2cd48298ca2 0xa2c40d45978b2e))))) (q (q (q (q (w 0x206e2718bb08b37 0x20b6205840f0249 0x20c626b84dd07b5 0x18524ccc0211745) (w 0x1437749b58f26 0x28de36989f68ddf 0x2692558cb490d39 0xad24d2c67909e6)) (q (w 0x161a593c2d505ae 0x88c1108a4b9496 0x19dc36a8d94965f 0x2e1636a8c9896a7) (w 0x2e8e3a987a30a39 0x2e9e1ed84db090d 0x2ec600286ff0dde 0x3945f0c2870571))) (q (q (w 0x138c522848698b3 0x1a440178bb698e3 0x2ede0028489090e 0x372646c2290bcd) (w 0x328e00286f10e22 0x5b2656c2c3193d 0x17ac3674d0983ee 0x3bc07587ea9a37)) (q (w 0x16742da8ab89a4f 0x4542ad4ab98ca2 0x34b626f854c822b 0x354607280e71945) (w 0x18126a9c4ff0d49 0xc5a6abc21f0452 0x7ec41043178682 0x1a426acc5fd0c0a)))) (q (q (q (w 0xd145564d5b85f2 0x8fc10a8d3a955b 0x50409f81210246 0xad402480e8842b) (w 0x184256423f856e 0x1542564d3b80ba 0x3d45fa4d5d80a2 0x4e00f80130a56)) (q (w 0x2aee32a83b11575 0x357e33885170d61 0xea26b1c92d0d65 0x2d242ac4d658f12) (w 0x145c28c89929693 0xfd42a74d69800a 0x145524d718aa2 0x2d060028b40954b))) (q (q (w 0x1bc24fcc00513f1 0x1400746f1800a 0x1bce00286f2801f 0x1bfa4fac00513e9) (w 0x1437a46ff800a 0x1bee00286fa8deb 0x1d5a3aac0050ea9 0x143a84757800a)) (q (w 0x1be600286f88ea3 0x77a3a6c0050e99 0x145af41df800a 0x264e002899296bf) (w 0x1d625dcc0051771 0x143b14759800a 0x2d960028b648ec7 0x31ca624c0051891))))))) (q (q (q (q (q (q (w 0x144fd4c73800a 0x34be0028d2e93f7 0x34fa42cc00510b1 0x146994d3f800a) (w 0x160028d449a67 0x65a6a2c2f713b1 0x1d526b9c6fb0e92 0x18945464d758df6)) (q (w 0x36463788702951b 0x36560b586fb0e7d 0x153a6ccc5190d6d 0x23a26d0c50d09ae) (w 0x1faa6d1c64b0c9a 0x23540108017003a 0xd641948bb89b4b 0xa4c5284da786aa))) (q (q (w 0x161a6d4c4df091a 0x36ae0c682b90c22 0x36b60c983351425 0x2b8e318861f15c5) (w 0x19dc53b86170d39 0x86410b81289b5f 0x29260ae8a489b63 0x3cc69d8d5d12c5)) (q (w 0x1d3c3cd84e492c7 0xa5c0168d9489cb 0x5fc2b74d3b852a 0x36ce15f8ad89b2b) (w 0x264c58c82291425 0xbcc27184db1a5e 0x10742fe4db585f6 0x16626dbc5d90d62)))) (q (q (q (w 0xeee32a819d0776 0x1e3a6dcc0bf1945 0x178a6ddc5110a1a 0x25408f4dbd8446) (w 0x3fc3b88081019a 0x79c56c8c3f020a 0xd6e1ae835b07c6 0xd762d985b91619)) (q (w 0x1222586cd6f1221 0x1a8c47a4dbf89be 0x37062d984d509be 0x16dc2d9864519c9) (w 0x370e289890e99cb 0xada6e2cce5116d 0x371e032827f152e 0x32262db85b51911))) (q (q (w 0x16d42ca80610b25 0x1e0c1d44dc98b6e 0x1e443c74dcb8f1e 0x25f630b897c9b9b) (w 0x24726e7c6430d3d 0x63415a4dd18c4e 0x3bc3b84dd384fe 0x375e2cf88ec9bab)) (q (w 0x27be2db85b313dd 0x36a626f8da9090d 0x19b424482930d21 0x111c6d48a2308d6) (w 0x1b3c285854d0896 0x36a66d286e509be 0x3643cb84bd0ea5 0x11c3078bb108aa))))) (q (q (q (q (w 0x161c35885bd083a 0x2bfc33586050b16 0x150c36d88f90ba6 0xf8c2da85b91b52) (w 0x22642d483ed07d2 0x6d40b388f511da 0x63443288b70362 0x191c32286390c7e)) (q (w 0x16841ad82470c2e 0x9e4053884b11da 0x27ba3cbc1ed03ce 0x27be42588ed0b42) (w 0x1e5c4f7818d1095 0xbb41b64797848e 0x38c4eb49ef93b2 0x194c28588c71222))) (q (q (w 0x27bc47c86c70d96 0x22dc2da85b909be 0x36a618d835c93df 0x32a24f7c9ef11ea) (w 0x2c344634dd98b6a 0x1b1c36586530a16 0x1354348866b11f2 0xbb445b85b50b72)) (q (w 0x1ac26edc8f506da 0x174c33586051922 0x23d46ed8dd911f2 0x27bc46a836d0636) (w 0x142c2af49ef8b42 0x19ac30286b1088a 0x16846ec88f90ba6 0x34ba648c84b11da)))) (q (q (q (w 0x16f42df84470a1e 0x340c57f86050d62 0x22642d485d30cd6 0xbc5d84ddb8b42) (w 0x3164073844b090e 0x11a44838935031a 0x142c46389110a9a 0x23e436386cb0ca6)) (q (w 0x32446d28dc11bb6 0x27bc1b1835d11ea 0x16d42dc8247116e 0x16a41f683e907c6) (w 0x79c13c835b1132 0x1e5c42588ed03da 0x16cc1c9857284f3 0x2fb21adc6450b6e))) (q (q (w 0x9e41ad81630b42 0x9e642588ed048e 0x29e21adc5bf1325 0x6340da435d831a) (w 0x1e5e30b856c86c7 0x285a4f7c2c904f1 0x371250bc5b70b66 0xbcc4484bed9222)) (q (w 0x29403880fa9923 0x27bc55382789b83 0x27be228860484f3 0x165a6edc6510d8d) (w 0x1bfc6b24ddd873e 0x2cb632a8b2c9bbf 0x16526f0c90911e9 0x6dc0c281630f2e)))))) (q (q (q (q (q (w 0x37240d04797836a 0x332c2548da49b93 0x16cc2da87969bc7 0x34c42b547978b6e) (w 0x16cc0f38d318ada 0x165430b8de58b6e 0x37a6650884a9bcf 0x23846f188f10b4a)) (q (w 0xfa41f685b704f2 0x37226f1c5b507c6 0x6c40b1856d0c2e 0x212c2d981ed030a) (w 0x378c6508de70b6e 0x16dc2da824711da 0xa446e4c27911c2 0x379e06c88b69bc7))) (q (q (w 0x18526f5c4710c29 0x1ab430a4ded8f22 0x37c607284a29bdf 0x5126f9c6511855) (w 0x3fa6fac05f00b6 0x209c56c838101d6 0x3ea6e4cdc9057e 0x1546f18865057e)) (q (w 0x374202acdc900be 0x378c43285930c2e 0x9e447085b70b6a 0x79c13b805580aa) (w 0x16c50c427983da 0x144c253405b80be 0x21f41238a089b93 0x26a43674a0980aa)))) (q (q (q (w 0x16e450488f90ca2 0x15443e85b5048e 0x21940718d929353 0xc9c0c28a130576) (w 0x16e432886cf0b2a 0x231a504c5b70b6a 0x282447c8513173e 0x16d44d481490fea)) (q (w 0x9e402a887d0b6e 0x33ac6e449a991aa 0x165c32a839f118e 0x5243fa807f0b2a) (w 0x16d447c832f06ae 0x21f446a82470b6e 0xad2504c27900aa 0x28240c28a6394c6))) (q (q (w 0x21f44d488f9065e 0xa8443249a980aa 0x6ec1a98a1305da 0x32242ca8327030a) (w 0x16e44d486510d9e 0x21f412385b70b6a 0xa824d4c27900aa 0xc9c1a98a0985da)) (q (w 0x16d42dc86510d9e 0x6ec02a887d048e 0x32f25cfc2790372 0x6e45cf88f91412) (w 0x21f413c82470376 0x185c50b41b980aa 0x16dc2da81b90b2a 0x185c6a941b984f2))))) (q (q (q (q (w 0xbdc0c288f50b2a 0x16e41a98a1305da 0x91c2db85b30b6a 0x1b3a504c05510fa) (w 0xc9c19788f90ca2 0x21925cfc5b50b72 0x2e7c4d481b91412 0x26820dcc05510fa)) (q (w 0x268632888f9065e 0x23e24d4c5b50b2d 0x26a40c28d2b13e6 0x15443e85b70b6a) (w 0x344a4d4c1b90a16 0x6f4463850b152e 0x6e41d881850376 0x16520dec2791352))) (q (q (w 0xec446381bd1342 0x6e428589a9073e 0x15443e85b70b6a 0xbb417b8de08373) (w 0x121a0dec5b30b72 0x2c352427989aa 0x22dc31f84690ad6 0xbb417b81bd11ea)) (q (w 0x2e2db85b30b72 0xef24d0c16313c5 0x1fc1e780fd00be 0x1354094891b016a) (w 0x22dc47a832514a6 0x15bc322863f070e 0x126c00589a10ada 0x16cc1f481f103ce)))) (q (q (q (w 0x21f40dc82910b6e 0x14a437341b980aa 0x246c05a85590ac2 0x34d426a88d50252) (w 0x22dc47a832514a6 0x15bc322863f070e 0x7c40f389a10ada 0xa4402a85b70b66)) (q (w 0x3cc0768770816b 0x7040e181790202 0xbdc47a863f0ada 0x16cc0dc88c7016a) (w 0x15443e86570b6e 0x4065fe88f8816b 0x16d42dc85290d9d 0x7060ba87708373))) (q (q (w 0xaea0e1c647142d 0xcbc08049a9893e 0x4062da85b9064e 0x21924f9c0f101f5) (w 0x23e205ac0b50386 0x406080832f0ca6 0x329a504c63f1aa5 0x285e2da85b90ca6)) (q (w 0x1d5a5fec5450c0d 0x412644c2ef05ea 0x7b40f3827b00fe 0x2d447882cf00aa) (w 0x6345c089de816b 0x25fe379897e9703 0x2b22653cd9100d1 0x9da564c3a501ce)))))))) (q (q (q (q (q (q (q (w 0x1540f681e7016a 0x2d60758cbe80ab 0x1a326c8c73b0ea1 0x24426e4c66d09b6) (w 0x3c42564dd199d6 0x185c31382a29bc3 0x37de2858a629bc7 0x298a6fcc9f90361)) (q (w 0x6341978b811352 0x37ee3ab87ce9353 0xa526fec1a504ed 0x175c4c94dff82c6) (w 0xb2c31c8de49c03 0xb1c6f242c18582 0x19ac3474e03859e 0x199431c8e029c0b))) (q (q (w 0x12a46c488e09c0f 0x23e447685b70b6a 0x23d437188d50db2 0x198a704ce070dbe) (w 0x32944634e0b8c9e 0x26aa160c2c11c12 0x1ada704ca990c4a 0xb0443e8e0d865e)) (q (w 0x16d425488e10ba6 0x231c28988ed0b6e 0x23e431b84a99c16 0x381c36e88d50da2) (w 0x2782705c6371c06 0x18f42544e0f8c96 0x23e2708ce0f11f2 0x2762254ce0f0952)))) (q (q (q (w 0x12a431d88b709be 0x21f470588f505ee 0x219470788f90582 0x196c70144a99c22) (w 0x2382254ce070952 0xb0443e864d19c2 0x235436b88f911da 0x382c47a8e070952)) (q (w 0x16540c28a2a8583 0x3792254c5b70b6a 0xb0448c8639196e 0x379623484868583) (w 0x278a552c4d91549 0x2e8445b4e0385ee 0x381e18983729743 0x1fd2705c5130a99))) (q (q (w 0x70c4254e0f80fe 0x384e14082949c23 0x385628a85dd0d61 0x122a70bc5830365) (w 0xc846a94e199446 0x354e2d985b90c86 0x15626d4c6e11b51 0x354c4324e1b88c6)) (q (w 0x387e18d86a49c3b 0x38863a8818b0de9 0x2eaa711c63f0d49 0x97c1a94e258666) (w 0x1b6c1a08dd89c4f 0x6e632981b89bb3 0x264a714c18d11c1 0xbd470e4e2b89c2))))) (q (q (q (q (w 0x28261768a089c3b 0x38b626a82ed0d45 0xd4a717c6d3142d 0x38ce17c8e3184b2) (w 0x181471ac1fb0bf9 0x1e2c3cf84e69c6f 0x1e2a71cc5190f17 0x16a45d14e3b87f2)) (q (w 0xb6c0854e3d9132 0x38fe3a6874285b7 0x2742720c3f50c0d 0x38f44708421084e) (w 0x17f271ec50b173e 0x390e2de868d07ea 0x1d5271fce3f032d 0x24a2195c3310656))) (q (q (w 0x354c47a4e4595a2 0x16f4720868c9c8f 0x16a41a982f11ad2 0x1acc2ed8a3b1132) (w 0x13542ad4e498cd6 0x1b9c72485f90d1a 0x1acc43e86830d52 0x392628582c10cd6)) (q (w 0x6d407380290de9 0xaec725cc590362 0x393e2348c709c9b 0xcbc6648e4911d9) (w 0x3702724ce4710fa 0xb0c1f481ed1b26 0x2fd26e0c1ed1432 0x29447080fd00ea)))) (q (q (q (w 0x212c1cf805b1702 0x3c450c8dc1095a 0x1aa41f481ed104e 0x391c43e8cc90a16) (w 0xdaa02dce49118e 0x1541938e478626 0x9f457a4e49857e 0x3bc728c2b70ee2)) (q (w 0x392467a80e301d6 0x3f202dc05b057e 0x38c65e82631c1e 0x282413f832f056e) (w 0x23d4504c5b30b72 0x235402d886511da 0xbbc0b389229c1f 0x371c65e81b71c3a))) (q (q (w 0x383c42582d104be 0xcbc15b80e701ca 0x22642d488ed04fe 0x235402d886510fa) (w 0x21926e3c8f50582 0x2382504c05b1412 0x212c6e98b2d965a 0x6142db85b51412)) (q (w 0x219443e832f1456 0x371c46388ed00b6 0x4a2504c8d511ea 0xdc2484dc7812a) (w 0x12469984e49c1f 0x1acc21384b91026 0x28ac6648891056e 0x27641ff827f065e)))))) (q (q (q (q (q (w 0x282433582f70d1e 0x219444c85a910fa 0x3262504c8d500b6 0x374a64cc6e109fe) (w 0x1bec49186810666 0x11a406c86151a9a 0xb413f88990b52 0x387462788b69c3b)) (q (w 0x8046f484d50cd6 0x1a44448868f052a 0x36a447a827f0cd6 0x6da70ec05b10ca) (w 0x1bec0328755167e 0xa4c06c80db01fa 0x2442724c8990b52 0x36d4491851901ca))) (q (q (w 0x261449a89b30062 0xbcc17d88990b52 0x394e13f84691a9a 0x1d5415b82250571) (w 0x36c72486fb01c6 0x11a46a68e5301b2 0xbec13f88990b52 0x1b46774e5385e6)) (q (w 0xec48d87711cab 0x12440918129021a 0x35a272bc1e709f2 0x243c50986b30452) (w 0x212c164836b064e 0x395c45b8e4f1ca6 0x387417682fb05e6 0x19ac02a88990b52)))) (q (q (q (w 0x16c4328da911ea 0x15641e180fc9c3b 0x394e256869109aa 0x392407e818b1b2d) (w 0xf042b74d978526 0x12b42d981631c93 0x22dc32a8a9e9cb3 0x26140c68d9711c2)) (q (w 0x3f40328e590366 0x2a7e02d886501e2 0xbcc54f8c9b1095 0x14ac0788e5305f6) (w 0x23d43358e1d118e 0x16c4328a091b52 0x97c476405b91aa 0x61403281b51413))) (q (q (w 0x16544704a9f9096 0x2043fa825d06c6 0x365e03285b70b6a 0x9746d4c36311c1) (w 0x2046cb87f50ca2 0x212c43e8065153e 0x16747144a9f81fa 0x1b3c19382390576)) (q (w 0x212c2db85b50b72 0x136c71e423981c6 0xcb43068bb71c9e 0x316415d82b90652) (w 0x1944470818d074a 0x29d4285839f0472 0x22642d484691222 0x38c425805b11f2))))) (q (q (q (q (w 0x354c47a8a9f1b8a 0x235402d88f910fa 0x1b6c4ce42398386 0x15411c82bf0b3b) (w 0x8e602d88f911aa 0x2a7e36984ff03b9 0xd4c0328b9f1b51 0x212c1688a09020a)) (q (w 0x181a5dbc2c110fa 0x8046a481f7199e 0x333e14a88991a76 0x11a406c8d4d11da) (w 0x14c45db81a51122 0x2a7c47a82f704fe 0x23e411c886510fa 0x333a5dbc8d500b6))) (q (q (w 0x9fc50982b70092 0x395c45b4ccf85ee 0x79c54f8325176e 0x16c47c88d503e2) (w 0x23e446a8dd90472 0xd43b8423980b6 0xbb45ac80fd0552 0xb0c4258a0906a6)) (q (w 0x1874319847b01fe 0xc9c29480f11272 0x285c36d887d0372 0xbdc5048352976f) (w 0x224406c8cce9413 0x2edc43282f71412 0xc9c71788f50a52 0x22dc476887d0372)))) (q (q (q (w 0x231c50b86db112e 0x235402d88f90472 0x23b42d28e1080b7 0x6e602d82c111e2) (w 0x23c411cc5a511d9 0x23c2504c05b0582 0x16e02d82c11bae 0x32f469d81f70529)) (q (w 0x353415b800b01ca 0x226467288b708d2 0xcbc0dc886504fe 0x28246f4400b9412) (w 0x231c32a84a89413 0x219402d88e10016 0x2e504887d0372 0x23542988b9f1425))) (q (q (w 0x282443e81b910ca 0x23e43288595030a 0x16c47085b70016 0xbb46e7400b8b6a) (w 0x16e46648cbd11ea 0xd2412f86eb0b66 0xb0400588f90a86 0x28145da8d4e80b7)) (q (w 0x26e422584470316 0x153453189171872 0x1a941b584d5064e 0x16a42dc8643062a) (w 0x144c02a88990b66 0x381a0dcc00b057e 0x150c16080550dca 0x21f40dc82bf0016))))))) (q (q (q (q (q (q (w 0x2c47c851300b6 0x370202dc84b11da 0x15041a489f101c6 0x126c1f683e90a86) (w 0x16c00588f90a26 0x12a60718cac8373 0x16c0dc804f10f9 0x1114643854c80b7)) (q (w 0x43404c8771168e 0x16cc2dc81490fea 0xd620dcc00b00aa 0x2c2d9854f1c5a) (w 0x5140dc814091ab 0x31242258b408373 0x176c0de82f5116e 0x245c35b89b906a6))) (q (q (w 0x2c28988990b52 0x6e60dc88d49413 0x136455085d91c55 0x19ac17b8d8b13b2) (w 0xc9c19881b911ea 0x16a412f86eb1412 0xfa42a185411132 0x16c432849b07da)) (q (w 0x144c1608b970692 0x23b4425800b11f2 0x23e428989f101c6 0x18242c341b98016) (w 0x28262e98ab311ab 0x1bcc17a81690529 0x160c0cb87430e9a 0x245c35b8a050452)))) (q (q (q (w 0x28ac19780e501ce 0x22642d4827f13e2 0x6940058513172e 0x16c43288f90372) (w 0x146728de682d3 0x224414a802d02ca 0x6e613f88990b52 0x27c637c875f05fd)) (q (w 0x95c0d882b31221 0x16e40b28909116e 0x1a0c4f882ed0b66 0x16a4176836f0dca) (w 0x2c289854300aa 0x21f402d88650582 0xcd4199832702d2 0x63462c4a1791f2))) (q (q (w 0xcd419981b89683 0x2e7c50b88ec973f 0x285e47c805b10ca 0x6145028ddd11c1) (w 0x285c50989171ba6 0x2c47c85130b6a 0x285e425805b10ca 0xdac1b8831b0dc9)) (q (w 0xb04005854300aa 0x6140e74b9f8592 0x1545cf83271426 0x16c43280850592) (w 0x16e0b4887d142e 0x23820b4c07901f5 0x189c32882a917de 0xbc6a88d67142f))))) (q (q (q (q (w 0x13542348935090e 0xc8448486a5116e 0x22642d985b50b72 0xc9c432864300b6) (w 0x62c6514b9f84be 0x354415b82bb050e 0x11a449a8487005e 0x1a9426a8909116e)) (q (w 0x97c5cf835305da 0x190c44c85b30b72 0x369a5cfc8ed10ca 0x1bec65382ed0292) (w 0x6c40b180290552 0x634564836318b2 0x1b1c47086170c4e 0x16a42da85b91bb6))) (q (q (w 0x2ed6005805b1132 0x11143b880730175 0x1354284854d1a4a 0x4e408f81230112) (w 0xfb41f181350276 0x4d6005854300aa 0x4e602d8617142d 0x4e45e9850b0269)) (q (w 0xd5c17681490fea 0x97c5da832706a6 0x1aa42a188ed0dda 0x2c160887d00b6) (w 0xacc6b08ab8826b 0x7c441381e7030a 0x20467541398b6e 0x79e26a81228277)))) (q (q (q (w 0x24346ea41f18a9a 0xb0c6c98321016a 0x2e7c6be884b0fea 0x2c43285b90c86) (w 0x1dc40ba81d087c7 0x2d403f8d9301de 0x2c02a81490fea 0x70415340b58586)) (q (w 0x185c31380eb01de 0xc9c3fa86c71b26 0x16e41ac835504c6 0xb0c43e805b0b6a) (w 0xfb61768c7a8383 0x1bb442580b50382 0x150c47683e3026a 0x2c160887d10ca))) (q (q (w 0x4d6270844c816b 0xafc02a83411c8d 0x2d6432805b016a 0x4e60c6813911c1) (w 0xd4c194832d0371 0x279c4eb41b9816a 0x5243fa827f069a 0xa4416881b90016)) (q (w 0x21f405a884b04be 0x20c20dcc2c111da 0x16a42a78551088e 0xf6a0e0c00b1132) (w 0x1da40e085110a1a 0xbbc19688b70eae 0xd641ab81bd05ea 0x16a443e825f0372)))))) (q (q (q (q (q (w 0x23b442580b51132 0xc6c1b741b98016 0x1bd20e0c0550daa 0x316468983e381ce) (w 0x18142288ca6889b 0x37a413c00b1132 0x1a424f3c00b09be 0x1c444f3854d16c2)) (q (w 0x344c07386f10dfe 0x2c44c85a918b2 0x69c3cb88e093cf 0x59c4f3818d0352) (w 0x2d413f8891052a 0x6c40b388268f2f 0x93411680e7036a 0x4e45b28c591a26))) (q (q (w 0x16c05a86a90b52 0x98403381b68273 0x1cb437d814b02ce 0x3940c3874d0eaa) (w 0x4e415b82b501ce 0x16a43cb82f305f6 0x209e05a827f1132 0x8b450bcb651a7d)) (q (w 0x127c2c4858b0c12 0x6345648c590572 0x352432888e11ba6 0x142c28885470d9e) (w 0x16a42da85b9104e 0x2d413f86a91132 0x1d5a413c00b00b6 0xbcc17d81390aea)))) (q (q (q (w 0x1e5c26c844707b6 0x16a42a785511ae2 0x2c05a827f1132 0x8b45508a168273) (w 0x127c2c4858b0c12 0x6345648c590572 0x1b3c32888e11ba6 0x209c09c850b0a22)) (q (w 0xd241a081c111ea 0x16d42dc88ed0372 0x9fc35488990b52 0x16c00580b51096) (w 0x6e619487508273 0x2cca0e0c2b317d9 0x37c2258b1d0dde 0x96410087110c0e))) (q (q (w 0x39c3a886f10dfe 0x70462c8d13089a 0x22642d48329065a 0x2c14b8295005a) (w 0x34ea0e0c0b504fe 0x964226c0e701ca 0x22640e08353056e 0x2d413f8139034a)) (q (w 0x36c24441c191da 0x1d5c3aa88310df6 0x22642d48c05120e 0x15d6234827f0016) (w 0x3942ba8d2b11c1 0x255c4888d4d073e 0xbd417788b708d2 0x16dc2da81c1037a))))) (q (q (q (q (w 0x70605a827f00b6 0x279c47a86d51339 0x2140e3479780aa 0x16c02a8797030a) (w 0x4e40e0887d0592 0xa5c14a802d02c6 0x23b451080b504fe 0x70443e83410592)) (q (w 0x70609c805b00aa 0x16a43cbccaf0ea1 0xd642a48606904f 0x2b224f3c2590402) (w 0xcb44134a17832a 0xb409c81a50652 0xa5447689e7052e 0x2d40e0887d04fe))) (q (q (w 0x113415b4aa18016 0x226447689e71542 0x21f40e08139034a 0x2d413f800b052a) (w 0xd343b48992889b 0x2c44c85a9065a 0x15d457888e093cf 0x284c15b818501ca)) (q (w 0x9fc2db85b513ce 0xbd4005850d0a22 0x23b40de88b705de 0x6f445b84691a9a) (w 0x9fc02d887d089a 0x204a0dec1c1016a 0x1a3c348816b0e82 0x8b42c3444d9132)))) (q (q (q (w 0x18243378827044a 0x23d428881a5089a 0x194447086cb0daa 0x16d42dc850b0d9e) (w 0xbb414b8295005a 0xd0402a81c106d6 0x4e40de82c900b6 0x15d605a827f0016)) (q (w 0x8040fb8bfd1a91 0xad40c98826916f 0x22dc22685750cde 0x238414b8295005a) (w 0x194417688ed11ea 0x1b2c367836b0daa 0x14440de83410592 0x4e40d281c10a16))) (q (q (w 0x16e402d80b504fe 0x16e00580550b6a 0x1fd405ac0f113a9 0x40400583550292) (w 0x4e643e805b118e 0x6f650981a70529 0x1c720e0c27f06a6 0xb4226c23f001e)) (q (w 0x284c14a8049017e 0x15d613f88910932 0x1ec0528a9d0ee1 0x7b44ea80fd00e6) (w 0x1fd238ec32707d2 0x3c438e47f593aa 0x1a42413c05b118e 0x33d409c48b789be)))))))))) (q (q (w 0x3cc0768e5091db 0x16c46388ed01c6 0x4e609c82bf104e 0x209c02d88990ae9) (w 0x2cb209cc13910ca 0x16dc2da8185031a 0x92426f87628aeb 0x16a41ab854f03f2)) (q (w 0x1fd2413c84b0016 0x2e823fac00b0292 0x1fd42a7882709aa 0x212c0058575164e) (w 0x16c46388650202 0x16c46380f10272 0x203 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17614035677211269466238532514847277060),(3,67),(5,1925216),(6,53881573187643),(7,1805979735667294212),(9,127008694263955),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,657604719426961424),(25,6789194545579405975685),(39,12953493673),(42,1925297),(45,15771435095),(90,1761425),(98,155037179535383),(105,12081062043),(128,8670726376561800912948),(137,1126021967399051411),(138,140752589652175),(154,563003284902903825),(156,15771435068),(157,1187863),(168,1228809),(169,936844941103079560),(170,12953395333),(171,13154451527),(172,1384598),(180,101166412382341),(181,1315075283132653572),(182,1315079681447600132),(193,810742502202318980),(196,4169432591651031081001),(203,10847144907794660253702),(208,95668787273862),(209,126455515504774),(220,14610298723676822290476),(222,2287666510258040610857),(224,292768064666509353),(225,15772065961),(234,16980582593),(236,1153027620231151785),(238,140754602959068),(239,1806001728584532012),(243,12617728093),(248,846761398851321936),(266,8634076146570498359446),(275,3355828239),(284,129200737296425),(287,1252047979570151442),(310,8633945523490613641361),(316,121501739794500),(327,102266662445202),(336,103366442524836),(341,9445872482560236757154),(352,2040043),(365,155037179830299),(371,1053947328648847525),(372,628949711360505988119847665819),(386,8633945525140149616802),(387,1053948428361777314),(390,9335106447525834768546),(392,631420150497895528918364364962),(395,9445881521099733999809),(399,9445872477612233072813),(405,14905541226988472623148),(412,139104933036225),(413,9408893426020367302818),(414,123709488152726),(415,9445881489759491457199),(429,20771479616327491572077834781940203566),(430,56628405936150),(433,468430989316923400),(442,135254628819094),(446,26374619235),(447,887298196832829572),(448,896305396087570564),(449,950348591616016516),(450,124804368744580),(453,178125984538628),(454,117111948681414),(456,112713230590085),(467,1468220762757849094),(468,1468229558850871302),(476,122060220784775),(477,1040455773166313607),(478,1035945575865442438),(493,15053020595190753755202),(495,923326993851793540),(497,14647106643978392584196),(498,932334193106534532),(501,986377388634980484),(502,12148088893),(503,119860593524899),(533,38387453479846891496267846),(534,77380661348778230601416866),(545,1071978770998018193),(550,25994340371182922812669956),(575,981902380739747986),(584,14765695172),(587,1098999269653250227),(588,4161183766),(596,12148088855),(598,122060220711062),(601,123709488226454),(606,52232909922324),(614,1098979476296319109),(615,140752589643931),(626,262472305979671137239970709570),(655,311992929939422362203222278210),(690,26106183779),(695,15839297700),(698,129207045005351),(710,1108007568822427798),(711,9187586565073077551230),(712,17181909223),(715,130857387475110),(717,12148088979),(718,1148541612991119536),(738,1639371844329504812),(739,1639378441399271468),(742,604186376364929407933922738308),(743,138554371571884),(752,13503584177088541540430),(753,13503521126143398363182),(754,13503584177088541343790),(755,13503584176538181550126),(760,139654017630414),(761,131407076245678),(762,139654017433774),(816,1622149),(818,17181909176),(819,12950091770787864870978),(826,14905536733288342437946),(832,27112816739),(849,1153060608667254972),(851,1098984424568430770),(862,16711868597),(869,1153061708313116862),(870,131401304367238),(887,2804215883863232135172),(888,1751936540138848260),(889,1769950938648330244),(890,1787965337157812228),(891,136905037201604),(892,1751958533056086060),(893,1823994134176776196),(894,3318039),(895,1842008532686258180),(896,117110136291475),(899,3318025),(905,3252501),(907,3318037),(908,3350805),(910,15771811903),(911,11207688242),(912,3350807),(913,3186971),(915,3318043),(916,3350811),(921,3318049),(922,3350817),(924,3219749),(925,3252517),(926,3285285),(928,3350821),(930,3252519),(931,3285287),(933,3350823),(934,1769972931565568044),(935,14352044320389790793794),(936,1783483730447679532),(937,14499618272979467206722),(938,1819512527466643500),(939,1842030525603495980),(940,277330607695589446404865884176),(945,37480611392548597437677612),(947,3350845),(948,508960089911697440),(951,3350847),(952,129202415255684),(954,15503909011),(955,3252549),(956,3285317),(957,3318085),(959,3187015),(961,3252551),(962,3285319),(963,3318087),(965,307041169819187842248950251586),(966,14942340130748496445506),(967,14610298737421724516418),(968,26643054691),(969,27381252195),(970,16913375373),(971,32038674249289998237212676),(980,3318111),(981,9445872513900345131213),(983,9076838540037729075375),(984,140204712665261),(985,15053110685878018850874),(986,14499708363666732302394),(987,1765467134257324038),(991,3285357),(992,200665972908036),(996,80273342496875),(997,756685010740740136),(1000,954843394345042004),(1001,864771401797632064),(1002,1134987379439861884),(1003,1143994578694602878),(1004,80273342496880),(1005,963850593599782998),(1006,1035908187637710950),(1007,140204713124024),(1008,37783101318059662709923844),(1012,508960088569397265),(1013,1008886589873487968),(1018,129202683125793),(1023,136905574113464),(1025,1153060607123661005),(1027,9335178524913699397813),(1029,120959232549018),(1030,810728206269186100),(1032,77078356106882334946926754),(1033,15053034108739421585474),(1035,846779546632364201),(1037,68725181653069),(1040,37480722203628425615786028),(1041,563012080190726176),(1044,5172638446277990141194655717916862),(1046,112713163833498),(1048,123314344747336099095494722),(1050,10625761487302972407824),(1055,7859195749650737307698),(1068,2150098844208105591415719610859524),(1080,1117012568181407864),(1092,13959757957),(1094,9408893443614701092999),(1096,4026966036),(1097,950367285595668612),(1098,1035926878865449012),(1099,17114521813),(1101,508942496181780497),(1102,7859263343234412232836),(1104,8117526758669507674244),(1106,1116972980930379896),(1108,1153060608667197628),(1110,923334690366128264),(1115,563017030140862524),(1130,554003234286264358),(1155,463924093772251215),(1156,1139548160517644476),(1157,101167217877125),(1158,846777897163497605),(1159,69827377741886),(1160,51682885672982),(1161,11611185306),(1162,563009333223923780),(1163,69825297276990),(1164,16712122549),(1165,108313439240333),(1166,134153372082354),(1167,1148536116574019782),(1168,468430990793293846),(1169,21103644531929143014340069997037010948),(1170,113260906021007),(1171,8634089648575770771606),(1172,572024230469492798),(1173,1153061708313116883),(1174,8254898198),(1175,1013432525396541492),(1176,51682885394454),(1177,1148557009912430812),(1178,50583374045204),(1179,1148539965200285846),(1180,17114521810),(1181,12617670796),(1182,116558367064148),(1183,134154714497157),(1184,101712879157288),(1185,134702322122872),(1186,1157564209166024768),(1187,1157562001754161216),(1188,101716972797992),(1189,1053948428495978658),(1190,9408979022452780179644),(1191,9445881522748867182780),(1192,1157565308677881920),(1193,1157562001888608320),(1194,1148557007965921461),(1195,51682885673030),(1196,140754468937974),(1197,1148541614937571521),(1198,140202833838273),(1199,101716973256744),(1200,4464621033075656753200),(1201,122060220252295),(1202,1157494381789249600),(1203,1108012517094514854),(1204,127008023134358),(1205,135255031472338),(1206,572017632124526614),(1207,968383332164452484),(1208,101712879058984),(1209,9445881522748867313852),(1210,120960574963893),(1211,15101255815),(1212,69827176415297),(1213,9408979022453115945148),(1214,135802304004277),(1215,3173137230899041058820),(1216,8633945523490613698722),(1217,14765695181),(1218,3557064724),(1219,42041906573270440252408935167459459104),(1220,136905774579798),(1221,136905640345652),(1222,140202162569366),(1223,139104663568468),(1224,101709120962600),(1225,262470492037476332793191841836),(1226,139104663568436),(1227,1098981675520925843),(1228,8634058124478226407589),(1229,9445872513898734166197),(1230,1153061705292906672),(1231,9445872513900343959613),(1232,11073454133),(1233,1148541612990840974),(1234,140754468692149),(1235,5192923329947815094563755007525026),(1236,4685941425714160476201),(1237,16980287698),(1238,123709823836368),(1239,13758939272),(1240,139654017376430),(1241,47834460618772),(1242,1837535725022232626),(1243,101166412488840),(1244,69825498669118),(1245,382843355748802580),(1246,1148554810553540792),(1247,140754602959056),(1248,1148553159339819158),(1249,123709958095053),(1250,1153060609606820021),(1251,9445786931761113522373),(1252,572010484829003798),(1253,10134519894),(1254,1153060605781278896),(1255,1745101),(1256,4058752127208035762198),(1257,1745106),(1258,1228945),(1259,12349259921),(1260,69827377725500),(1261,1099002567919771844),(1262,134155586904269),(1263,69823350849574),(1264,16712122552),(1265,4026966052),(1266,76775054650753708889129102),(1268,9224322400842373619866),(1269,15168348324),(1270,2271904730338006202848682145497134),(1271,4169459613798484017169),(1272,37480611406061045989883948),(1273,14429913224),(1274,262468981064678267941168398340),(1275,9445881522749001547998),(1276,2150190453584585897409895756611588),(1277,17614360195767043513140630773060124676),(1278,9003074081733309276242),(1279,436899746759057425),(1280,9298258020116721139908),(1281,3837233538248413872133),(1282,572010484829143110),(1283,9003029029246710292572),(1284,4685981958661636603942),(1285,140202498285778),(1286,16980336855),(1287,1139544861311606980),(1288,76473634987712128386293907),(1289,4161183782),(1290,1139539361270186146),(1291,57181517570055),(1292,9371945894126522908814),(1293,77078097897519443577815218),(1294,1243022085866012679),(1295,114362363814021),(1296,869299194036617277),(1297,32039854985043497856811012),(1298,137997232881726),(1299,138001528119390),(1300,69827377856604),(1301,69823350874150),(1302,122601385640006),(1303,12818202662),(1304,508960090381361169),(1305,17181909238),(1306,17181909161),(1307,9408979023553500029150),(1308,1148555905367113890),(1309,563017031214440493),(1310,9445786914167316676770),(1311,122058542899350),(1312,572010484829167686),(1313,1067415241476603952),(1314,563017029805252677),(1315,277331515939624790701357154348),(1316,8634116660276118233255),(1317,495453140528119846),(1318,563009333223923732),(1319,1053946228801650850),(1320,68725651431484),(1321,563000536661000252),(1322,1157562001888608368),(1323,1099002567651074212),(1324,76473634987712128721838227),(1325,120958896709765),(1326,9335178535359059820717),(1327,139103388934308),(1328,108307600261140),(1329,69825297104934),(1330,122058542596243),(1331,108308070047826),(1332,4612194978517299503121),(1333,563003286044188704),(1334,9408965512754617868478),(1335,13960249477),(1336,75566940623001157109170323),(1337,9445881522749001416894),(1338,47834460635158),(1339,9445881522749001547966),(1340,3557081110),(1341,47833453740054),(1342,124259109470341),(1343,47833453846550),(1344,508942496047636512),(1345,114358941237381),(1346,14765490323),(1347,563000534983155732),(1348,10133848102),(1349,14765695109),(1350,135806062395605),(1351,9371909852130196578344),(1352,115460667523219),(1353,1148553160883421371),(1354,9298023808193998979227),(1355,12349145111),(1356,136905708183736),(1357,14765744316),(1359,17114833121),(1361,76170444067909114594205836),(1362,21104030009139818081447655068085469228),(1363,1507497),(1364,2039977),(1365,8633945526239661170850),(1366,1148539964663128218),(1367,292766963879641105),(1368,633901773896676370955582980116),(1369,572024230469492830),(1370,136904701427878),(1371,120958896939153),(1372,631419243840446821342454792354),(1373,127008694296791),(1374,1139534413736353954),(1375,103366442524850),(1376,869298644079460476),(1377,572019281995808809),(1378,120958896939173),(1379,752191854459879465),(1380,468430991934144519),(1381,134702254981172),(1382,495453140528185385),(1383,869298094524989503),(1384,554003234286264390),(1385,140754468741325),(1386,69827377872990),(1387,140752589668571),(1388,1507461),(1389,16711999672),(1390,9335178538109449806012),(1391,1126004373065261234),(1392,14765490363),(1393,107764153352301),(1394,1035944471051493460),(1395,1035945576267300947),(1396,1108012517093875847),(1397,1022420481855627428),(1398,1148544913740710054),(1399,124806919266468),(1401,1148541614467629206),(1402,101167217918085),(1403,103366442524805),(1404,9445881521099733065791),(1405,127007552766087),(1406,1148541614467727510),(1407,4685981960860727042096),(1408,9408965512753543889007),(1409,79169199677481),(1410,864788446912512165),(1411,954842291477291049),(1412,77379886400858658216181922),(1413,9335106449725394895010),(1414,101161378701397),(1415,1067468018236063792),(1416,113812809744520),(1417,1098995421160743045),(1418,105556404936721),(1419,864770297587703849),(1420,69827377872958),(1421,9445881518899099295766),(1422,123314603042287727034376258),(1423,1130537662727880868),(1424,633902378211967181993612247202),(1425,1148555356550946997),(1426,62129588469808),(1427,4094124070),(1428,9408852908469007302810),(1429,14429888659),(1431,468430989384081446),(1432,4160929811),(1433,53332421550148),(1434,140204712845505),(1435,999903580948406407),(1436,468430992672604201),(1437,140202162667727),(1438,981897982156210240),(1439,8523227183),(1440,56630687637523),(1441,27490542338055),(1442,1144034165945630846),(1443,114361021636741),(1444,8302034746641488691220),(1445,1067415241476603984),(1446,1153061705292939440),(1447,932341889620869256),(1448,8634058123376835305605),(1449,9408979015306088816830),(1450,62129588469840),(1451,4685981960860727042128),(1452,14899929223),(1453,16912310332),(1454,14314961665113761153068),(1455,37782916774043436552929324),(1457,17614096554156082120664081284723015724),(1458,38085074315869460290191404),(1459,8389484636),(1460,67076786634811),(1461,118211393142934),(1462,68725651243067),(1463,9408965508355497582782),(1464,117112082702469),(1465,69827176046639),(1466,6174711875),(1467,69825296998447),(1468,9408979022453853921468),(1469,8523702334),(1470,127008492937429),(1471,1139542110049312935),(1472,4685941425713019625513),(1473,3288719382),(1474,1148557009039884481),(1475,68725651152941),(1476,68725651284027),(1477,468430992672219143),(1478,3837386691975785865248),(1479,1135029716073300092),(1480,11732696752056584101934),(1481,8523702366),(1482,69825297104955),(1483,69825297129531),(1484,8117382613242311696448),(1485,1157494381789184064),(1486,134702322122836),(1489,311992929976338370547801489474),(1490,3837107435808439205893),(1491,8275532635339373413657462557933634),(1492,118203875909655),(1493,69826370846779),(1494,8154384208672582598789),(1495,70730204196258027511496836),(1496,20771337580031890127038055711911231492),(1497,15053047628335000698926),(1500,14905446628855839596585),(1501,981902380337037398),(1502,563003285440184388),(1503,50583642480708),(1504,1139547059999326328),(1505,1153061708313116865),(1506,1117012568180719693),(1507,122060219670551),(1508,122408425186410819356295234),(1509,119688342092277903713206338),(1510,1004420928631717972),(1511,131400163115070),(1512,7423673909982550660257605573017646),(1514,1098981675520925859),(1515,1130537659238097060),(1516,9076798001593969074199),(1517,1098984424299995299),(1518,119860593524848),(1519,13758505093),(1520,2550317075),(1521,113812742217864),(1522,9076838540037124849798),(1523,1008928925366222984),(1524,12349259911),(1525,13960265861),(1528,77380661420849021262217422),(1529,923346788416626824),(1530,8523395679379461947524),(1531,139654017458350),(1532,9150566957438622359672),(1533,1153061706366836926),(1535,1468220762757849127),(1536,4132561606656395673604),(1537,277331515423093440838376136765),(1538,56629211316271),(1539,56628204453895),(1540,130304812490844),(1541,140202431144134),(1542,42374132388109497791028127430919815206),(1543,1148554810150936802),(1544,563017030878896181),(1545,88859811269304740122779671),(1546,140752589668559),(1547,17181712591),(1548,8191282194922742087814),(1549,8302021206160155213958),(1550,134155922342052),(1551,572025879736934494),(1552,136903493566660),(1553,92369111253032),(1554,5071211541165059919798140304507026),(1555,13154680941),(1556,7932856639454627004456),(1557,9408979023553499766974),(1558,12349218949),(1559,4169450606599229276177),(1560,950348591616041092),(1561,12953493682),(1562,756687760258048040),(1563,12349218951),(1564,572019281996005438),(1565,756687759519809576),(1566,14429511775),(1567,1507463),(1568,1761464),(1569,1098986073567436964),(1570,1468234508263809030),(1571,16577495204),(1573,134156258173092),(1574,136905037242564),(1575,1802453),(1576,140204712829121),(1577,136905171460193),(1578,579414276066963901516975718545),(1579,563000535318634528),(1580,5838782483),(1581,1126036811544150194),(1582,1121520017173348545),(1583,12349415557),(1584,135254830145746),(1585,68725986992195),(1586,1148557009979408577),(1587,67076786634805),(1588,5132068673496107718019775329861680),(1589,9445881505702812704918),(1590,14765695186),(1591,1153060609606779068),(1592,563017029335531597),(1593,94294077224445336403391048912892987858681093609930758),(1594,10067517573),(1595,140203236540623),(1596,1148539964663128214),(1597,12617949353),(1598,134156258173124),(1599,1228933),(1600,123709958095055),(1601,15973802199),(1602,5839020054),(1604,15089914069593136472110),(1605,436884902009765905),(1606,13503584176538181550119),(1607,114362497958021),(1608,68723436593172),(1609,1761493),(1610,9482747981598920548526),(1611,117108995235900),(1612,139104060448961),(1613,12953395350),(1614,14765711573),(1615,12349415574),(1616,1581225),(1617,2435204416456364179460),(1618,16711868600),(1619,2435051291319650533380),(1620,1153061708313141438),(1621,127008023019656),(1622,12148088982),(1623,1787953244006555652),(1624,1153061709319774389),(1625,15503892644),(1626,9335178535359059959996),(1627,136905708437673),(1628,1121530460251791538),(1629,120958896750725),(1630,69823350931504),(1631,101166412382353),(1632,140754200461543),(1633,134154714497229),(1634,292768063391268881),(1635,136901815607474),(1636,69827377741889),(1637,16711950529),(1638,69823350874134),(1640,1108007568553951367),(1641,810740302977540228),(1642,76775866384068991396659335),(1643,9187532518028922773672),(1644,1144045710280605832),(1645,1098979476296319145),(1646,122058542530695),(1647,572024230469492801),(1648,572025879736934465),(1649,17181958393),(1651,572025878663061569),(1652,16712122537),(1653,1114135),(1654,123709823779023),(1655,1114247),(1656,1228935),(1657,1761415),(1658,12953493654),(1659,70729281737446155435212962),(1660,135),(1661,1153060605781254306),(1662,140203236073607),(1663,1139534415682830529),(1664,138554371571901),(1665,572025879736934462),(1666,122058542628887),(1667,134155184283795),(1668,1315079681783144452),(1669,1745043),(1670,123708817047688),(1671,9224385468831423414426),(1672,139104933036257),(1673,51682885287958),(1674,4169459613797343305769),(1675,17181909185),(1676,6308945987),(1677,77078245480481981489201327),(1678,562985691106394148),(1679,1121524965579612328),(1680,981901280825409620),(1681,139654017433777),(1683,123155436830816),(1684,139104932913336),(1685,1148548762367180998),(1686,563003286044188752),(1687,314468809833471633322033012780),(1688,9003074081739215569064),(1689,15089819494550180372486),(1690,563003285440069692),(1691,1148557008301613246),(1692,1053966022494265479),(1693,163426221028544491710826299398),(1694,5192923331761572821935160869372066),(1695,170161456337575601869779096912309474443270),(1696,563017029805056045),(1697,418881499220639797),(1698,572025878327337013),(1699,16040902799),(1700,563000534513369133),(1701,1135012671898681519),(1702,47834259144711),(1703,1468229559052197894),(1704,3210030734989714432004),(1706,572010484829167638),(1707,508963937866604583),(1708,2515298598550982996049172416266306),(1709,563017029805154349),(1710,122060220211335),(1711,69826371084375),(1713,69826370846742),(1714,1837524728295251974),(1715,631424986976139899957829845014),(1716,2576128491667288936085707345477676),(1717,139104932864184),(1718,1098994319904645284),(1719,1507351),(1720,53332622811168),(1721,252559716987521837668862312452),(1722,262463237744553761983627837444),(1723,17181909173),(1724,139103388999853),(1725,16980025513),(1726,626473226744648405331644784657),(1727,9076874571584802177199),(1728,121502545199184),(1729,9261373532570748764310),(1730,631423777755100336306609701014),(1731,1130538761300140182),(1732,4686036006804967399511),(1733,572025879535558743),(1734,563003285574426644),(1735,110016861820450414577287212),(1736,1319612968828518444),(1738,129755526832261),(1740,572017631654699070),(1741,12953493527),(1742,130305886814344),(1743,1099002567651262600),(1744,436899197473169440),(1745,136905774579814),(1746,1008926177124515936),(1747,14905446628855973748768),(1749,495453140527947798),(1750,69825901010991),(1751,77380661434355422500454590),(1752,15906603181),(1753,12953493637),(1754,2576175536713549185944262510354485),(1755,4686022496006420889679),(1756,2435204417556077133828),(1757,119687567288493311217205314),(1758,13503521126143398363185),(1759,563003285440184340),(1761,572025878663061566),(1762,1925204),(1763,8117486230121823207556),(1764,68726725238869),(1765,262474119257666047147430658054),(1766,32040297801484556246286402),(1768,74773099634773),(1769,56629010014249),(1775,30830486412040401280090116),(1776,14899929286),(1777,1112492474403037348),(1778,50583374045252),(1781,549493036447842323),(1782,1787996129121157170),(1783,4685914399718014181426),(1784,51682885648403),(1785,9408979019154983493822),(1786,122059146903687),(1787,122604069830694),(1788,144297005627674727207321776929832091926532),(1789,1652879341253935148),(1790,864788446912544809),(1791,90713736257586),(1792,18777597050402363529304283675741339692),(1793,68723839246372),(1794,69827377856572),(1796,139104932765880),(1797,572010485164728400),(1798,69826371108929),(1799,120960574365829),(1801,32989308690468),(1802,572024229798355023),(1803,33551528880983088218537992),(1804,2150158272886847717549405613752324),(1805,123709958094993),(1807,9335178535360133824705),(1808,2150098843603384418182525842767876),(1809,1139548160517701820),(1810,8523726907),(1811,508942496182009897),(1816,508942496182009901),(1817,563012080190865453),(1818,4169459613797343174701),(1819,508967238012370989),(1820,21104009714348698342952134173939826754),(1821,307041169819187842248950194242),(1823,262474118076930293647676858374),(1824,4169450606598961078320),(1825,4612235519711716900941),(1826,38387564232378275183771710),(1828,129755728085129),(1829,982955826473932651420346269719),(1830,982955826473932659117397450790),(1831,563017029469773901),(1834,1187975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596307,get4 s2596307 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596307 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219408083ed0271 0x153c26a8e228203 0xbb42d985b90fea 0x2c09c82f711ea) (w 0x16c46380f10202 0xfb667a810190fa 0x3cc0768af70ee1 0x16c46382bf07da)) (q (w 0xfb6080813905da 0x231c2ba871d1425 0x16ce1f6886500b6 0x212a2dcc2050c0d) (w 0x16c46380f10b66 0x1c760808c9b0b67 0xbb402a8acf056d 0x4042d982c90272))) (q (q (w 0x219438e827f01c6 0x1624470410187da 0xad41cf83b10c22 0x16c4638575095a) (w 0x29209cc1010a16 0x7b45ac877118ea 0x142c02d88c707d2 0x5040a2810d0202)) (q (w 0xfa60a48cc483db 0x406080850b03d9 0x212c08083270271 0x16c46380f102b2) (w 0x16c11c884a80b7 0x1bd202dc2c111e2 0x56402d410181b6 0x70e0e1805a8273)))) (q (q (q (w 0xca41968c7311c1 0x12646958d4d0572 0x128c28988f904fe 0x16a42da8a75073e) (w 0x4e407188990b6e 0x2192005c00b08d2 0x2192005c00b0386 0x73c0c281c314f2)) (q (w 0xb2409c80e300aa 0x21402d800b10fa 0x3c4463400b80b6 0x2e6e281390016) (w 0xea4023804d0369 0x109c20e860480ab 0x4e60258db880b7 0x70e23489110942))) (q (q (w 0xc40db41ed800e 0xb0607386fe8473 0x121a1f6c6d314e5 0xe9425245758dde) (w 0x206c2de86068b53 0xe2c25c8bbe8b67 0x29d22dac77d07b6 0x63c1d281b50086)) (q (w 0x1df41c58ba6831f 0x1c7625d86148b6f 0x12843b8c42315a9 0xf5c27347f58a32) (w 0x212e6a784a0904f 0x1464432cdbd1755 0x21943a8487d8656 0x19b434847c78f8e))))) (q (q (q (q (w 0x1e9c28e486589b6 0x106c26b878e9133 0x15442508d710a9e 0x2d2c43f48c788d2) (w 0x190c44286770d4a 0x118c69c86cc91c3 0x5042ae86cb0222 0x2c29886db1346)) (q (w 0x23c602681b291db 0x139a47ac34116a5 0x6142cc479b8f36 0x1eec3378d8e91f3) (w 0x279e26d874f1326 0x1bba54ec66f0d1d 0x279c3cd4aa186ee 0x31416f479b8e9e))) (q (q (w 0xaec0c58dde93cf 0x1aca567c32f1352 0xf542da4af1865e 0x10846428ace95ef) (w 0x6ca567c469094a 0x1cfc0c683631a12 0xe2a596c6fb1bbe 0x34240da4b5387e6)) (q (w 0xfe43774b618366 0x2e8601586ee973f 0xcbc6b185830575 0x1bcc6ef87a30a3a) (w 0x74c19b4ba78842 0x1bec3b5876505fa 0x304443d42fd8de6 0x27c23b2c5ab0b62)))) (q (q (q (w 0x393c1ed4bb583f2 0x2ede28b85190cd6 0x1bba57bc3d715ed 0x1b4c6584bd387e6) (w 0x17ac1a28a7697db 0x1b4c0ee4bef8ca2 0x1cc3ea41dd910a 0x23b61a088ec97fb)) (q (w 0x357c1d4857d0c29 0x1e7427383d70976 0x31c3b987770efe 0xfe400386ef0716) (w 0x1bba624c4a10096 0x11a46244c8581ca 0x1c6424c499222 0xc470b8dca990f))) (q (q (w 0x2b542118a230056 0x2f3c2cb4cb189b6 0xe7c159818d10f2 0x2f3e0c284690942) (w 0xcbc4d48c450d6d 0x2f3c5cb8bb90f0e 0xac01881b70366 0x11a4250804b1892)) (q (w 0xfe40038cb11222 0x244423484a10096 0x12c1fc8c86988b 0x21dc0ee88829893) (w 0x18543c3868083bb 0xf5c25d8c878752 0x2c0c23189be87af 0x97c47f88fd0da6)))))) (q (q (q (q (q (w 0x6dc0ee825f11ae 0x2444624802b0062 0x311423484a109aa 0x264c178879a988b) (w 0x280c377479b89b6 0x1812501cba1031a 0x275420d8423162e 0x2c0a624cdcb10fe)) (q (w 0x3124658c0e313aa 0x280c3778031036e 0x311426d80e51742 0x122c1fc80e3000e) (w 0x11a4250804b0912 0x98422a4c459222 0x372c2118d9888ab 0x6cc15982b107ae))) (q (q (w 0x280c5d086ef0062 0x12841fc804b01ca 0xe2a1ebc91108d2 0xdca624c73f0ef6) (w 0x2412662c3150dc2 0x167615f8cc50b3a 0x167446d895511b9 0x21b42988cfe8b3b)) (q (w 0x91c2ce885f10d6 0x2e843778031036e 0x135400383d701ca 0x11a4250804b07f2) (w 0x385c1d443d79222 0x1e3c51187830062 0x12840258ad50846 0x2bb2662c91108d2)))) (q (q (q (w 0x23b44364aed8ace 0x3314667ccf510be 0xfe426a80e3000e 0xf5e1eb84db1222) (w 0x31141eb80e51741 0x122424583f9000e 0x244423484a10096 0x2c9612f8b2487af)) (q (w 0x19ec1734c4591d6 0x21ea151c2a306da 0x191c13e8c45123a 0x16c42d788630c2a) (w 0x2382173c46907ae 0x36621ebc8830642 0xc421181b30566 0x280c5d086ef1b96))) (q (q (w 0x8e2470c04b01ca 0xfe447042398056 0x244423484a109ae 0x108c5a54cc5800e) (w 0x372c352887f0836 0x191c0728a030cee 0x21544418321110a 0x2bb44714b4b8096)) (q (w 0x34540c28ce591fe 0xc420d84230366 0x280c5d086ef1b96 0xe7c1fc800701ca) (w 0x33145a584d70096 0x12841fc84d5000e 0x137c26b891108d2 0x128400388e09697))))) (q (q (q (q (w 0x171c3df873091c3 0x95c3dfc5fd0296 0x15441b98b9b04c2 0x106c21181b7048e) (w 0x2e843778dcb0062 0xc4c15f80e51406 0x128402583f9000e 0x137c26b891108d2)) (q (w 0x19dc6324cc58692 0x3314435886d18cb 0x11a44888b4b11c2 0x137c26b83f909aa) (w 0x58c5d081b291c3 0x9f406382a90562 0x23cc30a86430642 0x23842d885af10c6))) (q (q (w 0xfe402582e709be 0x2444244848b0942 0x6ca063c00708d2 0x2444013802d179e) (w 0x128402580071b72 0xb9e063891108d2 0x6da470c0271749 0x36f25a5c027005a)) (q (w 0x2d2c12f82531bf6 0x298c211822903da 0x12844d4832f0d6e 0xb9c5cb8b9308d2) (w 0x1b403142e7818e 0x1f4c58a87e70132 0x8540d9810d030a 0x94013802d1696)))) (q (q (q (w 0x2024442853103da 0xe7c07184d510ee 0x2c48884690942 0xc844bd88d680db) (w 0x18523f3c64311fe 0x1fda58ac5b10b5e 0x2d2a5cbc0e313aa 0x2e8648881ed1962)) (q (w 0xb9e06382e700da 0x36c408785671571 0x63435288790246 0x220c33b86430642) (w 0x12841cf8809110a 0x27325d2c18508d2 0x2aaa5e7c6e1057e 0xc4c150836b02b6))) (q (q (w 0x7b45a58247057e 0x2c14882e7018e 0x106c21185fc85cf 0x92e12587509557) (w 0x121c250802f0271 0x4e600384691222 0xb9c1488cb1818e 0x59417a829a85cf)) (q (w 0x108c33883da998b 0x3212692c6b70d6a 0xfe448884a10096 0x354e23484890916) (w 0x59c4c24d61800e 0x3fa6b0cd611ae3 0x38c173865705a2 0x1945964d8f9222))))))) (q (q (q (q (q (q (w 0x1df41c583d31ba2 0x12c003802f0dfe 0x244405f84690942 0x1c6dc4b2d818e) (w 0x20326cbc04b1b27 0x48c4a5810d0036 0x326418d836f1b62 0x7b40128b4b048e)) (q (w 0x1b84596848709aa 0xb9c23480c710be 0x354a596c00b1b1e 0x1ada6a9c98502ce) (w 0x2c46534da98bb6 0x7e410181b71b73 0x19cc35c4203800e 0x109410182ff0666))) (q (q (w 0x1d846a78ddf0846 0xa5235cc0070dea 0x1d4404b81650406 0x377c6e983350666) (w 0x1df41c583d307e6 0x36c37a870f1a66 0x9fc58a800701b2 0xccc5ca4dc188d2)) (q (w 0x9fc0b28922972b 0x18543348c6e9b8b 0x7e40d8818d0f26 0x371414a82ed05fe) (w 0x370424384d5172a 0x1d8413f814f162a 0x36469986f50e5e 0x1c3708d6101b6)))) (q (q (q (w 0x244423484a10096 0x2cb46c783490d06 0x6c40c686b898df 0xa5435cc2ff03f2) (w 0x9fc5ca814f1b8a 0x1bd43c4872f0ec2 0x358406d80d91a66 0xd245968c6f11a6)) (q (w 0x12c00386831b1e 0x2cb648884690942 0x15f447086ff0f25 0x2b5415982af0c2a) (w 0x21ac05f866b121e 0x12c1738007018e 0x2cb448884690942 0x16b456a88f285cf))) (q (q (w 0xbec19a875098df 0x53c35c4dcf921e 0xa546e78d8f0692 0x1cbc3b08b951b8a) (w 0x36c69986f50f12 0x31bc13f80e51aa6 0x12840258b2d05ce 0xb9e00384691222)) (q (w 0x1e3412b87cd1b79 0x349421186730eae 0x63426e86b70d6a 0x121c5998b770566) (w 0xbc0168b4b0366 0x1c06381ed004e 0x2e4c23484a11222 0xb5435a42e785ce))))) (q (q (q (q (w 0x7e40d846b98ce6 0x2cb619782b305fe 0x374c35b84231bbd 0x371414a8dcf165a) (w 0x36c37a8761172a 0xb9c13f80e51aa6 0x12840258b93000e 0x1802173c91108d2)) (q (w 0x1d8612681b50452 0x2dde2448b9f0915 0x139c3cf87790715 0xe842b2477987f2) (w 0x18541c58a230ee6 0x15961fc87790d12 0x17fc03484530161 0x1a0430a40b1836a))) (q (q (w 0x95c12687508f3f 0x31be1ff85c6973f 0x354e27184db0f1d 0x253a125c2550495) (w 0xbbc6fc42558c7e 0x13fc43b494f85ea 0x87c65381b29b1f 0x1c37a87510496)) (q (w 0x375e1798e129bab 0x99a413c3d3104d 0x17f2229c453015a 0x6d2229c45308aa) (w 0x37540d844559b72 0x11524fcc00713f2 0x17f41334455800e 0x61c3a84db9815a)))) (q (q (q (w 0x27ea6edc1b11bb3 0x209c2ba4ddd831a 0xb643d9457587a6 0x18fc4a644bb8976) (w 0x220c27f81dc9bcf 0x61c0d841dd90ee 0x35c606d8d709bd3 0x37e66b8846916ed)) (q (w 0xbd41778bb91bb5 0x15d26edc27f052a 0x2c22bac6ff0f42 0xfd422a40b1810e) (w 0x8b40588e078802 0x1c2c37f8799044e 0x1c37987050dea 0x18542be80b09c23))) (q (q (w 0x1404b82dd1c0e 0x1bfc3cc8b151c22 0x1c1437a870f0e16 0x1c6ef818d0de6) (w 0x114e04384528163 0x114c20083f51b71 0x25c16e86150afa 0x2c459781ad000a)) (q (w 0x1f0c3cc8b1518de 0x1d74387870b0dfe 0x1cbc0a78ddf031a 0x25a058c0070dea) (w 0x15f42fe422b8456 0x2b416e82670c2a 0x115459781ad000a 0x1bbc1f983fb07fa)))))) (q (q (q (q (q (w 0x37740a780b1090e 0x1cbc13f8b1502ca 0x374c115818d0eba 0x1c3c23485751bbe) (w 0x3752056c0070dea 0x6c414a81f9164e 0x15d46ef818d015a 0x11a413f8b15000e)) (q (w 0xb741968750815b 0x1a0412e861506a6 0x5946d38ddd029a 0x2c540038ddb05ee) (w 0x1152058c72f04fe 0x1854043866f1bb2 0x353c34083d3084a 0x1e2437d8b151bbe))) (q (q (w 0x1c37a870b0dfe 0x99e1fd8692835b 0x1bd46a98bb1090e 0x284c110875088a7) (w 0x6b430a81a70cde 0xa4c22983a10d02 0x11a413f8b1502ca 0x114e00386fb0dea)) (q (w 0xbec6ea89f90359 0x53c229829505e6 0x11a413f8b150162 0x1c37a872f0df6) (w 0x1c6b88df9015a 0xc5a056c0e701ca 0x2e6443141ad8ca2 0x1c3e1e986ee88a7)))) (q (q (q (w 0x31a0d6c6db0359 0x11a425080ad03da 0x1834346475d9222 0x2e84667806c8f33) (w 0xbc24384d501c6 0x128405680c70eba 0x1b623482e71222 0x23dc43d8c6511e5)) (q (w 0x1d762428d60815b 0x6d414982b306a5 0x231c0a48ca71bb6 0x2fc06d86fb0dea) (w 0x11a4250804b000e 0x9fc58a49f99222 0x6f24fcc46913f2 0x231c14082ef069e))) (q (q (w 0x36c37d86f51772 0x12840258007017e 0x27e412f88eb08d2 0x11a43ae848b1222) (w 0x6a4057883493f3 0x75c14a8a13010e 0x18543d984bb05ba 0x106c212868104fe)) (q (w 0x1cbc38586fb120e 0x128402580bf0dea 0xb740de470b800e 0x9fc30a87b30976) (w 0x20c4483870b0d02 0x34cc37d89f9015a 0x1d7424580bf01b6 0x1c26a84d709ba))))) (q (q (q (q (w 0x244423484a10096 0x1bbc1f9854c837b 0x121c05f80db0977 0x12c00381bd0912) (w 0x1b448884690942 0xfcc2db41bd85ce 0x153406d8d330836 0x137c244848716ce)) (q (w 0x2444250804b037a 0x6f6036800708d2 0x6141cf818d19c9 0x6dc0d984a104be) (w 0x11a40f68027005a 0x16de0de80c705ce 0x2e9418982bf06e5 0x91c0d98b9b10ce))) (q (q (w 0x7b4013802d036e 0x108c3df85508e17 0x95c1308dcb0836 0x6cc250818d0e16) (w 0x4013802d036e 0x135c003846903da 0x2b40de80c709ba 0x1b426f84d50b6e)) (q (w 0x266c43f406d85ce 0x32c2056cb9b10ce 0xb7a036c06d037a 0xafc15040c78606) (w 0x7b636988d6837b 0x6ca173c04711e1 0xb9c25280490086 0xd5412e814c85cf)))) (q (q (q (w 0x594149832b06a6 0x181c2a2878a8607 0x12f466283f91042 0x16c59284890916) (w 0xfec303432b84be 0x1e2c1ff8e408b6f 0x1d7601c8cd28e17 0x12e438547bf8ae6)) (q (w 0x16dc1ed470b80b6 0xfec41045b7963a 0xa4c1ac85490c0e 0x16dc69982e702ca) (w 0xcac12f805b164a 0xb9a41ac50d08d2 0x151c69983590526 0x2c9441a84871062))) (q (q (w 0x11a4195825f00b6 0x20d637088dc8657 0x21da478c4ff0ab5 0x22124cdc6d50da6) (w 0x6d241ac99b106a 0x394065499b80ca 0x2e662888a2293f3 0x122c25e83f90ef2)) (q (w 0x9fc58a8d710912 0x15d428e477988d2 0xc0c25f8ba18f5a 0x5946ee87930c2a) (w 0x1bec6998b151bb6 0x364378872b0dea 0x11a413f8d4d0ef2 0x377a181cd71000e)))))))) (q (q (q (q (q (q (q (w 0x2bda5d2c2b9031a 0x2bde234827f162a 0x1e4c30a82dd0f65 0x319613f8a130b16) (w 0x3646998af71741 0x19cc16f4cb188d2 0x59414989230666 0x1abc2c542df84fe)) (q (w 0x80a491c18d1ba6 0xb6417f81d3012e 0x25e49187930c2a 0xf6c1f982df052a) (w 0x370428b85190212 0x9fc58a814f1962 0x1d7c3958d3308d2 0x1c3400787250de2))) (q (q (w 0x74e00380d90de6 0x36469984691741 0x63435689b48407 0x25a17fc2b9056e) (w 0xb7c14a82ff093e 0xfd4101814f0212 0x121c25c84e7104e 0x1e8458a830303a6)) (q (w 0x1bc43af872b1a66 0x1bcc386800f0e4a 0x35c4036877901b2 0x1c234827f1a9a) (w 0xacc0d38352812f 0xea42f084a518ca 0x376c0b282931bba 0x1f3c3c486fb0656)))) (q (q (q (w 0x34cc288850d0a26 0x1de406c86f5162a 0x11a413f8d4d1ae2 0x74e24f8ba48213) (w 0x21fc47f88f511c5 0x284c0d3860111fa 0xb6416e85e7052a 0x1e4c30a87b303b6)) (q (w 0x52a101c7cf04fe 0x1da430382d984c2 0x374c2c5822d0bca 0x4240e98203031a) (w 0x20c424383f307f6 0x1444289850d1b76 0x1bd43e7872b012e 0x1de406c8d330de2))) (q (q (w 0x35c4036850b000e 0x11a413f8d4d162a 0x1a8427f88d0812f 0x19dc36486170ca2) (w 0xf6c02d85c48213 0x21946a4869307f6 0x2c5417b8b891772 0x18520e9c7c308d2)) (q (w 0x1e443de4203897e 0xb7630a868f0b8a 0x138c2b28c850949 0x122c25e829709be) (w 0x353458a8d710912 0x115216fc46904fe 0x140c38a130442 0x1c2413f8165010e))))) (q (q (q (q (w 0xa52043c0070de2 0x185433780870d12 0x2c40a78acd0f26 0x108420e8429084e) (w 0x2c5426f84e31aa6 0x1cac37a86fb1a66 0x353416f80d90de2 0x35c4003846904fe)) (q (w 0x34cc6b88af6810f 0x11a413f8d4d05be 0x92c6f487548163 0x1a4c0a5829305e6) (w 0xfcc1fd85531a92 0x9fc00383db0a3a 0xf4c1c5414f8f5a 0x121c0e980b1029e))) (q (q (w 0x1df45db872b010e 0x34cc37886fb0dea 0x1b400382df01b2 0x353458a8d71012e) (w 0x1c2a043c46904fe 0x174c3cf409784be 0x1dec39f40b18d56 0x1246248b60829f)) (q (w 0x421084a50086 0xb7e0008a2303a7 0xbc181c0071445 0x1156314856a8657) (w 0x97c2ae8b0f0d39 0x21b443386770da6 0x38e42b2c63f10be 0x12f443184d50a16)))) (q (q (q (w 0x11a4244848b07f2 0x179667f88548bc3 0x142c003885f0bc2 0x1786234848909aa) (w 0xc3432885eb146d 0x1a8441588e30c03 0x235c00586430cee 0x16a0f6c8ff03da)) (q (w 0x109c56681ed04be 0x2e8a0f6c50b0842 0x2cc20f6c1ed188a 0x21f45dc470981ca) (w 0xac0db825304be 0xf6c3e686ff0062 0x2dec28c82df0f1a 0x7b419789a90e12))) (q (q (w 0x2024300887883db 0x2c321895512f6 0x180467f88848c03 0x23744aa88768c03) (w 0x10842138acd0c02 0x142c00384531746 0xa1c6f787088c03 0xea415884a48e4b)) (q (w 0x1bfc018802b0366 0x11a434087250c2a 0xac0d947798a32 0x1e7e62c86ff0062) (w 0x21f646b8bcf10fd 0xac0db824704ae 0x19cc37f8d690062 0x63434087790e4a)))))) (q (q (q (q (q (w 0xf6c3c0879f030e 0x11a416f878d0ea6 0xa8a491c519000e 0xc544038bcf057e) (w 0x234c43d827d0dc2 0x7b43008923162a 0x135425e85e10c86 0x11a4244848b07f2)) (q (w 0x2b020f6c00b000e 0xd044d1836d046a 0x220c36d859d057e 0x129407188fd1a2a) (w 0x2e8c210841d084e 0xa8e46d88f3120a 0x7b4479886b1c72 0x122c25e84d507f2))) (q (q (w 0x7b600384690912 0x1c12f8b4b1945 0x17860178dde8b3b 0x20d441b8cfb1109) (w 0xafc188836c8c03 0x11c5b048078016 0x12924dac18b1247 0x1bcc073818b1246)) (q (w 0x13fc2b249238e72 0x60a57bc85f0a16 0x15c403d8b0f8b96 0x21842b381050ad6) (w 0xb441c38af71352 0x1b431f86570692 0x17442cb4af7810e 0xaec6b181851663)))) (q (q (q (w 0x2dee197839f093e 0x21845bd8d6f0949 0x121c26a85651352 0x11a432b82d115ee) (w 0xd2403680870a16 0x2bde12f86068acb 0x1dfc5bdc18d0751 0x1d043b989b50f3e)) (q (w 0xf541ec85b50716 0x16d6017800707b3 0x17443088a2f0d95 0x1d060c68acd0b12) (w 0x16d43bfcd510949 0x21c036800708d2 0x2dec25245b5805e 0x1e1400480e518b2))) (q (q (w 0x14743d187a71246 0x1b400384690b6a 0x1bba2dac02f010e 0x10840e984a5017e) (w 0xbc2da81d387a6 0x21c0f6800708d2 0x2c9404b45b580da 0x121c26a87e7012f)) (q (w 0x1b42da8469000e 0x1c2456745658aca 0x1c0178d51065e 0x2d2c129874c8b6b) (w 0x16742f18ca30f8a 0xa140c581870b5a 0x1c15b82bb1ac6 0x5341aa47c5865e))))) (q (q (q (q (w 0x19cc0ef87630e62 0x2c543e387910c2a 0x924129825d0562 0x9c0168b4b0366) (w 0x1f14073859d1aa2 0x146419787091352 0x16760f6800708d2 0x248c3d183d90a39)) (q (w 0x23e462c473188d2 0x241432885670e62 0xf645d34763873e 0x239c0c683a518b2) (w 0xe2a3b1c49f0ec6 0x1e8c3be851d07aa 0x2fc07389230dfe 0x1c2348763094a))) (q (q (w 0x7b4017859d0aca 0x23f23b1c06d010e 0x1d8c20e84271a2a 0x1b4043859d0aca) (w 0x121c04b88fc8ec7 0x11a42ce85650ec6 0x25e0368087000e 0x21822b2c0070e61)) (q (w 0x29cc08486510642 0x1676300886c8213 0x159438483270211 0x167441a802f0a16) (w 0x3c1ec88988acb 0x15940c683a518b2 0x11a43bf802f000e 0x11a40e9802f000e)))) (q (q (q (w 0xcea007c02f000e 0x2c0f941d38016 0xcee00589c683e7 0x28f21d2c00b1295) (w 0x2c50a45658016 0x1cc60058a4e8c03 0xc123b1c00b1401 0x2c18343058016)) (q (w 0x1f160058810860f 0x2c223e3c00b124d 0x2c58547e78016 0xc36005830c9023) (w 0x5a44cc00b1641 0x2c4d340178016 0x9b6005826c91f3 0x8200ec00b0039))) (q (q (w 0x2c44640218016 0x249e0058b50911b 0x2eba188c00b0621 0x2c62a494b8016) (w 0x10b6005842c934f 0x335a4e3c00b1a79 0x2c4c04a018016 0x28560058d1e9303)) (q (w 0x85251ec00b1a71 0x2c67b42158016 0x26660058998949f 0x21ea005c00b1491) (w 0x292641288d3157a 0x2e0c12581f70eb1 0x26d402a82850e76 0x1e042f08d4d05ce))))))) (q (q (q (q (q (q (w 0x1d6601784691246 0x1a0455ec7870751 0x1d64567c0090e4a 0x1c23488671492) (w 0x2e7a584c49f0a32 0x26d402a82850e76 0x1784585c7811a9a 0x2c8601784691246)) (q (w 0x1e4464c8b9f1485 0x1c2439286af0666 0x217c43188551642 0x17fa5a8c51908d2) (w 0x1d445cf878d0b82 0x1abc19986810f22 0x31643848725030e 0x2c245a88a491642))) (q (q (w 0x146428b800708d2 0x772584c1ed001e 0x20d428581090682 0x1a0c04b806d0b3a) (w 0xcda084c1a5010e 0xa14013876f0ec2 0x328c1ff83f50f5a 0x2e8c28e82bb0572)) (q (w 0x31645648421093e 0x2b4084818d0e82 0x121c26a84b908a6 0x20d42ce800f0cee) (w 0x25c285800708d2 0x1b4043868303da 0x179442f400f834a 0x1d5a084c4d5015b)))) (q (q (q (w 0x1e4c0628767018e 0x1aac05886150e4e 0xac443e85fd04ae 0x6cc12381870566) (w 0xfd4013802d1696 0x29243c58d5107fe 0x142c00384a50212 0x145c04381ed012e)) (q (w 0x121c036800f0a32 0x9e23481a50d06 0x1d541be867316d1 0x2e0c12b87810f0e) (w 0x3160008b4b0752 0x3144918b0b1bbd 0x2d2c123887c818b 0x2e0c0fb8750818f))) (q (q (w 0x26d402a82850e76 0x377c3c08d4d05ce 0x1c06280c71246 0x127c234800f0a32) (w 0x7b404b8a49004e 0x69403680870d06 0x11a40078519159e 0x2b40d2806d004e)) (q (w 0x142c234848709aa 0x1b43418097010e 0x2c243bf400f834a 0x1c234800f005e) (w 0x1a0c04b808703da 0x328a007c1a500da 0x3164564802791c2 0x7b400780ad831a))))) (q (q (q (q (w 0x1a0c003808700da 0xbc651400f834a 0x3160d28007010e 0x39c2528b210eb1) (w 0x1c0438469018a 0x694036800f0a22 0x21ec15f87c4818b 0x144c062882511ee)) (q (w 0x3160d2806d001e 0x215443688f510c1 0x4265c88614818f 0x1e043c4837d0ede) (w 0x1c2425281870752 0x2407280c118b2 0x21c23480c7018a 0x3c28985110a16))) (q (q (w 0x328a062c1a500da 0x21c0038c591592 0x3140d2802f031a 0x35644aa88fe818b) (w 0x3720eec68307ae 0x31a1ebcc5911c2 0x31e0c68c8d03ba 0x1d3c3e6871107ae)) (q (w 0x151426e84530f1a 0x11a4062848709aa 0x1a0c2858007010e 0x3c28685130a22) (w 0x1e7a062c1a500da 0xb7c41887cd018e 0x151426e84530f1a 0x314244848b09aa)))) (q (q (q (w 0x142c003808708d2 0x143428985110d06 0x3160d2806d001e 0xbc063c0071945) (w 0x154c1a7805483bb 0xb7c25282bb07e6 0x1e040ee80e70316 0x1c04384691246)) (q (w 0x694036850d0a22 0xbc242800f018a 0xdf43da861488a7 0x1c2425283290f6e) (w 0x114c00480e50182 0x144c288868308d2 0x694036800f0a1a 0xab430a4453818a))) (q (q (w 0x345dc867506ae 0x1a046d383d70b3b 0x1374418878d0e32 0x11a422984870a8e) (w 0x14342888007010e 0x3c28980c5188a 0x114e0d2806d0d06 0x1a046d3859d0f3d)) (q (w 0x1374418878d05be 0x114c244848b0a8e 0x1c0438469188a 0x143428985110d06) (w 0x3c06281a500da 0x9e0038026818b 0x122424584dd1405 0x63462c8ac9004e)))))) (q (q (q (q (q (w 0x21c234800f018a 0x1d8a007c1a5000e 0x159c323838707e2 0x3040848708804f) (w 0xbc3cf86ff030e 0x1e4416f80c58ede 0x144c28883db1b76 0x9c47341098a1a)) (q (w 0x3594252402790d6 0x18246a68d51018a 0x11a40138e4f0c1a 0x14440078007010e) (w 0xbc0d2806d0a26 0x114e5b388f2804f 0x1b423480270211 0x114c0d28007010e))) (q (q (w 0x5b2013c00f090a 0x5b2084c7150e7a 0x32346ac459d8402 0x1f341eb85e591fa) (w 0x1374418878d0e32 0x2ef447984870a8a 0x1444289850d004e 0x1b4003808708d2)) (q (w 0x2d82013c00f034a 0x15425280490086 0x129202ac2e71a12 0x11a407382df07b2) (w 0x694003808700da 0xcdc16a869087b3 0x12fc30a87930ede 0x81469746ab9746)))) (q (q (q (w 0x1aac28b89d91452 0x30462c8709030e 0x129421083d91946 0x21c03684691aa2) (w 0x121401381a5000e 0xf662428b67005e 0x1b2c1b685eb1581 0x1c92355c6db0682)) (q (w 0xf6c3c786ff0f22 0x241428b851905be 0x239c46d82bf0d56 0xf64479886b1106) (w 0x142c003808708d2 0x9c00781a500da 0x15406243d9805e 0x1eb439c837d0f0a))) (q (q (w 0xbc28e87a30f4e 0x31607587d480ab 0xafc6d98c3f01fe 0x28a4435888306fb) (w 0xf4c1ea83fb00aa 0x21c036846907b2 0x9c00781a5000e 0x8dc1824055890a)) (q (w 0x1b6c15f880706e2 0x241415f86aa860b 0x21ac44188e711b6 0x142c0038ba309c6) (w 0x95c6de43d98972 0xab45a58d690d66 0x1c9430a8ca3050a 0x1e440c581870f9a))))) (q (q (q (q (w 0x354c38c83d70f1a 0x11a45db866b09c6 0x1b425c8007010e 0x1c3c542ad834a) (w 0x1b423484870972 0x9b452746ab834a 0x43c01c8211012a 0x2f6c40581290542)) (q (w 0x21ac15f86470626 0xab444186ab07e2 0x694043806d07b2 0x121c26a8027001e) (w 0x16621ecc46900aa 0x19442ac80fd0786 0x21dc44288790ace 0x1ca44f387568d57))) (q (q (w 0x1a1434586150f26 0x219a12bc2570bfa 0xacc355825719ea 0x23840c281870562) (w 0x1c0438d511696 0x12e426a80270a16 0x15428c8427090e 0x108425280e3083a)) (q (w 0x11a40d2806d07b2 0x95c151886a84af 0x21c1ec83d30a32 0x1354013800f000e) (w 0x11a402a84870972 0x2da2013c1a500da 0x9f461940558cde 0x9c4318b1510f6)))) (q (q (q (w 0x9e0d2808708d2 0xb9c0c7873d1a11 0x11a406e8ca30e2a 0x2d040d28007010e) (w 0x1c04380ac831f 0x1b2a013c027034a 0x2b636d8311060a 0x44459e845d1691)) (q (w 0x108425280e3042a 0x142c0038ba30832 0x1b425e887b1012 0x137c43b84e309aa) (w 0x220c01384690912 0x1de212bc1a5001e 0xa8e3cf8783031a 0x19ac5db8d530f1a))) (q (q (w 0x138c16f82570a32 0x220c244848b097a 0x21c036846910f6 0x9c00781a5000e) (w 0x10846cd84a484af 0x1b425e80071746 0x11a42448d8d09c6 0xc160138257034a)) (q (w 0x234c47b86db0859 0x3634036850b060a 0xafc0d2864717b6 0x2032182c02704ae) (w 0x256c4364311802e 0x122426a830510be 0x142c04384691b1a 0x95c01381a500da))))))))) (q (q (q (q (q (q (q (q (w 0x32346ac8b9a860b 0x1e7c1b687cd031a 0x20c418982df0f1a 0x1224245854509ba) (w 0xafc288850d0682 0x23cc435890503da 0x21c0368469060a 0x9c00781a5000e)) (q (w 0xb7c151430584ae 0x11a45db8d530f1a 0x146428b8007010e 0x138c33581a500da) (w 0x9f461988628547 0x24d424582a3162a 0x95c013808708d2 0x144c0f681a5060a))) (q (q (w 0x21c0368027060a 0x62c0ee4027834a 0x2e620f6c7090576 0xd3434942578a1a) (w 0x95c1f983fb0aa6 0x114c0178d5103da 0x1b423484df177a 0x6940078007010e)) (q (w 0x42406e41ed804e 0x2e8a084c00905ce 0x147212bc4a50842 0x1d443d387910406) (w 0x30462c818703be 0x129421081091946 0x2e8a084c0071aa2 0xbe4432869307f6)))) (q (q (q (w 0x63c5c481ed0212 0xbc6a884a50842 0x9c0038087090e 0x4260d2806d08d2) (w 0x21c2348d5104ad 0x1b425c81ed000e 0x63e08484e3034a 0xbc43448ded0ea1)) (q (w 0x5343998bb88407 0x80c16e83550cde 0x1294101c2b10566 0x97c0c6879b0842) (w 0x2384124825304ba 0x424271818f1696 0x694003806d08d2 0x9c62281ed004e))) (q (q (w 0x121c2d682ac8213 0xcbc2da89a90d66 0x11a408485190cd6 0x9c0d2808700da) (w 0x63e0a683588213 0x2dda0f6c32d0ea9 0x1294072808705be 0x122c1518ba30842)) (q (w 0x12242718d8d097a 0x69403680070212 0x97410142ad88d2 0x6dc0d9824904a6) (w 0x345415680310056 0x107421384a5159a 0x122c1518ba30842 0x12242718d8d097a))))) (q (q (q (q (w 0x1b4084802708d2 0x23da101c1a5000e 0x337419383450d66 0x6040f987c9013e) (w 0x43c08682a902fa 0x9f432382ed0246 0x16b44318b1516b6 0x135410188250b62)) (q (w 0x21c23481090912 0x694007806d0a16 0x121c479832a8213 0x143428884690912) (w 0x424007809700da 0x23f2101c027034a 0x80c1f983fb15ee 0x3c0138469090e))) (q (q (w 0x6342f242038212 0xa8e479878d0f9a 0xf5c24582df0f3d 0x137441887190546) (w 0x144c28682030a8a 0x42447980970a22 0x1b4234800f004e 0x3e0d28007010e)) (q (w 0x2d72013c0430369 0x34bc5d1406d8df2 0x25e1028300810f 0x5c084c0210fa9) (w 0x80e22e8457147a 0x5c010801d0fb9 0x200405688448547 0xab613f8d4c815b)))) (q (q (q (w 0x3c05642b19a66 0xddc3b48a22815b 0x2e1c1118b5e85bb 0x288c3f085b30bfa) (w 0x1a4a16fc02f06ee 0xb9e17682a715c6 0xc060bb86471885 0x1d52182c66f00d9)) (q (w 0x1cbc179814b04a2 0x1bd437d8d3b0b6e 0x9fc1568d491a66 0x152416f43d785ba) (w 0x7418842df85ba 0x17fa1ecc0210623 0x9bc0e9442d984e 0x21322dac36d06e6))) (q (q (w 0x2b4288850d05be 0xbc28582911292 0x11a40078489090e 0x1c2d98a22815b) (w 0x14341eb42df805e 0x121c01780070a22 0x3c234848901b2 0x91c2d986ee87af)) (q (w 0x34ec1a082ed06de 0x1b6c13f82ad1a92 0x36442683d7108a 0x121c01780ad1072) (w 0x11a442988510912 0x359a056c007001e 0x38c07786270d9a 0x43c0a0814305d6)))))) (q (q (q (q (q (w 0x9d413789811472 0xd04164836b04d2 0x16ce6a48d3a87af 0x1cd42f2c2510295) (w 0x19bc1fd83db1326 0xb7c3488693170e 0x121c01782dd000e 0x7dc2db468588d2)) (q (w 0xab414a8d331a76 0x364007846904fe 0x1c561a0836c8d57 0xa82056cca10159) (w 0x25240bb864705ce 0xd0c6828b8285cf 0x52c0f980af021e 0x154c035821d044e))) (q (q (w 0xbcc1f983fd0ea2 0x34ec1ed872f0e06 0x352469986f50de2 0x21bc234827f055a) (w 0x215406c802f1012 0x1c9641d838705ce 0x179639785e50ea1 0xbcc2f282ad0de9)) (q (w 0x21fc16e82df0d0a 0x215406c872503ea 0x2ef41c3802f05ce 0x142c23485110a1a) (w 0x220c007883b10de 0xf4c1ea851c85bf 0xbc392c6ef0d0b 0xab469987ad01b2)))) (q (q (q (w 0xe1c173885508d2 0x21bc23482df090e 0x2214441800f1076 0xdaa056c935015a) (w 0x260216fc3a51302 0xb9e4ce85b50612 0x16d616486d5100a 0x1ce600b80210f95)) (q (w 0xaaa173c6d505cd 0xfec2fe42ab9292 0x1bfc4268dbb163a 0x20e406c82ad0dea) (w 0x1224243802f0556 0x20041a086cb0ba2 0x1b54003800f08d2 0x762155c50d0a16))) (q (q (w 0xaac36a831b0682 0x13fc4a642ab815a 0x211439ec63f0636 0x1cf440e4759801e) (w 0xaac3ac82c905ce 0x5d43eb42ab815a 0x32b4150828b01de 0x190c18a82e7854a)) (q (w 0x1cf600788530592 0xb24527817303a1 0x1ff411580ae8eb3 0x38c1238275056e) (w 0x21407d875907e6 0x1c0c38683fd00d6 0x34cc37886f307b6 0xc6c243827f055a))))) (q (q (q (q (w 0x1c23480db01b2 0x3c42982c9106e 0x1cf4436850d0a22 0xb944c0422b926a) (w 0x13fc4e6836d0246 0x20d416488370636 0xaac429822b11ba 0x71a115c0ad001e)) (q (w 0xd146b3823716fe 0xa84153830d0c4e 0x3bc3e9807902ea 0x190c65680e301d6) (w 0x71e44286771012 0x1f4c0c281790399 0x38c07580ef0572 0x215413f808501f6))) (q (q (w 0x3c41d8469038e 0x2c9c2bf800c838f 0x7e412885e70bca 0x1aac2db85fd0296) (w 0x1f3c37a8b9b0aa6 0x36c06c86f10e56 0x34cc1ed83fb07e6 0x11a424382ad0912)) (q (w 0x9461a281f2801b 0x179436585cb05a6 0xbb40fc85d112e6 0x1aac2db82dd0bfa) (w 0xfec31f800d10fe 0x34cc37a83db07e6 0x122424380db01b2 0x14340e38991055a)))) (q (q (q (w 0x142c00784690a22 0x202443780ad0d06 0x1a72006c22b110a 0x282c30b8b3d080e) (w 0xd1469b8a7317f6 0x157412a86010cee 0x21dc404850b1b1e 0xaae2e58972838f)) (q (w 0x2b441a81c71109 0xac2006c22b001a 0x39c5c140ad88d2 0xcb438483570dea) (w 0x8ae62b8754838f 0xab406c827f0b65 0x2e2411542b185ee 0x18346ff856e8457))) (q (q (w 0x8aa172c6910b76 0x1444195455d838e 0x22401f457f8a1a 0xa546a48cae8b67) (w 0x1a441fd860d1b76 0x214441c82f70d26 0x71c115886a8e1b 0x121c0178b75015a)) (q (w 0xf6c3c6893508d2 0x14441f985491b76 0x11a42438b750a1a 0x11a42bf8486838f) (w 0x1cf617b86928457 0x393c349834d1259 0x2dd44358d510ec3 0x11a424383fb005e))))))) (q (q (q (q (q (q (w 0xd346a8892c8edf 0xfec72785530d26 0x1de6428857f07e6 0xbc5ba82910586) (w 0x24d23c2c469090e 0x1e6e23484870afe 0xbc5ba800f0ef1 0x3449a8469090e)) (q (w 0x121c1fd87608ef3 0xe1c180476188d2 0x1de4180c469090e 0x183414a47798522) (w 0xcb41948c728f3f 0x129424c82b90bc2 0x1fec65f80e30bc3 0x364156827f0e7a))) (q (q (w 0x52411583fb0ede 0x1c3428881c70aa6 0x2dd449a802f0ef2 0x3c0068469090e) (w 0x24d40078784838f 0x11a42f0422b801a 0x1aaa2f0c27f01b2 0x1aae05685b706a2)) (q (w 0x154c3b7873d11fa 0x8ac3cd83f307f6 0x121c5ba850d0a22 0x71c006893508d2) (w 0x8ae210877e838f 0x11a4243802f0522 0xcb415d470d926a 0x328c388804d0df2)))) (q (q (q (w 0x1d5c3c9476f81ba 0x185419685810ef3 0x1dbc060870918b2 0x12fc6ad8d51094a) (w 0x2e24386876f9746 0xa4400381c7001a 0x24d42348487005e 0x1c3455388508e1b)) (q (w 0x1ea42ae477f801e 0x354428e87610f4a 0x121c1ea83d3005e 0xc04428855d88d2) (w 0x3c3bf8291000e 0xc0649a81c7001a 0x11a4243802f0455 0x1c32115c76f126a))) (q (q (w 0x1c0e3800d0aba 0x2142386c9350522 0x3c180870d0586 0x5c00e81088603) (w 0x11a415884888213 0x71c007822b0563 0x1224243802f000e 0x8ae0068b8908d2)) (q (w 0x8ac1fd873d0ab9 0x121c2448007038e 0xd4a115c469001a 0x157614a8d3b03ee) (w 0x1d4430a81930d01 0x157417782f50cea 0x109c2528c650566 0x3c2348ba30842))))) (q (q (q (q (w 0x9fc34286fb0dea 0x16040cb470d8f5a 0xadc15c832d0ec3 0xbd43aa476f893e) (w 0x38c0ac477f85de 0x1dbc3cdc4a50f0b 0x1d2438684bf0c2a 0x2b4156827f0df6)) (q (w 0x8ac428886b01b2 0xbc00381c7001e 0x341808489090e 0x1e7c34841c788d2) (w 0xca433a86148457 0x30438484a50ede 0x1c06e8d510012 0xaec02681dc8183))) (q (q (w 0xfec303834f0e12 0x213416e85490afe 0x1c1488d51094a 0x121c017850d0a22) (w 0x3c006893508d2 0x51206ec1c71af6 0x19441a186cb1a8e 0x31aa0eec89903e6)) (q (w 0x2fb442242dd868a 0x310a180c00f10a6 0x190c18082c302ee 0x11a406e8487070e) (w 0x55c25240dd838e 0xd1468d430181c6 0x2b4060457f8ca2 0x1e341ed87130e8a)))) (q (q (q (w 0x143428884691b76 0xab407185e08ceb 0xb4441c87e313ae 0x1c1a4865708d2) (w 0x134651470d8292 0x181c1a787090576 0x1dbe6a884a510ce 0xf2c54183af0701)) (q (w 0x4445ee8459013a 0x2f721d7c82b021a 0x85409f84f3013a 0x20ac3fb8085075e) (w 0xab435585e101c6 0x154c0a4870d0ede 0x19d41f883f307f6 0x1c341850b001e))) (q (q (w 0x1224243802f070e 0x374286851108d2 0x23c2006c00d038e 0x178642283af8da6) (w 0x217a0eec2dd03b9 0x3740e3850b075e 0x1eb439241c7801a 0x71c05682ad01b2)) (q (w 0x121c0178007001a 0x1c920e3c4690912 0xab406c87ad001a 0xbc0e3886d015a) (w 0x11a40038489090e 0x180412a400d81ba 0xc4c060888281bb 0x3bc3ea8025121a)))))) (q (q (q (q (q (w 0x21441618cad01d6 0xc8463d883a838f 0x33721d7c95504ab 0x7cc04d87cb068a) (w 0x43c08687e3004a 0x21344008d7d0182 0x1a940918c7b0b96 0xebc32186770642)) (q (w 0x3c23481c70a16 0x12e43c684df09aa 0x20c438c874b09ba 0x306288800d000e) (w 0x50c11a89250065 0x46c0448345155a 0x5d4486803f0e62 0x3bc3ea801500f2))) (q (q (w 0x21441618cad01d6 0xca438f82448067 0x17441a2809b050a 0x91c12787e30eae) (w 0x35f412c85fd03e6 0x2004426810f130e 0x48c2dd8db118f6 0x190c33b83210d4a)) (q (w 0x122c1c38033075e 0x11a400388310182 0x144426a850b001e 0x342a3854509be) (w 0x3061618aa68067 0x35ec2f0411b90a2 0x3c5d184e30236 0x1c00684b90a16)))) (q (q (q (w 0x32b4422411b8066 0x28f403d87ca82eb 0x434088855901fa 0x3c40081c7842a) (w 0x29d407184d50a16 0x3c0ba80c10842 0x46c2108a7501c6 0x29d2019c033001a)) (q (w 0x38c12b411b81c6 0x138c42b84b908d2 0x20e2122c00d09be 0x91412bc00f02b2) (w 0xca404b42458066 0x98c44d83590c0e 0x180413580b6812f 0x22409081290256))) (q (q (w 0x9433a8e188257 0x3ac077880d0bc3 0x12e426e851108d2 0x20e42da885510ae) (w 0x217c122886b001e 0x2da33ac00d0066 0x11a42f046ab8136 0x215c28884b909ba)) (q (w 0x3c41c85b510aa 0x217c006824510d6 0xcc43345e18066 0x180455b81f28e1b) (w 0x1f9404c8145068a 0x1784406870d012e 0x19d410a810f021a 0x20c42da876710aa))))) (q (q (q (q (w 0x217c28885450a8e 0x215c00684d50a16 0x21ac402800f1072 0x37204bc033048a) (w 0x1b4c2ad40dd8da6 0x142c122886b012e 0xce019800d09aa 0x12e4271888f1745)) (q (w 0x1faa04bc00d09be 0xc1c086809f02d2 0x38c1a08141028a 0x25c21084a507ae) (w 0x211428584690592 0x3426f881d001e 0x16c12c816a848b 0x36c378873711ae))) (q (q (w 0x9fc0728891052a 0xbdc007888f055a 0x11a421084a509be 0x137c1228877012e) (w 0x27e204bc033001a 0xc437a870905b6 0x9fc05682990916 0x9163948469055a)) (q (w 0x13740038dbb1062 0xcc00684b90a22 0x22c08781f285b7 0xf5e30081290246) (w 0xfe43d68d330915 0x147625c8ba30a3a 0x209c3d082450f39 0x11a415684b90a3a)))) (q (q (q (w 0x25c16d80070a3b 0x5aa04bc033001a 0x256c41d42db8e6e 0x142c00684d5001e) (w 0x10843cd45b5812e 0x150c25c85e19746 0x3400384e308d2 0x34ea2dac5b5012e)) (q (w 0x19d617b805b04b2 0x34ec0ff81f7015d 0x1c0c0358675172e 0xa5407280db0de2) (w 0x10a417b84a51122 0x2e8c2da8421083a 0x3425c800f09c6 0x11a415680970a86))) (q (q (w 0x10a6019800704fe 0x14722dac7610c29 0x25c2a1800d0852 0x327a019c033000e) (w 0x304429409781c6 0x1782214c033001e 0x12e423484df09c6 0x22ac0078853001a)) (q (w 0xc8417345e18066 0x91443682c30c86 0x144426e88311b76 0x3c429800d0972) (w 0xcc2f089051156 0x10a428e886c848b 0xcc45585e1048a 0x4e4244400d801a)))))))) (q (q (q (q (q (w 0x2141e5403388d2 0x4e62228387073e 0xef421b84390d89 0xb9e2798b3c848b) (w 0x1532214c2350149 0xbc25d451d96a6 0x1c2348489090e 0x17862ff884c8977)) (q (w 0x91c30b8c2b0ba2 0x2e141b7894d0b76 0x137c42886d50636 0x39c1a084bb09aa) (w 0x3c41d891101ca 0x25c48844bb801a 0x2dda33ac2c9012f 0x2614245870d8062))) (q (q (w 0x3433a84ba8e33 0x1c96228814a8e3f 0x121c25081390a99 0x44410a413988d2) (w 0x12ec00681388e53 0xebe00783ae8273 0x17f40a5825b18dd 0x108c2a8872f0c0a)) (q (w 0x1f0c4188b1d0dea 0x135c00380ad01b6 0x244407282ad09be 0x1c6443f84690942) (w 0x11a4156891101ca 0x137c44183af10aa 0x1c09c800d09aa 0xbc5e941398e3e)))) (q (q (q (w 0x24d42a68487017e 0x11a4250804b000e 0x32b4435425b9222 0x721d7c0e310a2) (w 0x26c3e581450a7e 0x35f41a287e30112 0x43c086811103e6 0x4a42e48db1109a)) (q (w 0x190c19086a50246 0x12ee33b88011072 0xebc25d8cad10cd 0x96c26a800f09be) (w 0x4e4006891101c6 0x1d8604d813c8e3f 0x48c10a86010d86 0x1d9e04f80628d87))) (q (q (w 0x29740f9476f8332 0x434406876f0c02 0x1d823b7c805021e 0x1dbc0918601068a) (w 0x21431f8d7d0fca 0xe7c0038ca3004a 0x39423484a10096 0x12ec65688050cee)) (q (w 0x135426f80e3075e 0x1d86488800f04b6 0xe1c3b7c0850799 0xe7c38f87610916) (w 0xebc25d84690942 0x38c12d84d509be 0x3c09c800d1222 0xd3c0cb8a12875f))))) (q (q (q (w 0x23f425dc605049e 0x1d0c483841b0846 0x1bd43798831118e 0x39438c80db1a66) (w 0x244402584df001e 0x96c1d784690942 0x1c7e003800d0272 0x1bd43f18149118d)) (q (w 0x1c6416880db13ae 0xd24007865701ca 0x2444025829101c6 0x4e41d784690942) (w 0x18023b0c007001a 0x23405e812904d6 0x14dc394479d88be 0x20ac3fb879d17ba))) (q (w 0x10640a4808501c6 0x34cc37a8831118e 0x1354072871901b6 0x11a425089110096) (w 0x3409c825b075e 0x1c7e3b0871f000e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17614035677211269466238532514847277060),(3,67),(5,1040433780048076967),(6,38085627907365398196707413),(7,544992735355641897),(9,127008694263955),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(19,3837138962656239214599),(25,423388948346871860),(39,12953493673),(42,68726054076475),(45,508963938873499696),(54,32038895677780574549164076),(67,2150173131189928839054456693186604),(75,828755246477664341),(86,15089828512195668254741),(88,122106193763040056035655730),(90,1761425),(96,1482921),(98,1134990128218931324),(99,234198726703366148),(105,12081062043),(110,9408979012007419560098),(128,119989023840511190087385094),(132,1135026966690889852),(137,1126021967399051411),(138,140752589652175),(141,83018967064646),(149,626464157034210386779887960197),(154,563003284902903825),(156,5172326446394993095449676016689216),(157,1187863),(167,2662693),(168,1228809),(169,936844941103079560),(170,12953395333),(171,13154451527),(172,1384598),(180,101166412382341),(181,1315075283132653572),(182,1315079681447600132),(186,1008905832400420904),(193,810742502202318980),(196,4169432591651031081001),(199,10625756967759084126224),(203,10847144907794660253702),(208,95668787273862),(209,126455515504774),(214,1148555359436939457),(220,14610298723676822290476),(222,106115490029732),(224,292768064666509353),(225,28412966877254866767618052),(227,68010268698575905989247016),(233,1148524020670759074),(234,16980582593),(236,1153027620231151785),(238,9445881505701604638870),(239,1806001728584532012),(243,12617728093),(246,14905446628856175214636),(248,846761398851321936),(249,102266259734690),(257,1135030815786934396),(266,999920074428203158),(275,3355828239),(277,563000534983155748),(284,468412297619251205),(287,1252047979570151442),(290,633902378359595182179548192902),(293,14610298719827592028177),(296,1148522920823586978),(298,1139516270988230696),(299,54407196450873161082904628),(301,436900847076171861),(307,563000536124137532),(310,869296994543485073),(316,121501739794500),(327,102266662445202),(336,103366442524836),(337,1035947774888738918),(341,9445881522748866920621),(342,47834259169287),(344,309512818325312516277833998376),(352,15089828501747421822980),(364,10625833528402255355937),(365,1747420847360221188),(366,1153061707238989974),(367,58337607609948269775757474),(370,7231686686777123766325),(371,9335047910078071439424),(372,628949711360505988119847665819),(382,20936679731121633869434561674052943876),(383,123315119501573945978855446),(384,882788549220032594),(385,3911115110478942609412),(386,309522188201296226113074610220),(387,106115557081250),(390,1139514621721690274),(392,8043708269822869651508),(395,9445881521099733999809),(399,9445872477612233072813),(405,3911115110478942609429),(412,139104933036225),(413,1153045213625245893),(414,123709488152726),(415,9445881489759491457199),(429,20771479616327491572077834781940203566),(430,56628405936150),(433,468430989316923400),(442,135254628819094),(446,138551418593404),(447,887298196832829572),(448,896305396087570564),(449,950348591616016516),(450,124804368744580),(453,178125984538628),(454,117111948681414),(456,112713230590085),(466,106115691282594),(467,1468220762757849094),(468,1468229558850871302),(471,5172326446394993095449676016689204),(476,122060220784775),(477,1040455773166313607),(478,1035945575865442438),(491,1139531663682060433),(492,981897982156111924),(493,15053020595190753755202),(495,923326993851793540),(497,14647106643978392584196),(498,932334193106534532),(500,436884902143926289),(501,986377388634980484),(502,9408979023552627589310),(503,119860593524899),(532,927838839682228358),(533,38387453479846891496267846),(534,7231862329362822791216),(545,1071978770998018193),(550,25994340371182922812669956),(553,16912310364),(554,138005085782212),(575,981902380739747986),(584,14765695172),(587,1098999269653250227),(588,4161183766),(596,12148088855),(598,122060220711062),(601,123709488226454),(605,400190841075786673730048582333815540948998),(606,52232909922324),(614,1098979476296319109),(615,140752589643931),(626,262472305979671137239970709570),(654,11953927060610865471492),(655,311992929939422362203222278210),(686,1338799984786681399450123550998534),(690,1153027619828400290),(695,15839297700),(698,2515256501033049214241853774282756),(703,1148555359436914863),(710,1108007568822427798),(711,9187586565073077551230),(712,17181909223),(715,130857387475110),(717,12148088979),(718,1315111018065862660),(724,463918595878076423),(729,882795696649994373),(730,5963330505628775702391204922843142),(731,67792919959790646135736381902550482992),(732,4169432579004164341805),(738,1639371844329504812),(739,1639378441399271468),(742,604186376364929407933922738308),(743,138554371571884),(752,6198601464106027712552),(753,13503521126143398363182),(754,980482667179423296885994389537),(755,13503584176538181550126),(760,139654017630414),(761,131407076245678),(762,139654017433774),(768,139100905914530),(816,1622149),(818,17181909176),(819,12950091770787864870978),(826,869287643123998805),(832,27112816739),(834,1576329145255452749),(849,1153060608667254972),(851,1098984424568430770),(853,792729751416569992),(860,69825297096763),(862,16711868597),(865,636378258548729276193869840529),(869,1153061708313116862),(870,131401304367238),(887,2804215883863232135172),(888,1751936540138848260),(889,1769950938648330244),(890,1787965337157812228),(891,136905037201604),(892,1751958533056086060),(893,1823994134176776196),(894,3318039),(895,1842008532686258180),(896,117110136291475),(899,3318025),(900,5838979091),(901,2515298597342057203464388349542448),(902,210474592203764686720564609030),(903,2914896348305489444868),(905,3252501),(906,1153061705292939448),(907,3318037),(908,25692699230105672135884806),(910,441403896880578610),(911,5172326446395214465389608747851861),(912,3350807),(913,3186971),(914,10625833546546344886305),(915,3318043),(920,103915996954786),(921,3318049),(922,3350817),(924,8043708269822064246824),(925,3252517),(926,563009333223759925),(928,77380661294670157846200361),(930,3252519),(931,3285287),(933,3350823),(934,1769972931565568044),(935,14352044320389790793794),(936,1783483730447679532),(937,14499618272979467206722),(938,1819512527466643500),(939,1842030525603495980),(940,7121289985950198546568),(942,98967322140813),(945,1135041261684228292),(946,105561505751093),(947,7305698874393304825991),(948,508960089911697440),(951,13289160873),(952,572025878461669447),(954,15503909011),(955,3252549),(956,3911169165218134999084),(957,3318085),(959,14905446628856040955950),(961,3252551),(962,1384471),(963,3318087),(965,307041169819187842248950251586),(966,14942340130748496445506),(967,14610298737421724516418),(968,26643054691),(969,27381252195),(970,16913375373),(971,32038674249289998237212676),(972,68726725247027),(973,92914571690054),(974,76472675581348570719199368),(975,67623992074276),(980,3318111),(981,9445872513900345131213),(983,9076838540037729075375),(984,140204712665261),(985,15053110685878018850874),(991,73753182877616450571665549),(992,200665972908036),(995,1013422079700615318),(997,756685010740740136),(1000,954843394345042004),(1001,864771401797632064),(1002,1134987379439861884),(1003,1143994578694602878),(1004,80273342496880),(1005,963850593599782998),(1006,1035908187637710950),(1007,140204713124024),(1008,37783101318059662709923844),(1011,9445602261634255257762),(1012,508960088569397265),(1013,1008886589873487968),(1018,572025877991931983),(1023,136905574113464),(1025,1153060607123661005),(1027,77380661308229890700910754),(1030,810728206269186100),(1032,1139516821281816738),(1033,15053034108739421585474),(1035,846779546632364201),(1037,68725181653069),(1040,37480722203628425615786028),(1041,563012080190726176),(1043,1567320846489067599),(1044,5172638446277990141194655717916862),(1046,112713163833498),(1048,123314344747336099095494722),(1055,7859195749650737307698),(1061,98531217857769513719308294),(1068,2150098844208105591415719610859524),(1074,68725584339004),(1080,1117012568181407864),(1092,13959757957),(1094,1148541615004549255),(1096,4026966036),(1097,950367285595668612),(1098,1035926878865449012),(1099,17114521813),(1100,77380661402821424854696098),(1102,7859263343234412232836),(1104,8117526758669507674244),(1106,1116972980930379896),(1108,1153060608667197628),(1110,923334690366128264),(1115,563017030140862524),(1123,980480551227332701892322541600),(1130,554003234286264358),(1136,468396903785209861),(1142,1148541614803132566),(1144,140754468741342),(1148,633901773675207329297907171490),(1155,463924093772251215),(1156,1139548160517644476),(1157,101167217877125),(1159,69827377741886),(1160,51682885672982),(1161,11611185306),(1162,563009333223923780),(1163,69825297276990),(1164,16712122549),(1165,108313439240333),(1166,134153372082354),(1167,1148536116574019782),(1168,468430990793293846),(1170,113260906021007),(1171,981896880765149317),(1172,572024230469492798),(1173,1153061708313116883),(1174,8254898198),(1175,1013432525396541492),(1176,51682885394454),(1177,1148557009912430812),(1178,50583374045204),(1179,1148539965200285846),(1180,17114521810),(1181,12617670796),(1182,116558367064148),(1183,134154714497157),(1184,101712879157288),(1185,134702322122872),(1186,1157564209166024768),(1187,1157562001754161216),(1189,8043748802220791185540),(1190,9408979022452780179644),(1191,1182081070101911382617469887591177164618350596),(1192,1157565308677881920),(1193,1157562001888608320),(1195,51682885673030),(1196,140754468937974),(1197,1148541614937571521),(1198,140202833838273),(1199,101716973256744),(1200,4464621033075656753200),(1201,122060220252295),(1202,1157494381789249600),(1203,1108012517094514854),(1204,127008023134358),(1205,135255031472338),(1206,572017632124526614),(1207,968383332164452484),(1208,101712879058984),(1209,9445881522748867313852),(1210,120960574963893),(1211,15101255815),(1212,69827176415297),(1213,9408979022453115945148),(1214,135802304004277),(1215,3173137230899041058820),(1216,869296994543542434),(1217,14765695181),(1218,3557064724),(1220,136905774579798),(1221,136905640345652),(1222,140202162569366),(1223,139104663568468),(1224,101709120962600),(1225,262470492037476332793191841836),(1226,139104663568436),(1227,1098981675520925843),(1228,981897982156251301),(1229,617050326775963686),(1231,9445872513900343959613),(1232,11073454133),(1233,1148541612990840974),(1234,140754468692149),(1235,58337681405932864185581713),(1236,4685941425714160476201),(1237,16980287698),(1238,123709823836368),(1239,13758939272),(1240,139654017376430),(1241,47834460618772),(1243,101166412488840),(1244,69825498669118),(1245,382843355748802580),(1246,1148554810553540792),(1247,140754602959056),(1248,1148553159339819158),(1249,123709958095053),(1250,1153060609606820021),(1251,633901773896676362166604251298),(1252,572010484829003798),(1253,10134519894),(1255,1745101),(1256,4058752127208035762198),(1257,1745106),(1258,1228945),(1259,12349259921),(1260,69827377725500),(1261,1099002567919771844),(1262,134155586904269),(1263,69823350849574),(1264,16712122552),(1265,4026966052),(1266,76775054650753708889129102),(1268,9224322400842373619866),(1269,15168348324),(1270,2271904730338006202848682145497134),(1271,4169459613798484017169),(1272,37480611406061045989883948),(1273,14429913224),(1274,262468981064678267941168398340),(1275,9445881522749001547998),(1276,3210102791484442050579),(1277,17614360195767043513140630773060124676),(1278,9003074081733309276242),(1279,436899746759057425),(1280,1121523315976626344),(1282,572010484829143110),(1283,9003029029246710292572),(1284,4685981958661636603942),(1285,140202498285778),(1286,16980336855),(1287,1139544861311606980),(1288,76473634987712128386293907),(1289,4161183782),(1290,136904701567144),(1291,57181517570055),(1292,9371945894126522908814),(1293,77078097897519443577815218),(1294,1243022085866012679),(1295,114362363814021),(1296,869299194036617277),(1297,32039854985043497856811012),(1298,137997232881726),(1299,138001528119390),(1300,69827377856604),(1301,69823350874150),(1302,122601385640006),(1303,12818202662),(1304,508960090381361169),(1305,17181909238),(1306,17181909161),(1307,9408979023553500029150),(1308,1148555905367113890),(1309,563017031214440493),(1310,123709689569415),(1311,122058542899350),(1312,572010484829167686),(1313,1067415241476603952),(1314,563017029805252677),(1315,277331515939624790701357154348),(1317,495453140528119846),(1318,563009333223923732),(1320,68725651431484),(1321,563000536661000252),(1322,1157562001888608368),(1323,1099002567651074212),(1324,76473634987712128721838227),(1325,120958896709765),(1326,9335178535359059820717),(1327,139103388934308),(1328,108307600261140),(1329,69825297104934),(1330,122058542596243),(1331,108308070047826),(1332,4612194978517299503121),(1333,563003286044188704),(1334,9408965512754617868478),(1335,13960249477),(1336,75566940623001157109170323),(1337,9445881522749001416894),(1338,47834460635158),(1339,9445881522749001547966),(1340,3557081110),(1341,47833453740054),(1342,124259109470341),(1343,47833453846550),(1344,508942496047636512),(1345,114358941237381),(1346,14765490323),(1347,563000534983155732),(1348,10133848102),(1349,14765695109),(1350,135806062395605),(1351,9371909852130196578344),(1352,115460667523219),(1353,1148553160883421371),(1354,9298023808193998979227),(1355,12349145111),(1356,136905708183736),(1357,14765744316),(1358,68726724984891),(1359,17114833121),(1360,342311506039324676),(1361,76170444067909114594205836),(1362,21104030009139818081447655068085469228),(1363,1507497),(1364,2039977),(1365,508966138500735047),(1367,292766963879641105),(1368,633901773896676370955582980116),(1369,572024230469492830),(1370,136904701427878),(1371,120958896939153),(1372,631419243840446821342454792354),(1373,127008694296791),(1374,1824013929413140486),(1375,103366442524850),(1377,572019281995808809),(1378,120958896939173),(1379,752191854459879465),(1381,134702254981172),(1382,495453140528185385),(1384,554003234286264390),(1385,140754468741325),(1386,69827377872990),(1387,140752589668571),(1388,1507461),(1389,16711999672),(1390,9335178538109449806012),(1391,1126004373065261234),(1392,14765490363),(1394,1035944471051493460),(1395,1035945576267300947),(1396,1108012517093875847),(1397,1022420481855627428),(1398,140203236311206),(1399,124806919266468),(1400,69827176546369),(1401,1148541614467629206),(1402,101167217918085),(1403,4169450606598088564777),(1404,9445881521099733065791),(1405,127007552766087),(1406,1148541614467727510),(1407,4685981960860727042096),(1408,9408965512753543889007),(1409,79169199677481),(1410,864788446912512165),(1411,954842291477291049),(1414,101161378701397),(1415,9335119953376042066052),(1416,113812809744520),(1417,1098995421160743045),(1418,7181320242),(1419,864770297587703849),(1420,69827377872958),(1421,9445881518899099295766),(1422,123314603042287727034376258),(1423,1130537662727880868),(1425,1148555356550946997),(1426,508965588744806441),(1427,4094124070),(1428,9408852908469007302810),(1429,14429888659),(1430,52507082006564404880493013468774170647),(1431,468430989384081446),(1432,127006881923183),(1433,53332421550148),(1434,140204712845505),(1435,999903580948406407),(1436,468430992672604201),(1437,140202162667727),(1438,981897982156210240),(1439,8523227183),(1441,27490542338055),(1442,1144034165945630846),(1443,114361021636741),(1445,468400752277233669),(1446,1153061705292939440),(1447,932341889620869256),(1450,62129588469840),(1451,4685981960860727042128),(1452,14899929223),(1453,16912310332),(1457,17614096554156082120664081284723015724),(1458,38085074315869460290191404),(1459,8389484636),(1461,118211393142934),(1462,68725651243067),(1463,9408965508355497582782),(1464,117112082702469),(1465,69827176046639),(1467,25692699230087530059710468),(1468,9408979022453853921468),(1470,127008492937429),(1472,4685941425713019625513),(1475,68725651152941),(1476,68725651284027),(1477,468430992672219143),(1478,3837386691975785865248),(1479,1135029716073300092),(1481,8523702366),(1482,8523595835),(1486,134702322122836),(1487,14610330271413866733609),(1489,311992929976338370547801489474),(1491,15952663001182005323465532663205511172),(1492,118203875909655),(1493,69826370846779),(1494,8154384208672582598789),(1496,20771337580031890127038055711911231492),(1497,15053047628335000698926),(1498,37480611406061045989908526),(1499,1010197460063806521014512951362),(1501,981902380337037398),(1503,50583642480708),(1504,1139547059999326328),(1505,1153061708313116865),(1506,1117012568180719693),(1507,122060219670551),(1508,122408425186410819356295234),(1509,119688342092277903713206338),(1510,1004420928631717972),(1512,7423673909982550660257605573017646),(1514,1098981675520925859),(1515,1130537659238097060),(1516,9076798001593969074199),(1518,119860593524848),(1519,13758505093),(1520,2550317075),(1521,113812742217864),(1522,9076838540037124849798),(1523,1008928925366222984),(1524,12349259911),(1525,13960265861),(1526,140204712927413),(1527,1153061709319823535),(1528,77380661420849021262217422),(1529,923346788416626824),(1530,8523395679379461947524),(1531,139654017458350),(1532,9150566957438622359672),(1533,1153061706366836926),(1534,1134987379641188476),(1535,1468220762757849127),(1536,4132561606656395673604),(1537,277331515423093440838376136765),(1538,56629211316271),(1539,56628204453895),(1540,130304812490844),(1541,140202431144134),(1542,42374132388109497791028127430919815206),(1543,1148554810150936802),(1544,563017030878896181),(1545,88859811269304740122779671),(1546,140752589668559),(1547,17181712591),(1548,8191282194922742087814),(1549,8302021206160155213958),(1550,134155922342052),(1551,572025879736934494),(1552,136903493566660),(1553,92369111253032),(1554,5071211541165059919798140304507026),(1556,7932856639454627004456),(1558,12349218949),(1559,4169450606599229276177),(1560,950348591616041092),(1561,12953493682),(1562,756687760258048040),(1563,12349218951),(1564,572019281996005438),(1565,756687759519809576),(1566,14429511775),(1567,1507463),(1568,1761464),(1571,16577495204),(1573,134156258173092),(1574,136905037242564),(1575,1802453),(1576,140204712829121),(1577,136905171460193),(1579,563000535318634528),(1580,5838782483),(1581,1126036811544150194),(1582,1121520017173348545),(1583,12349415557),(1584,135254830145746),(1585,68725986992195),(1587,67076786634805),(1588,5132068673496107718019775329861680),(1590,14765695186),(1592,563017029335531597),(1594,10067517573),(1595,140203236540623),(1596,1148539964663128214),(1598,134156258173124),(1599,1228933),(1600,123709958095055),(1601,15973802199),(1603,36876001003375281740070918),(1604,15089914069593136472110),(1605,436884902009765905),(1607,114362497958021),(1608,68723436593172),(1609,1761493),(1610,9482747981598920548526),(1611,117108995235900),(1612,139104060448961),(1613,12953395350),(1614,14765711573),(1615,12349415574),(1616,1581225),(1618,16711868600),(1619,2435051291319650533380),(1620,1153061708313141438),(1621,127008023019656),(1625,15503892644),(1626,9335178535359059959996),(1627,136905708437673),(1628,1121530460251791538),(1629,120958896750725),(1630,69823350931504),(1632,140754200461543),(1633,134154714497229),(1635,136901815607474),(1636,69827377741889),(1637,16711950529),(1638,69823350874134),(1640,1108007568553951367),(1641,810740302977540228),(1642,76775866384068991396659335),(1644,1144045710280605832),(1645,1098979476296319145),(1647,572024230469492801),(1648,572025879736934465),(1649,17181958393),(1651,572025878663061569),(1652,16712122537),(1653,1114135),(1654,123709823779023),(1655,1114247),(1656,1228935),(1657,1761415),(1658,12953493654),(1660,135),(1662,140203236073607),(1663,1139534415682830529),(1664,138554371571901),(1665,572025879736934462),(1667,134155184283795),(1669,1745043),(1670,123708817047688),(1671,9224385468831423414426),(1672,139104933036257),(1673,51682885287958),(1674,4169459613797343305769),(1675,17181909185),(1676,6308945987),(1678,562985691106394148),(1680,981901280825409620),(1681,139654017433777),(1682,1010197459362776192571587182654),(1683,123155436830816),(1684,139104932913336),(1685,1148548762367180998),(1686,563003286044188752),(1687,314468809833471633322033012780),(1688,9003074081739215569064),(1689,15089819494550180372486),(1690,563003285440069692),(1693,163426221028544491710826299398),(1695,170161456337575601869779096912309474443270),(1696,563017029805056045),(1697,418881499220639797),(1698,572025878327337013),(1699,16040902799),(1700,563000534513369133),(1701,1135012671898681519),(1702,47834259144711),(1704,3210030734989714432004),(1705,119688268305299409180672066),(1706,572010484829167638),(1707,508963937866604583),(1710,122060220211335),(1711,69826371084375),(1713,69826370846742),(1716,2576128491667288936085707345477676),(1717,139104932864184),(1718,1098994319904645284),(1719,1507351),(1720,46732801286149),(1721,252559716987521837668862312452),(1722,262463237744553761983627837444),(1723,17181909173),(1724,139103388999853),(1725,16980025513),(1726,626473226744648405331644784657),(1727,9076874571584802177199),(1728,121502545199184),(1729,9261373532570748764310),(1730,631423777755100336306609701014),(1731,1130538761300140182),(1732,4686036006804967399511),(1733,572025879535558743),(1734,563003285574426644),(1735,1139532214645293120),(1736,1319612968828518444),(1737,234199826416320516),(1738,129755526832261),(1739,319784162389303300),(1740,572017631654699070),(1742,130305886814344),(1743,1099002567651262600),(1744,436899197473169440),(1745,136905774579814),(1746,1008926177124515936),(1748,572019281391763503),(1749,495453140527947798),(1750,69825901010991),(1751,77380661434355422500454590),(1752,15906603181),(1753,12953493637),(1754,2576175536713549185944262510354485),(1755,4686022496006420889679),(1757,119687567288493311217205314),(1759,563003285440184340),(1761,572025878663061566),(1762,21103644531929143125007023640412209156),(1763,8117486230121823207556),(1764,68726725238869),(1765,262474119257666047147430658054),(1766,32040297801484556246286402),(1767,980486899120957393865433104437),(1768,74773099634773),(1769,56629010014249),(1771,68723436593188),(1775,30830486412040401280090116),(1776,14899929286),(1777,1112492474403037348),(1778,50583374045252),(1779,1148557007965921468),(1781,549493036447842323),(1784,51682885648403),(1785,9408979019154983493822),(1786,122059146903687),(1787,122604069830694),(1789,1652879341253935148),(1790,864788446912544809),(1791,90713736257586),(1792,18777597050402363529304283675741339692),(1793,68723839246372),(1794,69827377856572),(1796,139104932765880),(1797,572010485164728400),(1798,69826371108929),(1799,120960574365829),(1802,572024229798355023),(1805,123709958094993),(1807,9335178535360133824705),(1808,2150098843603384418182525842767876),(1810,8523726907),(1811,508942496182009897),(1816,508942496182009901),(1817,563012080190865453),(1818,4169459613797343174701),(1819,508967238012370989),(1821,307041169819187842248950194242),(1823,262474118076930293647676858374),(1825,4612235519711716900941),(1826,38387564232378275183771710),(1828,129755728085129),(1829,982955826473932651420346269719),(1830,982955826473932659117397450790),(1831,563017029469773901),(1834,1187975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596307 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0c48384230975 0x1bcc4188b1d118e 0x1c6406d8d330dea 0x135c007871f01ca) (w 0x11a425089110096 0x3409c825b075e 0x38c4884139800e 0x856086821484b7)) (q (w 0x71a1d7c4070795 0x35bc16188010a62 0x2444071800f02ea 0x38c12b803309aa) (w 0x14fc6d240339222 0x4e401941758a6e 0xb7406e4033801a 0x211433a8876838f))) (q (q (w 0xa0c3864257801e 0x11a414b829b0916 0x7dc057818e8977 0x109469d806b03fe) (w 0xac414a8d530836 0x1bd4382872d04fe 0x12ec05f80db0de6 0x3c447818f85ee)) (q (w 0x1c3414c41ff8096 0x14dc6d242b18916 0x160c12c89fa884b 0x377c46b85fd0c0e) (w 0x1bbc2ba83f307f6 0x36c13f888f08d2 0x34ec17787548977 0x15f438e84e68aeb)))) (q (q (q (w 0x80430385ff07ea 0x15d417a8259052a 0x209c6ef8c0511ae 0x3c23484bb090e) (w 0x1e8406d86fb04fe 0x394158888f1a66 0x128402581ff04fe 0x11a444782571222)) (q (w 0x7fe0198139001a 0x720e3c4ff038d 0x82c052812909fa 0x4441b781f304da) (w 0x1b2c2208307021e 0xd044d182dd0282 0x200441d86db0a62 0x3c48880e302b2))) (q (q (w 0x532052c1ff001a 0x3c0c74257815e 0x71a0c7c04b000e 0x200442886d30a62) (w 0x38c007818f02b2 0x24440ff84690942 0x4e4019800d014a 0x29600e87388067)) (q (w 0x181209cc0e50561 0x564429418f8bae 0x3448880e3001e 0x93c1ab400d8066) (w 0x2b840f94033865a 0x9fc09c41c78c02 0x11a4250804b1156 0x30fc61d41ff9222))))) (q (q (q (q (w 0x3c25dc0ff15b2 0x15f6112819689cf 0x139e007899109cd 0x15e0a180570281) (w 0x15a16fc10f05bd 0x48a02bc2df074a 0x9d404a470585be 0x1c1408f836b0826)) (q (w 0x16d2209c2df074a 0xadc15c86ad066a 0x85607582148b6b 0x139c0078991154d) (w 0xdcc13783a489cf 0x26043f341d983b2 0x7660ec83190612 0x166c3ea43098dc2))) (q (q (w 0x65a2cdc07100f2 0x96438547058452 0x2edc1c485e3090e 0x1d4c379874d0f9e) (w 0x1340cb87430e96 0xaec2c18229050a 0x11a42528d63056e 0x145c289883d0713)) (q (w 0x3419787090a32 0x135410a45e3801e 0x3c40089350e17 0xbc38584868e1b) (w 0x3c40084690e1a 0x1c2c67887ca8e17 0x20f45db86ff004a 0x1c2e007800d0a16)))) (q (q (q (w 0x1ec3e584ff0429 0x21444008cf101fa 0x144c422850b0e16 0x38c073800f001a) (w 0x139c19787090bc6 0x2af43a445e3801a 0x108c2c18229032e 0x3c19786b714c6)) (q (w 0x244423484a10096 0x139c2f18197801a 0x144c00783888bc7 0x1c2400385190a2e) (w 0x1aca1c4c00d065e 0x7c10a470b8bb6 0xe2425485e28e1b 0x19c43c544a989ce))) (q (q (w 0x65a2f1c3a11566 0xe22254c4e70952 0x12a441c81970f0a 0xd4a1c4c00f09ce) (w 0x145c71d44a996e6 0x3428983770a32 0x139e2ed85fe86ef 0x36406d86f51aa5)) (q (w 0xea238ec48b090e 0x1ab43c386150b02 0x16d415c82b70e92 0xd5a2c0c519093e) (w 0xcbc59f822704ae 0x157417a857484af 0x1cbc381806b04ae 0x1bc437d83f50802)))))) (q (q (q (q (q (w 0x1c7406d878b0dea 0x9fc19780070916 0xddc6da8d4284af 0x146428b800704ae) (w 0xab42c084a501ca 0xe24007800d04fe 0x36d469f425788d2 0xdde003827f0cd6)) (q (w 0x9fc00785810f35 0xe240068469055a 0x284c38286b68803 0x1d4419a8d248b6b) (w 0xc40fe86ff0dea 0x1e1448846ad8d72 0x1c72200c4010d73 0x1ab2382cad50846))) (q (q (w 0x122c14c829707f2 0x17f2356c00704fe 0xccc6e7471d8162 0x214238fc90f13b2) (w 0x129467f80e506ee 0x135412b85811076 0xe2423482ad04fe 0x144c42285190a16)) (q (w 0x95e200800f001a 0xfcc1fd871d1099 0x36c05686fb07b6 0x95c243848901b2) (w 0x9fc00785170a32 0x340038469055a 0x1f2a12bc4010712 0x48c0868cf11976)))) (q (q (q (w 0x121438288510636 0x11a415684d50d5a 0x244407280e312ae 0x1c12b81971076) (w 0x10040078389001a 0x32ec6d88dc686ef 0x326437084ff15a6 0x21122c0c31b13aa)) (q (w 0x1c7c42885810a3a 0x36c05686f50efa 0x3941bb84870912 0x65c488883b01c6) (w 0xab4007840104ae 0xe24006800708d2 0x1a3c1768abe801b 0x185413e88630b56))) (q (q (w 0x342d784690b62 0x23cc3218cda832f 0x218c0078849032e 0x16bc2d8861504fa) (w 0x218a0cbc469001a 0x65c00788490586 0x11a4633400f801a 0x3c00685af0b62)) (q (w 0x3e4d88594801b 0xf2a0cbc6391379 0x1e5401f4257870e 0x27ba1c4c56f06ef) (w 0x814036440184c6 0x16062858b008a3b 0x47a2d7cd470285 0x5cc52f45b1811e))))) (q (q (q (q (w 0x3ac07788a48d5b 0x1c7627688708e0b 0x1c7e0f98a391645 0x306a394c52f10e1) (w 0x9c405d4117822e 0x14dc438473983e6 0x1d8613187f88e97 0xa823c5c5d315a1)) (q (w 0x172c0f9479b8642 0x2bac52f81f28f43 0x744118830d102e 0x1e8e0bb8085039a) (w 0x1e9603c80710fa9 0x15b43d3c40d0b9d 0xa823dac5710f5b 0x348c2c947b78e62))) (q (q (w 0x1f260268dde8f8b 0x1f362b6838f1a01 0x198c3118de30ae2 0xd6a3f3c1770c7a) (w 0x35ac3f3435b8b7a 0x202e075880c8fcf 0x205e27684fd0041 0x1aca413c32f1871)) (q (w 0x44443848358452 0x181c20f85fe90fb 0x231e047803e9137 0x1b3a47aca0b10e1) (w 0x21c429f890d8bde 0x248e31386331416 0x19724a4ccc910d9 0x3724aac64b0dae)))) (q (q (q (w 0x2a9a06ec4ff0482 0x261e0d2800d12e2 0x26762f48651146d 0x1d2a38ec4fd0e39) (w 0x205c188474b8a7e 0x13ec1ec431189da 0x172c1d249b589d6 0x12a24dec69f06da)) (q (w 0xe7c25044a98662 0x279e07780c4939b 0xf341e8842f0779 0x5146a386ce93df) (w 0x5e41cb856e9407 0x293e08688a49493 0x5e41cb83771491 0x34042870506ef))) (q (q (w 0x2af63178762955b 0x26ea556caad02b1 0xbdc44849bb8062 0x2b0616780fe957f) (w 0x3332556caa91559 0xe5c6234ac981c6 0x3ac3eb4acf82f2 0x1f22570c0ef15a3)) (q (w 0x129448882b90842 0x137c6a247c988d2 0x2c0603280fa95c7 0x7340d1c2310345) (w 0x61415c4b0983a2 0x3462f87049617 0x9bc1b380569643 0x2c865908c9e80af))))))) (q (q (q (q (q (q (w 0x4921bbc07d06ed 0x2c8e137836705be 0x2d0627184db1325 0xae45a4c22516c9) (w 0x28fe1a18a3e96a3 0x3042425c84b0a99 0x19442d74b538b76 0x21c433e84cf062e)) (q (w 0x156c2af840517f6 0x133e1a085310d96 0xdca5aec1110241 0x1a242444b5f860e) (w 0x2d860ca8d748d13 0x2c8a598c39f1661 0x15041f084f3012a 0x15c16f813d087e))) (q (q (w 0x1d64137827506c2 0x1fe202bc1690636 0xb7e1238263168e 0x117c09584f3124d) (w 0x91c13182df0ff2 0x159c58442df905e 0x137451143e18ae2 0x122c2448003124f)) (q (w 0x1c8c39b4b238562 0xbbc0b584d70216 0xc07280cb05ea 0xac414b82990912) (w 0x6945a3c46904fe 0x27405d4b699146 0xa6417a816a96eb 0x2a6c00b4b7b852e)))) (q (q (q (w 0x32f422b845d05da 0x1c1427f82df0ab2 0xb7e285808502b2 0x1ae400688d9155a) (w 0x2364369890311f6 0x2c840d28941155a 0x2745e246b9801a 0x5040a289930222)) (q (w 0x2dfe45183270652 0x2e0e6998831090d 0x18d436785671a8d 0x2e0c02088a5159e) (w 0x34c088810d08fe 0xadc1938141028a 0x9fc45182910902 0x144428584690936))) (q (q (w 0x3428989030cee 0x2e164c38aad0c7e 0x1724217812b08c9 0x29241e883cd0d2e) (w 0x2144178705072e 0x5140888bf88257 0x1fe415b83270282 0x121451183f11462)) (q (w 0x228c06d812b170a 0x2c844a0827f0a86 0x14442858987034a 0x2ab435c88fb0a1a) (w 0x44934a23801a 0x11a45a384890003 0x25044518a230916 0x11a44c381a51642))))) (q (q (q (q (w 0x3435c850d0a22 0x76c3d98614924f 0x38c20edcd730f26 0x64c2ba4a2385ea) (w 0xad437d827f03b6 0x288c13f8683034a 0x7ca0edc8fb1146 0x2dfc0a281f50136)) (q (w 0x1fe40ed8327065a 0x36c69988311462 0x1434288882f1146 0x3940738aad11f6) (w 0x142c49380e3147e 0x1ae423485131206 0x6945908941130e 0x9ac0f941db801a))) (q (q (w 0x76c5a3457584e2 0x1ae4451892701ce 0x261c0d28b211282 0x1e7443e41db801a) (w 0x2f04042882f0d86 0x28fc0a987388d87 0x1b0c29f8459013a 0x244407187e90ff2)) (q (w 0x16d2361c085105e 0x28ac52086b70b06 0x23ec36186ea8b6b 0x76c48846c38a86) (w 0x2e0c21186048e73 0x9646998469163a 0x36c06c86f50ea2 0x39c4ab8b33130e)))) (q (q (q (w 0xca419688fb0e72 0x1ae455682c90d86 0x76c45181a51282 0x16da43ec00d1642) (w 0x21f437783d307aa 0x34cc37a875104b2 0xcb447d873901ce 0x36406d86c30652)) (q (w 0xb244518aad130e 0x3459081a51282 0x2d1a2dbc1db0d72 0x228c0d2891101ce) (w 0x250435c81db0b6e 0x344c381a51642 0x1b8428988d883b7 0x16de341888112ca))) (q (q (w 0x1ae62458e3b0911 0x2362361c68308d2 0xcb46ba46ef91e2 0x2b4c46c47398652) (w 0x305c292887090fb 0x288e1318c2e924f 0x7b23cec5070f39 0x18044bd41ed8652)) (q (w 0x21f44934b2189fe 0x76c377c8d90dde 0x23d2493c00d155a 0x1b2436586250bde) (w 0x1a842e48601068a 0x19dc31f882f0d3a 0x1e41cb83e08bdf 0x2c441e643e182f2)))))) (q (q (q (q (q (w 0x21c43828079072e 0x240c2f7850709e6 0x142c0ed8aad0a26 0x7ca47ac00d124e) (w 0xb7451f86010556 0x240c47a82ab8c7e 0x20bc556850b0a26 0x23d6493800d03b6)) (q (w 0x228c0d282ed0ab9 0x355407280e704fe 0x341978987124e 0x7cc22c8152930f) (w 0x19ec33c85cb10e2 0x1e744c386a10d46 0x1fe403f863f105e 0x2ab40ed88fb0fd2))) (q (q (w 0x1e76006832f124e 0x165c4c3cc3911c9 0x28640dd843d086e 0xd2422c81530176) (w 0x35540718c9f0d52 0x1fa43fc809d00fe 0x21c419788f511f6 0x2ab43ce850709e6)) (q (w 0x1d2a0a9c00d124e 0x18fc2f7869d0b92 0x96c15541bb8cee 0x240c0dd85070e96) (w 0x20bc55688f502a6 0x7620a9c00d03b6 0x6940a988811282 0x76c006882f155a)))) (q (q (q (w 0xe3c22a869c82a7 0x27c20edc63f0b92 0x2aa40a9425b83fa 0x3ac07787d2886f) (w 0x17be1c38c1c88ab 0xac23cec6991899 0x58c2f748f5800e 0x9fc23488f48bdf)) (q (w 0x249e6aa80e501ce 0x30924cfc99f052d 0xb9a069c0d3021a 0xe941b642e78a0e) (w 0x2c460b38dc4955b 0x266e07d82471335 0x23e22d4c0e70b51 0x23e62b2836d0466))) (q (q (w 0x166238cc4690e31 0x2cb414a4b7f875a 0x9fc6e983331622 0x2e0e28984a3165b) (w 0x316447ac27f11e9 0x10f42208a18970b 0x279455a45ed8bda 0x17d411e82410486)) (q (w 0x18dc66088789433 0x1bc43af8b829723 0x20ec2d4800701b6 0x2cf25c1c0d908d2) (w 0x4542b0852508ba 0x2e0c43b8d8f0ab6 0x10dc68b8b910d06 0x2e442d4818d170a))))) (q (q (q (q (w 0x10dc2348d171076 0x2e163d881d29707 0x29ca5c8c64b12b1 0x2e5e33b86c7087a) (w 0x2e0c68b8b911109 0xdcc18f83a49707 0x35dc42a431f86da 0x2a421b9cb831a2e)) (q (w 0x164c1c286310c5e 0x3f42f6807300f6 0x2e0e1d684a301c6 0x2cf41da809107bd) (w 0x8f4088810d156a 0xb9c2fa81230252 0x144c23488091706 0x17b450c42e798a6))) (q (q (w 0xb9c1cb879c9013 0x126c629880908aa 0x254c4a882e78dba 0xdcc36f89450d06) (w 0x1bc43af8b2c8f3b 0x128c07288f501b6 0x21e447ac5a90ebf 0x20ec00384690f3a)) (q (w 0x254c4a28513086e 0x21541b986df0d06 0x34a221bc3730dbe 0xb1c331479d858e) (w 0x128a21bc637086e 0x254623485131ade 0x286656c845501fd 0xdcc36f84370cb2)))) (q (q (q (w 0x10de136836e86e7 0x2d9232cc75705fd 0x1c8c0854b2d830e 0x75443d47238ee6) (w 0x4e4251437386e6 0xb9e35482e68273 0x21e42d08cb71075 0x18dc4ac887f05ce)) (q (w 0x1972173c33906e6 0x18dc34182e712a6 0xce656f81f285cf 0x18dc17389450cb9) (w 0x254e2d0887e85cf 0x193443c86571282 0x2b3c22a8c9e92b3 0xdcc4ac89531076))) (q (q (w 0xb9c0ea864d10f2 0x1c6ef895683ab 0x244407380e50a26 0x27c0f942e781b6) (w 0x2441ef8145013f 0x44443885410126 0x48c094810f021a 0xb9c2444373905e)) (q (w 0x13cc28388710832 0x34289846909aa 0x8c45bf445583aa 0xe940f9887106de) (w 0x1a842e586790cf6 0xc6c22a81db0d46 0x159c31f8869105e 0x75400688e5057e)))))))) (q (q (q (q (q (q (q (w 0x104426288708a83 0x17ac4088973129a 0x74c5398df3172e 0x254e31f882f0f62) (w 0x23944a985411205 0x4a22a0c1d5001a 0x15c42b580390d2e 0x18fc3828959872e)) (q (w 0xb9c20c837296ff 0x342a183738936 0x11545ccc2b11707 0x2dfc25180e701ca) (w 0x159c13f800708d2 0x239434189650b6e 0xd7c1b281d5001a 0xafc43485410daa))) (q (q (w 0x21c22a0c1d5001a 0x17245cdc679022a 0xc6c27f8c990d42 0x2e8646c86e10c7e) (w 0x15060ea800d0a82 0x185c18d84550d41 0x150432889030c42 0x3415f886911ca)) (q (w 0x7540068ba103aa 0x2ebe07384a2974b 0x2dfc22a8b830271 0x16dc5d780071206) (w 0x11a40ea800d04fe 0x1b841af836511b2 0x15043118651174a 0x3447282bf10d2)))) (q (q (q (w 0x19444a9454183aa 0x115418d88f892a7 0x240c31f8541105e 0x75400688e512a6) (w 0xc54417831e91f3 0x150447c8869063f 0x34377800d03aa 0x3945cc48f983aa)) (q (w 0x9fc5d7891101c6 0x1a925c1c00708d2 0xc9c1d285cb144a 0x115431f831b1706) (w 0x23642db86d5105e 0x1a0c47c89650dc2 0x256222ac00d03aa 0x1c145f449598c7e))) (q (q (w 0x242e4cb890b114a 0xed4039819f0ecd 0xa2445281f30e0a 0x30cc4cb890b12b2) (w 0x1d9e2b38315105e 0x1d9a485c2310b2d 0x67c2cc4a25801a 0x21a25c1c1f3076a)) (q (w 0x239422a8995144a 0x340ea88f90a82 0x36c38782e688ab 0x9fc5d782b1090e) (w 0x144c6aa80e508d2 0xeb43d742e7800e 0x19e433d887103e6 0x1a8c35085cb0c42))))) (q (q (q (q (w 0xc6c17384d503b6 0x2394417863f0ace 0x1aa41b941db83aa 0x15c21b9c5130a86) (w 0xe1c2a0c56b161e 0x2dfc4ac83730916 0xb9c31f856709aa 0xb240ed835f06ca)) (q (w 0x75414888e508d2 0xdce31f854085cf 0xc6c4ac870501fd 0x239417381db0ace) (w 0x76e0ea8ba103aa 0x76c4b289531205 0x76e0ea88e50d06 0x1d9a173c2bf063d))) (q (q (w 0x275c3fc431f857e 0x1c3e03988a48a83 0x1d9e1cb81810ae1 0x166218fc31f11c9) (w 0xc7c17347af80ba 0x7540ed8869132a 0x212c699878883b7 0x1f12173c4690912)) (q (w 0x1a841b786170c36 0x366435883270cd2 0x135c6e584190846 0x12c17384d509ba) (w 0x144c5028911073e 0x1a8218fc6a908d2 0x2f743c4c67909d6 0x1f1646b8ad3182e)))) (q (q (q (w 0x2b4c60b87890149 0x18fc3e285a5108a 0x11540ed8007063e 0x26dc0ec431f8636) (w 0xc7c3c4c2c9010a 0x26dc4c081ce863f 0x212e2d288e28f8b 0xb240ec48f9908e)) (q (w 0x275e40f88f912a7 0xc7e0ed8455063e 0x289627985070149 0x2c3e42985a511fd) (w 0x2dfe40085a51055 0x8400b837f06e5 0x29cc5cb84c5003a 0x25cc2088b7f170a))) (q (q (w 0x159c5878651129a 0x17ac6f94b998c7e 0x2dfc408cb851022 0x26da5cccb99161e) (w 0x17ac2ca49b7810a 0xa443c48b989743 0x76c22a831f13ae 0x219c2d28838863f)) (q (w 0x159c6bc8aac93af 0x275c15f8bd5057e 0xc7c0ed84550c7e 0x2ab418a89d6955b) (w 0x2ab618f81db08aa 0x2ab25ccc2c9136d 0x1e8c4234aad8f12 0x207c43082bf1096)))))) (q (q (q (q (q (w 0xc7c0ed8455155a 0xe3c54d8bdc863f 0x25646e583730832 0xb9c26a84dd09ae) (w 0x235c1568513140a 0x292425c29108d2 0xe3c20c81230222 0x137426b83731b96)) (q (w 0xab4173895909aa 0x16944228513140a 0x2c3c37084691096 0x1f62425c2910daa) (w 0x265c31382891706 0x1d9c6bc82bf123a 0x1f2a556c63f0ace 0x24444cb80e317d2))) (q (q (w 0x2e0e15f88450a26 0x2e0c5ea85a51559 0x212c4eb82bf0ece 0x1b5458786e10ace) (w 0x1a64698484b8c7e 0x159c4258319062a 0x1154003863f11f2 0x30720edc31f03b6)) (q (w 0x15a18ac39702f2 0xb24209405781de 0x159c356863f062a 0x115628986748633) (w 0xc6233ac00b0f89 0x23a218cc1db1732 0xc6222ac8d108aa 0x1b840ed84550636)))) (q (q (q (w 0x23aa0edc31f0daa 0x254c42443198b4a 0x23bc00688250632 0x2e4a18fc1db03aa) (w 0x1b5446988f70a26 0x76e0ed831f0dc2 0xc7e16480850ce9 0x1d7a18cc3191091)) (q (w 0x1c34186ef0a26 0x16a44778153109e 0x115623482bf10d2 0x12940abc39702ad) (w 0x77407180f90e0a 0x25cc2e4882f0e96 0x1154481863f0f62 0x144c513445588d2))) (q (q (w 0x20bc377836d137a 0x2e141b646758c7e 0x115441786751206 0x19d62d088fa88ab) (w 0x213c4a0882f03b1 0x7540ed84550cea 0xafc47a886883b3 0x54c427800708d2)) (q (w 0x11563418b0d11de 0x16844278941012d 0x25942db88fb08aa 0x76c0ea868303b2) (w 0x7663c4884c812f 0x15c1f0826f0825 0x20ac36a849b0eb2 0x21431f82c90dc2))))) (q (q (q (q (w 0x168c2cf81d9109a 0xc6c0ed8097001a 0x25e007859880af 0x27f20ecc26d0129) (w 0x26120edc4d50d2e 0x2e821f0c9b30bde 0x115632881f30016 0x1f222dbc38f141d)) (q (w 0x36c06c815901c6 0x21e4437827f07c2 0x21fc2d2883b0b3e 0x215431f8881001a) (w 0x21fa2f7c1d500ae 0x15c440800d0b4a 0x9542f741d583aa 0x21c202bc05703aa))) (q (q (w 0x48c09481110126 0x1ec38740939782 0x18dc56e88d083ab 0x34c4103856c84ab) (w 0x19e427986a48bdf 0x1c3e0c28b308ceb 0x25ea128c34304a1 0x32ec669475989fe)) (q (w 0x86408f475f8252 0x1e2622c80b88433 0x2b4c08a85250149 0x9da3d8c4ff11e2) (w 0x1f1605e80b9046a 0x1f8a425c6fb0efd 0x35543f480e313aa 0x172455848f1865e)))) (q (q (q (w 0x254e325865c91eb 0x267a33dc67b0f41 0x1974310893504fe 0x1c8c1c547a18c6e) (w 0x122c00180e50196 0x368413f82ef0562 0xd64234854f09ba 0x1224000848a8197)) (q (w 0x144428680019646 0x22ac47b827f03fe 0x1e8436e86d111ba 0x2a443eb41ff88d2) (w 0x1c8e07e807b00e6 0x3bc25281570fad 0x38c075815781f2 0x197431286270e46))) (q (q (w 0x1eaa3d0c4690cca 0x2e443d047ab8b92 0x4ec3fe47a18c6e 0xa524b9c7e91222) (w 0x1dfc3aa897b82ca 0x1bec4b9832d0652 0x9fc47b8469175e 0x2540f2834692e7)) (q (w 0x47c0a085070146 0x43410a813f1832 0x3f403d80730fae 0x27ba0f2c83713aa) (w 0x1f5c4ac83970ace 0x79407580ef01f2 0x1c8c071815683cb 0x854698828f0c5e))))))) (q (q (q (q (q (q (w 0x1a6c34c8323061e 0x55e41b849b03ca 0x2b6461f8ad101fd 0x23744b9850b02ae) (w 0x1e8436e86d114aa 0x7fc06d80d9000e 0x18dc1a4868308d2 0x14dc052415780ae)) (q (w 0x7fe368895283cb 0x55e31b815710a6 0x238c10ac32f1ba5 0x223c36143479982) (w 0x1a6e28b851911a6 0x1ae628c85170d71 0x1ec0398a910045 0x3f431286270102))) (q (q (w 0x35543f480e30cba 0xd1c02b8637065e 0x1dfa1a3c0570c6e 0x23c442646c39b52) (w 0x2f721a3c057068e 0x1eac08a855b0a4a 0x197431088d709fe 0x374c12a47238c6e)) (q (w 0x97c1978cbd05da 0x197466086210e46 0x9561a380570c6e 0xd1c12a87b11089) (w 0x2024629425582ae 0xe1c0128372868f 0x23442b3848b16ee 0x24445d78dd301ca)))) (q (q (q (w 0x211402b8469065e 0x1b74493869b111e 0x27541f487f68d37 0x21341978d5501c6) (w 0x36c37d86c28e47 0x1b0e289800701b2 0x1b0a3d0c513175d 0x15c23487a11726)) (q (w 0x15c12f83530a26 0x1c8c4788057065e 0x28aa361c69b00ae 0x1c8e37d877f030e) (w 0x159c326839f17c9 0x16a407388d1094a 0x1c8c1a947a18082 0x234c12f832f0f42))) (q (q (w 0x1c36188d7108a 0x1b7434d80db01b2 0x15c234815704aa 0x55c5c8886c82af) (w 0x1a6e413886084ab 0x15c43386371982 0x2b4c49746c38a26 0x217c60b89b50ab6)) (q (w 0x9560ab82550d86 0x126c6aa80e3068d 0x21b442f80570692 0x144c43380570d36) (w 0x1b4443686dd10be 0x1a8a0abc15704aa 0x95630086a10cf6 0x24ba085c4c10215))))) (q (q (q (q (w 0x1b742b0855f09f6 0x29cc27989c6868f 0x23d45f788710e96 0x194431f8677105e) (w 0x15aa260c56718ee 0x13cc283856d1332 0x150233dc63f0d2e 0x2ebc07180cb0292)) (q (w 0xb4412f88a31222 0x213c02b84690692 0x32e0ab886911f6 0x172c34dca3f03e5) (w 0x18044ac86a50e0a 0x19ec065850b0afe 0x31dc31f8677105e 0x168447284c10ace))) (q (q (w 0x11a40ab88fb109e 0x1d2c2bf869a8197 0x25642e585c90e0a 0x18fc33b882f0d4a) (w 0x19ee2b38c770cf6 0xc8e34c83231a61 0x159c260867b8cf6 0x13060ab84690c7e)) (q (w 0x290c34dc5d51c01 0xbb417a82ef0d4a 0x135426e83590c7e 0x368445188ef0a9e) (w 0x9fc00046c380ae 0x23bc6d086c30a22 0x213c47d825f1146 0x1304472846910d2)))) (q (q (q (w 0x15c0ab86770196 0x117c04684168003 0x32e2e4838f0a0e 0x24d42d485470271) (w 0x21a4451800104fe 0x55c26088e508d2 0x236436986ee8003 0x55c48180010273)) (q (w 0x18fc33d81ba8003 0x240c2b38c771782 0xbb464544c182ae 0x172406586a50ff2) (w 0x19dc29f874b1782 0xa4c0d8467b8c7e 0x1a40da46c3831a 0x1c0c36183590292))) (q (q (w 0x1b0e0c685a90de2 0x1b0a377c293129d 0x11a426088e50b42 0x15c47d825f1146) (w 0x406c80db109e 0x240c09c815710d2 0x116412b400182ae 0x29841b94257875a)) (q (w 0x11a42b382d115b2 0x13060ab80570692 0x13fc43e8b9b0d41 0x11a435c46c391b2) (w 0x178c25046b98d06 0x1ae4245848907f2 0x1304472868308d2 0x21a445188ef124e)))))) (q (q (q (q (q (w 0x13060ab88fb0002 0x35543f480e30a81 0x41a482d1065e 0x15060ab805711f6) (w 0x1d7c0408a5f1235 0xdcc382812901fa 0x18fc2b386c312b2 0x150446c84ff05da)) (q (w 0x213c12f8cbd02ae 0x55c02b88fb0002 0x168412f86ee8a83 0x3642a088e5197a) (w 0x23bc00084c101b6 0x23ec12f88691146 0x60ab884f00ae 0x35606a84d108fd))) (q (q (w 0xc5a23fc63f0eb1 0x169459243178db6 0x134632387668983 0x2bfa2a0c37b13e9) (w 0x168c1b145e38b3e 0x1b0e0038ca68d73 0x27e2377c3791bbd 0x1cc438f4723850e)) (q (w 0x45e00c81168e3f 0x372a12ac63f04a9 0x1b6c403475986f2 0x17b62f485ec8ebf) (w 0x133a1adc5ab06b5 0x16b434d44cf8db6 0x1d9e0c98b2e8d37 0xbf23d0c62d1245)))) (q (q (q (w 0x3e418042fd85aa 0x1eae2a08bb08603 0x2e9a3d8c0070f91 0xc844cb437986f2) (w 0x11c439147c98c86 0xb1616287e68e47 0x1e82184c2c90611 0x1b7466047a1868a)) (q (w 0xc844be47e78c6e 0x201e0ab82c71232 0x17241de8c3708c9 0xf341e886f7085e) (w 0x188c042848b070e 0x1ffc33286630dba 0x18dc234849b059e 0x4440694809900e))) (q (q (w 0x1ca6292872881a7 0x355407388a3168d 0x23c631486a490fb 0x202402b81a510f9) (w 0x1724416856a90fb 0x2f04091482d8c7e 0x20b43a58a930bd2 0x1ab40698455061e)) (q (w 0x18fc41785670ca2 0x32c3b0482d8cee 0x229233dc74b0cf6 0x188c56786ad013e) (w 0x23942d48b688ec3 0x236443e8903105a 0x15c240849b0002 0x21f6234880910d2))))) (q (q (q (q (w 0x23d618a870502b1 0x23d447285a90561 0x9fc66680e50c7e 0x15c481800108d2) (w 0x23d640488a310d2 0x13fc47a86d30375 0xf3a0ddc80910fa 0x293c091487d80e6)) (q (w 0x13fc1908cbb19e2 0x117422b801691eb 0x21c412b848a9247 0x30e447289a50196) (w 0x1fe404086eb08d2 0x6ec47d85130fd2 0x15c481832f0692 0x5a12bc80911b2))) (q (q (w 0x4bc08880911902 0x23d409481230e0a 0x95c245c4ff0642 0x23ea12bc8090376) (w 0x17a422148f59012 0xa436144438a7e 0x21c463c871e924f 0x1a9420a81110b96)) (q (w 0xc8433d81290246 0x19dc321882f09aa 0xa2408c82ea929f 0xc340f988710686) (w 0x15fc63b8d790b6e 0x19dc321882f0ace 0x17243d0871e8233 0x6043528db10552)))) (q (q (q (w 0x13544a787050642 0x24d433b8643105e 0x15c40482570376 0x2fb446c430d91ea) (w 0x20240dd8257061a 0x95e6fd85e68377 0xae2186c1110281 0xc8466385e784fa)) (q (w 0x214c474818d1ade 0xb1c4a8879d058e 0x1e761cb83cc8d4b 0x12943f5839f0cc1) (w 0x3fc07180ef01d6 0x11a40ab82c70d4a 0x4f40318a4e82af 0x9dc119823113ca))) (q (q (w 0x116405c80bb0116 0x2040658871013a 0x1bac3f489a50ff2 0x39c6c9802511f6) (w 0xa44197891101c6 0x144c02b83490002 0x126c0ab88d91206 0xb1c32f40638376)) (q (w 0x1b4432580010c86 0x24320abc0630177 0x462330c53f068a 0x15c0ab88fb0cf6) (w 0x354208cc0630002 0x58c0d846a59696 0x1a942f382a90f43 0x63412f88a30522))))))))) (q (q (q (q (q (q (q (q (w 0x23ec42788e50b42 0x22c04e87888bcf 0xc842f340938126 0x15c0dd80010c86) (w 0x303a08cc1570232 0x23620abc5670bd2 0x122c03181190176 0x7fa000c001100e)) (q (w 0x2aa400040638c6e 0x4240882c8177 0xf3208cc0bb0936 0x3bc5678397048a) (w 0x21441782ab0e0a 0x1fa43fc42458cee 0xd1430081f30126 0x4042882f064e))) (q (q (w 0x1d82049c0570176 0x5040a28a03021a 0x9140958a3f0126 0x126c33b81190cf6) (w 0x23640008057105e 0x169a049c0bb11f6 0x34cc3dc89870aee 0x144c6aa832f01ce)) (q (w 0x69447d80931206 0x40a980571146 0x6ec43488d911de 0x6944af40938176) (w 0x20bc3d180930002 0x24e04980bb0002 0x38c48182df1221 0x15c0ac813911f6)))) (q (q (q (w 0x2ec00080930a86 0x24e6b98a2a8003 0x2ee2cf85a31099 0x46642285a511ad) (w 0x2814531870f0d6d 0x2734695412b8a26 0x1c7c2bf85eb0a16 0xb446bc8b7f08d2)) (q (w 0x23e42b383490cae 0x3458786770176 0x275209cc00100ae 0x4a404a8e1b025e) (w 0x25619084ff0246 0x4be27585250ab5 0x33b20a9c63f03b5 0x25408c41bb88ae))) (q (q (w 0x4e4197812b03b7 0x16dc16884d11af2 0x2ec31f88f90ace 0xd24006865708d2) (w 0x4aa09cc00100ae 0x13541734245865e 0x2fbc44c82550a16 0x2ec47c865116fe)) (q (w 0x48a155c001001a 0x172c15581530d32 0x34c23482ad000e 0x159c328863f0cee) (w 0x344eb80bb11f2 0x54e240849b0002 0x34c44cc820f0ce9 0x16dc0a9856b0ada))))) (q (q (q (q (w 0x23e42b38c770c7e 0x54e000800d0176 0x18fc5bf8bef1641 0x400680bb11f2) (w 0x340a981190da6 0x11a412241198002 0x2c3c6b78ccc82a7 0x4e402b89d70232)) (q (w 0xe0208cc001001a 0x17ac69582ab876a 0x4e45bf87c90e3e 0x2c3c2b384d11af2) (w 0x3408c80bb11f2 0x54c47c41398002 0x15c09c800d0176 0x35e426881db0002))) (q (q (w 0x23e42b385b70232 0x400680bb0c7e 0x38c1cf8a748233 0x54e122885e8273) (w 0x12820edc2ed13c5 0xab42ae42df8af2 0x2d1a173c32f04fe 0x1ec2245c469055a)) (q (w 0x167c43045798f0a 0x167c46b457f90ce 0xf822f3c8d10b4f 0xa3417546758c7e) (w 0xd0c187880d05d7 0x194422a8cfd01a6 0x19d40a9886d0cee 0xe1c60e815b02f2)))) (q (q (q (w 0x11a4240849b1366 0x159c35680570c7e 0xbbc69d430f8232 0xe2c5df434383ae) (w 0x1ecc1ea84d70cf7 0x1e4c63383430d33 0x9fc15680ad0efa 0x1a0c06c80db048a)) (q (w 0x1c08c81a508d2 0x916187857700ae 0x20341468a710041 0xc542db8c7719fa) (w 0x21b433b865108aa 0x18fc234880502a6 0x4642b386ad00ae 0x121c1f9860282a7))) (q (q (w 0x366426a85bb07b6 0x176c12786a10d3e 0xb9c049867105da 0x195c46e86eb065e) (w 0x18fc08c81a50692 0x19a415688d311ae 0x402b879318ce 0x109451f409388d2)) (q (w 0x38c049845518ee 0x36406d87b10b6e 0x20741f0827f015a 0x159c3568153048a) (w 0x1c31f81190aee 0x1ecc2b18c668127 0x2a840b183d50ae2 0x121c1738295070e)))))) (q (q (q (q (q (w 0x241c60288310efe 0x1bec13f834308d2 0x54e24580d901b6 0x1a6419785130b69) (w 0x1d0c0a9879318ce 0x2b41a186f30efa 0xab424580d901b6 0x179c234827f162a)) (q (w 0x1a0c00380930afe 0x6940008057001a 0x15e2049c63f0232 0x36408c857704fe) (w 0x202a0a9c67501b6 0xc540ac824581de 0x54e31f811902a6 0x1c241c5877b03d9))) (q (q (w 0xac401882f507f2 0x26cc4c288910912 0x11a413f8b15055a 0x23fc5648158849f) (w 0x36c2bc859f153e 0x15fc13f824f01b2 0x24c08c800d02a6 0x15e0008057000e)) (q (w 0x15e02b8d7b0231 0x24e2ad8803125d 0x197437b8697189d 0x2740a241198726) (w 0x13ac27d8d2082a7 0x8ce11981f2849f 0xa362b3817914f9 0x145c23786710985)))) (q (q (q (w 0xbb41a88c688563 0xa06140829685cf 0x4aa187c45b1a41 0x129a095c513122e) (w 0xd0e07382b9009a 0xf866668c131455 0xfbc00e802106fd 0x4aa1ccc39d0732)) (q (w 0x59400243f3865e 0x82212c00704fe 0x14041ec41138226 0x11bc251445589de) (w 0x1d443a283e088b7 0x1bc438880de87c3 0xb414a448b800e 0x11c46f844c38916))) (q (q (w 0x140605f848a89df 0x15e619a81871425 0x2e22dac505189d 0x10cc00e45e78132) (w 0x8943ab46758806 0x316438484ef05fe 0x9fc588847101ca 0xbfe4c2889103fa)) (q (w 0xbfc34cc0e71685 0x1bec05842ff84fe 0x1ad424e80b08d3f 0xccc3398bab056e) (w 0x9fc34c8b110df6 0x12763ab8bb28163 0x130e13f84c31121 0x532350c2cf0ffd))))) (q (q (q (q (w 0x8740e346a58e6a 0x21042b386ad07c2 0xbd41778815116a 0x39c26188b109fe) (w 0x22fc1978709199a 0x122a1f0c0570aee 0x169412f82ff1696 0x22d400388b907c2)) (q (w 0x333407384c305de 0x15c45f832f0e12 0x15c2da88bb10b6 0x44408a8d2085ff) (w 0x13fc35181230b92 0xf8602b86e105da 0xc2602b88150611 0x1c2427783330cb1))) (q (q (w 0x594058847101ca 0x15e44488295005a 0x1c45c83e104fe 0x22c41848841116a) (w 0xbfc439805710b6 0x1f9c02b85b5117e 0x2c602b85b51162 0xbfe16682c710a9)) (q (w 0x1662184cb991001 0xfbc1c143e19616 0x130e296899c87df 0x2d2a32cc3330ea9) (w 0x30c2387c48b176a 0x2a2c24980fd08ee 0x3bc075837e8e6b 0x1cd654587350922)))) (q (q (q (w 0x13bc24547438a0a 0x9de10482768e8b 0x1d0a3b0c18d1411 0xa40b646418c82) (w 0x1ae43a881b10e76 0x36aa3a1c5d7031a 0x9640f647858ba6 0xb021aac35906aa)) (q (w 0x23aa160cd1909de 0x12c3ac44c18982 0x2923c4c4a10946 0x2d123d1c45f08b2) (w 0xf423d8c45f08b2 0xf8a3dcc0850726 0x1b545e143e381ca 0xe7c24f83e08f93))) (q (q (w 0x1fae22c8b7487c3 0xf323a4c7870e91 0x21468583930556 0xaae659815b051a) (w 0x1e1e43f859f10f1 0x200e0ad816113d5 0x162a403c4751415 0x2f92404c9d10566)) (q (w 0x2bd2405c6270c62 0x214a24bc39d092e 0x14a4255482d865e 0x243636b859091eb) (w 0x12aa497c149155d 0x61c71049358c3a 0x14942748558929f 0x164c03081a092a3))))))) (q (q (q (q (q (q (w 0x189c56f49538b2a 0x188c3b149598c42 0x13ac2ad49738c2e 0x216c02b885c92fb) (w 0x232c000898e930f 0x16d402b87d08003 0x265e1d584aa931f 0x34c24cec8d50d65)) (q (w 0x265a4cfc56d0422 0x2fac1c149978a4e 0x2eec02b8d20936b 0x273631784aa937b) (w 0x274631f8571188e 0x27424f2c653146d 0x14ac2ad49eb806a 0x24d24fac6e109fe))) (q (q (w 0x194c47a49358c2e 0x14542ec86b691eb 0x201e278880693f3 0x27f62f483b71a55) (w 0x35a2507c5bf1a75 0x1d42513c2f905e2 0xfb2521cc571712 0x1f921f6c6530a52)) (q (w 0x14ec2144a4f8102 0x123a214c141027a 0x25ea1ccc39909ea 0x1354604497b85f6) (w 0x125c57782a10ae6 0x125e3248181073a 0x295631386330955 0x297e1c083830955)))) (q (q (q (w 0x298628b851909c9 0xc1634983050d19 0x21d2531c53b0281 0x1f0c2e34a71801a) (w 0x19b41ad4a7d8eae 0xbdc1a94a938cde 0x2abe183836c955b 0x58c3068b530add)) (q (w 0x2ac617b829b052e 0x2b2602b85b51161 0xec40ae81610b31 0xf62568c8190caa) (w 0x261a56ec5390a66 0x18e43da4af58b6a 0x56c0f180630f6b 0x18f41534aff82c2))) (q (q (w 0x9ea31ec15b02be 0x78c0e48b0900fe 0x7a40ae815b0036 0x78c34187b49613) (w 0x18f23dac16102b6 0xb3c584463d858e 0x1f2a584c82f0aee 0x1f4c1978b091ba6)) (q (w 0x5400d863d101a 0x1f5a31ec82f003e 0x7c417863d15fe 0x3a31ec01b002a) (w 0x1ed44198ab500c6 0x20bc31e881f0c9a 0x3e0f4816102ba 0x279228dc6670a35))))) (q (q (q (q (w 0xcbc6b1463d8a52 0x1ed665987d08ccf 0x5400f8ad1001a 0x1ed24f2c15b0036) (w 0x56c00d8015003e 0x91c556880c8f6b 0x2144db81cb0586 0x6c00a801f16fe)) (q (w 0x207c4f2815d02b6 0x9ec09d84a4936f 0x2142cc81cb073e 0xcbc3eb8b7f0ca2) (w 0x2b443da8469136e 0x5740ad81e313ca 0x7c3e981e902c2 0x1ed640f801b002a))) (q (q (w 0xcbc3eb89cb1319 0x6c00f80150fb6 0x20cc4c78ad0931b 0x6c00a801f0f6a) (w 0x167c3ec47b5903e 0x1ed44018815001a 0x3c00d8015003e 0x1f6c64987d0936f)) (q (w 0x2bfe00d8015003e 0xbc15c8b8b1b25 0x34d4244860d0c12 0x294626f8a510d22) (w 0x34543a1832906a5 0x11144158a3b04be 0x209434884d50ab2 0xe7c4c647438b46)))) (q (q (q (w 0x183430482b50b12 0x168c0c685290e86 0x6c00f80150fb6 0x94c14289928e87) (w 0x109c25c84e30492 0x276465e89df1632 0x1d0c41b832f1992 0xc844198a51103a)) (q (w 0xb0c3e585a3031a 0x57c15482a705da 0x1ed4412880f02b6 0x3c4db8aff0fa6) (w 0x7c00d8015100a 0x15ca0afc8050c8e 0x13f44e142498b92 0x1d0e2838cb484a7))) (q (q (w 0x9fc06c80db0899 0x10ec2208d84889b 0xb4221dc1450ca6 0x272c3dac0ff02b2) (w 0x26dc0af82910cae 0x402007c015001e 0x11b4244410181b2 0x9843ec415f81b2)) (q (w 0x8c3e580650d72 0x7c4ea815901fa 0x8e00a89cb0036 0x8c41782cd01fd) (w 0x8e00a89cb001e 0x18e433187ad188d 0x15c0b0815b03c6 0x56e0118803102a)))))) (q (q (q (q (q (w 0x3c00685a30611 0x20bc166815a8613 0x8c40188150612 0x16843b04023801e) (w 0x1b6c294855e82b7 0x165464a86648613 0xb3440f864d0b32 0x5840ae800f0046)) (q (w 0x2ffc2c2415d83d2 0x16944f241618b0e 0x8c40f831f0f96 0x22940f781e3001e) (w 0x57400d801f002a 0x1b8c1658664802b 0x8e27c84908037 0x2ad42ca89551361))) (q (q (w 0xcf20aec64d0c72 0xcbc3eb41e381e2 0x14f425a41e98ca6 0x16f434641ef9396) (w 0xe0c1c081ee867b 0x7be00a86530936 0xe0c1c080f10961 0x30e43ee47ad802a)) (q (w 0x1f5c28587ad0caa 0x38c25647ad83de 0x24a430682b70fa7 0x1f5c3d680150702) (w 0x297c32a87dd03de 0x12c23d6c0150f5a 0xe043d681e91396 0x7a624d80150706)))) (q (q (q (w 0x167c3b08c9b0f95 0x193c32a88a50fba 0x2cf41c183810962 0xf7c1f583e503d2) (w 0x12b428580f1002a 0x1d8600a838101e2 0xfec0b0860f090d 0xe041bf83cc8f5b)) (q (w 0x164c11e85f48fb7 0x1e0c0b047dd8b32 0x191c3b1480f8f1e 0x7bc3eb4815901a) (w 0x22c08f41ef8ec2 0x209631c8762903f 0xdfc1ef83850d06 0xdcc3ea482f802a))) (q (q (w 0xa441bf8385105e 0x274a1b9c015034a 0x2eec00687d10706 0xfac1ef83e503de) (w 0xdcc45285a5002a 0xe041bf876e86e7 0x20541b987cb002a 0x2eec4c7838506fe)) (q (w 0xf7c1f283eb03de 0x19345f241ef802a 0x15cc1078ac486e7 0xd4418243819b62) (w 0x17f43038b870446 0x182c25243058d0e 0xe16369897c86a3 0xf7e1e389db0ec5))))) (q (q (q (q (w 0x101c0c180350795 0xf963b1856b0426 0xfae02d85d915a9 0x2f74343c01703dd) (w 0x117451e80210edf 0x179e03785e68fa3 0x15c40ac4df1209 0x18ec3128662905f)) (q (w 0x21b445f82c713a6 0x168412f81b0914b 0x22944814929831a 0x25f61c98892914b) (w 0x274c23b8c3f0fad 0xd4082498d859a 0x274a4c6c2cd131a 0x22a4482497d92fa))) (q (q (w 0x84c10789a105ee 0x263444282910306 0x1ba428281289153 0x83c10888a90a86) (w 0x8464c682910306 0xeb43d8840508c9 0x150c1e689ef07a2 0x125423984750022)) (q (w 0xd401e8c4f0c76 0x13e4627403d8422 0xf424ac8dd0423 0x1ec612f8aac807b) (w 0x241201ec03d1205 0x9fc0b189ab1a3a 0x199416588850c4a 0x2a62454c63b0cba)))) (q (q (q (w 0xd9c4c0836112b2 0x22a444282cb106e 0xdac0b983a486c3 0xd840ed82cb106e) (w 0x240c01e888502c6 0x76e4d088a4807b 0x18ac48485690921 0x2414282863b0926)) (q (w 0xf40ed82ed05ee 0xf645f88a51206 0x12aa0edcc93117d 0xd8632a8593087a) (w 0xd9e21c843d0959 0xd622b4c7af17c9 0x47a2c9c20503f6 0xbcc4a747af819a))) (q (q (w 0x22a603987d6914b 0x22a2484c10d0241 0x263601a89819a16 0x21b41618ae101f5) (w 0x5e42da89051c06 0x22fc4c7c98d02c6 0x26de57080fc9343 0x7cc12386ab0ff9)) (q (w 0xbb41078359125e 0x20dc090812905c6 0x2e409a87fc8d57 0x23dc10e80a31326) (w 0x8ac43640a39156 0x43c08f82ed0616 0x1114051817f03e6 0x154c5a2850d0a22)))))))) (q (q (q (q (q (q (w 0x13c42a78c571712 0x20dc35584d50a06 0xe42da890502c6 0x268442989b7092a) (w 0x22fc0ed88cf131a 0xc9414f84968147 0x48409482e3041e 0x8ae01c8349120a)) (q (w 0x2bdc6ab850d06b5 0x97c22281b10a9a 0x27447f8b0f0172 0x2d140a484190ffa) (w 0x140c2788b8911ba 0xe411584d509f2 0x214c0b188ab006a 0x26dc01cc5b5120a))) (q (q (w 0x233c01c8981119e 0x28c01e88bf03b6 0x48454a81288073 0x22fc4c78038807b) (w 0x28e5a882b68073 0x104a115c17915c1 0x43448989e305da 0x1c43eb8163106e)) (q (w 0x21b4115816901f6 0xe444282c9009e 0x244c08688a8809f 0x21b20b4c2910306) (w 0x221407e816919ea 0x1c220b4c04f0072 0x1a642458c59165a 0x261413f829512f6)))) (q (q (q (w 0xd407d82bf10da 0x58c47b8169004a 0x13c4298039110a 0x233c45f85b5120a) (w 0x25ec051416983b6 0x23dc071827f13c6 0x13c429803902c6 0x13e45f85b5120a)) (q (w 0xafc2da84971209 0x2214027886d15c2 0xe60b488bf0072 0x1940d48a8901f9) (w 0x5a6290858c809f 0x6a64d983871561 0x124a0edc6391839 0xe742d9422b89e2))) (q (q (w 0x159c6d1858e853f 0xc2e489818285c7 0x41424980371139 0xde27c8023187e) (w 0xc9626f881b0aa5 0x12c2209cbc90ea9 0x524527449381da 0x252c1d58016892b)) (q (w 0x203452c800a892f 0xeec32a86ad12ce 0x15fc31f8567062a 0x3444da400b93ae) (w 0xd9c1b0843300ba 0x314c2b38ab50fba 0x201418ac3b10c9e 0x283424b436190d2))))) (q (q (q (q (w 0x3d43b08a490b92 0x201425584af19a2 0x125c4e84503930e 0xe0c2db839702f2) (w 0x2d64317847908f6 0xcbc35b850b0a06 0x218444a85a11072 0x21b442f885506c2)) (q (w 0x197403186dd0dbe 0x2c43489950c9e 0xf621b0c805130e 0x10c62628431080a) (w 0x1b7427b8093068d 0x219a049c86b130e 0xcbc2c888611a06 0x215431c895510da))) (q (q (w 0x197432780931996 0x338443340938c72 0x1b8c42a86d710da 0xd1e04986dd10d6) (w 0x140e3a6872d0299 0x2441cd83810079 0x159c1cb87628703 0x163c27e83808b1f)) (q (w 0x34043d743818ace 0x76c2b6840d0f2a 0xe0440680cd0616 0x1934371856900be) (w 0x218431c85670d42 0xc2e04986dd068e 0x3f457483c117c9 0x159c350864d0ec6)))) (q (q (q (w 0x1b741a388610c72 0x3132049c30b0126 0x1a84049838f0b9a 0xd1c43085670c72) (w 0x2d02049c30b18fe 0x3b4406430b8bb2 0x19721c0c0f3068f 0x21ac368864b1316)) (q (w 0x1a8627983d88b9b 0x2aca355c6df0cb9 0x1e0c3a98bcb0ce2 0x182435946ad8f02) (w 0x2e34407472d865e 0x1cb419789b90ed2 0x218c42b8861112a 0x21b4433836100ae))) (q (q (w 0xc5443584810b9a 0x12044c385cd100a 0x2d43f2431590d6 0x261c18a814906c3) (w 0x215218ac86b0902 0x193c4c583150d56 0xc564358481130e 0x193c18a8d1110bd)) (q (w 0xc564358481130e 0xc5442d88050c81 0x3d452f431590d6 0xd5a2e6cbf501ee) (w 0xe0a320c6b70a8e 0x2b2c32f46ab9aba 0x197e43486d90c96 0x253a396c20d0bdd)))))) (q (q (q (q (q (w 0xb3432f4761850a 0xcfc5af465f90d2 0x1e0e1668868867f 0x1ebe199833500d9) (w 0x22543278d8b10b9 0xc5431c8adb0cc6 0x1e0c32f886d10d2 0x1e0e35681608cbf)) (q (w 0x21a432f809310bd 0x1f5e2e88ad48cbf 0xf62174c0d505d1 0x24da1ccc6450732) (w 0x10c46f047fd95ba 0x1014350842f15ea 0x203e1cb89ee8d43 0x1284488802f1b2d))) (q (q (w 0x3c44b4857e906f 0x13542228e0b10ba 0x101428484c710be 0xec42bf489d8d42) (w 0x1a8420285091816 0xbaa454c89d10da 0xc7c0e981ef060e 0x73c0b981790336)) (q (w 0x20c13a82c903a2 0x34042b7408399fa 0x22c0b98387023e 0x1b141208899090e) (w 0x194404186ed1052 0x219c23289d70afe 0x21b4454885d08d2 0xf9c26484cb113a)))) (q (q (q (w 0x10c426a88050a12 0x216c3508657080a 0x101422b83108107 0x2aec1ec40838106) (w 0x159c3b141cf88ae 0x15fc0e9c3930c8a 0x20e35084050106 0x1864315893f0489)) (q (w 0x19441a086cf028a 0x21542a6851310da 0x217c3f285530292 0x10cc21a845708b2) (w 0x101426a844507b2 0x13c42188b7d10ba 0x142426384aa85d7 0x217432a81cf0762))) (q (q (w 0x10c4175885b001a 0xbae04186a1080a 0x184c236894f0571 0xc7e1d88de08623) (w 0x281a362c0f10b19 0x163443686170c46 0xefc26380f10ffa 0x10c426a8805092e)) (q (w 0x3784350886b080a 0x16bc36744c78862 0x1ff6495891e8b5f 0x1a423d7c32f0f5d) (w 0xae462c860d05fa 0x2b644c8818d0576 0x215c50b8245004a 0xd040a280e310ba))))) (q (q (q (q (w 0x135427883d9086a 0x3442d84050862 0x20c35484c710ba 0xbac43086a110d6) (w 0x11641ec42eb90aa 0x27fc3f2880705fb 0x3442d8405088a 0x135404184c710ba)) (q (w 0x13e442f42eb85d6 0x3442d82eb0d43 0xbae04184c710ba 0xbac4368e0b0d41) (w 0x131c42e800d10b6 0x20e26a84450106 0x217a175c45707b1 0x217c20282eb09da))) (q (q (w 0x10cc21787fc898f 0x20c67188688d43 0x1b1632786c48ffb 0x21b43628e0b10b9) (w 0x10c426a84450ffa 0xbf40418869098e 0x11144ff42fd880a 0x131c32f885509aa)) (q (w 0xbf43f247fd8106 0x11cc25542fd8ffa 0x339c43647fd8c9e 0x17ca414c3150c96) (w 0x2dc09b86cf0b1e 0x22408f8d4b04ee 0x2aa432d8683048a 0x125407e824515b2)))) (q (w 0x192c32f8855062a 0x10c426a855310d2 0x21b423284cb0992 0x197c42a83d919ce) (w 0x20c4348445062a 0x131c2a1840505fa 0x26f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139547061610004600),(2,17614035677211269466238532514847277060),(3,67),(5,9335020874181085306932),(6,66527433515093),(7,1573027),(9,127008694263955),(10,1335409),(11,119860593524869),(13,136904298733737),(14,119860593524871),(16,119860593524883),(17,15101239492),(19,3837138962656239214599),(25,62126769430560),(27,1099002018432221346),(28,139649050722388),(30,9298149910632832794764),(39,27490542460937),(42,68726054076475),(43,16979255381),(45,508963938873499696),(49,17114833145),(54,32038895677780574549164076),(65,995410428694569012),(67,2150173131189928839054456693186604),(73,136904298627124),(74,9335065923375525625988),(75,9372054001961546399910),(79,837764099563708551),(81,38085074315868360040349718),(82,981897982156013608),(86,15089828512195668254741),(88,9372085527155850346583),(90,1761425),(93,92367097765991),(96,1482921),(98,1134990128218931324),(99,234198726703366148),(101,16980222097),(105,619044377583625476291826188443),(106,117661972979867),(110,9408979019704336638114),(128,14647097636781151133702),(132,1135026966690889852),(133,155037515333659),(137,9224371956932157210771),(138,140752589652175),(139,1013430322749137040),(140,9335174032860555002069),(141,83018967064646),(149,1040401339421220926),(151,140754468741339),(154,563003284902903825),(155,8154402246163520217140),(156,109411541114965),(157,1187863),(167,2662693),(168,1228809),(169,999912929481638033),(170,12953395333),(171,140204444541135),(172,1384598),(173,572019281996005417),(174,9187519004481194148006),(175,50583239565331),(176,98531513050719486512644174),(180,1108009218089869462),(181,1315075283132653572),(182,1315079681447600132),(186,1148541065248735328),(193,810742502202318980),(196,4169432591651031081001),(199,4169432591649823129647),(203,140204444491960),(208,95668787273862),(209,126455716831366),(212,4612077878328575827988),(214,1148555359436939457),(220,14610298723676822290476),(221,15101296847),(222,106115490029732),(224,292768064666509353),(225,28412966877254866767618052),(227,1139531663682142370),(231,69823768085966836678950964),(233,138553968992460),(234,136349240860792),(236,505137873562217585139392815236),(237,136904701411492),(238,9445881505701604638870),(239,1806001728584532012),(241,15101255878),(242,9408843893572164190248),(243,12617728093),(244,7932757550916841644097),(246,1819512527936544812),(247,80273342496881),(248,846761398851321936),(249,102266259734690),(255,140204713124084),(257,1135030815786934396),(264,1843413),(266,572013781887393833),(268,130304745775258),(275,3355828239),(277,134155117174994),(281,860289795288826018),(284,468412297619251205),(287,1252047979570151442),(290,98966181019700),(292,9335151503864684380324),(293,14610298719827592028177),(295,9335065932723455115348),(296,140200551743650),(297,15101313229),(298,1153060607593136290),(299,311994441502579288907440308268),(301,37480611406061045989883941),(307,563000536124137532),(310,869296994543485073),(316,121501739794500),(320,32989308690452),(326,127007888580741),(327,102266662445202),(335,959356890315292805),(336,103366442524836),(337,1035947774888738918),(341,15503892649),(342,47834259169287),(344,572007736318550042),(352,1842023930479697924),(354,136904298635433),(364,10625833528402255355937),(365,1747420847360221188),(366,1153061707238989974),(367,4095650118955552137298),(369,1121527164602138726),(370,7231686686777123766325),(371,42041906573280111658965842854001745953),(372,5152356035465265054679993249333403),(373,8302016732800721780788),(383,136901613322292),(384,882807241924337746),(385,3911115110478942609412),(386,20771682450327048919637003110984351777),(387,106115557081250),(388,1148541614467711169),(389,172884213875458018691234231915361341915180),(390,122060489080982),(391,68010121088617062100770900),(392,2150145892881401568039396918345732),(394,136901278269492),(395,1148555360443572417),(396,92367097782377),(399,15503966423),(401,77682819061743788085379240),(402,563003285440143392),(405,3911115110478942609429),(412,75564874335436931207626914),(413,1153045213625245893),(414,563017031214661709),(415,9445881489759491457186),(417,51682885386247),(419,7932910682650155450420),(424,67625804152854),(426,14905478176593689411616),(429,309519165997544756919495245870),(430,56628405936150),(432,118209580007440),(433,468430989316923400),(435,131406069620886),(441,9187519004479382159494),(442,135254628819094),(443,16912818309),(444,1947346557761475254684861759275012),(446,138551418593404),(447,887298196832829572),(448,968372886065676340),(449,950348591616016516),(450,1148557008301703387),(452,1135014869243854981),(453,178125984538628),(454,117111948681414),(456,112713230590085),(460,68010121093121211618459700),(466,106115691282594),(467,1468220762757849094),(468,1468229558850871302),(471,1067465824917815432),(476,122060220784775),(477,1040455773166313607),(478,1035945575865442438),(491,1139531663682060433),(492,981897982156111924),(493,15053020595190753755202),(495,1135041261684179140),(496,74357461319927496484380722),(497,1787976885251268612),(498,623995532613648292735972868261),(500,436884902143926289),(501,4686036006805034360880),(502,1148557008301646014),(503,65894242622850078675615876),(505,1040401339421220929),(512,4169459613798484156433),(521,2576128492272046993798201285656620),(530,2150150837085292667578302660231172),(532,64986773364256134277496966),(533,38387453479846891496267846),(534,7231862329362822791216),(536,1004424226965717044),(539,77378373754336014845100177),(541,9408839394920540651670),(545,1148544912465641617),(550,25995041365478721703813126),(553,16912310364),(554,9335047913926496256052),(557,51683154124822),(575,140204712927420),(581,378313914779222020),(584,14765695172),(585,1108003719927611539),(587,981902929958592674),(588,4161183766),(590,277332120402588641210264829996),(596,572024227247915055),(598,122060220711062),(601,123709488226454),(605,12349407272),(606,52232909922324),(608,66527634661417),(609,1148557008704381135),(611,995410428694364212),(614,1098979476296319109),(615,1148554259522396280),(616,15168086149),(626,262472305979671137239970709570),(627,4685981960860726591535),(631,6308945939),(640,378315014492176388),(641,32040076255883895471611920),(653,262472306053458114634320543810),(654,32947139582506186584784942),(655,311992929939422362203222278210),(672,32039670540121858879045636),(686,1338799984786681399450123550998534),(690,1153027619828400290),(692,9076838540037124849815),(695,15839297700),(698,837766848812695697),(700,69822545518633),(702,10847144917140509089798),(703,1035926878462746676),(704,9408965512751395758175),(710,1108007568822427798),(711,1135041262019772549),(712,17181909223),(713,59927746158624),(715,130857387475110),(717,1135006623242199164),(718,1315111018065862660),(723,1008872844031746144),(724,56630687973383),(727,77078245480481431733387418),(728,103365704106117),(729,882795696649994373),(730,2072789),(731,139104597328077),(732,4169432579004164341805),(738,1639371844329504812),(739,1639378441399271468),(742,9076838537839242395780),(743,138554371571884),(752,6198601464106027712552),(753,4686017992406793510960),(754,980482667179423296885994389537),(755,114358941220999),(758,1076487318427664534),(759,9003074081739215610024),(760,139654017630414),(762,139654017433774),(768,139100905914530),(798,1148557009174143191),(800,38387453493360987906490416),(812,14905541226988338266156),(815,106114952658996),(816,1148555360443424943),(818,17181909176),(819,69826370871318),(826,1076480171736342663),(829,11953904540962991472644),(832,27112816739),(834,1576329145255452749),(835,8043708269820587851889),(836,4612240007916302082068),(844,47832111587335),(845,279808000370424893023302664236),(847,21103786620222155856239404744622260228),(848,9445881505704490705103),(849,1153060608667254972),(850,224856570601488),(851,1098984424568430770),(853,67103316038912205919428740),(854,6632662411320140293001569326694466),(860,544992182982221832),(862,16711868597),(865,81073589989720068),(866,136904097620183),(869,1153061708313116862),(870,131401304367238),(887,3763487110841554223108),(888,1751936540138848260),(889,1769950938648330244),(890,1787965337157812228),(891,136905037201604),(892,1751958533056086060),(893,1823994134176776196),(894,3318039),(895,1842008532686258180),(896,117110136291475),(898,136349576364152),(899,3318025),(900,5838979091),(901,572024230469156911),(902,14899970195),(903,1382790499314140938769099379110151792411951110),(905,3252501),(906,1153061705292939448),(907,3318037),(908,26297272820377428980547590),(910,1117016417478754424),(911,1148517422460141730),(912,3350807),(913,47830500802579),(914,10625833546546344886305),(915,3318043),(916,1117016417612955768),(918,9003029020453973106856),(920,103915996954786),(921,3318049),(922,134155184283810),(924,262463238002884740209226858500),(925,3252517),(926,563009333223759925),(928,77380661294670157846200361),(929,1139548161054449852),(930,3468379745205874638852),(931,3285287),(932,2679079),(933,1148554259388268664),(934,1769972931565568044),(935,14352044320389790793794),(936,1783483730447679532),(937,14499618272979467206722),(938,1819512527466643500),(939,1842030525603495980),(940,32040297760945562395926534),(942,98967322140813),(943,9408852893623519715490),(944,262463237486290336104581316612),(945,1135041261684228292),(946,105561505751093),(947,57181517258799),(948,508960089911697440),(951,981897982155833478),(952,572025878461669447),(954,15503909011),(955,3252549),(956,3911169165218134999084),(957,3318085),(959,14905446628856040955950),(961,1416251146015577968656245512340924377781076034),(962,4685981958661636169750),(963,1035933475532513344),(964,262474119405294048980687765580),(965,4686026999605779816518),(966,14942340130748496445506),(967,14610298737421724516418),(968,26643054691),(969,27381252195),(970,16913375373),(971,32038674249289998237212676),(972,68726725247027),(973,139100570427556),(974,13288669317),(975,67623992074276),(976,743151116342337574),(977,981899629007347752),(978,1135000024628928636),(979,138554371514540),(980,3318111),(981,2535563669437339004807910449528836),(982,54168272163194087940543309825207550029),(983,4685950410921437724716),(984,4612194960923569856553),(985,15053110685878018850874),(986,136352328220822),(987,828761848916770978),(988,14295892137),(991,73753182877616450571665549),(992,200665972908036),(994,62871226944396526168932488),(995,1013422079700615318),(996,1148557009174118593),(997,756685010740740136),(998,9298258015716728348836),(1000,123709689569486),(1001,122060220710935),(1002,1134987379439861884),(1003,131400163369054),(1004,80273342496880),(1005,729663413110751364),(1006,9372054001961546662086),(1007,140204713124024),(1008,37783101318059662709923844),(1011,139104932913377),(1012,508960088569397265),(1013,113811265822856),(1018,572025877991931983),(1022,1121518367436087494),(1023,136905574113464),(1025,1745059),(1027,17114554581),(1028,4058752127208035762239),(1029,1040440377587597446),(1030,810728206269186100),(1031,1035945571167289477),(1032,9408979015304142626978),(1033,15053034108739421585474),(1034,9372080965826292457557),(1035,123709890871443),(1037,68725181653069),(1039,103365704106129),(1040,37480722203628425615786028),(1041,563012080190726176),(1042,1135044010463297732),(1043,572019281996005441),(1044,75264745773284343723597876),(1046,1144006668691431464),(1047,9371513496330056687701),(1048,123314344747336099095494722),(1050,572024227046481959),(1051,28412966877263664001744917),(1055,7859195749650737307698),(1061,2150098845719558045365482201071620),(1068,2150098844208105591415719610859524),(1074,68725584339004),(1080,1117012568181407864),(1086,13960265863),(1092,13959757957),(1094,1148541615004549255),(1096,4026966036),(1097,950367285595668612),(1098,1035926878865449012),(1099,17114521813),(1100,77380661402821424854696098),(1101,508966138500735024),(1104,8117526758669507674244),(1106,20771337532983820851159295846537904132),(1110,923334690366128264),(1115,563017030140862524),(1123,882800645727387781),(1130,554003234286264358),(1136,468396903785209861),(1142,1148541614803132566),(1144,9335151509363719110844),(1146,1148541614467727558),(1148,1035920281392980070),(1155,463924093772251215),(1156,14765154444),(1157,1071983718196191407),(1158,140204444541153),(1159,69827377741886),(1160,51682885672982),(1161,11611185306),(1162,563009333223923780),(1163,69825297276990),(1164,16712122549),(1165,108313439240333),(1166,134153372082354),(1168,468430990793293846),(1169,123709689569413),(1170,113260906021007),(1171,166643082891173894),(1172,508963387104108580),(1173,1153061708313116883),(1174,8254898198),(1176,51682885394454),(1177,1148557009912430812),(1178,134705074331846),(1179,1148539965200285846),(1180,17114521810),(1181,12617670796),(1182,116558367064148),(1184,101712879157288),(1185,134702322122872),(1186,1157564209166024768),(1187,1157562001754161216),(1188,9371756706103164411956),(1190,9408979022452780179644),(1191,262463237744544753136515039236),(1192,123709756711120),(1193,9076870067985174610088),(1194,140204444647649),(1195,51682885673030),(1196,135802438254779),(1197,1148541614937571521),(1198,140202833838273),(1199,101716973256744),(1200,4464621033075656753200),(1201,122060220252295),(1202,1157494381789249600),(1203,1108012517094514854),(1204,127008023134358),(1205,135255031472338),(1206,572017632124526614),(1207,968383332164452484),(1208,101712879058984),(1209,138555042660548),(1210,120960574963893),(1211,15101255815),(1212,69827176415297),(1213,562979093835259945),(1214,117110069330052),(1215,3173137230899041058820),(1217,14765695181),(1218,3557064724),(1220,136905774579798),(1224,101709120962600),(1225,262470492037476332793191841836),(1227,1108009217821393103),(1228,981897982156251301),(1229,6789199038729511313446),(1230,4685968447862754230310),(1231,9003074081739215536269),(1233,1148541612990840974),(1234,140754468692149),(1235,58337681405932864185581713),(1236,4685941425714160476201),(1237,16980287698),(1238,123709823836368),(1239,13758939272),(1240,139654017376430),(1241,47834460618772),(1244,69825498669118),(1245,3136216737647807332357),(1246,9335034403677772824780),(1247,140754602959056),(1248,1148553159339819158),(1249,123709958095053),(1250,1153060609606820021),(1251,633901773896676362166604251298),(1252,572010484829003798),(1253,10134519894),(1254,1108010317802823878),(1255,1745101),(1257,1745106),(1258,1228945),(1259,810740300024455220),(1260,69827377725500),(1262,134155586904269),(1263,69823350849574),(1264,16712122552),(1265,4026966052),(1267,138548599619708),(1268,9224322400842373619866),(1269,76472749413376807031349381),(1270,2271904730338006202848682145497134),(1271,1035945575193837702),(1272,37480611406061045989883948),(1273,14429913224),(1274,139103322169537),(1275,9445881522749001547998),(1276,572019281593229374),(1277,17614360195767043513140630773060124676),(1278,1148544913740849359),(1280,1121523315976626344),(1281,77078245480481431733387414),(1282,572010484829143110),(1284,4685981958661636603942),(1285,140202498285778),(1286,16980336855),(1287,20771479616315401206964439781539463174),(1288,76473634987712128386293907),(1289,4161183782),(1290,136904701567144),(1291,57181517570055),(1292,12886409280),(1293,77078097897519443577815218),(1294,1243022085866012679),(1295,114362363814021),(1296,869299194036617277),(1297,4169450606599229415441),(1298,1139532215585407016),(1299,21104029996757999467943174895263260718),(1300,69827377856604),(1301,69823350874150),(1302,122601385640006),(1303,12818202662),(1304,508960090381361169),(1305,17181909238),(1306,17181909161),(1307,9408979023553500029150),(1308,1148555905367113890),(1309,563017031214440493),(1311,140202632241302),(1312,572010484829167686),(1313,119688268305298858082418720),(1314,563017029805252677),(1315,277331515939624790701357154348),(1316,15839076485),(1317,495453140528119846),(1318,563009333223923732),(1319,98965240840208),(1321,563000536661000252),(1322,122060220711091),(1323,1099002567651074212),(1325,120958896709765),(1326,9335178535359059820717),(1328,2576128491969815615467284274446402),(1329,968387732090077334),(1330,122058542596243),(1331,108308070047826),(1332,4612194978517299503121),(1333,563003286044188704),(1334,9408965512754617868478),(1335,13960249477),(1336,7896071221203576725568),(1337,9445881522749001416894),(1338,47834460635158),(1339,9445881522749001547966),(1340,3557081110),(1341,47833453740054),(1342,37480722275684918933962796),(1343,47833453846550),(1344,508942496047636512),(1345,114358941237381),(1346,14765490323),(1347,563000534983155732),(1349,14765695109),(1350,135806062395605),(1351,9371909852130196578344),(1352,115460667523219),(1353,37783470270965980770877486),(1355,12349145111),(1357,14765744316),(1358,68726724984891),(1359,17114833121),(1360,342311506039324676),(1361,76170444067909114594205836),(1362,21104030009139818081447655068085469228),(1363,1507497),(1364,2039977),(1365,508966138500735047),(1366,562985691710398512),(1367,9445602264933327028386),(1369,572024230469492830),(1370,136904701427878),(1371,120958896939153),(1372,631419243840446821342454792354),(1373,127008694296791),(1374,1135041260677595332),(1375,68723839246356),(1376,16711491734),(1377,572019281995808809),(1379,752191854459879465),(1380,139103254085719),(1382,495453140528185385),(1383,16577273989),(1384,15503482966),(1385,140754468741325),(1386,69827377872990),(1387,140752589668571),(1388,1507461),(1389,16711999672),(1390,9408843898519966613556),(1391,1126004373065261234),(1393,4686035998007666155573),(1394,1035944471051493460),(1395,1035945576267300947),(1396,1108012517093875847),(1397,1022420481855627428),(1398,140203236311206),(1399,124806919266468),(1400,69827176546369),(1401,1148541614467629206),(1402,139102583685172),(1403,4169450606598088564777),(1404,9445881521099733065791),(1405,127007552766087),(1406,1148541614467727510),(1408,12349259785),(1409,79169199677481),(1410,864788446912512165),(1411,954842291477291049),(1415,1144006672785547369),(1416,2576128482901506729126833940480006),(1417,1098995421160743045),(1418,7181320242),(1419,864770297587703849),(1420,69827377872958),(1421,9445881518899099295766),(1422,123314603042287727034376258),(1423,1130537662727880868),(1427,4094124070),(1428,9408852908469007302810),(1429,14429888659),(1433,53332421550148),(1434,140204712845505),(1435,999903580948406407),(1436,468430992672604201),(1437,140202162667727),(1438,981897982156210240),(1439,8523227183),(1440,2535563671855448907461402672087084),(1444,38085074315869460290175015),(1445,468400752277233669),(1446,1153061705292939440),(1447,932341889620869256),(1450,62129588469840),(1451,4685981960860727042128),(1452,14899929223),(1453,16912310332),(1454,14765744268),(1456,2150190453584585906418744278794244),(1457,17614096554156082120664081284723015724),(1458,38085074315869460290191404),(1459,8389484636),(1461,118211393142934),(1462,68725651243067),(1463,9408965508355497582782),(1464,117112082702469),(1465,69827176046639),(1468,9408979022453853921468),(1469,88253983147315782721110020),(1472,4685941425713019625513),(1474,1148557006153965730),(1475,68725651152941),(1476,68725651284027),(1477,468430992672219143),(1479,1135029716073300092),(1481,8523702366),(1482,8523595835),(1483,9445881522749001294014),(1486,134702322122836),(1487,14610330271413866733609),(1489,311992929976338370547801489474),(1492,118203875909655),(1493,69826370846779),(1494,8154384208672582598789),(1495,51682885648391),(1501,981902380337037398),(1503,50583642480708),(1504,1139547059999326328),(1507,122060219670551),(1508,122408425186410819356295234),(1509,119688342092277903713206338),(1510,1004420928631717972),(1512,7423673909982550660257605573017646),(1515,1130537659238097060),(1516,9076798001593969074199),(1518,119860593524848),(1519,13758505093),(1520,2550317075),(1521,113812742217864),(1522,9076838540037124849798),(1523,1008928925366222984),(1525,13960265861),(1528,77380661420849021262217422),(1529,923346788416626824),(1530,8523395679379461947524),(1531,139654017458350),(1533,1153061706366836926),(1534,1134987379641188476),(1536,4132561606656395673604),(1537,277331515423093440838376136765),(1538,56629211316271),(1539,56628204453895),(1541,140202431144134),(1542,42374132388109497791028127430919815206),(1544,563017030878896181),(1546,140752589668559),(1547,17181712591),(1548,8191282194922742087814),(1549,8302021206160155213958),(1551,572025879736934494),(1552,136903493566660),(1553,92369111253032),(1556,7932856639454627004456),(1558,12349218949),(1559,4169450606599229276177),(1560,950348591616041092),(1562,756687760258048040),(1564,572019281996005438),(1566,14429511775),(1567,1507463),(1568,1761464),(1571,16577495204),(1573,134156258173092),(1574,136905037242564),(1575,1802453),(1576,140204712829121),(1577,136905171460193),(1580,5838782483),(1581,1126036811544150194),(1582,1121520017173348545),(1584,135254830145746),(1585,68725986992195),(1587,67076786634805),(1590,14765695186),(1592,563017029335531597),(1594,10067517573),(1595,140203236540623),(1598,134156258173124),(1599,1228933),(1601,15973802199),(1603,36876001003375281740070918),(1604,15089914069593136472110),(1605,436884902009765905),(1607,114362497958021),(1608,68723436593172),(1611,117108995235900),(1614,14765711573),(1615,12349415574),(1616,1581225),(1618,16711868600),(1620,1153061708313141438),(1621,127008023019656),(1625,15503892644),(1627,136905708437673),(1628,1121530460251791538),(1630,69823350931504),(1632,140754200461543),(1633,134154714497229),(1636,69827377741889),(1637,16711950529),(1638,69823350874134),(1642,76775866384068991396659335),(1644,1144045710280605832),(1647,572024230469492801),(1648,572025879736934465),(1649,17181958393),(1651,572025878663061569),(1652,16712122537),(1653,1114135),(1655,1114247),(1656,1228935),(1657,1761415),(1660,135),(1664,138554371571901),(1665,572025879736934462),(1667,134155184283795),(1669,1745043),(1670,123708817047688),(1671,9224385468831423414426),(1672,139104933036257),(1673,51682885287958),(1675,17181909185),(1680,981901280825409620),(1683,123155436830816),(1686,563003286044188752),(1687,314468809833471633322033012780),(1688,9003074081739215569064),(1689,15089819494550180372486),(1690,563003285440069692),(1693,163426221028544491710826299398),(1695,170161456337575601869779096912309474443270),(1696,563017029805056045),(1700,563000534513369133),(1701,1135012671898681519),(1702,47834259144711),(1704,3210030734989714432004),(1705,119688268305299409180672066),(1707,508963937866604583),(1711,69826371084375),(1716,2576128491667288936085707345477676),(1718,1098994319904645284),(1720,46732801286149),(1724,139103388999853),(1726,626473226744648405331644784657),(1727,9076874571584802177199),(1728,121502545199184),(1729,9261373532570748764310),(1731,1130538761300140182),(1732,4686036006804967399511),(1733,572025879535558743),(1734,563003285574426644),(1736,1319612968828518444),(1737,234199826416320516),(1738,129755526832261),(1742,130305886814344),(1743,1099002567651262600),(1746,1008926177124515936),(1749,495453140527947798),(1750,69825901010991),(1751,77380661434355422500454590),(1752,15906603181),(1753,12953493637),(1754,2576175536713549185944262510354485),(1755,4686022496006420889679),(1757,119687567288493311217205314),(1759,563003285440184340),(1761,572025878663061566),(1764,68726725238869),(1766,32040297801484556246286402),(1768,74773099634773),(1769,56629010014249),(1771,68723436593188),(1776,14899929286),(1777,1112492474403037348),(1778,50583374045252),(1779,1148557007965921468),(1781,549493036447842323),(1786,122059146903687),(1787,122604069830694),(1790,864788446912544809),(1791,90713736257586),(1793,68723839246372),(1794,69827377856572),(1796,139104932765880),(1798,69826371108929),(1799,120960574365829),(1802,572024229798355023),(1805,123709958094993),(1807,9335178535360133824705),(1810,8523726907),(1811,508942496182009897),(1817,563012080190865453),(1818,4169459613797343174701),(1819,508967238012370989),(1823,262474118076930293647676858374),(1825,4612235519711716900941),(1826,38387564232378275183771710),(1828,129755728085129),(1829,982955826473932651420346269719),(1830,982955826473932659117397450790),(1831,563017029469773901),(1834,1187975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596307 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x274c1c9862f1049 0xf9c28483150d06 0x131c2a18405026e 0x20c43483150d06) (w 0x10bc3fe8508826f 0xf6213bc40507ce 0x4dc42e82770d8a 0xc5434184c70a86)) (q (w 0x1014218808310d2 0x9de2e98e44826f 0x301a17ec50b1bc1 0x283457a44319716) (w 0x131e3e98666892b 0x132629a853b07b1 0xc54434800b15e9 0x2b1c2b6400b8d06))) (q (q (w 0x174464188948a77 0x2bd42648de08be7 0x2bd4402865b892e 0x16dc3148e1e8ccf) (w 0x199a3e9c63f0b92 0x125642a87d3092a 0x3d40f7466789e6 0xf3c5f584ad00de)) (q (w 0x141c32d406f95ea 0x122232dc80515ea 0x196a3e9c4870656 0x12b224ac4950cce) (w 0x283407880cb092e 0x20146be87e50a7a 0x18f442f86770c7e 0x2bd42e885f310da)))) (q (q (q (w 0x196e43384950016 0x11cc64e8b3b08a9 0x32c1ec445595ea 0x18fc6be87e509e6) (w 0x2c43384950cee 0x1f92333caf51676 0x1dc35547fd8196 0x1ff456e84970792)) (q (w 0x119c23d8487070e 0x135404184f30cce 0x1f9442d8af5100a 0x115433b863f1afa) (w 0xc544348867092a 0x282a041c00b0d06 0x20c402849708f2 0x1164037408395ea))) (q (q (w 0x2b740418c0b07b2 0x18fc6be87e515ea 0x2c43384950cee 0x18fc6be87e50196) (w 0x2c43384950cee 0x18f406e83ec80df 0x2bd4402806f10be 0xec42b38d7e80df)) (q (w 0x20e2f885f50caa 0xec4430832f04ed 0x383428584c7073e 0x125432d806f10da) (w 0x2e0058af510ce 0xd1a037c07b1861 0x327a06ec4ad16b2 0xd1e00882c9048a))))) (q (q (q (q (w 0xfb62af81370ab5 0x1156234850d0fa5 0x12b430b8cc30991 0x3dc23983b30962) (w 0x11ce685880c81ef 0xfb207bc0f700f6 0x3dc07e44958db6 0x13d41ec40f781e2)) (q (w 0x5c60b8803e898f 0x7ca264c4f116b9 0x26404d880d02e2 0x15d405e80b70806) (w 0x2344028121021e 0x13c633e8bf082e3 0x27da247c63b091d 0x19dc36489c70482))) (q (q (w 0x17c6005886a8aeb 0xfa2263c4e9098d 0x174c4ce463d865e 0x9042fa465b865e) (w 0x199e16788508483 0x7142cc83c103b5 0x6fe3268567037e 0x8ce17082090465)) (q (w 0x1aae51d860d12f5 0x105a2f3c45f0bcd 0x85c15444178f7e 0x1efe323817d0ada) (w 0x20aa3e9c1ef0fb1 0xe6c1244015802a 0x9263238181002e 0x1f6642080571085)))) (q (q (q (w 0x21723fecb03162d 0x209642d8869001a 0x20ae45d80571195 0x227620a840f1899) (w 0xed41c783af1899 0xebe2b3864d15d2 0x17e421384b913d9 0xd4c35a86b30446)) (q (w 0x30441ff868316b6 0x88e17b89d90cd6 0x1472454ca6f0305 0x11453d451d85aa) (w 0x1d242be4045808e 0x18344ef43a98752 0xa9414581ee8e93 0x7be15086470302))) (q (q (w 0x15f615b857d0571 0x13fc31f86d30ae9 0x247e23d880c9157 0xbe41a981fb0d1d) (w 0x243c1168ad4925f 0x252e0878142927f 0x23e2000c6370001 0x13dc12748f98176)) (q (w 0x5d62988174849f 0xe12171c57705c5 0x14d436243858a46 0x16de31f85b68d8b) (w 0x124a353c6490d4d 0x14e4350449388f6 0x10ee29f843a8d43 0x17324c0c5ab14f9)))))) (q (q (q (q (q (w 0x11740e745cd8caa 0x14762d5851c839f 0x12721d4c04d0751 0x540ee449d8b5a) (w 0xc8e34a832283bb 0x57234ac5a31599 0x19dc3a1415d8ace 0x46631c81188e87)) (q (w 0x290a3c2c5a10f09 0x1c226498796ce 0xc461bd8310889b 0xf3a182cb550609) (w 0x3bc3e9437b810a 0x21442d288fc9317 0xf0c5168558931b 0x1f4c40b813901fa))) (q (q (w 0x23e41cf83ad076a 0x263e650800d08d2 0x202c5f286251521 0x23e42b3801901d6) (w 0x33e43e9480b801a 0x202e650898f1016 0xe5c07e81390799 0x239a09cc80b00f6)) (q (w 0x169441d480b8b3e 0x2450e498f90fe 0x136c6a987590e26 0xf7c1c3848709c6) (w 0x29d4488839f0842 0x26003846900ae 0x364c386802f04f1 0x26561fd8aa084f3)))) (q (q (q (w 0x142c2988cc9161d 0x39c67887d304f2 0xc64234800901c6 0x263c02b898d0176) (w 0x159c26886470272 0x2600688f913ae 0x94c1cf850b12ad 0x26cc1c3876307be)) (q (w 0x15c4eb86470012 0x2600688f90ace 0xe1c24282e50e79 0x83c094427985ee) (w 0xf2172c75d007a 0xf218cc7951b62 0x15a407e44859236 0x1f4a1e2c3c5077e))) (q (q (w 0x31dc44685230042 0xf142b085590dce 0x15b41c783970c2e 0x135417283190ade) (w 0xa440d48279090e 0x26342b3898f0012 0x4e4006846911f2 0x262a004c65700ae)) (q (w 0xde2089c6190226 0x15fc06c80db055a 0x2444234800d0f0e 0x5cc0898c4a8353) (w 0xc6424281a906ee 0x135425c845708c6 0x26cc243837b135e 0x24441c3839f0a16))))) (q (q (q (q (w 0x564071830114ea 0x4e42348543154e 0x24060808500ae 0x30640588fc8013) (w 0x121c2448b670655 0x4e62dd8c7c8227 0x21946e48c03177d 0x6a623483d509b6)) (q (w 0x44a16fc2df15a9 0x4343b7432b9c9e 0x41c15843798222 0x2c546e68614820f) (w 0x2b46da82968563 0x2b623487f504fe 0xbec702820113c5 0xf162728a2886f7))) (q (q (w 0xf5633684b90d21 0xf4094820f007d 0x21d2272c4050806 0x1dbe44088730012) (w 0xada3c3c3970ae1 0x259a405c2d705aa 0x179a446c6550ace 0xb1c56d45e7811a)) (q (w 0x15c2da88b29237 0xa8a4c5c8c312cf 0x13fc506855908ae 0x1484151498f9316) (w 0x149e4c5898f0a4e 0x149c129852b1315 0x1dc621087708a4f 0x2b5219ec3f90679)))) (q (q (q (w 0x2d8a20fc41f083a 0x1a3440582050b7a 0x8b42c5498f8d22 0x14dc18649a1844a) (w 0x4343d280fc936b 0x13f408447a58282 0x271e1f084a4936f 0x21aa4e8cc9f10a1)) (q (w 0x220c48282c5199a 0x38c428801b032e 0x338a00dc66713a2 0x149456b42c58dae) (w 0x14bc4db49d18406 0x27442b0855f0a4a 0x11741bc81228a5f 0x3bc65e82ed08ae))) (q (q (w 0x23f412f86d7120a 0x155c00d8543128e 0x33c43ea45578a5e 0x44460c4117822e) (w 0x80c23181170022 0x115c2ab852f0aaa 0x80e16380fe822f 0x2b640624555862a)) (q (w 0x3c446640c581de 0x222603d88888aaf 0x45c07780eb0faa 0x196e0c6865a822f) (w 0x205c17249b78b42 0xdcc1e083ad03b6 0x31fc07e80730faa 0x1b8c00d81a50ace))))))) (q (q (q (q (q (q (w 0xf062978291022e 0xcbc1e08dd311cd 0x24142a189470036 0x45c2aa852f0dae) (w 0x45e3a486b28037 0x1f521e0c9470b21 0x634490452f821a 0x94c24b45558b46)) (q (w 0x27460888d0e928f 0x13a623a84e918d9 0x7cc084817b1759 0x4a43ea810f0222) (w 0x20cc398893b023e 0x4c409987a482f7 0x1044205856e8263 0x12469d47d58242))) (q (q (w 0xd4c24c8a1303ee 0x22f43d280d9064e 0x1f5408484c9098a 0xbb444889e302c6) (w 0x694098811f0242 0x5ec43582d104fe 0x27404d88a701f6 0x2041a486570132)) (q (w 0x6c00489008133 0xb2454b89108243 0x48446d89050a26 0x2404006898d010a) (w 0x4c41f988828263 0x3409088db0182 0x79a060c9051202 0x101405c4131821e)))) (q (q (q (w 0x23403f8099007a 0x14fc0a481090ff6 0x7dc4da87a506b2 0x15740b5832703ea) (w 0x21ac13f8883034a 0xa4c45386f10e6e 0x614576409990d6 0x7b46028a1311ce)) (q (w 0x2644f182f50efe 0x38c38c80db0df6 0x128448884ef073e 0xab406088a711e6) (w 0x48446d890108d2 0x21ac13f82c91106 0x3014340417b8586 0x1bec3d9875118ce))) (q (q (w 0x34cc17782f50dea 0x26144f180d901b6 0x79e13f88a711e6 0x121c04c83870601) (w 0x23cc37f88310912 0x144428681e7114e 0xb0c43582ad02f6 0x30435482c91106)) (q (w 0x11a409088db1202 0x36c01889b28133 0x29d42bd83a887e7 0x340728c590e12) (w 0x14340f383f30132 0x21ac156817b0a22 0x11a416482c31106 0x1aa4480812111b6))))) (q (q (q (q (w 0x26664f81a50182 0x263404c837713cd 0x50204cc901001a 0x33043608c7f0a5e) (w 0x26423484a501c6 0x159c31c8373073e 0x48446d809918a6 0x330436081448183)) (q (w 0xed42b4859900b2 0x159c31c864b0182 0x48446d809918a6 0x30435f8cc08183) (w 0x48446d8c530c72 0x168447e40c18132 0x5ee42880c111ce 0x26409086e91981))) (q (q (w 0xfce1668ada83cf 0x239c0f3c63903ce 0x2640bd88fd0b42 0x79c04c417b90a2) (w 0xb6430241e78d52 0x79e0f388e685b3 0x79c47380c11209 0x6c413086c28183)) (q (w 0x261406d80d90366 0x16a4428818d02f6 0x79e234886b0182 0x23cc44181ed0569) (w 0x59c37d816504fe 0x144c50444c5914e 0xb3433289650993 0x195c07284c50692)))) (q (q (q (w 0x236c2d4818d02f6 0x214404c84690242 0x214413f818d0572 0x23f443580c103ce) (w 0x5ee1c78bf28183 0x79e33e81110b5d 0x262262c07b17f9 0x244407180c10406)) (q (w 0x195c4a186628a5f 0x241432580c1058e 0x48446d852f0a26 0x31456040c18132) (w 0x26406081a50cce 0x2c4c31984cc8133 0x3fc08289e70183 0x1160218044818b))) (q (q (w 0x195429a85690969 0x13362b3812188f2 0x159c659839307c9 0x13e439a43e58c8a) (w 0x14be46d86491066 0x1312062c6490189 0x24aa29ac0fd0e02 0x101437681090866)) (q (w 0x24141cf850b0792 0x11d44e484a50946 0xe545b888cd08ce 0x38c07c89e701e2) (w 0x192441987350a6a 0x14bc15f88830a86 0x155a062c0c5058e 0x14be06288bd0132)))))) (q (q (q (q (q (w 0x35b229ac61917ad 0x166c4f945578c3a 0x31445e8099119a 0x1ae4473459b8586) (w 0x194262825d0eea 0x14bc4ea80fd0ff6 0x264466837d1106 0x166c06288bd10a2)) (q (w 0x3b423d8afc84bb 0x974101890086fb 0x22f404c88cd01e2 0x1c8411f40c5818a) (w 0x11ac23683db1a5e 0x91407e42038c26 0x216c26a8a8b04bb 0x4dc1e844c5810a))) (q (q (w 0x9141ca807b1516 0x166e42d852f81fa 0x216c03d807308e5 0x16be289893e88e7) (w 0x16062a685810c09 0x2152324ca4f0209 0xada24ac85f092a 0xde4269466794fe)) (q (w 0x1f41e844d388f2 0x4dc1c0807d872e 0x125c2c6867d09a6 0x2b7440283b30756) (w 0x193c31c865d0dd2 0x197c04983150d06 0xe5c06e44d38cae 0x134c255862f0ec6)))) (q (q (q (w 0x1a0c32e86e915ba 0x24c3278639062a 0xf7a06ec6570cbe 0x15ba269c4ab0c5e) (w 0xf1c0e28681880e 0x1f20e2c38f135e 0xe041e3ca49080e 0x7a423d89c101ba)) (q (w 0x3740e283b3078e 0x18e4652865d0dd2 0x197c42a83150d06 0x219c32780930cae) (w 0x142c29e894881bb 0x195c32f8855062a 0x197c6648854838b 0xe021e3c3150cae))) (q (q (w 0x134e25684d3072e 0xe0c24b83971b3d 0x1634317847b00de 0x134c1d980f1126e) (w 0x193c18a8683100a 0x224a1d9c639038a 0x125c63f84af071e 0xf1c17e86c501e2)) (q (w 0x193c40283b310da 0x142206ec1c501ba 0x14ba0e2c3dd07ce 0x91456043b380ca) (w 0xf1e31c8cb7159e 0x27bc269c2e503b5 0xe1c1e88cef026e 0x137c2348683090e))))) (q (q (q (q (w 0x24c42f80dd10ba 0x14be32b865f062a 0x1941d983c710b6 0x14bc07c89b48767) (w 0xe4c1c7885b07b2 0x314c2f486c1059e 0x1a0c2c886e910be 0x195c32f8093062a)) (q (w 0x84c20388a8878f 0x14be0ed8c4d0ec6 0xc543418567078e 0x379218ac639059e) (w 0x16841b143c789be 0x215412f831510c2 0x195c4b883b30cbe 0x20a4331431590ce))) (q (q (w 0x2154049885f0c72 0x37442e86570cbe 0x17146e44093862a 0x1a4206ec7c307b6) (w 0xc563358a290a3a 0x1bb21b1c63f14b9 0x22546c543b38cee 0xe5409b83c88a3b)) (q (w 0xfdc34643959516 0x3721e4c4e10a9a 0x131c4e140dd8eae 0x2f642c445e987b2) (w 0x184c233860f0572 0x197619686f88b13 0xe2a324c1490c91 0x2efc25e865f805e)))) (q (q (q (w 0x261c3ab8777163a 0x1da42a785531046 0x2e2432487018066 0x218c005886b09be) (w 0x215442f886710ae 0x1926049885b05a2 0x1c66309846d047d 0x2b5419a8e430825)) (q (w 0x137c3358a290b7e 0x17cc4358b191c4a 0x216c42b88630016 0x217c43389d7104a) (w 0x1672209c09310d2 0x2efc014838b029e 0x16c28f81b50362 0x8145b2824d030e))) (q (q (w 0x215c43186910d1a 0x137c0498869001a 0x2e7a0a7c00b10d6 0xbc02d838b0eee) (w 0x19bc24484870226 0xd8228fc60b0cda 0xd82130c83904c2 0x275c130860508a2)) (q (w 0x986049886910ce 0x6140c6888d10c1 0x2a842fc802686c3 0x1224243802f04c2) (w 0xad415d8613050e 0x218c28f868d029e 0xd24049886913ae 0xd84005886b09be)))))))) (q (q (q (q (q (q (q (w 0x1a4a0a7c83910ce 0x206c2de868d060a 0x44a130c4df064a 0xc166e4868d0c16) (w 0x1cfc3a7877b0cf5 0x6c4014859d0e6e 0x111c18285fb036a 0xd84130814f0a9a)) (q (w 0x218c005886b09be 0x20e443389d710ae 0x1924209809310d2 0x217c42d89d7104a) (w 0x166a0a7c09310d2 0x53e0a7848108e6 0x2c43582ab0a39 0x53c07b885d10be))) (q (q (w 0x39c1578c8684c3 0xb7c25187f5121e 0x3423485131482 0x216c335809310d2) (w 0x2c435885f04c2 0xcbc19a83148557 0x17cc58c430589be 0x216c155885d060a)) (q (w 0x217c005886b04c2 0x111c288854c84c3 0xc1642f88670557 0x5c21b0cca1029d) (w 0xf6403f808d1212 0x216c0a488070fca 0x111c26a84df0aa2 0x21b40a78867060a)))) (q (q (q (w 0x2bd4435841904c2 0x215442f85110936 0x13140a7417186c2 0x2bd4435885f09be) (w 0x215c0e143058936 0x1a34196835a8387 0x184c305846f056e 0xe5412e43619712)) (q (w 0x215c1b084a5073e 0x216c24d8af510d6 0x354458d425d99d6 0x70c2858455067a) (w 0x121c2bf802f0ca2 0x97400684690912 0x53c42b8863010a 0xc140b8826110da))) (q (q (w 0x21ac1a486ed10ce 0x24c434849b15ea 0x264407d417190be 0x53c0428171034a) (w 0x2bd41bb814e82e3 0x5c60b882450936 0x21740a780f102b1 0xd0421d414f82e2)) (q (w 0x11d4636417181e2 0x2e045e382ba8387 0x916197818d0b46 0x2442d81370385) (w 0x53c049886910ba 0x216c248840305d6 0x21a40a7885d0012 0x156209bc1370126))))) (q (q (q (q (w 0x2442d84f90a62 0x24c434814f10ba 0x73c09bc86d026e 0x118c0a741c3829e) (w 0x20e40b9857284bb 0x280c0c6840304a2 0x1874317892107b2 0xe7c217858d0c56)) (q (w 0x16ec0f180f112d6 0x9743f282630c0e 0x14a42a18805092a 0x21b409b8653029e) (w 0x70c2bf8861088a 0x70e049886910ce 0x26b212ec3e709e1 0x70e0a781370386))) (q (q (w 0x13f4276849703c5 0x4dc0a781c3100a 0x16344a38af28387 0x194c0a78529100a) (w 0x70c071886d026e 0xe320e1c5f3026f 0xf92130c14f08ba 0x2442d8683068e)) (q (w 0x53c2f8809310d2 0x20340aa83e485d7 0x216c34182eb1a16 0x17c404988690012) (w 0x21540e1885d029e 0x1a0c13081d285d7 0x247c4cb41d38be2 0xeec0e787dd00fa)))) (q (q (q (w 0x216c004885d0caa 0x21a44eb856703a6 0x4dc354814f0126 0x73c5f585cc80fb) (w 0x2b54285814f100a 0x24c1758481104a 0x73e2f8807d026e 0x357c28c85bf0789)) (q (w 0x216c07b885d1ad2 0xcd456a81cf01ef 0x1f458c8e430666 0x150c42b886305d6) (w 0x17c43358867029e 0x218c07b407d826e 0x3de0a7854310ae 0xcd4199866b1c86))) (q (q (w 0x219c2bf8ad51632 0x24c4348137112a 0x12040f18824839f 0x53c03e857f039e) (w 0x1f62f8809310d2 0x1b9c487850b07d9 0x1a0c03e8349065e 0x4dc354814f0be2)) (q (w 0x13a42f4407d8126 0x20940a7807d075a 0x4dc049890f0a16 0x31b20e7c07d0762) (w 0x209426384a108ce 0x53c1d883ad10ba 0x1abc049807d073e 0x20320e7c137039e)))))) (q (q (q (q (q (w 0xa34274839908ee 0xed442e800910b6 0x275c0e181d3875a 0x53c0498869039e) (w 0xec40e941c380fa 0x53c049886913ae 0x3dc56a41cf80fa 0x209207bc13710ce)) (q (w 0xcd407b84810762 0x70c58c8e430666 0x219c04981370cd6 0x3de2f881cf00fa) (w 0x25cc24b838102d1 0x2c22e83bf1492 0x16ec359880910ba 0x20e42c285fd0c12))) (q (q (w 0x219c0a788050d2a 0x2254430807d073e 0x21a407b857f026e 0xc520e1c4450126) (w 0x2c4d6886b09aa 0x53c2c581930386 0x1acc404885d15e2 0x1f41cf85850c12)) (q (w 0x3dc2bf8861112a 0x2e09b809310d2 0x1f608f810f134d 0x2eea049c0c11141) (w 0x15ac1e68407085e 0x3061c986450f72 0x3de569812f1775 0x4de27584fb1775)))) (q (q (q (w 0x2eea0a7c3f91489 0x45a0e1c5230a5a 0x1b2208bc32f031a 0x6e20e7c6510cfa) (w 0x1c5c06f8709065a 0xb40b5873f0e76 0x74e1a187448373 0x109c4c9870b148d)) (q (w 0x252a130c90f0d66 0xa361368273074a 0x1d82175c78b1565 0x1fd43c44305850e) (w 0x3ac54843158a26 0x189c56c8c3f0fa6 0xcf616689e10c4a 0x30fc1a1c0eb0fa5))) (q (q (w 0x233404c88bc868f 0x976299825c86c3 0xdde02b8d8d0131 0x11a45d781011b19) (w 0x1a3472785c48703 0x144c4bd83810f7a 0x137c13f80070cd6 0xe5630d8a00871b)) (q (w 0x27421ccc9770fa5 0xf2469743bb8a4a 0xf16335837b121e 0x177c0c98b3f045d) (w 0x22e2117c335044e 0x2db21ecc5b500ae 0xfec60043e585e6 0x121c6a4869307db))))) (q (q (q (q (w 0x22dc543860b01b6 0x325a1fcc27f09be 0xfe445c89e302c6 0x2af44e943fb91fa) (w 0x100e4e786450726 0x1234305814f0715 0xa4c0b387771b7e 0x63435c81b30496)) (q (w 0x1fdc3e9877511c6 0x3f44ea806500e6 0x23ac17984df18fe 0x238a125c00d1192) (w 0xae40c2818d111a 0x34464824b01c6 0x4044c2424b84fe 0x8940c581ab0ea2))) (q (q (w 0x6ae13f84990572 0xd044da8c7717b9 0x1dd4464838d11fe 0x31fc07e80730fa6) (w 0x23e42b381ab01c6 0x100c45c81a50496 0x23f41fd82f305f6 0xcf447d88eb113e)) (q (w 0x6ac650884c8357 0x12340188c008357 0x2132125c985149a 0x38c0218159035e) (w 0x64450982b90442 0x2a841c587730df2 0x36c06c827f11d6 0xcd449c88fe871b)))) (q (q (q (w 0x1bc437c81911426 0x1a3446485c50f76 0x121c305846708d2 0x36444f88eb071a) (w 0x92c149824b01b6 0x22e426f81ab07e2 0xfec17982fb0806 0x23c420b419191fa)) (q (w 0x10542048ca10c7e 0xc6c2838129081e 0x8945b041ab8522 0xe3613f84990572) (w 0xfee07e80730fa5 0x298c5ee440398fe 0x374c1938a0d021a 0x100c426877511c6))) (q (q (w 0xf6446480f102b2 0x14cc2c641598356 0x5640c841ab8ca6 0x634675892082b3) (w 0x414164884d11f2 0x15641e188e3073e 0x6461d8852109da 0x64424b852b04a5)) (q (w 0x2f720c8c8d7002a 0x273c0dd83bf12a2 0x2445c84f90046 0x8e46b81911192) (w 0x64600481e31191 0x6421e1c4e91172 0x6ea0c8c8d70046 0x13d44c141bb89f2))))))) (q (q (q (q (q (q (w 0x64445c81bb17ba 0x56446b80230786 0xd1a011c33d11f6 0x2c15f80ff1b66) (w 0x32011c02302b3 0x82c0ec419191f2 0x51429f86e506de 0xf7400a87d30142)) (q (w 0x50421f813c8143 0x7661418dea8377 0x82e4678009117d 0xa0e5dd80091a41) (w 0xf0e46180091165 0x2a92204cac91181 0x85c10c440f89c2 0x68210bc9130ada))) (q (q (w 0x5744d88bf710fa 0x1b5c2b3864d12a6 0x784698415d8b22 0xe5c1ef41a18bea) (w 0x294a10cc5670762 0x173c698427984f2 0x10561cd80168827 0x1a8a00dc01b11b5)) (q (w 0x3e45f3441789fe 0xec431784ab0962 0x1ffa21dc64d1402 0x141c6904395872a) (w 0xb3c56d443f89e6 0x8f40298cd888ab 0x14e2b38ab506e6 0x1ba2237c81b1325)))) (q (q (q (w 0x193451989e1059a 0x11ce46780570a86 0x352c209889d023d 0x1934174815d042e) (w 0x237431c85671996 0x15c22a891b08e6 0x3362174c481119e 0x285444681bf0336)) (q (w 0xba41d882e313c2 0x2ba41c141bf8c9a 0xe465942e98c5e 0x116a01cc1bf117e) (w 0xbb41aa41bf8a1a 0x116e1318c8a86ab 0xf342cb8675079d 0x11de29e85cc88e7))) (q (q (w 0x230224ac0d3028d 0x9e454344a19996 0x113213cc4df05ee 0x28ac14c844d8092) (w 0x12c613f832f199a 0x9fc15b844d0569 0x254c4d88052889b 0x95a262c5670c9a)) (q (w 0xaea263c32f065a 0xc1600382b7060a 0x76a274c9450b21 0x104c22e838f1152) (w 0x18e42b3815d03c2 0x21dc274864d1232 0x1b32274c039065e 0x11dc0a2801118ea))))) (q (q (q (q (w 0x25f4069447781e2 0x29ba278cc7f0282 0xe5c2c7809109ca 0x13c407c80eb0fb6) (w 0x193431c856715b6 0x3bc4da8da48123 0x1aec23b8091075e 0xa440ab82e30d7e)) (q (w 0x2a048c6d10d52 0x24342c880911236 0x3c22a832709d2 0x1b0404843af87e6) (w 0xb1c005859105c6 0xfcc00786a915b6 0x704005409188aa 0x21141d7864d1232))) (q (q (w 0xb8e1f9887708aa 0xbdc272c9190015 0xfcc43b864d05c6 0x9417480fc85c7) (w 0x38c2828a851356 0xbd46668a2b129e 0x22c448c800b05de 0x1c32680570e12)) (q (w 0xba642282ed11a6 0xadc005827d1971 0x2fd2274c0e3199a 0x142c2e4858d002e) (w 0x17440f086b71a62 0x2ad42ca8097076e 0x2c51581850ace 0xba446084e91232)))) (q (q (q (w 0x18dc01c864d05da 0x389c46b409790ee 0x6c4228877012e 0x3c22a809105c6) (w 0x26f2048c3af07e6 0x5c00e802103d2 0x70204bc4fb09ee 0x243401c41e985ee)) (q (w 0x159c172856c85c7 0x1a442dd84d50c72 0x2c17b866b1822 0x1f9c56d801b058e) (w 0xb8c22a83f30122 0x104426942e38122 0x7846988413081a 0x18e4148868302ba))) (q (q (w 0xfcc04884550ace 0x24417f8ada8123 0x24617183c105c6 0x21d402b811910e5) (w 0x34c20aec5670c9a 0x17d459e81e10b92 0x18dc36280f106ce 0x314c48c815d00c6)) (q (w 0x115432688830ace 0x1ba42c8415d8122 0x57434185430d52 0x246429742e38122) (w 0xb962b386390c9a 0xba600382fb1149 0x137c2348a6705c9 0x21d4048868310e6)))))) (q (q (q (q (q (w 0xb9217fc15d08aa 0x115417f83678726 0x32aa0aec15d0d06 0x11541ca843b0102) (w 0xbfe0ae80910a86 0x17341cd86c51679 0x314c2c881570d7e 0xb8c01c8091001e)) (q (w 0x2daa01cc2ff02ba 0xfcc01c415781e2 0x36406d82e88073 0x8ae23a822a82bb) (w 0x1f12171c3ad0885 0x20448c80bd0e5a 0x115432686390ace 0x7a217fc0390692))) (q (q (w 0x1e544cf41e9865e 0x159c31c864d1232 0xbfe34182ff08aa 0x51a1cacae915f5) (w 0x1b04069837f01d6 0x32cc37486bf0d76 0xd24007854303b6 0x24462985670072)) (q (w 0x193448c86391982 0xbdc1ca86cd1bfe 0x193448c800b04fe 0x314c2b386830072) (w 0x51e17f88890122 0x1c0e086990e71 0x16424a41db84fe 0x15a435f86bb0d82)))) (q (q (q (w 0xefc3748ab506e6 0xb9466089190726 0x51c31c856718a6 0x2442a184550c9a) (w 0x285434180390692 0x115450a405988aa 0x18c1b38360828f 0x51e0a3805908aa)) (q (w 0x682172c5670b6d 0x159c31c864d1232 0x42408c89bc8343 0x4242db86e88213) (w 0x28542c880530872 0x1154326856718a6 0xe41a480910a86 0x274a084c14700b2))) (q (q (w 0x33c09e411988ea 0x34c1208c5b051e 0x7ac31c83e70cf2 0x4641b084c50486) (w 0x193408485671232 0x314c22a814700b2 0x1d7409340cf8122 0x33c23e83830f0e)) (q (w 0x68419180d30d2e 0xed408c83610cf2 0x193466080531232 0x16422a8349001e) (w 0x4241f38039028e 0x24462985670c72 0x15d2007c455142a 0xd140a140398da2))))) (q (q (q (q (w 0x1cc440f40538136 0x16608680530e3e 0x14c08f808b0e3d 0x2f7400e86868123) (w 0x4264918bea819f 0x4661da8ae90799 0x11ca093c01707dd 0x33a028c05100ba)) (q (w 0x17627e881709da 0x12b2010c021019d 0x21d2067c9cd0ad2 0x2f220a3c87300ae) (w 0x7409341a18b7a 0x49e2ec835a803b 0x7ae27985070041 0x17fc30383f50d35))) (q (q (w 0x90e27c8d068483 0xa3e422895510a5 0x210217fc3290cb9 0xc8e26a84df189e) (w 0x24644f7801112f9 0x3c610862500de 0x2004008cd0b0726 0x141454543679082)) (q (w 0xdfe1068d9486e7 0x28ca1cdc3130015 0x15021d7c637151a 0x2cd43ec43b78862) (w 0x3d453243bf98a2 0x280a1e0c3410a7a 0x194c40086cf08ee 0x214c29e834101e2)))) (q (q (q (w 0x113410e8b6487df 0x58c0bf898503e6 0x16ec3e584150ae6 0x1a340058df5040a) (w 0x19a448e84b5116e 0x1864314862b0c5a 0xc3451f84df07de 0x5c407883c11082)) (q (w 0x21241a088970a7a 0xefc42883491002 0x5c642986530936 0x213450789750015) (w 0x202c54e869109aa 0xe842be417f907a 0x1dac3b687530e8e 0x119c1e4817f066e))) (q (q (w 0x210402682250c16 0x129c68989310946 0x212441e8911037e 0x5c442184ef0692) (w 0x5fe42983bf10a2 0x2943e5810d0375 0x3f44e78c7f00e6 0x206c20d87aa80e7)) (q (w 0xddc4ab854d005e 0x1cc42084df078e 0x20f407180e7136a 0xada0ddc4ef1092) (w 0x21440dd893102fe 0x5c44218341077e 0x1a9c420417f90a6 0x2c18982b704fa))))))))) (q (q (q (q (q (q (q (q (w 0x15ec3ac41bb8932 0x1340dd800d1c9e 0x212449682bb0cce 0xcf442783bf10a2) (w 0xcaa0ddc50d0a22 0x2e1c2f0431388d2 0x1d4c3a684e10b86 0xcdc2bd85830ed6)) (q (w 0xd4415c82250752 0x6ec1a4860d0cde 0x21440bf85110a1a 0x210c41e8849077e) (w 0x2142195c85302e2 0xd461df83238646 0xae413f898f1099 0x1a341028b65044a))) (q (q (w 0x6ec19583510d22 0x21441a48849107a 0x14342888853077e 0x6ee0b8884302fe) (w 0x7cc094808f0141 0x87428480a5060e 0x35246dd875107e2 0x3544306866f07c6)) (q (w 0xf1c1bb8313005e 0x434039884109be 0x38c4da8141147e 0x142c288850d0376) (w 0x2004424883d02fe 0xcf41df88510a86 0x214c0b888430682 0x23e29f81e480e7)))) (q (q (q (w 0x172050c53f02a5 0x1b6c2af895d17f6 0x1cc42283410a62 0x2fac614407390a6) (w 0x55e1d5815682a7 0x243a0b8c5d11905 0x14542a6417f9a5e 0x187c06b41bb883e)) (q (w 0x19541d880ce81af 0x23e46418083087a 0x1cc354833d109e 0x137c7218112819f) (w 0x2104006884283cb 0x296c54287ca8657 0xea635e800a86a3 0x20ec0078ce1108d))) (q (q (w 0xeae428884d067a 0x3c449c847b0805 0x27521d5c3ab10a6 0xef41c883bf9846) (w 0x1f8c1ee800f1caa 0xeac19e883b0292 0x195c4b884ba8723 0x36ec2d48100877b)) (q (w 0xbdc543846914d6 0x212441e83bd07bb 0x211c1f8833d1076 0x210442884df001e) (w 0xe441d58843139e 0x212441e83dc8723 0xcf441d800f108e 0xbdc54343ab89be))))) (q (q (q (q (w 0x1b140ab80a4877b 0x29424b8b6a87bb 0x1a4a1f7c80106ea 0xe441ee43f38b7a) (w 0xa2e145800a87bb 0x25c461f80930209 0x2c31d86571002 0x23c67388528127)) (q (w 0xe44428833d1076 0x2da047c3dd1086 0x1f2c707803b1546 0x1c3424883510522) (w 0x1f8c0478e550126 0xee19e883b0292 0x82409f8c35016d 0xa7a049c08b023a))) (q (q (w 0x1f2c03a80b7160a 0x22c049811f021a 0x27401d8e5503c2 0x20ec0a487e3011e) (w 0x1e8c541403b867a 0x9440508c230127 0xbdc4ec88530076 0x2741f383231002)) (q (w 0x20ec0a487e310a2 0x30b4611403b867a 0x195c01d897101fe 0xcf441d81490fc6) (w 0x1f8c72a87ca8077 0x24c19e883b0292 0x27401d81c50e1a 0x1f8c047854307ce)))) (q (q (q (w 0xee19e883b0292 0x24e0a18233016d 0x339c429864b03cd 0x3c40081f305c2) (w 0xf1a05bc33d1076 0x2dc107803f070e 0x22408f80930136 0x4443f1880100ea)) (q (w 0x1f8c42083bf1086 0xcf441d80a50292 0x24c31d822a8127 0xe44428803b014a) (w 0x12ea01dc08f07ba 0xeaa047c65712be 0x23c00582f707e6 0x210c19e883b109a))) (q (q (w 0x21441ee83230076 0x2c7a01dc3dd06ce 0x2dcc302408f8c32 0x16d445a40938bb6) (w 0x305c12740b791e6 0x4fe15f800a823b 0xd6460881f70f3d 0xf6a0a1c2f50b26)) (q (w 0x1184187420f8d4a 0xc2436d86a08457 0x93e18e800a8467 0x2a0b7c16f0015) (w 0xa9c005429f858e 0xa96152800a854f 0x2a154c2a90015 0x191c00542a18542)))))) (q (q (q (q (q (w 0xb1e321800a857f 0x2a15ec2bd0015 0xa7400542c38586 0xa26144800a853b) (w 0x2a0bbc1770015 0x604005417d82fa 0xb4614882d08303 0x2a0c1c2910305)) (q (w 0x1cc400542e18642 0xc76575800a861f 0x2a190caef0015 0x2e7400543239656) (w 0xd9e4e2800a86a3 0x2a1c8c9a50015 0x1d7c00543ab9bc6 0xf7638f800a877f))) (q (q (w 0x2a1f3c7b70015 0xa442f744118f36 0x10566bc800a8827 0x2a20dc4d10015) (w 0xa440584095812a 0x6f60de800a8163 0xf221cc2910f69 0x924005403d8522)) (q (w 0x10ee14884848493 0x2a21ec7bf0015 0xa4418c41ef83de 0x316062800a8633) (w 0x2a221c5350015 0xa4406944558aae 0xa46148897c81a7 0x2a02cc0590015)))) (q (q (q (w 0x3c459400b8122 0x159c3c340919176 0x13fc08a80f688c3 0x12f413040f78dc2) (w 0x243c213851a822b 0x7ba213c66b0d66 0x6dc03280fb01de 0x34bc1ad868f03fa)) (q (w 0x232412385a507d6 0x210c44588c506d6 0x138c26d866b1942 0xe6c1998335064e) (w 0x4fc45780f706c2 0x22442418c6683fb 0x36dc34a868b0f26 0x1dc446485a50bb2))) (q (q (w 0x7f41bd8b410eae 0x222c46283350666 0xd843358ca11086 0x138c21388af01ee) (w 0x222c462854309b6 0x7f645780f706c2 0x28a410288c50f5d 0xd8433581fd0d22)) (q (w 0x10c15c446781ee 0x9fc0ae810108e7 0x1234015838a88ef 0xae335869108ee) (w 0x59c149838b0919 0x26140ae81b288ef 0x119c01584770367 0xccc37c87510ee6))))) (q (q (q (q (w 0x81444588c5066a 0x210c2d2866b0d22 0x28a446485bd1942 0x3dc1b088af03fa) (w 0xbcc0ae81148057 0x243c102866b1426 0x23141a4806c822b 0x1a7a233c20500db)) (q (w 0x17645a580bf0a82 0x12f411c87e0817f 0x2c9c0c580bf091a 0x454233880b05ae) (w 0x243c38585f90bb2 0x16942de802b0d66 0x7f43488a291192 0xd8444588c50cd6))) (q (q (w 0x328442188af01ee 0x18b410382a88057 0xc5c5a681dd0c32 0x63446186510a62) (w 0xbcc4058b2701c6 0x328442180f706c2 0xbb4015820b0db6 0x61c102806d017f)) (q (w 0x1222036cca11086 0xd84036815d0e32 0x1d5437e88af01ee 0x23146508843030e) (w 0xefa036c0bf040a 0x82c40c806d1426 0x230a036c2ed0056 0x19a415a818d035a)))) (q (q (q (w 0xd84036868d0f32 0x82c650884301ee 0x38c476406d8056 0x1b426a802b0416) (w 0x1b424c83be80db 0xbb4015820b1032 0x154241869080db 0x1bfc4a787930cde)) (q (w 0x36c06c897b0316 0x9fc5098dd31122 0x2fe1cd83be80ab 0x2064462806d00aa) (w 0x22bc07b83611116 0xac1058ca11086 0x82c40c80be80db 0x120c30a40bf8056))) (q (q (w 0x19bc69986910f26 0xae44a7818b031a 0x224406d80d912f6 0x222c46280bf04fe) (w 0x210c45780f706c2 0x1a2463341159942 0x26143c881670622 0x63417d815d0ea2)) (q (w 0xd844628225027e 0x328442188af01ee 0x454176836d05aa 0x82c36d806d064e) (w 0x9fc09f40f78056 0xbb41b680f70572 0xac10586db022a 0xdc207bc06d064e))))))) (q (q (q (q (q (q (w 0xc1c21b41159336 0x1b2c16e8a3f0d9a 0x206402085311346 0x25720aec0e30db6) (w 0x364064848909aa 0xac10580bf01ee 0x35c44bf40c9915e 0x3dc05f815d0192)) (q (w 0xac105806d064e 0x22bc4458ca11086 0x36c4dd829a8057 0x1b3c1d986ca80db) (w 0xa2431a40bf8ca2 0x115c3e840c98cfe 0xc3c55b83dc81ef 0x6b6191839882bb))) (q (q (w 0x31da0fec53d1bc1 0xec432a84ab0c5e 0x2c029830e844b 0x16fc6c8859c8017) (w 0x8e6011887e80a7 0xeea04cc0570131 0x189c153429b88f2 0x53c12542d78c2e)) (q (w 0x53e33584df091a 0x11b415c843112fd 0x10144ad424b8c26 0x4216ec5290612) (w 0x4645788191552 0x1914152863313a5 0x21d41cd8875027e 0x1bc06082908613)))) (q (q (q (w 0x342c4e9862f08ea 0x30656c83091032 0xbb417b84171199 0xc264c48a328523) (w 0xc4646585430941 0xc2218bc32f1339 0x199414f827f13be 0x210c00788c3031a)) (q (w 0x3384464430990ea 0x1b7436b88cd119e 0x230c18888750612 0x2332184c8cb001e) (w 0x199443a86dd19c2 0x65c46488cf0942 0x230c2a18309059e 0x1ba40cbc8cb001e))) (q (q (w 0x232c51a86a90d06 0xb6e17f82da8613 0xc4606d844d13c6 0xc24465898919d1) (w 0x2b3c4e58ac08613 0x233400088cb196e 0x2b0446540018612 0xc240aa89ca8613)) (q (w 0x28cc46540018002 0x232c46786d11312 0x3c461818d1456 0x55600088431196) (w 0x23040aa82791199 0x272c07e4155832e 0x232c0aa80108613 0x3fc56c89ca8023))))) (q (q (q (q (w 0x232c008829f02ab 0x92e307824a8023 0x232c0088d1710e9 0x30606088ae86e3) (w 0x232c0088875059a 0x2b540d08a288733 0xe6426f897b0eaa 0x174c6e98dad0666)) (q (w 0x1b6436f88cf119a 0x222c462827f06e2 0x4443a81971182 0x230c00088431192) (w 0x7ba000c8cb001e 0x232c46482cd187e 0x400888750736 0x8a41168a128003))) (q (q (w 0x352433787968023 0x2b7c13641a18d22 0x104c3f786bb0c3e 0xc1c2dd845106da) (w 0x17442f585ff0c0a 0x230c32885670b2a 0x38c53c8185031a 0x16941a0881901f6)) (q (w 0x8b612388430002 0x159c2cc85bb1c91 0x230c0b18c2f0ca2 0x1ae40db87ef030a) (w 0x8b40328081036a 0xac46088430b4a 0x233c12380010902 0x1db419b422d954e)))) (q (q (q (w 0x87433781df83be 0xbb418388b700aa 0xac460822d06d6 0x222c40c88c50902) (w 0x25ec46783410692 0x4553884304fe 0x934008860480ab 0x15406040118b4a)) (q (w 0x38c08a40558692 0x2044461818d14f2 0x15446686d506da 0xd0440c88c90b4a) (w 0x45538843119e 0xa941448ab880ab 0x7bc15f856700be 0x6140c680fb1186))) (q (q (w 0x81c0db81b100ca 0xdac0de824702c6 0x206446485a50682 0x1541cd80011086) (w 0x55202acaa7119e 0x2b0c472405f827e 0x200c03783d08183 0xd7208ac3931a16)) (q (w 0x9340c7413f81c6 0x101c217801c831f 0xe4c322856b079a 0x200c03784750c5e) (w 0x764e981151a16 0x1bd42a881351b75 0x4d62e9896c822b 0x4d20dec1631251)))))) (q (q (q (q (q (w 0x5f41ee41358a26 0x8b60be82a883df 0xe2144c5191565 0x1c242ae40398c96) (w 0x112c35683a6854b 0x167c2e985fd1556 0xb342dd8e1e859b 0x19a402689f5108a)) (q (w 0x167c5048ab305d6 0x20f4424833d109e 0x8042ff42cd9086 0x96617a8259052a) (w 0x20ea140c2ef0501 0x214431f82cd104e 0x744208c1f0132 0x2d43f142cd909a))) (q (q (w 0x1cc41d82eb8292 0x21042bb81911086 0xfba19bc2cd003a 0xd5452d437181e2) (w 0x275407980ed0f96 0x111c228878d0fc6 0x1da42a7855109ae 0x20ec41e8849066e)) (q (w 0x210c42682cd00e6 0x7442085770322 0x14cc2e480a4866f 0xe43ec89330a72) (w 0xcdc42786390076 0xb34429801d1002 0x211429482528073 0xdc416688530072)))) (q (q (q (w 0xcde16688530ca6 0x210c00482c5109d 0x214c01c8845066e 0xe600e8841059a) (w 0x278a14dc67d0535 0x33544b142cd83ee 0xec4041844117ca 0x159c3ec86551906)) (q (w 0xcde03986a9003a 0x214403987d71905 0x17dc3584355866e 0x2442284df1452) (w 0x19ac1aa88430656 0x1cc426833710a2 0x74420800f109e 0xf1c41b8dbe866f))) (q (q (w 0x11a4004884504f2 0x3c42788430132 0xd5641d801d1082 0x2aec07b839517c9) (w 0xdc61d886550ace 0x6632a801917c9 0x10cc01a868108c9 0xe5c5f583cd0f46)) (q (w 0x46433a83948733 0x159c00c83990f96 0xdc41d88c830caa 0x211c19b83550033) (w 0xd541d881210072 0xe44238567066e 0x641d884cc8073 0x24c6ab88d48033))))) (q (q (q (q (w 0x3c460d40938ba6 0x25dc12980a506f2 0xe42858e1b0832 0x138c25c88450a36) (w 0xe441e884909be 0x46600e88410936 0x26b407b80f10619 0x2f2442283270a16)) (q (w 0x340c16a83350eaa 0x20f442485d31c86 0x28a43358691040a 0x211c01c8119109a) (w 0x1e040b041198032 0x2eac359874d0c12 0x2dcc10f88d48243 0x1e0440987ac82c3))) (q (q (w 0x87e3a687571302 0x11441aac9ad1089 0x178c2fe8265088a 0x38943a6821f0eb6) (w 0x7442085d3107a 0x48441688490936 0x174c354849b1092 0x17f471289808243)) (q (w 0x174c09083d3083a 0x107471a805a8243 0x121c32f8488843f 0x2f2c3c187770c1e) (w 0xd54132c5d30a8a 0x17040fd8961088a 0x87c24d883d1092 0x7ee00e88410ba6)))) (q (q (q (w 0x26b4422844b04c9 0x87c0fd85fd088a 0x210424d883d1092 0x1aca0fdc5d3003a) (w 0xfdc41084bf066a 0x24c0b0841d0bc6 0x20f42e981fb0242 0x644238039109a)) (q (w 0x6600c88f90232 0xe4285862f18c1 0x46600c884f0c9e 0x193c01c850b18c1) (w 0xf7a090c019109e 0xe5c31c879d13d6 0x125c01a8d9c82c3 0xe5c37b81610ae2))) (q (q (w 0x11ec23c8c3d0706 0x213c31c81190242 0xe428588010032 0xf444ee84968033) (w 0x18742b88035079a 0x20041cb84790c5e 0x4645ac83828233 0xe4285880108f6)) (q (w 0x6600c88531272 0x2ee00e80bb0655 0x35443cc83e114e9 0x159c328856b0b76) (w 0xbc15f80bb108e 0xf1c1bb8279070e 0x2a3c26f80731076 0x20f400488450a26)))))))) (q (q (q (q (q (q (w 0x6442180990072 0x211201cc01d1082 0xe4427803b058a 0xee00e80190fb2) (w 0x210404c8ce11099 0xcf441d800f108e 0x214c00e8039109e 0x6600c88430076)) (q (w 0x126201cc1810551 0xc4201dca130092 0xbdc1de827f1a92 0x2ee3068d488093) (w 0x1f2a08ccce70131 0x3c463f832319e6 0x2b8c51288508243 0x210c00c81570242))) (q (q (w 0x58600e88410232 0x29541dc80390f95 0x194c24b80a50926 0x1f64279850705c2) (w 0xafc00c801d1002 0x11a428681128073 0x214419281211086 0x142c20e85490072)) (q (w 0x584429801909aa 0x210a0fdc01d1082 0x1f8c04081211ba2 0x13540fd854f0292) (w 0x48600e88410032 0x143428483f10225 0x214426584690a22 0xbac01c800b1086)))) (q (q (q (w 0x15340a4850b0fc6 0x135440081210aa6 0x58442985430032 0x26201cc01d1082) (w 0x2104421811384f2 0x125a090c039003a 0x21440d584ad0a0e 0x2004424804901e2)) (q (w 0x584429801909aa 0x126c01c801d1082 0x153a01cc50b0242 0x1354090803905d6) (w 0x55c0f540398032 0x792090c8430032 0x38543c1850f0c1e 0x320c42385d3183e))) (q (q (w 0x19ac51480830b7a 0x33c0908851038a 0x135441e88491086 0x1aa442685430032) (w 0x210401c883b00e6 0xcdc0c840cf803a 0x1cc42780cf0a26 0x210401c883b067a)) (q (w 0x2acc4234039803a 0x18e4147866b001e 0xe44228009109e 0x1ce00e88410132) (w 0x1354067c3130131 0x145c04c866b0032 0x18e414780730a32 0x744208009109e))))) (q (q (q (q (w 0x1ce4268039108a 0x292090c64f1a21 0x211400c84fd09da 0x54c25940a58072) (w 0x13b4052849708ae 0x1cc421897709fa 0x200400c8039108a 0x2a405583588033)) (q (w 0x1ce27580968073 0x65c24080570055 0x4bc07b409780ae 0x1b8408e86e10ac2) (w 0x6204bc9f5012e 0x3c15140a58592 0x20d450940a990e2 0x146421540ab866a))) (q (q (w 0x161208ec41f0bba 0x182446a8101009a 0x2e243488a870ea2 0x14ac372404d85ee) (w 0x4341e0836f0282 0x54e1978222825f 0x58619a837b0cb1 0x64645f8057119d)) (q (w 0x65e45f82791109 0x1fba0e2c3b111e9 0x20f2c7ed00ae 0x5dc00c41fb8cae) (w 0x19dc369869c82ef 0x16ec18d8b78843f 0x2c9c4f842658c7e 0x19444c58189031a)))) (q (q (q (w 0x7ac2448b970c1e 0x59431f894d09aa 0x231444889850682 0x22bc18d86d50d06) (w 0xd2446485a5003a 0x63423986c28313 0x91c4c586b9185e 0x9945cb836f0ca2)) (q (w 0x230436a8819170a 0x23242d280970636 0x62413f80d901b6 0x379c0f5801d115e) (w 0x14fc5dd41898636 0x21d2132ca6d0d9e 0x74400c405f80be 0x37663880dc83a3))) (q (q (w 0x1f6a147c28b054d 0x6ec10142a395a2 0x142c6c041bb800e 0xa9e1e380988407) (w 0x22ea164c5a50019 0x167c00642eb803a 0x1c603880188627 0xa8a0e6c1cd0031)) (q (w 0x2f42151c49b0eea 0x69c30a866b1526 0x1d5c62c87910f9e 0x59c13f84250ea2) (w 0xb5616a8baa8657 0x2f42658405002d 0xda4094811f169e 0x2d5a00bc08906ca)))))) (q (q (q (q (q (w 0xb428043378b7a 0x109a1b8c03b06ab 0x1fb21bcc4db09c6 0xe663f787f90012) (w 0x2da1d3c505087d 0x14a40e140b78132 0x976329825c8387 0x16ca112c5390449)) (q (w 0x393c04c407580ea 0xee600a85cc8767 0x63a12bc5ad04ad 0x56450c418f8b42) (w 0x6a60d48098877f 0x1621e0c5ad098d 0x3c05f401f803e 0x2fe2ed812680b3))) (q (q (w 0x79a029c5ab00a5 0x19ac25441278a6e 0x4761d0811c83cf 0x25fa1d0c1670849) (w 0xb3c00c43c7800e 0x9be1378018859f 0x62138c2710031 0x9a400c416f82de)) (q (w 0x9d613a801884d3 0x62165c2cb0031 0x9ac00c42bd857a 0x1fe03f801884d7) (w 0x62042c0850031 0x66400c407980f2 0x66e0cd80188333 0x620cec19d0031)))) (q (q (q (w 0x5e400c417382e6 0xb0e161801882f3 0x620e4c1c90031 0x6940c140198396) (w 0x6960d282d08307 0x5fa07ac0f5025d 0x16ac130412f9726 0x60e109818282ff)) (q (w 0x72e31c86f70ae2 0x60e2b881830ad5 0x18e432782cf0cc5 0x72e1d481cb04c3) (w 0x21ca168c0850799 0x7449e43cd803a 0x30c24543d382f2 0xd142f5805887bf))) (q (q (w 0x4b412785b080b3 0xcf443c412d84a2 0xc0b543e1801e 0x1bf437c80e90e6e) (w 0xa643bf82ef05ea 0x113415b8195052e 0x1cf2001c27f056a 0xe5c1c440e989be)) (q (w 0x1e4082429982f2 0xe545f587d28713 0x320c2b380830866 0xd0a041c3b10caa) (w 0x3c40ee439581de 0x8dc12a43ef8a7a 0x29dc5cb836f03d6 0x28bc5b742558636))))) (q (q (q (w 0x2b3459c85d10c22 0xb3c4f0436f831a 0x1dd404143f78c96 0x101e0428102880b) (w 0x10144684413814a 0x10663178182882f 0x107612f85a10369 0x68e0e881a30399)) (q (w 0x107e0778d2702f2 0x434087809f0fa5 0x2e8a04fc141028a 0xb3c082442587ea) (w 0x3bc4074427810a 0x3c24d81031a4e 0x63420e88d68207 0x3c468810300ca))) (w 0x40e213833d10ee 0x9fc19e89df10ed 0x109c081818d053e 0x20ec00f11a2))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14362280022),(1,2150190459630211214250159932555304),(2,17614035677211269466238532514847277060),(3,67),(4,123703179010133),(5,9408839365779925377076),(6,66527433515093),(7,2040039),(8,4464621016579626623017),(9,127008694263955),(10,163),(11,9482495750329349505157),(12,792724804889280552),(13,138555176222816),(14,213),(15,1148539960636350516),(16,14631420108),(17,1581168),(19,3837138962656239214599),(21,8301998720050741059670),(25,62126769430560),(27,1099002018432221346),(28,364827307971584009),(29,4161183751),(30,9298149910632295661621),(34,5838544903),(36,309517049750153122262028820520),(38,1393946316763989729062277889450565578938236972),(39,27490542460937),(40,1040451373978804359),(41,309519165997400627436425879556),(42,963876435478429782),(43,16979255381),(44,9408879932265995960495),(45,508963938873499696),(46,15101305038),(47,117653516058676),(49,17114833145),(54,46733271146501),(55,116009349562505),(56,9195020328),(57,9335065932723051700289),(58,107763146563717),(60,9195003944),(62,58337681405931763197419660),(63,9731907624),(65,139653480636562),(66,1122344),(67,2150173131189928839054456693186604),(71,138004548583588),(72,116556286443604),(73,4685981958661636489263),(74,9335065923374921318452),(75,16980385985),(76,8322211925),(79,8191210147225114165380),(80,1148531717184864401),(81,38085074315868360040349718),(82,12953526312),(84,981897982155620454),(85,69827176079407),(86,8295820002446354681567638094102581),(88,9372085527150213128245),(90,1761425),(91,8322375767),(93,563017579560869933),(95,314474553079813667132507963450),(96,74961886890404046183120937),(98,16912449588),(99,234198726703366148),(100,77078097897519442973646900),(101,16980222097),(103,4501419934634711097422),(105,619044377583625476291825983541),(106,117661972979867),(107,1103497367762682003),(110,170161456459297296288763959029941179629612),(116,4612172460519162650677),(122,623996741133617016447402639507),(123,15101280465),(128,14647097636781151133702),(129,1121519464866381911),(131,85233956170207278378991634),(132,123709689479301),(133,155037515333659),(137,436896998315532341),(138,170158797699022539169002473085546618994692),(139,572017632728326185),(140,572010484829167681),(141,83018967064646),(142,572025879065714767),(144,139104932864215),(147,1148553160346525886),(149,1040401339421220926),(150,9408699754191275466804),(151,314474552378742799696000466988),(152,12617998429),(154,4685981958111478079510),(155,9335065932723589333078),(156,134155922341997),(157,1187863),(159,83020040544297),(161,562985691106353184),(163,1139528367697559616),(167,314474553042857115393682931732),(168,1228809),(169,4686036000755170156597),(170,1507414),(171,1761487),(172,1581108),(173,572019281996005417),(174,9408830365178277273652),(175,50583239565331),(176,14905541237436584550453),(180,1108009218089869462),(181,1315075283132653572),(182,1315079681447600132),(183,95118829191208),(184,15503908975),(185,11611185192),(186,140202699489376),(187,11073388584),(188,11074052136),(189,112713230590088),(190,11611185204),(191,21104030036376312076124459336202666028),(192,11074052148),(193,9003029029247045247017),(196,631425892489710290295849394217),(199,508963388110790697),(200,1144053407936053374),(203,76774611829776611520815157),(204,96218475716648),(205,127005338427432),(206,127004801294376),(208,20771337597356400662571190830609244164),(209,8486331026406911295528),(210,1116998273119723561),(212,61578758774869),(213,140202431144086),(214,123709487611956),(217,2535563675179994834833291270717448),(220,262469585564422999014088417301),(221,21104029996758604115365469389788381228),(222,743156067835846697),(223,53332421566486),(224,292768064666509353),(225,1148541615004549206),(226,1148544913673740498),(227,1139531663682142370),(228,828759099600830504),(229,1121520566459203716),(230,828753601908244520),(231,9445881510652762874046),(232,828759099466383400),(233,3468379745207820918788),(234,136349240860792),(236,549493036447866899),(237,2150150839201171137847782577160196),(238,1153061707238965398),(239,38085074315869460088864812),(241,15101255878),(242,1139528367697166352),(243,572025876515356719),(244,572025876515299369),(245,16980353230),(246,1819512527936544812),(247,1148513573565382708),(248,846761398851321936),(249,102266259734690),(253,16711860310),(254,17114521798),(255,140204713124084),(257,122610378350672),(261,9371959417022582866041),(263,262472305868936625203332784144),(264,1843413),(266,572013781887393833),(267,134155586609306),(268,1135041262019862661),(271,9408979022453854183644),(273,38388006918186353922916405),(274,140203236450511),(275,3355828239),(277,8302016734450324480084),(278,1098981675118207028),(279,69825900986415),(281,1148541614467702977),(284,917568),(287,1252047979570151442),(288,18777536198221792527885992874081648684),(289,134155519828115),(290,67103315660587294345666601),(292,9335070434673411792948),(293,257522661184437006160797941764),(295,12684992564),(296,140200551743650),(297,15101313229),(298,77380661434359817661038754),(299,38085258954455229361668140),(300,34156213156219589218418733),(301,37480611406061045989883941),(302,1153061707776221399),(304,16711868456),(306,631424986976139913159822000214),(307,563000536124137532),(308,106114751782952),(309,97318524297256),(310,869296994543485073),(311,106114751766568),(312,97318390079528),(314,106114751537192),(315,4685981958661636407358),(316,563003285440045109),(320,35738087759892),(321,68010121097625910757654649),(324,4686022496006085206095),(325,12013690932),(326,8191223660772775305358),(327,1098979475155214388),(328,633896635039470614642577350709),(332,138547592994856),(333,140202833830103),(334,101716839407668),(335,16711622708),(336,103366442385460),(337,1040449720550473860),(338,1764733063250213232327679675793414),(339,53332153114692),(340,1098981675118133300),(341,508960090381541455),(342,47834259169287),(344,302088200514816231442559287346),(350,106115287646248),(351,2007092),(352,1842023930479697924),(353,12415565864),(354,17114800353),(355,16980549684),(356,544997683157966889),(357,136902151184424),(358,32988906004525),(359,16711622696),(360,13289160744),(362,69826370838587),(363,135802035404852),(364,713087618841535266178189303841),(365,32038932580268223836233732),(366,1148541614467686593),(367,38388006931717495716503634),(368,16980090932),(369,140203236384913),(370,16980435149),(371,42041906573280111658965842854001745953),(372,309517048606306346713332465668),(373,16643981396),(382,14430027871),(383,1751958533525987372),(384,882807241924337746),(385,3911115110478942609412),(386,3910988990995329368068),(387,106115557081250),(388,9127886934),(389,172884213875458018691234231915361341915180),(390,122060489080982),(391,103915527094324),(392,2150148369365906164131261143384085),(393,544997684231725141),(394,2576175536713881281387383289954380),(395,4685968447862754254886),(396,1135037412990779445),(398,1022420481855488052),(399,15503966423),(400,124806919127092),(401,14429610036),(402,563003285440143392),(405,766332336755281970815627253015388247331554985248381280293),(411,38388006967746843095203917),(412,75564874335436931207626914),(413,1153045213625245893),(414,2040001),(415,9445881489759491457186),(417,10134536324),(419,12349268100),(424,134698496589876),(426,378322711207911430),(429,309519165997544756919495245870),(430,56628405936150),(432,138552828133500),(433,1139548159443697837),(435,1153060609606819892),(439,631424986090592554350415495209),(440,3099332256699642994709),(441,16980287621),(442,135254628819094),(443,53332153114644),(444,2576175536713659902441901108248638),(445,69827377405997),(446,140202833797267),(447,107764019208325),(448,982962173703546631930700644405),(449,950348591616016516),(450,140204712927451),(452,12349120552),(453,178125984538628),(454,2150190453584585937943940529537028),(456,140754468692020),(458,1237124),(460,9150598488138068394000),(461,12953559092),(464,262469584605138265085242023954),(466,106115691282594),(467,139103053660244),(468,16711868468),(469,1112492474402897972),(471,1153060609539670229),(473,67076048461901),(475,17614380569794185001388763292597895172),(476,127008492937348),(477,137454054760658),(478,563000535318700052),(479,12348555316),(480,33551454981413505637761068),(481,8486515701484524347494),(482,2576175536713696800435846708215861),(483,387322213545590788),(484,563017030140936269),(486,12885590080),(489,90719843418152),(490,68725852823612),(491,1139531663682060433),(492,16979460183),(493,15053020595190753755202),(494,1148513574035144756),(495,378347999841009668),(496,16710942784),(497,1787976885251268612),(498,68725651234869),(499,828757999954968628),(500,436884902143926289),(501,4686036006805034360880),(502,504463086280081412),(503,140754602877100),(505,563012082002927676),(507,17114800168),(508,4612190474917672091701),(509,10067525764),(512,4169459613798484156433),(513,1228946),(514,17047544023),(515,12349259816),(516,139103255052384),(519,2576175538225075449395465035399212),(520,139100570288180),(521,12953239592),(522,139103388934196),(523,1144037465083658336),(524,9002961475252634689577),(525,15167692852),(526,1121519461041176663),(527,69521499597931553116389416),(530,2555846082366163945044986089291842),(531,2039848),(532,64986773364256134277496966),(534,7231862329362822791216),(540,136352327974965),(541,76170444090428761461358645),(542,124256760733748),(545,138001058660404),(550,387356301359226901),(553,16912310364),(554,116010826104884),(557,508960088569380881),(560,134155922079877),(567,20771337592412197324946041076980236332),(575,140204712927420),(581,378313914779222020),(583,1121517267790217412),(587,981902929958592674),(588,4161183766),(590,33854018585804027250196524),(598,122060220711062),(600,4685860351023786663972),(601,123709488226454),(608,66527634661417),(609,1148557008704381135),(612,38387564205356127261220902),(615,1148554259522396280),(626,16712122420),(627,4685981960860726591535),(631,6308945939),(641,32040076255883895471611920),(659,139103657795686),(669,73753182877600502551805993),(672,32039670540121858879045636),(682,544992184458616854),(690,1153027619828400290),(695,15839297700),(698,633902378470275654318923940002),(700,69822545518633),(704,42374213577169033840686215347518963760),(708,74357129228999522687541286),(713,59927746158624),(723,1008872844031746144),(724,56630687973383),(727,572025878663061551),(729,882795696649994373),(730,2072789),(731,16980394189),(732,4169432579004164341805),(739,1639378441399271468),(743,138554371571884),(754,980482667179423296885994389537),(755,13758505095),(758,1076487318427664534),(768,139100905914530),(798,572010483352412177),(800,38387453493360987906490416),(813,4685981958661636366377),(816,1148555360443424943),(818,17181909176),(834,1576329145255452749),(842,544996034964144169),(844,47832111587335),(845,279808000370424893023302664236),(853,4612194960922965811241),(860,544992182982221832),(865,81073589989720068),(866,16711901399),(869,1153061708313116862),(870,131401304367238),(887,3763487110841554223108),(888,1751936540138848260),(889,1769950938648330244),(890,1787965337157812228),(893,1823994134176776196),(896,20771479608897131327089916211506921504),(898,136349576364152),(899,3318025),(900,5838979091),(901,572024230469156911),(902,14899970195),(903,1382790499314140938769099379110151792411951110),(905,3252501),(906,1153061705292939448),(907,3318037),(910,1117016417478754424),(913,47830500802579),(914,10625833546546344886305),(915,3318043),(916,1117016417612955768),(921,3318049),(925,3252517),(928,77380661294670157846200361),(929,1148557009576632508),(930,3468379745205874638852),(932,69827243286566),(933,1148554259388268664),(936,1783483730447679532),(938,1819512527466643500),(939,1842030525603495980),(945,1135041261684228292),(946,105561505751093),(947,57181517258799),(948,508960089911697440),(951,9150598488138068787264),(952,69827377619015),(954,15503909011),(956,3911169165218134999084),(957,3318085),(959,14905446628856040955950),(962,572019281995571222),(967,14610298737421724516418),(968,26643054691),(969,27381252195),(970,16913375373),(972,68726725247027),(976,743151116342337574),(979,138554371514540),(980,3318111),(984,4612194960923569856553),(992,200665972908036),(995,1013422079700615318),(996,1148557009174118593),(998,9298258015716728348836),(1001,9798992004),(1007,140204713124024),(1008,37783101318059662709923844),(1012,508960088569397265),(1013,113811265822856),(1018,572025877991931983),(1022,105562780344361),(1033,15053034108739421585474),(1034,9372080965826292457557),(1037,68725181653069),(1040,37480722203628425615786028),(1045,1139547059529613432),(1047,9371513496330056687701),(1055,7859195749650737307698),(1061,2150098845719558045365482201071620),(1068,2150098844208105591415719610859524),(1074,68725584339004),(1080,1117012568181407864),(1094,15503909030),(1096,4026966036),(1100,77380661402821424854696098),(1101,508966138500735024),(1109,9408979023552627589282),(1110,923334690366128264),(1115,563017030140862524),(1123,882800645727387781),(1136,468396903785209861),(1144,9335151509363719110844),(1146,1148541614467727558),(1155,463924093772251215),(1157,1071983718196191407),(1159,69827377741886),(1160,51682885672982),(1162,563009333223923780),(1163,69825297276990),(1170,113260906021007),(1171,166643082891173894),(1172,508963387104108580),(1175,563017027993190445),(1178,134705074331846),(1180,17114521810),(1181,12617670796),(1182,116558367064148),(1184,101712879157288),(1187,8302034752147771941026),(1189,122058542899342),(1191,262463237744544753136515039236),(1196,135802438254779),(1200,4464621033075656753200),(1203,139103656788055),(1204,127008023134358),(1205,135255031472338),(1207,968383332164452484),(1208,101712879058984),(1211,15101255815),(1212,69827176415297),(1213,562979093835259945),(1216,4575283464424686731308),(1218,3557064724),(1221,139103657705574),(1224,101709120962600),(1225,262470492037476332793191841836),(1226,490930293742551044),(1228,981897982156251301),(1232,468430990793498671),(1236,4685941425714160476201),(1239,13758939272),(1242,140202430939286),(1243,572019281995767849),(1244,69825498669118),(1246,9335034403677772824780),(1247,140754602959056),(1251,609136323132846051200785072150),(1253,10134519894),(1258,1228945),(1260,69827377725500),(1262,134155586904269),(1263,69823350849574),(1265,4026966052),(1268,9224322400842373619866),(1272,37480611406061045989883948),(1273,14429913224),(1276,572019281593229374),(1277,17614360195767043513140630773060124676),(1278,1148544913740849359),(1281,77078245480481431733387414),(1282,572010484829143110),(1285,140202498285778),(1286,16980336855),(1288,76473634987712128386293907),(1289,4161183782),(1291,57181517570055),(1293,77078097897519443577815218),(1295,114362363814021),(1296,869299194036617277),(1297,4169450606599229415441),(1299,21104029996757999467943174895263260718),(1300,69827377856604),(1301,69823350874150),(1304,508960090381361169),(1305,17181909238),(1307,9408979023553500029150),(1308,1148555905367113890),(1309,563017031214440493),(1311,140202632241302),(1312,572010484829167686),(1317,495453140528119846),(1321,563000536661000252),(1323,1099002567651074212),(1325,120958896709765),(1328,2576128491969815615467284274446402),(1330,122058542596243),(1331,108308070047826),(1332,4612194978517299503121),(1336,7896071221203576725568),(1337,9445881522749001416894),(1338,47834460635158),(1340,3557081110),(1344,508942496047636512),(1345,114358941237381),(1347,563000534983155732),(1355,12349145111),(1357,14765744316),(1359,17114833121),(1360,342311506039324676),(1366,562985691710398512),(1367,9445602264933327028386),(1369,572024230469492830),(1373,127008694296791),(1375,68723839246356),(1382,495453140528185385),(1386,69827377872990),(1387,140752589668571),(1388,1507461),(1393,4686035998007666155573),(1394,1035944471051493460),(1395,1035945576267300947),(1401,1148541614467629206),(1403,4169450606598088564777),(1404,9445881521099733065791),(1408,12349259785),(1411,954842291477291049),(1416,2576128482901506729126833940480006),(1420,69827377872958),(1422,123314603042287727034376258),(1428,9408852908469007302810),(1433,53332421550148),(1434,140204712845505),(1435,999903580948406407),(1444,38085074315869460290175015),(1445,468400752277233669),(1446,1153061705292939440),(1452,14899929223),(1458,38085074315869460290191404),(1459,8389484636),(1463,9408965508355497582782),(1469,88253983147315782721110020),(1472,4685941425713019625513),(1476,68725651284027),(1479,1135029716073300092),(1482,8523595835),(1492,118203875909655),(1504,1139547059999326328),(1508,122408425186410819356295234),(1510,1004420928631717972),(1519,13758505093),(1520,2550317075),(1521,113812742217864),(1538,56629211316271),(1541,140202431144134),(1542,42374132388109497791028127430919815206),(1546,140752589668559),(1547,17181712591),(1551,572025879736934494),(1559,4169450606599229276177),(1564,572019281996005438),(1567,1507463),(1568,1761464),(1571,16577495204),(1580,5838782483),(1582,1121520017173348545),(1585,68725986992195),(1587,67076786634805),(1595,140203236540623),(1599,1228933),(1604,15089914069593136472110),(1607,114362497958021),(1608,68723436593172),(1620,1153061708313141438),(1630,69823350931504),(1636,69827377741889),(1637,16711950529),(1638,69823350874134),(1647,572024230469492801),(1651,572025878663061569),(1657,1761415),(1664,138554371571901),(1665,572025879736934462),(1670,123708817047688),(1683,123155436830816),(1686,563003286044188752),(1687,314468809833471633322033012780),(1689,15089819494550180372486),(1690,563003285440069692),(1693,163426221028544491710826299398),(1695,170161456337575601869779096912309474443270),(1696,563017029805056045),(1700,563000534513369133),(1702,47834259144711),(1705,119688268305299409180672066),(1716,2576128491667288936085707345477676),(1720,46732801286149),(1726,626473226744648405331644784657),(1729,9261373532570748764310),(1731,1130538761300140182),(1732,4686036006804967399511),(1733,572025879535558743),(1734,563003285574426644),(1737,234199826416320516),(1743,1099002567651262600),(1749,495453140527947798),(1750,69825901010991),(1751,77380661434355422500454590),(1759,563003285440184340),(1761,572025878663061566),(1764,68726725238869),(1769,56629010014249),(1771,68723436593188),(1787,122604069830694),(1790,864788446912544809),(1793,68723839246372),(1794,69827377856572),(1796,139104932765880),(1802,572024229798355023),(1805,123709958094993),(1810,8523726907),(1811,508942496182009897),(1817,563012080190865453),(1819,508967238012370989),(1823,262474118076930293647676858374),(1829,982955826473932651420346269719),(1830,982955826473932659117397450790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2596307 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ec2d480db13f5 0x22c446d8469157e 0x234c447801d00c6 0xa7c13f833d10ee) (w 0x23442138103031a 0x18e20e88dd001e 0x34081c01d1161 0x10ae03188d9083b)) (q (w 0x33c05682c301f5 0x6a41d9811d07b6 0x167c33588d3111e 0x102446d85a3010a) (w 0x10ac00e88b10936 0xc02056c06311b2 0x2b420f8d27072e 0x22c423485a3010a))) (q (q (w 0x18c46c842b003a 0x1c2469f40ad8aee 0x19ac5ca833305e6 0xbb4098411d84fe) (w 0x8740f3868d03e6 0xa143ab843d02fe 0x145c15883db04fa 0x21dc1978979125e)) (q (w 0x234c40e888f02b2 0xecc05688d10ace 0x40c23487f50cd6 0x4c624d840911b6) (w 0xab4633811d0ef1 0x1fd4098837b0156 0x234c447810308d2 0x102446d80ad0cd6)))) (q (q (q (w 0xafc15440ab8936 0xb0c0c382b504fa 0x207419681ef0542 0xc3c10e80ab11ba) (w 0xa92056c21d103a 0x9fc0e0811d8076 0x2b417b8131865a 0x102446d888f10ee)) (q (w 0x29408240ad8936 0x2364164817f810a 0x40c05688d700c6 0x40e1648102815b) (w 0x18c46c81e791ae 0x876071840683df 0xc6018802f1309 0xa9604280a5152d))) (q (q (w 0xe7c00e8a751161 0x237432885670b32 0x29e2152c2a50156 0x2141528185152e) (w 0xe82152c159014a 0xc064c2889105e6 0xa94031810311b1 0x1084251410391ae)) (q (w 0x169c46c42a5894a 0x107408188d100c6 0x236a081c06311b2 0x21dc24d84091c06) (w 0xbfc08e43db8206 0x2afc016816b0e6e 0x234c44781f704fe 0x126c20488db05ee))))) (q (q (q (q (w 0x7bc1ed810310ee 0x29c21d856e823b 0x349c0ba81dc82d7 0x5ac3f88089011a) (w 0xc6416d81f5007a 0x2afc01681a109aa 0x2ac46e88d304fe 0x58c17b86ed015a)) (q (w 0x47455681ef07b6 0x126c031840911b6 0xa8201ec10310ee 0x2b60bb82c3049e) (w 0x1b1c11b823d0391 0x324056825103e6 0x115416b84430642 0x237440e81770586))) (q (q (w 0x126c20486ed0156 0xf415f810300c6 0xf603188d903ce 0x2c62031c2f10a05) (w 0x123a055c3310bbe 0x2b631d83930832 0x21ca064c18d1495 0xb740104103812e)) (q (w 0x5cc52b411d84ba 0x19fc01085eb03e6 0x1b240e786cb0c32 0x86a0b5c567002a) (w 0x5d60b9808b04e2 0x18fc2e581730ad9 0x1c403c87d282e7 0x83410981d080e3)))) (q (q (q (w 0xb0c0bb84108393 0x79e5388872839f 0xa0f7c03d1181 0x7e42dc420d869a) (w 0x12626f80488427 0xd343648669116d 0xffc4c0421b864e 0x1b3c2e885fd1c6e)) (q (w 0x142c1938329065a 0xd640fb8310846f 0x7de00689e31122 0x194c29480151155) (w 0x97629388e6847b 0x1a6a150c3a30b09 0xd9a026c04d0b7a 0x55216bc6d30cee))) (q (q (w 0x3bc36642db8586 0x29418d871485bb 0x9a41ee43218daa 0xe6c1a0836b04de) (w 0x2dba15ec015057a 0x18ac25543318ba2 0x9a41a08aae86cf 0xcfe05286db067e)) (q (w 0x195c1c9c0f10871 0x3c40d580208737 0x9fc5bd43a382ae 0x10660718a0287b7) (w 0xe1c243860f076d 0x152c2258265188e 0x17442ea86070196 0x79418882590402)))))) (q (q (q (q (q (w 0x19dc0fb8149069e 0x11340b18361064e 0x9fc44889e30092 0x126036800d118a) (w 0x260459982410919 0x1cec00383db0062 0x1da413f8c050ea2 0x162c599869a80db)) (q (w 0xe340ca804b0716 0x1c06c80db0202 0x1b41a58002832b 0xbdc0068769032a) (w 0x30143a8877f0ef6 0x83417782f504fe 0x34462827f180a 0x230446488c30092))) (q (q (w 0x44c4644049801a 0x9e4473406d91ae 0x1b42cf88d11316 0xf3a024c39b0092) (w 0xe1407b83d10676 0xa64184406d8da6 0x1b6004808500da 0x1220cac47f06c1)) (q (w 0x884057404980da 0x64c113806b1426 0x1cbc3a887030296 0x352415681010de2) (w 0x206c1fe860d0cde 0xc0c06c80cf064a 0xa9c1bb8907005e 0x11a443d80070352)))) (q (q (q (w 0x21dc2cf836109be 0x1dbc0f3814710ea 0xe6c32b804910f2 0x11c42c184a48093) (w 0xd54245825914f2 0x22444f1802d0372 0x82036ca1704fe 0x5d2067c9b50142)) (q (w 0xe5c2d941758b96 0x944067893d07a6 0x32c03682ed02ea 0x1fb404288b5002a) (w 0x19dc45988b91afa 0x1b645888bd0c7e 0x50e0a185471a91 0x285c01687450372))) (q (q (w 0x1b413f8e03157e 0x21cc45788b3116a 0x1b602488b10736 0x181430385d506b5) (w 0x3dc1cc84b704c6 0xca42ac8e1b088a 0x38c0d0849909aa 0xb429884391172)) (q (w 0x9fc7018abf180a 0x195c54f88bd05ee 0x21cc4598887116a 0x1b6036839b0092) (w 0x9fc0dc814303a5 0x50e55f8e03005a 0x1b40bac59f1171 0x1c02024c0491166))))) (q (q (q (q (w 0x2e243418453000e 0x1e414c406d89be 0x226c23786068327 0x18c415441a19b92) (w 0x6e62dd82bf0ada 0xf9c0e681990345 0x23220ccc0850586 0x7de02b898b0b3e)) (q (w 0x1240bb80150331 0x73403081a28093 0x66604289f280c3 0x1540248201814a) (w 0x29401186a90626 0xa641a1420d8092 0x8044c580fb187e 0x1240528085041a))) (q (q (w 0x278c1a08a20841b 0x230212cc1d102c6 0xa82184c8d10626 0x1f843048aa10baa) (w 0x219434986910b7a 0xdaa150c4df1a6a 0x24015431184ea 0x6e617681b8864b)) (q (w 0x1fe13a807f04b1 0x160219dc3210091 0xb4c4ac869b09b2 0x7cc30285bf0b7a) (w 0x30bc1a08a39060e 0x91c137826908a2 0x29403f82590fda 0x22f44438015010a)))) (q (q (q (w 0x8c459859f0676 0x834458820d0092 0x12400a833e80ff 0x12602482bd00fe) (w 0xa8a03fc5370041 0xec404282d1072e 0x1182106c88d033a 0x28443e9825982f2)) (q (w 0x5cc01081f308f2 0x6742b385b70c7e 0x820cdc88d0336 0x2146058225135e) (w 0xce2151c0490762 0x16412886330c02 0x7ac0108a0b0a6e 0xd8433b81730b6e))) (q (q (w 0x542b3827918ee 0xaf615181ef0092 0xb4606c80db1329 0x89c0a585e5015d) (w 0x1da422583fd00d6 0x1cbc38182f30eaa 0x1bc469d86fb1542 0xc41bb80d90202)) (q (w 0x9fc15684871a92 0x137c234887b10de 0x21dc0a388751106 0x1ae15182bd10fe) (w 0x42423d80510705 0x2aec1d881c515e6 0xe142db828280a3 0xe3c5948282815f))))))) (q (q (q (q (q (q (w 0x1f4c2b780d1019a 0x17414c831901fa 0x9fc042829502c6 0x31dc057836105ee) (w 0x12403580510ace 0x31fc3e940cd802a 0x31dc298805d0e1a 0x34602483b50ace)) (q (w 0x166406882991395 0x2bc04280090ca2 0x54028856718ee 0x332057c04900d6) (w 0x1dbc02480af033a 0x5432b806b00a2 0xc841b0406b8092 0x1c2057c2a300d6))) (q (q (w 0x33607f810501d6 0x364377811b01f5 0xa9c1bb82ab0062 0x8c02a84691a9a) (w 0x2940f784df010a 0x1aa415180af04fe 0x15603580490aee 0x159c4fe834102d5)) (q (w 0xc9432886db0a52 0x156024806b00aa 0x19442b38c770335 0xe1c48a406b802a) (w 0xafc2b685710b76 0x2f2057c56702ee 0x122068c08b04e2 0x6743e9406b80d6)))) (q (q (q (w 0x223415f84610213 0x164191889902de 0x1ac3768b8f0237 0x194400a86a90cae) (w 0x2ba035c0550092 0x14f408d414b89be 0x195c03586830dda 0x1540248651002a)) (q (w 0xf742f5826480d7 0x159c0b985b704a2 0x2641b086770ca2 0x1ac02a8049002a) (w 0x7bc02a80490296 0x1ae02a815900d6 0x46e00a804900a2 0x87c2ba85c90385))) (q (q (w 0x1b4c16384c3026e 0x1540248651002a 0x82035c06b0012 0x1354092811118ee) (w 0x1e542068d01015e 0x5dc15f856d0ae2 0xd8402a80490ace 0xf0202ac11b00d6)) (q (w 0x154402d83290b26 0x11443f48a230802 0xf5a035c14904c6 0x71a08dc01500b2) (w 0x23406880bd04d6 0x46c29b802108be 0xb8c0428015074e 0x180a068c04900aa))))) (q (q (q (q (w 0x322428882571026 0x15442a9832905ea 0x11443f4803306b2 0x3443f6814904c6) (w 0x22d402485770d52 0xa8c45788b9110e 0x34602a88731162 0x22bc068814306c1)) (q (w 0x22c445a88730546 0x34654f817f00aa 0x21407e82991279 0x33202ac05501a2) (w 0xe6a02ac0550586 0x1c1c03440d18692 0x10c31f81ed1afa 0x24a435c816502ce))) (q (q (w 0x3444c58dd306ba 0x19dc260825f0b4a 0xc9c20c406980aa 0x374c1ae86530a7a) (w 0x1a447188c90237 0x1a602b867700aa 0x1a4468811b0811 0x1b22034c0550cee)) (q (w 0xc9c071839f1b06 0x194c6e9835d0e82 0x1ec410d8a808237 0x14f408d88e705ee) (w 0x195c03486ed0ca6 0x49602a85a50692 0x3a46028b890099 0x137c17b897b10ca)))) (q (q (q (w 0xb2409283611186 0x1304003827f0b4a 0xfe2026c06900aa 0x13447e812585ee) (w 0x2c0435c404d80d2 0x235c1ae825f01c6 0xd240d2804d11a2 0x21d2026c0550cae)) (q (w 0x15c1cd80698312 0x1a459a8055009a 0x4de02a804d00ae 0x12b4315839f06dd) (w 0x14f40a5c653095e 0x1542d2835d01c6 0x3c46c38a0282d7 0x5be29e83410ca6))) (q (q (w 0x5ae026816b10f2 0x26146df81670495 0x2d920b9c18d000e 0xf1c150804b1342) (w 0x25ec164817301b6 0x57c1ae8dd304fe 0x230c46285a509be 0x1aa4164816b06c2)) (q (w 0x8e409b804d00aa 0x5bc1844137809a 0x13409b88d710ee 0x8cc36d811c809b) (w 0x4de071814a823b 0x694620416b86ba 0x13402a8657023a 0x389c2dd8290823b)))))) (q (q (q (q (q (w 0x29cc2e883270bfe 0x5ce369825f146e 0x216455f82ed0329 0x10c014816513f6) (w 0xd7460286b91252 0x21d412f827f031a 0xf0c464888b118a 0x134004811d064a)) (q (w 0xec40fe404d80aa 0x2d9412681b0823b 0x47402641959692 0x67608088588337) (w 0x22da0e2c21316c9 0x1d420e3c2f30cde 0x1c0af86f507ca 0x8ce1a48392844f))) (q (q (w 0x82125c02714f1 0x27a40f9425785ca 0x841b18a0b04a2 0x180417182e503d6) (w 0x7940c4801500b2 0x1a42d2863f1afa 0x16633b88c100aa 0x16429f853704ad)) (q (w 0x19dc2b3863f01a6 0xb240cd804d0ca2 0x934013405980aa 0x284c53c81df078e) (w 0x9fc6b8897b129e 0x137c0af8279038e 0x222c354805906c2 0xb240cd88c1118a)))) (q (q (q (w 0x87a013c0550b4a 0x5cc0e1863f0b92 0x21d403982c90b4a 0x130c02a82c9064a) (w 0x92c0ce40598ca2 0xca4196894f0ea2 0x36406d86ab0382 0x1641b082f71122)) (q (w 0x231444585a5009a 0x9c192887504be 0x9e02a819b0592 0x26446b82790471) (w 0x66c01388c90012 0x11ec1248382804f 0x24e45ac81ab0c5e 0x5429e80f102ae))) (q (q (w 0xcc2026c027018a 0x63415d8dab064e 0x171c3e08b3280b3 0x17fc22382051042) (w 0x1dc00b406992c2 0x1ce02981a0802f 0x24a435c85d70052 0x1694719825f0192)) (q (w 0x1dc4ea87f280ef 0x2e245b38c6301e2 0x194c10d814909be 0x195c1a486ed00da) (w 0x154013804d0d06 0x364c5f0406d8a7a 0x17e43cc40c7818e 0x11c6d582b90d72))))) (q (q (q (q (w 0x36fc47080c70096 0x1bb40c687410b12 0x9c32b815910f2 0x1a0c02a85a50ca6) (w 0x14f4036804d09be 0xbc40394047823a 0x1694540803305f2 0xbc403b404b84be)) (q (w 0x136c120406d9c4e 0xfbc02981f5181a 0xc9c1a68329065a 0x1ae4014804b00da) (w 0x1bb412f818d1252 0x194c32b815910ee 0x1694469888f0d06 0x1de025892880e7))) (q (q (w 0x154013807311a1 0x14f418f8047009a 0xe7c31588f4808f 0x38c294855500b2) (w 0xe8a026c5290296 0x11e023852904a6 0x1ce15f824f0459 0x1662d1813700b1)) (q (w 0xd9a063c6770a7a 0x194c3a08059073e 0x31c376853d0b46 0x11c08e88e30cae) (w 0x166023802300aa 0x31e47185a30099 0xa6c11282530041 0x1642948055018e)))) (q (q (q (w 0x38c0674047808e 0x9f415a82b9064e 0x1d0c6be82a90fde 0x16633b82c705c2) (w 0xd3419680530d25 0x137c025806d1712 0x24a412f86b90052 0x58c0c680588097)) (q (w 0xb2446085a51252 0x222c013804b06c2 0xb2402388c1118a 0x9c461805f00aa) (w 0x12e02a82c9008e 0x7ac02cca9b0041 0x1d0c6be87ef05c6 0x12c33b82c705c2))) (q (q (w 0xb2446085a5004e 0x2752063c04700aa 0xb242b3841b1396 0xd8426f8a310fde) (w 0x23040258027018e 0x12e02a82c9008e 0x1f4c063c28b00e5 0x16642f583b507ba)) (q (w 0x159c20d86510b2a 0x9c025805e8193 0x12e02380550592 0x24a435c802900ed) (w 0x11b430a407784be 0x14ec06440d3850e 0xafc03b88c30ace 0xbe417881a10b76)))))))) (q (q (q (q (q (q (q (w 0x222c00a803306b2 0xc9443a825f118a 0xd8402a85a50592 0x11c013804b05ae) (w 0x206c01c820e8067 0x14c4328af71136 0xa4194832d069a 0x97c49486b900da)) (q (w 0x272c4da40398b4a 0x159c63b841b0506 0x389c193853104a6 0x154164832510ea) (w 0xe3c50d899880a7 0x3542b6856b053a 0x17409481230f2a 0xafc0aa856718ee))) (q (q (w 0x14c176865105ae 0xd8401980391186 0x2314445802705ae 0x12c19288750a86) (w 0xce02a80470592 0x144415282c10ef9 0xbc1f883030716 0x121c1c383770ec6)) (q (w 0x238c15f85670352 0x15c46b85a309be 0x24006809908d2 0x11c01988eb1192) (w 0x22ca013c055004e 0x2d43f6402f80a2 0x15445c85a51afa 0x3441a888bd0cee)))) (q (q (q (w 0x1852019c0271162 0x37c33487930186 0x2d2c38b86c90eae 0x7b41938329065a) (w 0x1aac3d88abf0236 0xe612f865304fe 0xe4023c3230805 0x2f342d288b501e2)) (q (w 0x15401388b90d52 0xd2401986830dda 0x2cd443940338cae 0x86201cc0270066) (w 0x22cc1d883b9126a 0x5643548bcd02d6 0x169401c803310e6 0xce02a80271172))) (q (q (w 0x169400a804d005d 0x15401388b90066 0x154430b8236805f 0x11446be83e91462) (w 0xce33b85a50292 0xcc3f680810209 0x22e432b8349034a 0x9c45e80551162)) (q (w 0x36bc10187c88067 0x18142dd85d10682 0x1fb45838451185e 0x15445888b90b4a) (w 0x95201cc6d5004e 0xc6c5a6826d12b2 0x772025c3410daa 0xe2026c0a100fe))))) (q (q (q (q (w 0x22f401988730096 0xcaa019c027002a 0x4c4194851106ba 0xb43a283df06aa) (w 0x2afc70182f70f62 0x9fc4bd86990b4a 0x19c24588908073 0xd7435c81c501ca)) (q (w 0x9fc34c85a51ba6 0x6c41aa83008097 0x16540c28c5914f2 0x12c45986510ace) (w 0x9fc34c88b50d52 0x169430285d10022 0xbc45780551172 0x1fb45838451004e))) (q (q (w 0x22bc45880330072 0x22d444388b9005e 0xc02008c055004e 0x12e13f86990916) (w 0x3940d881670d85 0x1a641ae818d0d72 0x11c44e3405184fe 0x12c2b380e509de)) (q (w 0x14e13f88b502ce 0x2d2c5a48709129d 0x26144f18dd70362 0x6d2036c27f12f6) (w 0x14c0c38c590d86 0x22cc328806d02ce 0x221c45a86a900a2 0x9fc34c88b90b4a)))) (q (q (q (w 0x9c01788af00aa 0x375c0b3804a80a3 0x374c1ae81df01ca 0x1262025c27f12f6) (w 0x14c4f18b650276 0x93402588b30ca2 0x9fc4bd86a900a2 0xcc01c8011014e)) (q (w 0x22e401788af1162 0x9c02a88b5110e 0x1ae462c89268023 0x97c0c68a171252) (w 0xe9c02c40338b4a 0x1d0c01988b305c6 0x19dc6be87ed05c2 0x22c445788bd06a2))) (q (q (w 0xbc008815910e6 0x15401388b90b4a 0x52422881148073 0x1ae40198c590052) (w 0x97c0c68a171252 0x1d43e940298b4a 0xc3c0ae893b0816 0x179c05e80b9046a)) (q (w 0x2a019c081011a 0x37f2005c5370222 0x2e40198235040e 0x84046845f017a) (w 0x1fb404082e30016 0xe401488b300d6 0x22d400a815910e6 0x15445c85a5110e)))))) (q (q (q (q (q (w 0xbc01388b1115e 0x22f454f80118022 0x16c0434029804e 0x1ea4277868507aa) (w 0x4c419481ed0742 0x169417b87b11c06 0x181422289be8073 0x1b6c1a08ca90ba2)) (q (w 0x9fc4bd803910e6 0x169444388b50d52 0x22bc00880290a86 0x15401388b9005e) (w 0x69c09d8a788073 0x91c5a682ed13c6 0x97c43986db160e 0x9c02a88b90072))) (q (q (w 0x13c0d840398022 0x12e15982af036a 0x942cc893d0f8d 0x22cc328816d0ace) (w 0xbfc39b8185031a 0x1460ac8873116a 0x6d402280670df5 0x16940f6805118b2)) (q (w 0x97c29888b504a6 0x22bc01c815910e6 0x15444388b9005e 0x128a022c011004e) (w 0x2bdc44d8693084a 0x28ec2df860b0cda 0x1c8a028c25f05f2 0x1bec07084ef0216)))) (q (q (q (w 0x6c40db818b00ce 0x7b402287110e4e 0xca4025805105fe 0x221c2a185a5116a) (w 0x564439825f0d52 0xbc45780110052 0x9c01c80551172 0x12e01283fa808b)) (q (w 0x253c029c1510369 0x22d40a0810d0096 0xc1202cc5a5110e 0x164071893d004a) (w 0x38cc1a9870905e2 0x97c29888b5008a 0x44014815910e6 0x15445c802f115e))) (q (q (w 0x12a022c0270072 0x221c45a894f018e 0x14c0ac887305e2 0x564439825f0b4a) (w 0x12c096893c8097 0x94471983530e12 0x97c00a8045064e 0xa401c815910e6)) (q (w 0x15445c802f115e 0xacc7254045804e 0x24f459b87d28097 0x296c04e805c80a7) (w 0x8ac17680531506 0x53400f800b1502 0x21cc2a188b9002a 0x1cac3f6853102b2))))) (q (q (q (q (w 0x4402a88b505fe 0x5644398327008a 0x1e3a00fc0270072 0x226c349804b07ea) (w 0x16fc028866d15ee 0x22d400f82f91476 0x21cc12f85430b4a 0x44014803902b2)) (q (w 0x221c45c802f115e 0x7e3548055004e 0x5340c38e4d0e5d 0x38cc1ab835300c6) (w 0x21cc12f8045003e 0x169444388b502b2 0x22bc00880290a86 0x15401388b9005e))) (q (q (w 0xfb407440118072 0x58c154401f9a92 0xa613f897a804f 0xad40d8827d004d) (w 0x4343e94027831a 0x284c1108b64805f 0x116099811e8073 0x12e03c817903a1)) (q (w 0x2242028c01d0021 0x1bca029c98504b6 0x113438d848d0062 0x9fc003803b047e) (w 0xb544f8403182be 0x1662a082b080ab 0xcbc0e0803b1095 0x94404f405b8af2)))) (q (q (q (w 0x18e00a80890116 0x19e2e488f10b6d 0x5424b8be30041 0x78c362894680d7) (w 0xeea036c0150a56 0x1d623c81690c42 0x1de43b84df1105 0x21ca03fc2cb0cc9)) (q (w 0x137c459408780ee 0x205445f408b91ce 0x2862ed830a813b 0x29e45f8ae515a9) (w 0xe5c1e880350859 0xd42228604806b 0xbcc17d8750806b 0x2f61ba8020816b))) (q (q (w 0x30e259807510e1 0x12c2b7837f0b9d 0x31e00a81f28097 0x1592068c0150749) (w 0x5451c40d5802a 0x3a600a830e81c3 0x9b2085c015060d 0x541ee4115802a)) (q (w 0x47600a82508237 0x251a037c01500dd 0x5403e4129802a 0x4c600a828c80fb) (w 0x57201bc015006d 0x544b74133802a 0x27e00a809e826f 0x322096c0150259))))))) (q (q (q (q (q (q (w 0x5401940c9802a 0x2e00a800a8067 0xdb200ac39f03c5 0x25040cc40d181a2) (w 0xbf438681368277 0x24045e0815b0a16 0x4ec0ab80f118fe 0x2b5419b8bc8826f)) (q (w 0x52e2d085d308a2 0x1d540a589d50ff1 0xccc19a813712f6 0x9fc09d80f11ba6) (w 0x23ec48188ef1146 0x21407880fc826f 0x23644818137042a 0x4dc0b78880826f))) (q (q (w 0x30a09bc23311ca 0x4dc078852b04a6 0xec40fe84050187 0x9bc06840c38186) (w 0x7a412e40d181aa 0xcda09bc00f11d2 0x4ee2878bc9163a 0xd43fe8463143d)) (q (w 0x161a01ac5a1072e 0x174c2d085b70ac6 0x25ac31781ca8297 0xe3c0a586e9006a) (w 0x6340ab86c50042 0x22142e9864f1466 0x9841f08239067a 0x1bc1c78d9e806b)))) (q (q (q (w 0x24e41d1862f08f6 0x47c265806a8297 0x1f4c0448bdf14b6 0x2044ea80ed01e6) (w 0xd431c814a80d7 0x1ac31e87f2806b 0x4dc4688cbd05da 0x3c47188e904be)) (q (w 0x15ba035c261006a 0x841c785c9037a 0x150c37481570d8a 0x3b619e864f1466) (w 0x6c090821511b9 0x85447f40ed81da 0x1b437440ed81da 0x28cc0768683067a))) (q (q (w 0xd4130806b0c9e 0xd606186390296 0x15842ad89dd0e51 0x240400e882a80d7) (w 0xf2a061c03500db 0x9a408540ed875a 0x34637280d501a2 0x2a1c06d83031a69)) (q (w 0xfcc288850d09be 0xd446588fb11de 0x232c175891109be 0x77206ac0c3006a) (w 0x2a82079c27306d2 0x2a1c06d82a704ce 0x39400e88bb09be 0xd446580d501ce))))) (q (q (q (q (w 0x84c4f840d58186 0x1b3c16e894a81cb 0x2cc03e40e7947e 0x1f61a0836b0262) (w 0x384063895901cd 0xdac13a826904de 0x22041a082ed1282 0x374c0c78b648167)) (q (w 0x240c05982fb11de 0x142c01a88cb0a26 0x1b32059c45101aa 0x24942ca8599076a) (w 0x31e328856718ee 0x31c0a280e30145 0x23bc3fc80b311ca 0x9fc17d88810682))) (q (q (w 0xd446585131206 0x22b2059c0d50a16 0xd04067806301e6 0x43c08a40638102) (w 0x5c0448b4d023e 0x5e03e80630e0a 0x144c481806d0166 0x220401a88cb0a16)) (q (w 0x18e47d80d505da 0x16bc3a8838105d5 0x232c47788a31206 0xbec1798063006a) (w 0x22ea036c0d50186 0x30c031801d1a5a 0x2e2031c8fb08a2 0x1d2c046845f008a)))) (q (q (q (w 0x18c3fc8081002e 0x354176888100da 0x7408988ba802f 0x5e00b80351196) (w 0x36c17b801f14a5 0x1c1200fc4df077a 0x1164a084070712 0x5c46c82111175)) (q (w 0x1b6382843880c7 0x18c02b83490326 0x11601a88cb008a 0xe5c0bc8d0d0095) (w 0x4141b281228097 0x1c3407b81d50222 0x2992031c55b0ab2 0x1f607f840306be))) (q (q (w 0x323c1cf83ad0181 0x1f4075870503aa 0x18c02e8c1708ae 0x236447d8903008a) (w 0x2b640364063802e 0x114031806d834a 0x43430e80d680c7 0x1ec0ea87050306)) (q (w 0x1ee022856707a2 0xe3c03d815b11c9 0x5c46c845d008a 0x240c031850b0e52) (w 0x18e00b88d911f6 0x18c267806d0089 0x30e200bc01711b2 0x11609a84c90566)))))) (q (q (q (q (q (w 0x2212031c33d10f5 0xcf4441406d867a 0x208412684e680f7 0x22619e887280fb) (w 0x21d2046c33d10fd 0x2ce00b80351996 0xeba05cc6df00fd 0x1ea060c5050dbe)) (q (w 0x382203fc07f0dbe 0x5c03f88831282 0x22f405c887280ff 0x5c0fd809900fe) (w 0xdcc056407f806a 0x5c060807a815b 0x1fc056801680f7 0x22403d88830a0a))) (q (q (w 0xd400b81fb0132 0x1fe22c802080f7 0x22f466687df0321 0xb3c01a81fb0132) (w 0x5c167821d002e 0x8540ff8190815b 0x22f44c58637015a 0x7ec04c800f003a)) (q (w 0x1ee03d8035002e 0x19ac2718d691565 0x36b417982fb0912 0x1b2056c4691122) (w 0x41f08d8907ee 0x2e600b807b006a 0x3062a687250a9d 0x3642de8aa1054d)))) (q (q (q (w 0x2d434940c381b6 0x1c2868b1d031e 0x404061872f0182 0x18c00385a91a66) (w 0xddc1f084df08d2 0x7bc00080890172 0x7403d8017006a 0x101c56c893c8113)) (q (w 0x4fc4ea40b9859e 0x2e417b845b0fda 0x7400b800f1166 0x9e403d40b980f6) (w 0x22401a81ef0172 0x22e409282390113 0x7403d808911ae 0x317428580a68113))) (q (q (w 0x305c02e40a7801e 0x21cc37182c5014e 0x22400e807b002e 0x29e059808880bb) (w 0x1bd46a980b513b1 0x36b423485a90512 0x2b406c80db0cd6 0x18c00382c500da)) (q (w 0x5c02e80a707c2 0x22fa02ec08900f6 0x109c00b4063858a 0x59c06c81da80db) (w 0x9fc4bd8295157e 0x7a403182c511ee 0x17417b806d0002 0x7403d8017006a))))) (q (q (q (q (w 0x7a421340018112 0x5c03d8001011a 0xd416288fe806b 0x600b80890002) (w 0x307a00bc03b1c7d 0x145435840358276 0x262c473405d8bb2 0x1b604b887480c7)) (q (w 0x22f203dc07d1325 0x1b4466407d8206 0x22602888e880db 0x2342046c0511209) (w 0x362c46940a784ba 0x14444240ad8b5a 0x2d602888dc8167 0x374c35c876703bd))) (q (q (w 0xcbc22640b98002 0xbd41668cbc8183 0x375c1b882b68187 0xd52063c27f0666) (w 0x2afc4f1803b0182 0x30617b832f199a 0x22c2036c06d1181 0x5c51540cf80fa)) (q (w 0x14447f4017865e 0x1fe22f807e81ab 0x934049844b00d1 0x1562e985a300aa) (w 0x642034c0b71189 0x16d403e40938022 0x2de204806d0012 0xd206bc011117d)))) (q (q (q (w 0x350201ac0010b3e 0x4c04140bb8176 0x1d603a81288107 0xb7a015c02b10e9) (w 0x264070c00d08d2 0x3ae5d48acc81cf 0x1b0a079c15b06ba 0xda07bc1b70316)) (q (w 0x1c407e4037814a 0x10e2009c0f10026 0x432b8ccd01c6 0x22406080a6820b) (w 0x191401b410b8002 0xde00088750056 0x233a087c3490209 0x401b810f00a2))) (q (q (w 0x21e2009c013006f 0xdc009810b0402 0x7bc10688d08027 0xd1c20940138026) (w 0x90c0384037814a 0xe5407f407181fa 0x2c4111836081fb 0x4445f8007065e)) (q (w 0xf40008009003a 0xda07fc0130936 0xde05280850096 0x7407f81030ede) (w 0xf4004849b0cae 0x1c2025c0010026 0x9fc41f839d072a 0xf0c03182f70c8a))))))))) (q (q (q (q (q (q (q (w 0xf424d80010096 0x5fc43c40138026 0x50c009c04b0026 0xa5401681d2807b) (w 0xdb2016c27f052e 0xb419382ed0dca 0x1aa42a18657121e 0xb605280010a26)) (q (w 0x4445f801f1109 0xc5200fc00104fe 0x21d423481a90766 0x7c335815310e6) (w 0x65a00fc765000e 0x1bba025c0010022 0xddc0af82ad01b6 0x21c43a84691482))) (q (q (w 0x19ac0a9805d10e6 0x1c341801f0096 0x8a4320401f8a86 0xa0400c8017048e) (w 0x12c4226803102c6 0x277c0958185115e 0x51c0c8832f0186 0x21400f836100d2)) (q (w 0x7400885770026 0x5fc106800104fe 0x3c40ab80bc8027 0x21e446f803c802f) (w 0x298200cc01311ce 0x276448785ab07fe 0xcbc17b80071c0a 0x4bc3938106803f)))) (q (q (q (w 0x2e540b08e15081e 0x1c00c837b09de 0x144c33586b51b16 0x23a418988fe8033) (w 0x4c00e8049117e 0x54c43c403d8002 0x39c00c404b800e 0x144c3b283c90096)) (q (w 0x19ac34180010026 0x7c3b74019807a 0x195c00c81ef0012 0x66000803d003a) (w 0x22e461c849f04ed 0x5d40a3832f199a 0x641b080630132 0xf400e80010026))) (q (q (w 0x121c1688a288033 0x2b9c0458d8d055a 0xf400e80131166 0x384016401f8d06) (w 0x7c28980010d06 0x7ba00fc03d0032 0x64341801f006e 0x22e42cf8044803f)) (q (w 0x18c04c80cf0a26 0xf400c8349003e 0x6600e80130002 0x19ac00383790d21) (w 0x231419782f715c6 0x40098049119e 0x7e00c801d115e 0xac43a80a501a1))))) (q (q (q (q (w 0x643418657003e 0x4009801d0092 0x231400188ae803f 0xcbc461827f045e) (w 0x740248019119e 0x38da001c0010026 0xc441c681e508a2 0x113407d832701c6)) (q (w 0x14c18d80d901b6 0x1b446288af000e 0x21413f822f014a 0x51c46485d31c4a) (w 0x233c461801f06c2 0x6400180130092 0x4c0fb8001003a 0x6400f8361115e))) (q (q (w 0x2001c001003a 0x6600180138736 0xa00fc52b00e9 0x3cc001c0190402) (w 0x19c01040198ba6 0x4c18d8a0d03d6 0x3d2016c63f02ae 0x100c193810d0852)) (q (w 0xc417689d519e6 0xb4473808b13b2 0x64468801d1166 0x4078849b0cae) (w 0x65200cc0130046 0xf9415080b9009e 0x274046815f0176 0x22fc0118d71005a)))) (q (q (q (w 0x23a46e9827f003a 0xd2400c88f711ba 0x402880030026 0x25a403789ae8033) (w 0x5c1d8877501e2 0x78a00bc0190caa 0x5e0788017003e 0x400185a50045)) (q (w 0x2612009c0170026 0x13bc1d089e30e1e 0x1a434c8513172a 0xc2bc827f0026) (w 0x660638c90802f 0x6fc25387710789 0xc0437a88e10566 0x2b400c84ef0ea2))) (q (q (w 0x1c2bc8dc30a26 0x9fc34c85430052 0x4c464401f8006 0x12742118a048047) (w 0xcbc5ca86b7122e 0x5c28980c3042a 0x6442bc8023001a 0x7bc008800306c2)) (q (w 0xb60008013003a 0x10c0d98293029d 0x57c4a7822714f2 0x71c6b8857913b2) (w 0x231445788cf09be 0xb40148011000e 0xc009801d03de 0x7c45f40378002)))))) (q (q (q (q (q (w 0x7bc0168037001a 0x4009801d0022 0x262c0588022805b 0xc1b080b7042a) (w 0x44016820b0a86 0x8e0098001003a 0xb410580c10055 0x4c000801d0022)) (q (w 0x3445c40238046 0x36000801d0046 0xc417784dd00f5 0xcbc0e089b913f2) (w 0x3400180070186 0x233c45788c503de 0x4c000801d0022 0x114407b81b08047))) (q (q (w 0x96c4f880e503f2 0x7c2016c00d0006 0x1f4c599810d163a 0x11843ab8041070e) (w 0x58c0b28b110ae2 0x3642b3802d13c6 0x2e540ad80531316 0x23140f7800d000e)) (q (w 0x233c2bc88af1ae2 0x18fc00080030022 0xd8401181470636 0xb201bc01d0026) (w 0x23140f7805301b2 0x233c2bc88af1ae2 0xc009801d0022 0x162016c0230002)))) (q (q (q (w 0x15401d803109ba 0xb40eb83330ce6 0x2314006827f000e 0x8c00188af1ae2) (w 0x233c01b850f0a2a 0x7bc000801d0022 0xb643b4402d8026 0x1d5c6978733163a)) (q (w 0x59419986af0eaa 0xb444889e3089a 0x1c01b85150a1e 0x22bc46281ef001a) (w 0xc00888cf0af2 0x400e80130046 0x16f40dd8c668047 0x1d5c51480350f26))) (q (q (w 0x19ac26f81c70eaa 0x233c2bc80230052 0xc00388c5115e 0x740f7800d0022) (w 0x2612011c0010026 0xe8412f805b1696 0x7c5ca84ef002e 0x22fc45a85790a26)) (q (w 0x1c0f780230592 0x4c00e80110006 0x1ea00bc00d0002 0x19c4173844f0892) (w 0x18fc069814d0cd2 0x4044c28b110f26 0x1dfc27f87510e66 0x7041ab82ef1912))))) (q (q (q (q (w 0xcbc12f83610316 0x30406182151456 0x1c462802b115e 0x82c2bc8543001a) (w 0x4c00e8011002e 0x41200fc0010006 0x150c1b080cf012e 0x400980110416)) (q (w 0x7641ae87908047 0x59c002802d87c6 0x1d4413f8003000e 0x24f44ea8b06800b) (w 0x3416480251696 0x740008003003e 0x9401680de804b 0x19ac0038005130a))) (q (q (w 0xa400c87510e26 0x7c16488b50046 0x5c1058579001a 0xc009801d0022) (w 0x169446440058002 0x40018013000a 0x142d283d9001b 0x4c00e83610006)) (q (w 0x1a6411340178002 0x9fc1bd8d710b5e 0x230c47488df0116 0x1a0c00285a31166) (w 0x400e80110006 0x7a411c40198026 0xc00285a5003f 0x3b2011c0170002)))) (q (q (q (w 0xc340a28021086a 0x6bc2a680650a16 0xe41f8881b064e 0x2a8414980e31426) (w 0x1a6405182e9070e 0xddc05d815f04fe 0x9e41fc8d71054e 0x8c45f809d11ee)) (q (w 0x142d28019001a 0x400e80110006 0x82a006c0170d06 0x5c00681ef003e) (w 0xc00285a50026 0x6000801d0022 0x416d4003839e 0x3618e856c800b))) (q (q (w 0xb0a009c1b91451 0x1e40d140178002 0x37dc12240198fa6 0x11a00fc32f031a) (w 0x2fa011c00101e2 0x137c5148b191712 0x17b44858dfc804b 0x10544de87eb075a)) (q (w 0x941b083910196 0x230c2b3841b1396 0x26e404082ed004e 0xd5c0a487ef197a) (w 0x233c2d2825f065e 0xafc01188af1192 0x443758005000e 0x42a18349003a))))))) (q (q (q (q (q (q (w 0x9401188ca804b 0x21c00988b68047 0x19ac2a1801d10e6 0x56405940138002) (w 0x402f40258002 0x44c88c40804f 0x56c07587848053 0x4420288790ba6)) (q (w 0x56443f85a5003a 0x9c01280290002 0x56444040258046 0x40118025004f) (w 0x26a409589668047 0x10441b04025865e 0xb0c0bb849b003a 0x23a2014cce70002))) (q (q (w 0x20bc0628313015e 0xa404988bf11fe 0x400e80110936 0xf642d280248053) (w 0x126c00e8ce706c2 0x22fc16488fe804b 0x440118029004a 0x9640844025803a)) (q (w 0x32014c001057e 0x74415f82090392 0x132006c00102ee 0x3408e827b02f6) (w 0xa400c806101de 0x2140e881cd0462 0x40bb82bf051e 0x22ec08c890312e2)))) (q (q (q (w 0x7424d882b0dda 0x3600085430692 0x11443f48af90c09 0x1422014c62d0c4e) (w 0x2c099807f0066 0x3a415480290ff2 0x42a1801d057e 0x1c143a5809e8053)) (q (w 0x26c03f8a830066 0xd1453487f90016 0x20ac0de802903c2 0x22ec04c825f0936) (w 0x1e9a005c001003a 0xa42b6857103c2 0xd2437688fb057e 0x6143d080010a86))) (q (q (w 0x2c47285670192 0x7424d882b0dda 0x23ec12f85430692 0x44410b400b8002) (w 0x15c420680a90b9e 0xa600082bf0ada 0x8ec0cf802f0279 0xa40be811b023a)) (q (w 0x32463b841b0e0a 0x2c2d088e50ace 0x7447d849b1056 0x464481800d0002) (w 0x8c00e80251176 0x51c0bb80128017 0x26400888850936 0x400e815910e6))))) (q (q (q (q (w 0x21e41c38138801b 0x342d184871452 0x4444281e7057e 0x21cc03b809908d2) (w 0x126c0ac81470a86 0x2c0118001003a 0x2e000800b004e 0x106c000829f01f9)) (q (w 0x400584e50c46 0x3600083a88017 0x7ea009c001053d 0x7445c40238132) (w 0x9e00082a8804b 0xafa014c0010515 0x40c0402d8002 0xc600084e4805f))) (q (q (w 0x46a019c0010755 0x41df40358002 0xe60008414806f 0x25201dc0010835) (w 0x4062403d8002 0x10e00081ac8083 0x562022c00102ed 0x414740478002)) (q (w 0x12e000812c8093 0x62000c00100e5 0xb400b804912ee 0xc0204019808a) (w 0x13600f88d88093 0x21fc00f812111f5 0x12446b88c9012e 0x9404c80410016)))) (q (q (q (w 0x23fc16288fa803f 0x2c00f88d701aa 0x236402680b4803f 0x360238877001a) (w 0x372024c11d0281 0x1dc44978613050a 0x2e0419789df0156 0x1362d1866b031a)) (q (w 0x188c01987cd188d 0x5c022802d0062 0x23ec00480048063 0x7c34180250062) (w 0x23fa002c00b11ae 0x23ac00e8011009a 0x3f2018c04710fe 0x116009803395b2))) (q (q (w 0x7c002803111f6 0x235a002c025000e 0x20c464401f8016 0x3c47d80110012) (w 0x94002801f11c6 0x34040134005803a 0xe5c01d856f0c62 0x14ac0218253005e)) (q (w 0x2c0068416801f 0xe02080030d52 0x340c58c817111a1 0x11c43b832f0006) (w 0x2c0f7800b000a 0x1aa404180190007 0x2b9408b400d8006 0x196c05340199166)))))) (q (q (q (q (q (w 0x3400285a50016 0x174c00a8694803f 0x10404b801f10f2 0x5600680050006) (w 0x1400589b7014d 0x6c480400d801a 0x25c09088808037 0x2c00a800d0036)) (q (w 0x1aa4041400d8006 0x1c2a006c00d0006 0x5619781870e92 0x34341802d001d) (w 0x11c1e6400d8006 0x5e00b80cc801f 0x6e1b080231055 0xb9401c803b0079))) (q (q (w 0x1f400c8567003f 0x3400b800306c2 0x2b5c1414019803a 0x289c2858c1507e2) (w 0xcbc7138cc90dce 0x1a0c00780150692 0x7445a88af0032 0xc3548005000e)) (q (w 0x3e32b8017001a 0x159c00e801f06c1 0x5c2d2865b1186 0x24002801d0056) (w 0x660068003001e 0xd6c2b5846b14cd 0xbc4050868d0b76 0x19ac58c83eb1c66)))) (q (q (q (w 0x389c46185670032 0xcbc12f865b002a 0x3c00488c50056 0x1c00e802d0b4a) (w 0x5c0068003000a 0x3e18b807c800f 0x19ac66f8ccb10e5 0x6342e985a1001e)) (q (w 0x3e00e88bb0122 0xb460b871d00d5 0x1aa437388e50ace 0x19ac66f83490d06) (w 0x1c007801d0036 0x14001800d002e 0x11c3b74007808a 0x1c001800d003a))) (q (q (w 0xc00980368007 0x35c45d4003800e 0x3605a88d8800f 0x26008800911b9) (w 0x22435c80f102a1 0x7400180110106 0x1600b800504be 0x1e542b9862f1271)) (q (w 0x1f4c0178397007e 0xdf411e897703aa 0xc01680051206 0x160058003001a) (w 0x82a007c0b31101 0x3c00288cb0022 0xc023800b001a 0x40244005803a))))) (q (q (w 0x62018029021a 0x188c33081270041 0x1e5401a8573011e 0xbc1cb803f118e) (w 0x41ca804b01f2 0xb4298803304a6 0x2007c0570aee 0x159c01d8531072a)) (q (w 0x24481800f11ca 0xc0068005000e 0x22801d0016 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h15 h27 h28 h44 h58 h59 h64 h74 h76 h78 h79 h91 h100 h108 h114 h116 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2596307 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3982,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1083 21),(R u37 Z1914 37),(R Z2882 u184 184)⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z4076,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u57 Z1242 57),Z2117,Z3155⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4165,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,(R Z1525 u14 14),Z2372,Z3328⟩,⟨(R u114 Z929 114),(R u101 (R u65 Z1698 65) 101),Z2610,Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4005,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1131 21),(R u37 Z1969 37),(R u121 Z2935 121)⟩,⟨⟨(R u79 Z344 79),(R Z4096 u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1335 u74 74),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3207⟩,⟨(R (R u78 (R Z719 u74 74) 78) u80 80),(R u78 Z1545 78),Z2409,Z3430⟩,⟨(R Z983 u91 91),Z1782,Z2654,Z3749⟩⟩,⟨⟨⟨Z88,Z4023,Z88,Z88⟩,(R u85 Z1170 85),(R u101 Z2000 101),(R u121 Z2978 121)⟩,⟨⟨(R u1 Z414 1),Z4124,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1433,(R u37 Z2291 37),Z3246⟩,⟨(R (R u79 Z773 79) u80 80),(R u79 Z1589 79),Z2429,Z3496⟩,⟨Z1026,(R u100 Z1848 100),Z2769,Z3816⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4043,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1201,Z2052,(R Z3101 u108 108)⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z4149,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,(R u85 Z1475 85),Z2343,Z3306⟩,⟨(R u85 (R u65 Z875 65) 85),Z1641,(R (R Z2487 u80 80) u108 108),Z3601⟩,⟨(R u85 Z1060 85),(R u101 Z1891 101),Z2827,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3988,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1104 85),(R u101 Z1935 101),(R u57 Z2923 57)⟩,⟨⟨(R u78 Z284 78),Z4082,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u121 Z1268 121),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3168⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1530,Z2376,Z3372⟩,⟨Z943,Z1730,(R (R Z2618 u59 59) u179 179),Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4009 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1142 21),(R u37 Z1973 37),(R u121 Z2939 121)⟩,⟨⟨Z371,Z4100,Z371,Z371⟩,(R Z1339 u74 74),Z2207,Z3211⟩,⟨(R (R u78 (R Z723 u74 74) 78) u80 80),(R u27 Z1554 27),Z2414,Z3449⟩,⟨Z992,(R Z1788 u36 36),Z2700,Z3755⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4028,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1187,Z2021,(R u121 Z2982 121)⟩,⟨⟨(R u1 Z421 1),(R Z4129 u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u76 Z1437 76),(R u101 Z2310 101),Z3260⟩,⟨Z797,Z1606,Z2444,Z3505⟩,⟨(R Z1037 u116 116),(R (R u100 Z1866 100) u108 108),(R u114 Z2796 114),Z3822⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4047,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1213,(R u57 Z2067 57),Z3105⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4153,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R u85 Z1493 85),Z2356,(R Z3314 u120 120)⟩,⟨Z900,Z1650,(R u114 Z2586 114),Z3606⟩,⟨(R u85 Z1065 85),(R u101 Z1896 101),Z2849,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3992,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1108 85),(R u101 Z1939 101),(R u57 Z2927 57)⟩,⟨⟨(R u78 Z291 78),Z4086,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1288,(R (R Z2165 u74 74) u108 108),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 (R u78 Z648 78) 79),Z1537,Z2387,Z3412⟩,⟨(R u27 Z953 27),(R u100 Z1751 100),Z2639,Z3666⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4013,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1156 85),(R u101 Z1986 101),(R u121 Z2943 121)⟩,⟨⟨(R Z377 u136 136),Z4115,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u27 Z1355 27),(R Z2220 u108 108),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z764 79),Z1562,(R u79 Z2418 79),Z3472⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z1799 100),(R u37 (R u21 Z2720 21) 37),Z3767⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4032,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1192,Z2031,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z447 65),Z4134,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1442 u91 91),(R u101 Z2320 101),Z3291⟩,⟨Z830,Z1620,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3521⟩,⟨(R Z1041 u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116),Z2806,Z3854⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4066,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1220,(R u57 Z2080 57),(R u57 Z3117 57)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4157,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,Z1504,(R u78 Z2362 78),Z3318⟩,⟨Z921,(R Z1657 u80 80),(R (R u114 Z2591 114) u116 116),Z3613⟩,⟨(R u85 Z1073 85),Z1905,(R Z2853 u120 120),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3998,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1112 85),Z1958,(R u121 Z2931 121)⟩,⟨⟨(R u79 Z331 79),Z4092,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2169 u74 74) u108 108),Z3199⟩,⟨(R u79 Z660 79),Z1541,Z2399,Z3420⟩,⟨Z968,(R u114 Z1755 114),(R Z2644 u116 116),Z3696⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4017,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1166 85),(R u101 Z1996 101),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R Z401 u80 80),(R Z4120 u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u37 Z2278 37),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u79 Z769 79),(R u79 Z1582 79),Z2425,Z3489⟩,⟨Z1016,Z1809,(R u101 (R u85 Z2746 85) 101),Z3800⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4037,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1197,(R u100 Z2044 100),Z3085⟩,⟨⟨Z469,Z4138,Z469,Z469⟩,(R u21 Z1456 21),Z2332,Z3297⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2483 u80 80) u108 108),Z3545⟩,⟨(R u21 Z1049 21),(R u37 Z1885 37),Z2814,Z3870⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4072,(R u76 Z181 76),(R u76 Z181 76)⟩,(R Z1231 u120 120),(R u121 Z2102 121),(R u121 Z3137 121)⟩,⟨⟨(R u76 Z599 76),Z4161,(R u76 Z599 76),(R u76 Z599 76)⟩,Z1515,(R u78 Z2368 78),Z3323⟩,⟨(R u114 Z925 114),(R u37 (R u1 Z1672 1) 37),Z2600,Z3637⟩,⟨(R u21 Z1078 21),(R u37 Z1910 37),Z2863,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3983,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1084 21),(R u101 Z1932 101),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u100 Z186 100),Z4077,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u57 Z1245 57),Z2124,Z3158⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z4166,(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,(R Z1526 u14 14),(R u78 Z2373 78),Z3351⟩,⟨Z930,(R u101 (R u65 Z1703 65) 101),Z2613,Z3645⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4006,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1133 21),(R u37 Z1970 37),(R u121 Z2936 121)⟩,⟨⟨(R u79 Z346 79),Z4097,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1336,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3208⟩,⟨(R (R u78 (R Z720 u74 74) 78) u80 80),(R u78 Z1546 78),Z2411,Z3441⟩,⟨(R Z988 u91 91),Z1784,Z2656,Z3752⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4024,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1171 85),Z2009,(R u121 Z2979 121)⟩,⟨⟨(R u1 Z415 1),Z4126,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u76 Z1434 76),(R Z2299 u173 173),Z3247⟩,⟨(R (R u79 Z774 79) u80 80),(R u79 Z1595 79),Z2435,Z3500⟩,⟨Z1027,(R u100 Z1851 100),Z2773,Z3817⟩⟩,⟨⟨⟨Z139,Z4044,Z139,Z139⟩,Z1202,(R u100 Z2055 100),(R (R Z3102 u108 108) u116 116)⟩,⟨⟨Z512,(R Z4150 u120 120),Z512,Z512⟩,(R u85 Z1481 85),Z2346,Z3309⟩,⟨Z883,Z1643,Z2488,Z3602⟩,⟨(R u85 Z1061 85),(R u101 Z1892 101),Z2829,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3989,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1105 85),(R u101 Z1936 101),(R u57 Z2924 57)⟩,⟨⟨(R u78 Z287 78),Z4083,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u121 Z1271 121),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3178⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u78 Z1532 78),Z2382,Z3375⟩,⟨(R u27 Z944 27),(R (R Z1735 u36 36) u50 50),(R (R Z2619 u59 59) u179 179),Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4010 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1143 21),(R u37 Z1974 37),(R u121 Z2940 121)⟩,⟨⟨Z372,Z4101,Z372,Z372⟩,(R Z1340 u74 74),(R Z2217 u108 108),Z3225⟩,⟨(R u79 Z761 79),Z1557,(R u79 Z2415 79),Z3469⟩,⟨Z993,(R u100 Z1796 100),(R u37 (R u21 Z2710 21) 37),Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4029,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1188,Z2025,(R u121 Z3026 121)⟩,⟨⟨(R Z429 u137 137),Z4130,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1438,(R u101 Z2311 101),Z3261⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),Z1608,Z2450,Z3506⟩,⟨(R Z1038 u116 116),(R (R u100 Z1867 100) u116 116),(R u114 Z2797 114),Z3823⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4048,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,Z1214,(R u57 Z2070 57),(R u57 Z3106 57)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4154 u120 120),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z1496,Z2358,(R Z3315 u120 120)⟩,⟨(R Z906 u50 50),(R Z1653 u80 80),(R (R u114 Z2588 114) u116 116),Z3608⟩,⟨(R u85 Z1066 85),(R u101 Z1898 101),Z2850,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3995,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1109 85),(R u101 Z1940 101),(R u57 Z2928 57)⟩,⟨⟨(R u78 Z293 78),Z4089,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1305,(R (R Z2166 u74 74) u108 108),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z651 78),(R u78 Z1538 78),Z2388,Z3415⟩,⟨(R u27 Z954 27),(R u114 (R u100 Z1752 100) 114),(R Z2641 u116 116),Z3668⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4014,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1157 85),(R u101 Z1987 101),(R u121 Z2944 121)⟩,⟨⟨Z382,Z4117,Z382,Z382⟩,(R u27 Z1358 27),(R Z2221 u108 108),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z765 79),(R u27 Z1566 27),Z2420,Z3473⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z1800 100),(R u101 (R u85 Z2736 85) 101),Z3769⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4033,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1193,(R Z2032 u36 36),(R u121 Z3037 121)⟩,⟨⟨(R u65 Z449 65),Z4135,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1447,Z2325,Z3293⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3522⟩,⟨(R u21 Z1044 21),(R u37 Z1873 37),Z2811,Z3866⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4068,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1222,(R u121 Z2093 121),(R u57 Z3118 57)⟩,⟨⟨(R u76 Z547 76),Z4158,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1507,(R u78 Z2365 78),Z3319⟩,⟨(R u114 Z922 114),(R Z1658 u80 80),(R u114 Z2592 114),Z3632⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1906 37),(R Z2855 u120 120),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3999,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1128,(R u37 Z1959 37),(R u121 Z2932 121)⟩,⟨⟨(R u79 Z334 79),Z4093,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2170,Z3200⟩,⟨(R u78 Z705 78),(R u78 Z1542 78),(R Z2404 u15 15),Z3424⟩,⟨Z969,(R u114 Z1757 114),(R Z2645 u116 116),Z3742⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4019,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1167 85),(R u101 Z1997 101),(R u121 Z2975 121)⟩,⟨⟨(R Z404 u80 80),Z4121,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u37 Z2284 37),Z3239⟩,⟨(R u79 Z770 79),Z1583,(R u79 Z2426 79),Z3491⟩,⟨Z1020,Z1811,Z2753,Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4039,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1198,Z2046,Z3091⟩,⟨⟨Z479,Z4139,Z479,Z479⟩,(R u21 Z1461 21),Z2335,Z3300⟩,⟨(R u85 (R u65 Z862 65) 85),Z1634,(R (R Z2484 u80 80) u108 108),Z3546⟩,⟨(R u21 Z1050 21),(R u37 (R Z1888 u5 5) 37),Z2815,Z3871⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4073,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R Z1232 u120 120),(R u121 Z2106 121),(R u121 Z3138 121)⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u80 80),(R Z4162 u120 120),(R (R u76 (R Z612 u74 74) 76) u80 80),(R (R u76 (R Z612 u74 74) 76) u80 80)⟩,Z1518,Z2369,Z3325⟩,⟨Z926,(R u37 (R u1 Z1677 1) 37),Z2604,Z3639⟩,⟨(R u21 Z1080 21),(R u37 Z1911 37),Z2875,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3984,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1085 21),(R u101 Z1933 101),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4078,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u57 (R u27 Z1248 27) 57),Z2135,Z3166⟩,⟨⟨(R (R (R u76 (R Z617 u74 74) 76) u80 80) u108 108),Z4167,(R (R (R u76 (R Z617 u74 74) 76) u80 80) u108 108),(R (R (R u76 (R Z617 u74 74) 76) u80 80) u108 108)⟩,Z1527,(R u78 Z2374 78),Z3352⟩,⟨Z936,(R u101 (R u65 Z1704 65) 101),(R (R Z2615 u59 59) u179 179),Z3647⟩⟩,⟨⟨⟨Z35,Z4007,Z35,Z35⟩,(R u21 Z1140 21),(R u37 Z1971 37),(R u121 Z2937 121)⟩,⟨⟨(R Z349 u69 69),Z4098,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1337 u74 74),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3209⟩,⟨(R (R u78 Z721 78) u80 80),Z1548,(R u79 Z2412 79),Z3446⟩,⟨Z989,Z1785,Z2665,Z3753⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4025,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1180,Z2011,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R u1 Z417 1),Z4127,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1435,(R u101 Z2304 101),Z3258⟩,⟨(R (R u79 Z775 79) u80 80),(R u79 Z1599 79),Z2437,Z3501⟩,⟨Z1029,(R u100 Z1857 100),(R Z2776 u50 50),Z3820⟩⟩,⟨⟨⟨Z141,Z4045,Z141,Z141⟩,Z1203,(R Z2061 u120 120),(R (R Z3103 u108 108) u116 116)⟩,⟨⟨(R u27 Z528 27),Z4151,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u85 Z1487 85),(R Z2351 u14 14),(R Z3311 u120 120)⟩,⟨Z894,Z1645,(R Z2511 u50 50),Z3603⟩,⟨(R u85 Z1062 85),(R u101 Z1894 101),Z2830,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3990,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1106 85),(R u101 Z1937 101),(R u57 Z2925 57)⟩,⟨⟨(R u78 Z288 78),Z4084,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u121 Z1280 121),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 (R u78 Z645 78) 79),Z1533,Z2383,Z3384⟩,⟨(R u27 Z945 27),(R u100 Z1749 100),(R (R Z2620 u59 59) u179 179),Z3663⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4011,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1144 21),(R Z1983 u167 167),(R u121 Z2941 121)⟩,⟨⟨(R Z375 u136 136),Z4102,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u27 Z1352 27),(R Z2218 u108 108),Z3227⟩,⟨(R u79 Z762 79),(R u27 Z1558 27),Z2416,Z3470⟩,⟨Z1001,(R u100 Z1797 100),(R u37 (R u21 Z2716 21) 37),Z3757⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4030 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1189,Z2026,(R u121 Z3027 121)⟩,⟨⟨(R u65 Z443 65),Z4131,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u76 Z1439 76),(R u101 Z2316 101),Z3262⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),Z1609,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3517⟩,⟨(R Z1039 u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u114 Z2798 114),Z3824⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4049,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1216,(R u57 Z2074 57),(R u57 Z3111 57)⟩,⟨⟨(R u76 Z542 76),(R Z4155 u120 120),(R u76 Z542 76),(R u76 Z542 76)⟩,Z1500,(R u78 Z2359 78),(R Z3316 u120 120)⟩,⟨(R Z908 u50 50),(R Z1655 u80 80),(R (R u114 Z2589 114) u116 116),Z3610⟩,⟨(R u85 Z1068 85),(R u101 Z1901 101),Z2851,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3996,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1110 85),(R u101 Z1941 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z296 u69 69),Z4090,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2167 u74 74) u108 108),Z3197⟩,⟨(R u79 Z656 79),Z1539,Z2390,Z3417⟩,⟨(R u27 Z956 27),(R u100 Z1753 100),(R Z2642 u116 116),Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4015,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1158 85),(R u101 Z1988 101),(R u121 Z2945 121)⟩,⟨⟨Z395,Z4118,Z395,Z395⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2222,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z766 79),(R u27 Z1571 27),(R u79 Z2421 79),Z3475⟩,⟨(R (R Z1014 u28 28) u148 148),(R u100 Z1801 100),(R u101 (R u85 Z2742 85) 101),Z3773⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4035,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1194,(R Z2033 u36 36),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z450 65),Z4136,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1449 21),Z2329,Z3294⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2469,Z3524⟩,⟨(R u21 Z1045 21),(R u37 Z1875 37),Z2812,Z3867⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4069,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1225,(R u121 Z2096 121),Z3129⟩,⟨⟨(R u79 Z551 79),Z4159,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1511,Z2366,Z3321⟩,⟨Z923,Z1659,(R (R u114 Z2593 114) u116 116),Z3633⟩,⟨Z1076,(R u37 Z1907 37),(R Z2856 u120 120),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4000,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1129,(R u37 Z1960 37),(R u121 Z2933 121)⟩,⟨⟨(R u79 Z335 79),Z4094,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1316,Z2183,Z3205⟩,⟨(R u78 Z707 78),(R u78 Z1543 78),(R Z2406 u15 15),Z3427⟩,⟨Z972,(R u114 Z1758 114),Z2646,Z3745⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4020,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1168 85),(R u101 Z1998 101),(R u121 Z2976 121)⟩,⟨⟨(R Z405 u80 80),Z4122,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1431,(R u37 Z2287 37),Z3240⟩,⟨(R (R u79 Z771 79) u80 80),(R u79 Z1587 79),(R u79 Z2427 79),Z3493⟩,⟨Z1021,Z1817,Z2767,Z3813⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4040,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1199,(R u100 Z2048 100),(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4140,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,(R u21 Z1462 21),Z2340,Z3302⟩,⟨(R u85 (R u65 Z868 65) 85),Z1637,(R Z2485 u80 80),Z3547⟩,⟨(R u21 Z1053 21),(R u101 Z1889 101),Z2823,Z3872⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4074,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1235,(R u121 Z2109 121),(R u121 Z3143 121)⟩,⟨⟨(R (R (R u76 (R Z613 u74 74) 76) u80 80) u108 108),(R Z4163 u120 120),(R (R (R u76 (R Z613 u74 74) 76) u80 80) u108 108),(R (R (R u76 (R Z613 u74 74) 76) u80 80) u108 108)⟩,(R Z1521 u14 14),(R u78 Z2370 78),Z3326⟩,⟨(R u114 Z927 114),(R u37 (R u1 Z1678 1) 37),Z2606,Z3641⟩,⟨(R u21 Z1081 21),(R u37 Z1912 37),(R (R Z2880 u64 64) u184 184),Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3987,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1103 85),(R u101 Z1934 101),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4081,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u57 (R u27 Z1251 27) 57),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3167⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u78 Z1529 78),(R u78 Z2375 78),Z3357⟩,⟨(R u27 Z941 27),Z1712,(R (R Z2616 u59 59) u179 179),Z3649⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4008,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1141 21),(R u37 Z1972 37),(R u121 Z2938 121)⟩,⟨⟨Z353,Z4099,Z353,Z353⟩,(R Z1338 u74 74),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3210⟩,⟨(R u78 (R Z722 u74 74) 78),Z1553,Z2413,Z3447⟩,⟨Z990,(R Z1787 u36 36),(R (R Z2671 u36 36) u50 50),Z3754⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4027,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1182,Z2019,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u1 Z420 1),Z4128,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u76 Z1436 76),(R u101 Z2307 101),Z3259⟩,⟨(R u79 Z776 79),(R Z1601 u91 91),Z2439,Z3503⟩,⟨Z1036,(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z2778 u50 50),Z3821⟩⟩,⟨⟨⟨Z153,(R Z4046 u120 120),Z153,Z153⟩,Z1206,Z2064,(R (R Z3104 u108 108) u116 116)⟩,⟨⟨(R u27 Z532 27),Z4152,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u85 Z1490 85),(R Z2353 u14 14),(R Z3312 u120 120)⟩,⟨Z897,Z1647,(R u121 (R u114 Z2516 114) 121),Z3604⟩,⟨(R u85 Z1064 85),(R u101 Z1895 101),Z2832,Z3903⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3991,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1107 85),(R u101 Z1938 101),(R u57 Z2926 57)⟩,⟨⟨(R u78 Z290 78),Z4085,(R u78 Z290 78),(R u78 Z290 78)⟩,(R Z1282 u91 91),(R Z2164 u108 108),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z1536 78),Z2385,Z3385⟩,⟨Z946,(R u114 (R u100 Z1750 100) 114),Z2636,Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4012,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1154 u151 151),(R u101 Z1985 101),(R u121 Z2942 121)⟩,⟨⟨(R Z376 u136 136),Z4114,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u27 Z1353 27),(R Z2219 u108 108),Z3231⟩,⟨(R u79 Z763 79),(R u27 Z1560 27),(R u79 Z2417 79),Z3471⟩,⟨(R (R Z1010 u28 28) u148 148),(R u100 Z1798 100),(R u37 (R u21 Z2719 21) 37),Z3765⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4031,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1191,Z2027,(R u121 Z3028 121)⟩,⟨⟨(R u65 Z446 65),Z4132,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u76 Z1440 76),(R u101 Z2317 101),Z3263⟩,⟨(R (R (R Z800 u12 12) u14 14) u15 15),Z1614,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3519⟩,⟨(R Z1040 u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z2803 u120 120),Z3825⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4065,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1219,(R u57 Z2076 57),(R u57 Z3112 57)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4156,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1501,Z2361,Z3317⟩,⟨Z920,(R Z1656 u80 80),(R (R u114 Z2590 114) u116 116),Z3612⟩,⟨(R u85 Z1069 85),(R u101 (R Z1904 u69 69) 101),Z2852,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3997,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1111 85),Z1957,(R u121 Z2930 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4091,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2168 u74 74),Z3198⟩,⟨(R u79 Z657 79),(R u78 Z1540 78),Z2394,Z3418⟩,⟨Z959,(R u114 (R u100 Z1754 100) 114),(R Z2643 u116 116),Z3690⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4016,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1159 85),(R u101 Z1995 101),(R u121 Z2973 121)⟩,⟨⟨(R Z400 u80 80),Z4119,(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2276,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z767 79),(R Z1577 u15 15),(R u79 Z2424 79),Z3488⟩,⟨(R (R Z1015 u28 28) u148 148),Z1808,(R u101 (R u85 Z2745 85) 101),Z3774⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4036,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1195,(R u100 Z2042 100),Z3052⟩,⟨⟨(R Z455 u74 74),(R Z4137 u120 120),(R Z455 u74 74),(R Z455 u74 74)⟩,(R u21 Z1452 21),Z2330,Z3296⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2475,Z3525⟩,⟨(R u21 Z1046 21),(R u37 Z1879 37),Z2813,Z3868⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4070,(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z1230 u120 120),(R u121 Z2100 121),(R u121 Z3132 121)⟩,⟨⟨(R u79 Z556 79),Z4160,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1513,Z2367,Z3322⟩,⟨(R u114 Z924 114),(R u37 (R u1 Z1666 1) 37),Z2594,Z3635⟩,⟨(R u21 Z1077 21),(R u37 Z1908 37),Z2860,(R Z3914 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4004,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1130 21),(R u37 Z1961 37),(R u121 Z2934 121)⟩,⟨⟨(R u79 Z343 79),(R Z4095 u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1325,Z2188,Z3206⟩,⟨(R (R u78 (R Z718 u74 74) 78) u80 80),Z1544,(R Z2408 u15 15),Z3428⟩,⟨Z981,Z1765,Z2652,Z3746⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4021,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1169 85),(R u101 Z1999 101),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u1 Z408 1),Z4123,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u76 Z1432 76),(R u37 Z2290 37),Z3245⟩,⟨(R (R u79 Z772 79) u80 80),Z1588,(R u79 Z2428 79),Z3495⟩,⟨Z1023,(R u100 Z1845 100),Z2768,Z3814⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4041,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1200,(R u100 Z2050 100),(R Z3100 u116 116)⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4148,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,(R Z1470 u157 157),Z2341,Z3303⟩,⟨(R u85 (R u65 Z873 65) 85),Z1639,(R (R Z2486 u80 80) u108 108),Z3598⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1890 101),Z2824,Z3898⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4075 u120 120),(R u76 Z184 76),(R u76 Z184 76)⟩,(R u57 (R u27 Z1239 27) 57),Z2112,(R u121 Z3144 121)⟩,⟨⟨(R (R (R u76 (R Z614 u74 74) 76) u80 80) u108 108),(R Z4164 u120 120),(R (R (R u76 (R Z614 u74 74) 76) u80 80) u108 108),(R (R (R u76 (R Z614 u74 74) 76) u80 80) u108 108)⟩,(R Z1524 u14 14),(R u78 Z2371 78),Z3327⟩,⟨(R u114 Z928 114),(R u101 (R u65 Z1692 65) 101),Z2607,Z3642⟩,⟨(R u21 Z1082 21),(R u37 Z1913 37),(R (R Z2881 u64 64) u184 184),Z3981⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
