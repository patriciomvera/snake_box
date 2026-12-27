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
private def s2573448 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14227767331) (lf 57349) (lf 57349)) (lf 1417261) (lf 15906480325) (lf 1007667)) (node (node (lf 1122437) (lf 1925315) (lf 1122437) (lf 1122437)) (lf 1466419) (lf 50583239688212) (lf 68727664902204)) (node (lf 5838659603) (lf 11658900736126696767532) (lf 53332690001999) (lf 3178773)) (node (lf 11611218085) (lf 1613893) (lf 1108016365720846534) (lf 3244363))) (node (node (node (lf 1335443) (lf 17046683683) (lf 1335443) (lf 1335443)) (lf 12684992653) (lf 14027448519) (lf 2056371)) (node (node (lf 11745222791) (lf 126458199326806) (lf 11745222791) (lf 11745222791)) (lf 32988905898004) (lf 999917328870719638) (lf 69827176546366)) (node (lf 12349259912) (lf 16980091061) (lf 17114603743) (lf 3244321)) (node (lf 6912532487) (lf 14430101703) (lf 1941739) (lf 3342687))) (node (node (node (lf 13221601413) (lf 12080144436) (lf 13221601413) (lf 13221601413)) (lf 16040468655) (lf 15101206735) (lf 16712130791)) (node (node (lf 3422724115) (lf 139653412798566) (lf 3422724115) (lf 3422724115)) (lf 4161060886) (lf 14967070875) (lf 17249067257)) (node (lf 120956615032972) (lf 17114341567) (lf 141302345490653) (lf 3244331)) (node (lf 216195324652584968) (lf 13289160840) (lf 1957999) (lf 3285391))) (node (node (node (lf 13355835527) (lf 126456722931776) (lf 13355835527) (lf 13355835527)) (lf 11215841098488869093392) (lf 6107603027) (lf 8389615707)) (node (lf 1220755) (lf 4501284810151336230938) (lf 14832853205) (lf 3187075)) (node (lf 1335331) (lf 141300197744817) (lf 1892455) (lf 3326271)) (node (lf 828755251310133384) (lf 1925339) (lf 9372022478413690945710) (lf 123154966773776)))) (node (node (node (node (lf 155655) (lf 15033172003) (lf 155655) (lf 155655)) (lf 4094009381) (lf 8707854109071898083468) (lf 67076786634802)) (node (node (lf 1384585) (lf 16913031292) (lf 1384585) (lf 1384585)) (lf 483379) (lf 1098995421161226388) (lf 9445872513900345131228)) (node (lf 14429642899) (lf 139101174472891) (lf 69825364418639) (lf 3326229)) (node (lf 99517413499013) (lf 13758931077) (lf 1108016365720617126) (lf 3178833))) (node (node (node (lf 1409359877) (lf 11274838056) (lf 1409359877) (lf 1409359877)) (lf 3288719399) (lf 14966972615) (lf 9224480056518695862450)) (node (node (lf 2951623176328392572936) (lf 138552827412566) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 9002857885867424759972) (lf 9076798001593970114710) (lf 141304358985951)) (node (lf 155037179789339) (lf 4362592315) (lf 140202699579599) (lf 3195173)) (node (lf 127004935774343) (lf 15503777927) (lf 1941613) (lf 3309923))) (node (node (node (lf 7231862348606289805445) (lf 123157382692916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819226767) (lf 14027448465) (lf 16577781975)) (node (node (lf 10403094675) (lf 16913358972) (lf 10403094675) (lf 10403094675)) (lf 12416622761) (lf 53332555817045) (lf 17249067201)) (node (lf 14966546583) (lf 1581121) (lf 1153045214564942032) (lf 3178801)) (node (lf 468400752277356552) (lf 745549) (lf 13503516619794991923246) (lf 3187075))) (node (node (node (lf 1122313) (lf 138551351017536) (lf 1122313) (lf 1122313)) (lf 106114751783057) (lf 14430150867) (lf 114248139091603012690067514)) (node (lf 14295408787) (lf 12550824091) (lf 15101305045) (lf 3260675)) (node (lf 811043) (lf 1153027620231151792) (lf 61029808365639) (lf 3227973)) (node (lf 483373) (lf 6241787981) (lf 17248936145) (lf 138548129792016)))) (node (node (node (node (lf 548883) (lf 876579) (lf 548883) (lf 548883)) (lf 7315365933) (lf 7449747535) (lf 2007251)) (node (node (lf 13758505101) (lf 123159530176596) (lf 13758505101) (lf 13758505101)) (lf 12550824083) (lf 52232641470487) (lf 9335178535360133824700)) (node (lf 14429642899) (lf 106115557138605) (lf 123710025195735) (lf 3293463)) (node (lf 6641602578041397330052) (lf 14295867589) (lf 197919140266024) (lf 3244381))) (node (node (node (lf 4630683653) (lf 123156577386536) (lf 4630683653) (lf 4630683653)) (lf 3154436111) (lf 14966972559) (lf 16712114357)) (node (node (lf 114910844559501) (lf 15772418144) (lf 114910844559501) (lf 114910844559501)) (lf 9002857885867424645268) (lf 6376087635) (lf 9445881521099733975230)) (node (lf 14698111123) (lf 69823350956079) (lf 9371954918371161194702) (lf 3326245)) (node (lf 1384489) (lf 8486466157489704943750) (lf 1941677) (lf 3342697))) (node (node (node (lf 2617434119) (lf 136351522422836) (lf 2617434119) (lf 2617434119)) (lf 1450033) (lf 15101206733) (lf 140754200477940)) (node (node (lf 14161240211) (lf 139654620758136) (lf 14161240211) (lf 14161240211)) (lf 16711688377) (lf 68725987057749) (lf 17249050817)) (node (lf 122056126677134) (lf 35738221944865) (lf 13060772241828601151522) (lf 3244349)) (node (lf 97318121824393) (lf 12175328519692063703106) (lf 16040911023) (lf 3309947))) (node (node (node (lf 9731907719) (lf 14362001475) (lf 9731907719) (lf 9731907719)) (lf 11879686313) (lf 14430134419) (lf 17114816731)) (node (lf 12147925125) (lf 35738222026805) (lf 139103053717709) (lf 3350935)) (node (lf 1859747) (lf 565315) (lf 495453140528414790) (lf 3162439)) (node (lf 1433773) (lf 5167947789) (lf 140753462198480) (lf 12080021539)))) (node (node (node (node (lf 1597573) (lf 16643981347) (lf 1597573) (lf 1597573)) (lf 15906250925) (lf 7449862223) (lf 2023635)) (node (node (lf 1216014783430647814) (lf 136353669906516) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 33538661720085) (lf 47834259308566) (lf 69827243663423)) (node (lf 101165137297544) (lf 139101174472877) (lf 140202833862871) (lf 3293467)) (node (lf 2751782919) (lf 56630687948871) (lf 893035) (lf 3244383))) (node (node (node (lf 10000343173) (lf 136350717116456) (lf 10000343173) (lf 10000343173)) (lf 4058562945784431820814) (lf 53331750412305) (lf 2007253)) (node (node (lf 936845489248256136) (lf 15435915366) (lf 936845489248256136) (lf 936845489248256136)) (lf 4228177943) (lf 14832853203) (lf 141304359002361)) (node (lf 12684845205) (lf 12953575611) (lf 53332622934096) (lf 3309863)) (node (lf 26940786663433) (lf 14027366537) (lf 16980484301) (lf 3342701))) (node (node (node (lf 10134560903) (lf 13087801408) (lf 10134560903) (lf 10134560903)) (lf 35737416605737) (lf 1712273) (lf 140754200477880)) (node (lf 46732801122309) (lf 4094124083) (lf 12839492374438441861196) (lf 141303956119745)) (node (lf 53330676293649) (lf 35738154827808) (lf 129757540286628) (lf 3211583)) (node (lf 101716168319113) (lf 1695939) (lf 140203773452495) (lf 98965710602256))) (node (node (node (lf 11342520455) (lf 15436636262) (lf 11342520455) (lf 11342520455)) (lf 106114751733905) (lf 51132995510293) (lf 2072701)) (node (lf 14295408773) (lf 68723839311925) (lf 9298167940976811344076) (lf 3178765)) (node (lf 29140078338053) (lf 1614019) (lf 495452590436827174) (lf 3293511)) (node (lf 1925295) (lf 14027432133) (lf 140753461969072) (lf 548899))))) (node (node (node (node (node (lf 155653) (lf 14228414548) (lf 155653) (lf 155653)) (lf 3288703013) (lf 13758931085) (lf 811091)) (node (node (lf 11342520453) (lf 16643981379) (lf 11342520453) (lf 11342520453)) (lf 434227) (lf 1098999269653364932) (lf 68727664771132)) (node (lf 5838659591) (lf 11658900734477227950124) (lf 69825498701911) (lf 3227925)) (node (lf 99517145063557) (lf 1459208065340948484) (lf 1108016365720846502) (lf 3260747))) (node (node (node (lf 1597587) (lf 17046986878) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 14966989007) (lf 1859795)) (node (node (lf 13892968591) (lf 14362173526) (lf 13892968591) (lf 13892968591)) (lf 103916265447589) (lf 1108007568553951382) (lf 69827176415294)) (node (lf 12349243528) (lf 16980091053) (lf 140202699612375) (lf 3277089)) (node (lf 88859811084653856798556166) (lf 15503843527) (lf 1958123) (lf 3162467))) (node (node (node (lf 11074183301) (lf 13087703092) (lf 11074183301) (lf 11074183301)) (lf 12819226791) (lf 1712335) (lf 16712130775)) (node (node (lf 3422740499) (lf 16643981419) (lf 3422740499) (lf 3422740499)) (lf 106115288703145) (lf 14698569883) (lf 141304358969569)) (node (lf 120958896783508) (lf 17114325179) (lf 1153045214564942032) (lf 3260715)) (node (lf 468400752277372964) (lf 13960265864) (lf 69826438291535) (lf 3309935))) (node (node (node (lf 11208417415) (lf 12885778496) (lf 11208417415) (lf 11208417415)) (lf 11215908654132681342992) (lf 5704933395) (lf 8389615675)) (node (lf 12147925139) (lf 12819341499) (lf 16980353243) (lf 3195139)) (node (lf 303139) (lf 869299194305118384) (lf 61029942616135) (lf 3350935)) (node (lf 828759099802173576) (lf 1053962173398220994) (lf 17248936173) (lf 126453501706256)))) (node (node (node (node (lf 286727) (lf 15033720928) (lf 286727) (lf 286727)) (lf 3020201997) (lf 1695823) (lf 2023669)) (node (node (lf 1207006484530044932) (lf 17046683715) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 417811) (lf 9003002017000365523092) (lf 9445872513900345131196)) (node (lf 1237127) (lf 12685107381) (lf 12913153249393756520526) (lf 3211543)) (node (lf 12148121765) (lf 1745093) (lf 9076870067985174806694) (lf 3293521))) (node (node (node (lf 2483101701) (lf 13087604776) (lf 2483101701) (lf 2483101701)) (lf 4228259887) (lf 16040714439) (lf 16980582645)) (node (node (lf 2951695233922430500872) (lf 139652339056726) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 9002857885867424759956) (lf 1794139) (lf 141304358756543)) (node (lf 1269907) (lf 69823350956091) (lf 14967038159) (lf 3227941)) (node (lf 127005338427527) (lf 127008023109831) (lf 1639370194860736556) (lf 3342691))) (node (node (node (lf 1105927) (lf 126455917625396) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 15101206733) (lf 2039929)) (node (node (lf 10403111059) (lf 17046683755) (lf 10403111059) (lf 10403111059)) (lf 136901614280873) (lf 68725987057755) (lf 141304358772929)) (node (lf 12819062927) (lf 35738356260913) (lf 140752589668560) (lf 3211569)) (node (lf 97318121824421) (lf 876621) (lf 13503584176538449985582) (lf 3195259))) (node (node (node (lf 22541129293829) (lf 139650862661696) (lf 22541129293829) (lf 22541129293829)) (lf 12953460911) (lf 14698586323) (lf 17114833147)) (node (lf 1220741) (lf 16845856923) (lf 139103322218701) (lf 3293443)) (node (lf 1351843) (lf 1153027620231119024) (lf 61029808365607) (lf 3260741)) (node (lf 385059) (lf 7315529805) (lf 17248919761) (lf 139647641436176)))) (node (node (node (node (lf 9518817198302440767492) (lf 1925155) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686309) (lf 6375989319) (lf 2007219)) (node (node (lf 13758472325) (lf 126458065109076) (lf 13758472325) (lf 13758472325)) (lf 837768498751226002) (lf 52232641372183) (lf 9445872510601273245884)) (node (lf 14429642887) (lf 12953559221) (lf 140202833862875) (lf 3326231)) (node (lf 1368103) (lf 13758931077) (lf 1621361843598311464) (lf 3277149))) (node (node (node (lf 4630814725) (lf 126455112319016) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 16040714383) (lf 2072821)) (node (node (lf 792713258540826760) (lf 136354475212896) (lf 792713258540826760) (lf 792713258540826760)) (lf 4228276263) (lf 8255168603) (lf 9445881521099197104318)) (node (lf 14698111123) (lf 8523341883) (lf 1843297) (lf 3211559)) (node (lf 26940786663461) (lf 14027382981) (lf 16980484301) (lf 3178861))) (node (node (node (lf 4764917767) (lf 138550545711156) (lf 4764917767) (lf 4764917767)) (lf 35737416622121) (lf 14027432081) (lf 1153058410315284664)) (node (node (lf 7748434236364146507923) (lf 139654889193596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16711622825) (lf 68725987057741) (lf 141304224555201)) (node (lf 122058542629014) (lf 35738289143856) (lf 1892579) (lf 3277117)) (node (lf 101716168335497) (lf 1695949) (lf 17114718415) (lf 3342715))) (node (node (node (lf 9731907719) (lf 14362894422) (lf 9731907719) (lf 9731907719)) (lf 106114751766673) (lf 14698569875) (lf 17114816699)) (node (lf 14295408773) (lf 68723839311931) (lf 14832804045) (lf 3178761)) (node (lf 1351717) (lf 581699) (lf 495453140528414758) (lf 3211591)) (node (lf 1417379) (lf 7315628109) (lf 140753462198448) (lf 12080930868)))) (node (node (node (node (lf 1204359) (lf 16644333688) (lf 1204359) (lf 1204359)) (lf 12684992677) (lf 6375989263) (lf 2023603)) (node (node (lf 9731956871) (lf 138552693194836) (lf 9731956871) (lf 9731956871)) (lf 32988906012708) (lf 51682885550102) (lf 69827243532351)) (node (lf 10067542152) (lf 16980123837) (lf 15101321431) (lf 3326235)) (node (lf 6912548903) (lf 56630687883271) (lf 909419) (lf 3277151))) (node (node (node (lf 11074084997) (lf 138549740404776) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 53331750395921) (lf 2007221)) (node (node (lf 936845489248239752) (lf 15772467302) (lf 936845489248239752) (lf 936845489248239752)) (lf 4161159206) (lf 16846135515) (lf 17249067261)) (node (lf 14832328853) (lf 140200686117051) (lf 53332622934048) (lf 3326247)) (node (lf 57727649128487) (lf 13960265924) (lf 16980484269) (lf 3211631))) (node (node (node (lf 11208302727) (lf 116561118134336) (lf 11208302727) (lf 11208302727)) (lf 26941055115281) (lf 15101206673) (lf 140754200461496)) (node (lf 1243022085866012676) (lf 8254890043) (lf 123709890978005) (lf 17248821441)) (node (lf 158333969637392) (lf 106115691421873) (lf 134155586797732) (lf 3244351)) (node (lf 6789194545579406164104) (lf 1794255) (lf 140203773452463) (lf 9664225296))) (node (node (node (lf 9731907717) (lf 876611) (lf 9731907717) (lf 9731907717)) (lf 12953460905) (lf 50583239802948) (lf 68727732019293)) (node (lf 14295670933) (lf 68723839311917) (lf 1826911) (lf 3244301)) (node (lf 10773096719422698307588) (lf 1630403) (lf 131407143526599) (lf 3342663)) (node (lf 1532067) (lf 14832771277) (lf 140753327751344) (lf 1597475))))) (node (node (node (node (node (lf 286725) (lf 14362001443) (lf 286725) (lf 286725)) (lf 4094042157) (lf 15906611405) (lf 811059)) (node (node (lf 11342585993) (lf 16644595832) (lf 11342585993) (lf 11342585993)) (lf 3959857203) (lf 990909030104334484) (lf 68726725247036)) (node (lf 1252047976952643590) (lf 106115557187765) (lf 69825498701903) (lf 3277077)) (node (lf 12148088997) (lf 14295867589) (lf 1071983720075411622) (lf 3293515))) (node (node (node (lf 873787397950718084) (lf 98967321215016) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218125) (lf 16040730831) (lf 1859763)) (node (node (lf 927837190414786694) (lf 15772336214) (lf 927837190414786694) (lf 927837190414786694)) (lf 103915996881045) (lf 1108003719927611542) (lf 69826371108926)) (node (lf 155035032051730) (lf 9298023808194401697964) (lf 14967070935) (lf 3293473)) (node (lf 96218610196615) (lf 15503909063) (lf 1925347) (lf 3195235))) (node (node (node (lf 13221666949) (lf 116560312827956) (lf 13221666949) (lf 13221666949)) (lf 11745419407) (lf 14027448465) (lf 17114783975)) (node (node (lf 3025491222364862709779) (lf 16644923512) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12953526453) (lf 9224371956933029675162) (lf 141304358969537)) (node (lf 120958896783500) (lf 17114325167) (lf 123709958095056) (lf 3309867)) (node (lf 468396903785332744) (lf 13960249480) (lf 69826438291503) (lf 3342703))) (node (node (node (lf 13355901063) (lf 15772155968) (lf 13355901063) (lf 13355901063)) (lf 106114751783081) (lf 6107619411) (lf 8523833435)) (node (lf 14295408787) (lf 12685107355) (lf 123709890928845) (lf 3227907)) (node (lf 319523) (lf 9445602264933595545776) (lf 61029942616103) (lf 3178821)) (node (lf 828759099802157192) (lf 1679437) (lf 16040960209) (lf 15771762704)))) (node (node (node (node (lf 548871) (lf 15435874339) (lf 548871) (lf 548871)) (lf 7315234853) (lf 5436465223) (lf 2056437)) (node (node (lf 9731940485) (lf 17047249022) (lf 9731940485) (lf 9731940485)) (lf 12550840499) (lf 1098999269653250196) (lf 9445872513900345000124)) (node (lf 1761431) (lf 139100906021045) (lf 12913288357932669026382) (lf 3227927)) (node (lf 11611185285) (lf 14295801989) (lf 66527500754985) (lf 3342673))) (node (node (node (lf 4630585349) (lf 116559507521576) (lf 4630585349) (lf 4630585349)) (lf 7449485359) (lf 13893165199) (lf 2040053)) (node (node (lf 2951695242168969052172) (lf 126458870415456) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 9002839869819446395028) (lf 6376104027) (lf 9445881521099734106334)) (node (lf 1532059) (lf 4362592303) (lf 17114587351) (lf 3260709)) (node (lf 783718705347707014) (lf 118211393151111) (lf 2072813) (lf 3178857))) (node (node (node (lf 1543577607) (lf 12080472116) (lf 1543577607) (lf 1543577607)) (lf 16040452239) (lf 1712333) (lf 141303956299961)) (node (node (lf 12013723795) (lf 17047576702) (lf 12013723795) (lf 12013723795)) (lf 16711622837) (lf 68725718605909) (lf 17249050873)) (node (lf 14966546575) (lf 35738356260897) (lf 140752589652176) (lf 3244337)) (node (lf 101716168335525) (lf 745551) (lf 17114718439) (lf 3219847))) (node (node (node (lf 1188959098322862084) (lf 14227767363) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11879702673) (lf 14295916691) (lf 16980599003)) (node (lf 1482901) (lf 9224227824150620029082) (lf 15101305037) (lf 3318163)) (node (lf 1368227) (lf 1153027620096901296) (lf 56631493189671) (lf 3293509)) (node (lf 483363) (lf 6241755205) (lf 17248919729) (lf 11274616867)))) (node (node (node (node (lf 1106053) (lf 1335403) (lf 1106053) (lf 1106053)) (lf 12685025453) (lf 7449731143) (lf 2056439)) (node (node (lf 13758734477) (lf 14227955796) (lf 13758734477) (lf 13758734477)) (lf 1482805) (lf 51682885648454) (lf 2089087)) (node (lf 12416376969) (lf 139101174472885) (lf 15101321435) (lf 3162395)) (node (lf 3154452519) (lf 14295801989) (lf 197920146923560) (lf 3342685))) (node (node (node (lf 2508919334607006007301) (lf 11275165736) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 4228243471) (lf 8781650092566125265038) (lf 16980549845)) (node (node (lf 936828446616682632) (lf 138553498501216) (lf 936828446616682632) (lf 936828446616682632)) (lf 4228276247) (lf 4501428942933745877018) (lf 9445881518900173848766)) (node (lf 14698373275) (lf 8523341871) (lf 53332690051105) (lf 3227943)) (node (lf 22542605918217) (lf 13356277897) (lf 16980484269) (lf 3244397))) (node (node (node (lf 4765048839) (lf 139650057355316) (lf 4765048839) (lf 4765048839)) (lf 26941189333009) (lf 1843409) (lf 1153058410315284664)) (node (lf 1220629) (lf 1116998273120764072) (lf 68725718556749) (lf 17249018081)) (node (lf 122058542629006) (lf 35738289143840) (lf 134156258132164) (lf 3309885)) (node (lf 101716705222821) (lf 1679555) (lf 17114718383) (lf 9663963152))) (node (node (node (lf 11342520455) (lf 15033172035) (lf 11342520455) (lf 11342520455)) (lf 12953460909) (lf 8043744303020015894674) (lf 16846119099)) (node (lf 14295670933) (lf 68723570860085) (lf 16980353237) (lf 3211529)) (node (lf 29140078370853) (lf 680003) (lf 468430992672604198) (lf 3227975)) (node (lf 1925293) (lf 6241755149) (lf 130857723101360) (lf 12885426211)))) (node (node (node (node (lf 1335431) (lf 16912449571) (lf 1335431) (lf 1335431)) (lf 11611185293) (lf 7449731087) (lf 2056419)) (node (node (lf 11745239183) (lf 139652204838996) (lf 11745239183) (lf 11745239183)) (lf 32988906012692) (lf 122609976631495) (lf 69826438225983)) (node (lf 12349259924) (lf 12685058221) (lf 140202833862863) (lf 3178785)) (node (lf 56627600613383) (lf 12027664488512300269574) (lf 876643) (lf 3293535))) (node (node (node (lf 13221568645) (lf 139649252048936) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 1513262256791076940) (lf 16443416757)) (node (node (lf 1543675923) (lf 136354877866086) (lf 1543675923) (lf 1543675923)) (lf 4161159190) (lf 14832853147) (lf 141304359002337)) (node (lf 12684845197) (lf 12953575599) (lf 53332622835744) (lf 3162411)) (node (lf 26940786647049) (lf 114362498449544) (lf 15906480301) (lf 3244399))) (node (node (node (lf 13355786375) (lf 117660629778496) (lf 13355786375) (lf 13355786375)) (lf 35737416605713) (lf 1728595) (lf 2056315)) (node (lf 1243039678052057092) (lf 4228341787) (lf 139103322218715) (lf 9482770506747171569856)) (node (lf 158336117121040) (lf 106115691389105) (lf 1099008066618687652) (lf 3277119)) (node (lf 828759099802173604) (lf 1925327) (lf 131407143362735) (lf 116557896908816))) (node (node (node (lf 9731907717) (lf 1925187) (lf 9731907717) (lf 9731907717)) (lf 11879653521) (lf 50583239802900) (lf 68727731888189)) (node (lf 117110136283269) (lf 68723570810925) (lf 53332690034775) (lf 3211535)) (node (lf 10773132750418740527108) (lf 1728707) (lf 127008828350631) (lf 3162443)) (node (lf 1925307) (lf 15906513101) (lf 1007715) (lf 1335363))))) (node (node (node (node (node (lf 548869) (lf 14362632278) (lf 548869) (lf 548869)) (lf 7315267629) (lf 14832738445) (lf 679987)) (node (node (lf 1187977) (lf 16912449603) (lf 1187977) (lf 1187977)) (lf 3557187603) (lf 1098999269653364884) (lf 141304224653533)) (node (lf 1237139) (lf 12953559227) (lf 69825364451415) (lf 3293461)) (node (lf 11342749829) (lf 1679557) (lf 1108012517094375590) (lf 3342667))) (node (node (node (lf 1089541) (lf 105564391079976) (lf 1089541) (lf 1089541)) (lf 1433647) (lf 14027448463) (lf 1728691)) (node (node (lf 1187857) (lf 136353804124246) (lf 1187857) (lf 1187857)) (lf 6936804533563976614036) (lf 1108007568553853078) (lf 572024230268092478)) (node (lf 155037179535378) (lf 1564735) (lf 17114587355) (lf 3178789)) (node (lf 127005338443943) (lf 14430036103) (lf 2056427) (lf 3228003))) (node (node (node (lf 13221798021) (lf 117659824472116) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 15101206735) (lf 17114783959)) (node (node (lf 10134659219) (lf 16912449643) (lf 10134659219) (lf 10134659219)) (lf 136902151184565) (lf 1810525) (lf 17249067233)) (node (lf 120958896734348) (lf 1144019871287689390) (lf 140752589668572) (lf 3326251)) (node (lf 468400752277372936) (lf 647245) (lf 13503584176538450182222) (lf 3252619))) (node (node (node (lf 13356032135) (lf 136352327729216) (lf 13356032135) (lf 13356032135)) (lf 11879702697) (lf 5839151123) (lf 8523833403)) (node (lf 12147925139) (lf 12819325083) (lf 139103322218709) (lf 3252619)) (node (lf 417827) (lf 1153027620231151800) (lf 57731273252903) (lf 3195205)) (node (lf 385069) (lf 5436448837) (lf 16040960177) (lf 136349106503696)))) (node (node (node (node (lf 286739) (lf 15436374118) (lf 286739) (lf 286739)) (lf 4094009357) (lf 6376005711) (lf 2007267)) (node (node (lf 11611021453) (lf 117661971955796) (lf 11611021453) (lf 11611021453)) (lf 12148170899) (lf 1761367) (lf 9445872513899808129212)) (node (lf 14429642887) (lf 16980091067) (lf 12913288357382577635406) (lf 3277079)) (node (lf 12148056197) (lf 1613957) (lf 197920146923622) (lf 3178845))) (node (node (node (lf 2483200005) (lf 117659019165736) (lf 2483200005) (lf 2483200005)) (lf 4228243495) (lf 16040845519) (lf 16712114389)) (node (node (lf 114908697059465) (lf 15033262176) (lf 114908697059465) (lf 114908697059465)) (lf 9002857884217955877012) (lf 8255152219) (lf 9445881521099734106302)) (node (lf 1794203) (lf 8523358271) (lf 17114587343) (lf 3309861)) (node (lf 1035923583015338118) (lf 127008023044231) (lf 1941709) (lf 3211625))) (node (node (node (lf 4764803079) (lf 15772057652) (lf 4764803079) (lf 4764803079)) (lf 8781505959783715618958) (lf 14027432081) (lf 141303956283577)) (node (node (lf 12013756563) (lf 138555109113976) (lf 12013756563) (lf 12013756563)) (lf 12953526441) (lf 53332555767885) (lf 17249050849)) (node (lf 104463940632718) (lf 35738356162593) (lf 1859683) (lf 3178813)) (node (lf 101716705222823) (lf 876635) (lf 16040911055) (lf 3277179))) (node (node (node (lf 1188972292462395396) (lf 14228676692) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 106114751766697) (lf 14698602707) (lf 16980598971)) (node (lf 1745045) (lf 1548349) (lf 16980386013) (lf 3326211)) (node (lf 1466531) (lf 1597507) (lf 61029808136231) (lf 3342661)) (node (lf 10994736881380318609442) (lf 7315497029) (lf 17248690353) (lf 11275624488)))) (node (node (node (node (lf 1335429) (lf 1925283) (lf 1335429) (lf 1335429)) (lf 11879686285) (lf 5302181903) (lf 2023651)) (node (node (lf 918828891648401540) (lf 15772319828) (lf 918828891648401540) (lf 918828891648401540)) (lf 29140480991253) (lf 51682885648406) (lf 69827243663455)) (node (lf 12416360585) (lf 12953559213) (lf 123710025162959) (lf 3277083)) (node (lf 56628003282983) (lf 1630279) (lf 1925227) (lf 3211615))) (node (node (node (lf 9463472261) (lf 15771959336) (lf 9463472261) (lf 9463472261)) (lf 7449600047) (lf 1712209) (lf 16980549813)) (node (node (lf 936845489248256140) (lf 139653010145376) (lf 936845489248256140) (lf 936845489248256140)) (lf 3422871575) (lf 14967087323) (lf 9408965512754617893054)) (node (lf 10403094669) (lf 11732696719620923932718) (lf 53332689952801) (lf 3260711)) (node (lf 57727112241189) (lf 14027382921) (lf 15906480301) (lf 3309933))) (node (node (node (lf 9597689991) (lf 12885450816) (lf 9597689991) (lf 9597689991)) (lf 35737416622097) (lf 15101206673) (lf 136905708437688)) (node (lf 46732801122323) (lf 4228358203) (lf 12839366271999406669900) (lf 17249018049)) (node (lf 122058542596238) (lf 35738289045536) (lf 134156258132132) (lf 3162431)) (node (lf 97318121808009) (lf 1925325) (lf 16040714415) (lf 92368640737296))) (node (node (node (lf 1122439) (lf 15033983072) (lf 1122439) (lf 1122439)) (lf 11879686289) (lf 1744981) (lf 9372081034554964132026)) (node (lf 12147925125) (lf 35738221977645) (lf 16980353229) (lf 3326217)) (node (lf 29139809902597) (lf 811075) (lf 495453140528185382) (lf 3260743)) (node (lf 1532079) (lf 7315496973) (lf 1153052362329948336) (lf 12886237248)))) (node (node (node (node (lf 1597575) (lf 16912769148) (lf 1597575) (lf 1597575)) (lf 15906218149) (lf 4058707078566841466894) (lf 2056403)) (node (node (lf 13892722831) (lf 123159664394326) (lf 13892722831) (lf 13892722831)) (lf 29140413874196) (lf 1108007568553951430) (lf 69827176546398)) (node (lf 101165137297544) (lf 139100905971885) (lf 15101321423) (lf 3211553)) (node (lf 6912598055) (lf 12027736546106338197510) (lf 1007723) (lf 3318163))) (node (node (node (lf 11074117765) (lf 105565196386356) (lf 11074117765) (lf 11074117765)) (lf 11879702671) (lf 1513254010252525584) (lf 17114800375)) (node (node (lf 1812111379) (lf 138553901154406) (lf 1812111379) (lf 1812111379)) (lf 3355754518) (lf 16846151899) (lf 141304359002305)) (node (lf 103364428988556) (lf 140200686117039) (lf 53332488618016) (lf 3195179)) (node (lf 57727649128485) (lf 114362498449544) (lf 139104127393965) (lf 3260783))) (node (node (node (lf 11208351879) (lf 123158187999296) (lf 11208351879) (lf 11208351879)) (lf 35737416572945) (lf 5839167571) (lf 8523849851)) (node (lf 1243039680132456466) (lf 8254906427) (lf 15101305051) (lf 3162371)) (node (lf 158336117375009) (lf 141300197744825) (lf 134156257886372) (lf 3309887)) (node (lf 792726454291169416) (lf 1794243) (lf 140203773255855) (lf 117657408552976))) (node (node (node (lf 11342520453) (lf 1597547) (lf 11342520453) (lf 11342520453)) (lf 7084346957107568115856) (lf 46734747664404) (lf 68727664902236)) (node (lf 1237015) (lf 11658630518499585720364) (lf 69825498701915) (lf 3244303)) (node (lf 99517413531813) (lf 1859779) (lf 131407143297191) (lf 3195211)) (node (lf 1053944579064430754) (lf 14832738501) (lf 1007699) (lf 1597603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1252334c59f0cd1 0x1a4246ac3990a02 0x184c15848d789ea 0x3dc0c182a7854e) (w 0x236e32f86a291b3 0x4fa46ec45f092d 0x11ea46fc21b043a 0x7fa470c67f0bfe)) (q (w 0x1a8a19dc33b067e 0x20401248e38bfe 0x100c04b48e580ee 0x1a4c306868e91cf) (w 0x1a4e16282aa8d1f 0x14a424f48e98626 0x181415f48eb8c8e 0x183c2af48ed8aea))) (q (q (w 0x65415d45598ab2 0x1d040bd81ef066a 0x1b9437086e70e4e 0x2922afc0130dbe) (w 0x187c35648ef849a 0x180415e48f18c32 0x147c28a83e291e7 0x23de303849691eb)) (q (w 0x121c02280e90049 0x184424248f98906 0xa0c15e4485891a 0x23ee22f847c891b) (w 0x43447ec6470945 0x4ac073813e91ff 0x41c08580249203 0x128430c84a69207)))) (q (q (q (w 0x241628b83a10943 0x3f4483c38d0911 0x242612181ae81fb 0x209a39bc7c10e6d) (w 0x214a485c86705a6 0x16b444d490d8b5a 0x18c431b88ce921f 0xb2416288269223)) (q (w 0xce419e81fe9227 0x245e1678120922b 0x246633586bf0d19 0x242a48dc0f5090d) (w 0x1754127491d85a2 0x196c3058658849f 0x196e3e6877e8cb3 0x242c48e82cf1071))) (q (q (w 0x2476335868c9217 0x247e18a86371231 0x1942490c45f0929 0x1b2c2a349238c5e) (w 0xb241668838924b 0x24a61a281fe924f 0x161a495c5ad0aa9 0xe94252492d874a)) (q (w 0x24c62ff869e925f 0xe142414933892a 0x20941698850926b 0x19ac3454937924e) (w 0x14b41d384a69273 0x18f448d44a78c8e 0x24f61d384a09277 0x247249fc32f0d45))))) (q (q (q (q (w 0x186c15549418d7a 0x251638581049287 0xaea4a3c26f03fd 0x1212118c2350462) (w 0x11542a64949870a 0x2536141829e9297 0x253e31f86431155 0x2546318862b10a5)) (q (w 0x1a3a4a9c52d0941 0x1bb438849558b5a 0x18ac31a88988ddb 0x20fc16788248e23) (w 0x1e7c3c249579226 0x25660f783d10e8a 0x24ca4adc5d503fd 0x9220ec417083a))) (q (q (w 0x17542f94933874e 0x257e18a868c92bb 0xd041b549618c6e 0x7bc378874692c7) (w 0x259647184948e8f 0x1a324b3c34102ad 0xd5a4b4c3210c6e 0x14b447f496b864e)) (q (w 0x1c363e3870c91ff 0x25b607680ef1089 0x25be27084f307c5 0x25c61e083f90785) (w 0x7fa389c6f10e25 0x221401249738426 0x184434648859036 0x1a3a4bbc4a512eb)))) (q (q (q (w 0x11fa4bcc4f70b66 0x189c245497b88be 0x24ce1bd893292fb 0x25fe0b5816d03c1) (w 0xcf419c821903fd 0x260e28d84a09303 0x17c24c2c6650d45 0x16b42f949878b5a)) (q (w 0x262e303847e9313 0x19523a2c74503dd 0x14842a546558c7e 0x263e21585e0931b) (w 0x10a425b83ff07c5 0x13124c8c54b0a9a 0x259a4c9c4730262 0x21cc48149678a42))) (q (q (w 0x240a4cac10d100e 0x78a481c86f1006 0xc6c1b6499784f6 0x266e021855a9333) (w 0x252247cc96f11f1 0x11ac1f1894989e6 0x122247cc0ef11f2 0x21c08d496f8716)) (q (w 0x267e2d48556933b 0x7dc25f86a90ced 0x197c34144bf83f2 0xfe41fe85548d53) (w 0x268e16688449343 0x10dc4d2c5af0be9 0x26a627d893e934f 0x195a4d5c32f0575)))))) (q (q (q (q (q (w 0x38401249ad8c5a 0x3ac09149af81d6 0x26ce141829a9363 0x53c21484c10a61) (w 0x1f2439e442982ae 0x26d606e81ef0e02 0x18a24dbc38b0ab5 0x13c449a46758cea)) (q (w 0xf4432d87ba89e3 0x5cc2ab49358b92 0x180449f49b98386 0x140c4dec9ab1377) (w 0x270633586ac937f 0x1d044e1c7c70dc9 0xe042aa49c58026 0xc3418f81fe938f))) (q (q (w 0x4c4e187809393 0xcc0e249c387a2 0x273628184949397 0xd5a4e7c5a90aa9) (w 0x4bc26249d1865e 0x4bc27184c493a7 0x275e2dc855493ab 0x7fa4ecc2830575)) (q (w 0x155a4edc30f0646 0xb9c1a349dd830a 0x1bba4efc15702a2 0xa3c06946ef8de2) (w 0x155c2f681e48de3 0x19fa165c2cb030a 0x271c23d499f933e 0x1b843b28382938f)))) (q (q (q (w 0x278e1e8877d13c3 0x19fa05fc0bf0249 0xcbc4ec49e58cbe 0x27a60b9855a93cf) (w 0x273e32f89cf0cfd 0xaea4f5c52d0d59 0x18b432849ed864e 0x27c61d2884693df)) (q (w 0x17cc21085b707c5 0x17c24f9c37b0bf2 0x194a10cc5f90432 0xbe41aa49f58c5a) (w 0x8ec0e781ac93ef 0x27ee33981fe93f3 0xdb41b583171229 0x1b9c372801293fb))) (q (q (w 0x1b9e316899e8dcb 0x54a4cfc62d0aa9 0x117c4e649ff825a 0x280e3a387c49403) (w 0x16aa502c3ef0cfd 0xf443be86e10f66 0x282606a8480940f 0x7ba505c1a703fd)) (q (w 0x180414e49c5938a 0x1d063a081ee941b 0x19fa507c6050575 0xf42508c47d0bfe) (w 0xc140ff47818f02 0xc7418581fe9427 0x285e2ff8682942b 0x149c4e94a1988f6))))) (q (q (q (q (w 0x33c14949d38ce2 0xa4e2dd8556819f 0x1a8a50dc38108fd 0x1b7c0094a1d8c02) (w 0x278436f46e18dc2 0x3fc24d46df8026 0x287e1c0847a93c3 0x27ea510c4fb0a75)) (q (w 0x134429d49fb8b4e 0x19c429386b69447 0x289e22f8498944b 0x27e2514c66b0d5d) (w 0xcac50149f982da 0x1a7c35182370b92 0x28ae14182be9407 0x1262516c9bf1149))) (q (q (w 0x3fc2144a2f8c0e 0x10a615d82bf064e 0x28c614e86010d05 0x2da38ac7c90e29) (w 0xe542424a3384ee 0x20bc281883c946b 0x28e61a186b6946f 0x1ae442a89bf13e1)) (q (w 0xb341688853107e 0x254432086570326 0x25464a886410ca2 0x121a4f8c62f0cad) (w 0xa0c2144a3b89ea 0x6b412284298a66 0xb4c35c806702da 0xe9432086510cae)))) (q (q (q (w 0x53a4a8c19312a2 0x46c4728a3d8256 0x226c22f849901fe 0x23241cb83a311f2) (w 0x5b41bd8067135e 0xb4c0d682450486 0x1904033816d0cae 0x23964a883a51152)) (q (w 0x239247cc2d30cb1 0x35423e48e58c5a 0xbac174862892a3 0x12fe25f862885d7) (w 0x53c0ab80cf093a 0x10a424ec1f7021a 0xa542be816d0326 0xb4c0d68243048a))) (q (q (w 0x19e4033864102da 0x18b432b862d11ca 0x196c3cb44298c82 0xb94192465b87a2) (w 0x19ce3398a38947f 0x48a51cc2450149 0x290e1698a418112 0x2e42278a2507c5)) (q (w 0x7e411d82450486 0x290c0d64a45810e 0x19c1bd816d135e 0x291e12f8358935f) (w 0x23fa214c6c10851 0x18c432b4a498c22 0x1272526c2cd1497 0x193c0d682450486))))))) (q (q (q (q (q (q (w 0x19e4033816d05a6 0x26b224eca4d135a 0x190424e4a4f85a2 0x14fa24ec8e50afa) (w 0x29143ec457d82b2 0x26fc3608854948b 0xb341688847107e 0x294624e84290326)) (q (w 0x13ec29d81591489 0xe8c32b860d0d6e 0x13442bf837b0486 0x27c44228a0110aa) (w 0x211c472864114a2 0x26bc2148397093a 0x1b144e688548aff 0x211422f857f107e))) (q (q (w 0x12742148397108e 0x10a63208a5113e2 0xab224ec3111425 0x2934214457f831e) (w 0x10a632089ef0c82 0x1512472c64113dd 0x1b5445b49af8a36 0xf124f8c8e50852)) (q (w 0x1b044f84a138102 0xff42f949f191ca 0x16ec19d4a458bf2 0x19ac18a868b06ce) (w 0x294e0c5891494a3 0x2e252ac0a302a9 0x154c2c34a57813a 0x23c0a34a598c82)))) (q (q (q (w 0x29762ed81fe94b7 0x297e2378511093d 0x1272530c63b0555 0xaaa531c3151192) (w 0xc5c0ff4a6581aa 0x1f343b34a67860e 0x170c2e289588ecf 0x29ae301857494d3)) (q (w 0x15da536c4c70a85 0x16c0904a6f8336 0x29ce078857e94e3 0x153253ac26b06d5) (w 0x29e62758a778896 0x23d253dc65f0d3d 0x245247ac843109e 0x29f61b3836d04ea))) (q (q (w 0x151a53fc4ed0a99 0x2044d84a8189be 0x48401c811c9507 0x2a1632089ac8073) (w 0xa9a543c6d50cb1 0x29ac24c4a8981da 0x2a2e09682ec94d7 0x1572546c5c10b01)) (q (w 0x18c0d64a8f8b52 0x16b43454a918486 0x224c22f88a09527 0x25ce11e8972952b) (w 0x25ca54bc05d0b0d 0xdb415582b1051a 0x2a6605081568563 0xaa254dc0f50911))))) (q (q (q (q (w 0xab254ec60f0c4a 0x162a54fc60f0c4a 0xff42a64aa18c92 0x1bbe37780129547) (w 0x15fa552c6450b05 0x63c153457f8c76 0x2aa61d483c2954f 0xf0a555c9fb0d5d)) (q (w 0x24541b54aad88aa 0xc6418481fe955f 0x2a361cb8a8c9563 0x10841e24ab38d3e) (w 0x2ade2a98580956b 0x1a8255cc03d0911 0xea45564abb8cbe 0x1ac42ea89fa957b))) (q (q (w 0x19cc4948abf8d6a 0xdb2494c6450b9a 0x1572188c31104ea 0xd0c3584ac18c3a) (w 0x1a2a561c9fb03fe 0xaac15886210b42 0x1ad2158c31506ce 0x23ba359c6b30c2a)) (q (w 0x10447346b58866 0x239e02f8a388083 0x19da477c16d1521 0x168c2f046778b4e) (w 0xec61bd83b08bc3 0x6b223ac37d08e9 0x5b40d741ad82da 0x6460b58190835f)))) (q (q (q (w 0x263a484c16d1211 0xba4067498f8b46 0xba60b58972819f 0x16aa474c0ed11d1) (w 0x5940d145ab8b32 0xe0e1b883828347 0xe7a1cec3730739 0x166c2e5439f86e6)) (q (w 0x171e2cd85c68b97 0x15422e4c59b0b91 0x58c0bd45518b3a 0x5f60b1817c82f7) (w 0x26da253c113094d 0x18cc14949738c72 0x26de31e8a9a8527 0x27ca4c8c3791321))) (q (q (w 0x142420e49f383ea 0x28e62cd8a68883b 0x2942165c6310595 0x58c2af4a518c66) (w 0x1bae37580128abf 0x4a371c6e30025 0x1cf40f740138dd2 0x1cf639f81ee8dd3)) (q (w 0xf420f7c74303dd 0x1dfc1e8473f8efa 0x1df63c183d08e87 0xf423bfc78507a1) (w 0x1e9c2a843d18f0e 0x1e163d585508f07 0x15423c3c7a50aa1 0x1e8c2a847a58f52)))))) (q (q (q (q (q (w 0x1e8e3e786688aa3 0x19a23d3c7d30cd1 0x1f4433447a98f96 0x1d5e3e487568cd3) (w 0x1ba23b8c7c90ee1 0x1f2439f46e98f92 0x15463e485508e7f 0x1b8a394c7cd0e51)) (q (w 0x1f3439e46e38f9a 0x1d0e3e687428e7b 0x1ea23c3c7cd0f0d 0x1f1c38147a98f9a) (w 0x1cae3e3872a8e07 0x1da239ac7c70e69 0x1f1c3ba47698f8e 0x1e0e3e387828eeb))) (q (q (w 0x1efa396c7c10e59 0x1f043b547ab8f82 0x1dde3e087768ed7 0x7ba009c7c10025) (w 0x1f043be41ef8f82 0x1c1e3cf87068efb 0x1c9238cc79f0e31 0x1e7c3b647258f3e)) (q (w 0x1de63cf87788edb 0x1e723c5c79f0f15 0x1e7c375479d8f3e 0x1dfe3cf877e8dd7) (w 0x1cc23b0c7630ec1 0x1d8c38d47318ec6 0x1cee3b1873a8e37 0x1c2237bc7630ded)))) (q (q (q (w 0x220401247098ec6 0xf661ec80248ec7 0x921bec37d0049 0x1fec012437986f2) (w 0x1efe43f80248f3f 0x921b7c36f0049 0xdfc012437b86f6 0xf561ea802486ff)) (q (w 0x921efc3df0049 0x21bc01247c19056 0x1f2642c80248f8f 0x923e5c8890049) (w 0x21cc01247cd911a 0x1f4643c80248f9f 0x923e9c8770049 0x8c1f140259086))) (q (q (w 0x1fee3ff83e28047 0xf8a00cc01907c5 0x205c3fd401f803e 0x1d8e40b876287c7) (w 0x1e7a067c16f019d 0x20543df479f82c2 0xdbe3fe836e8f7f 0x1e121bfc17106fd)) (q (w 0x5a43d2478582d2 0x15460b485508f4b 0x1e0a3c3c1690f0d 0x1fbc3e0478382d2) (w 0x1f1e40187c68f83 0x1f2a3e4c7f70f91 0x208c3e647cb903e 0x1f3e40387ce8f9b))))) (q (q (q (q (w 0x1f4a3e8c80f0fa1 0x1fcc01247d39016 0x1fee35f8a50804b 0x131c3118a8f0d09) (w 0x1ffe31c84850912 0x2712415c0771579 0x2212421c287050a 0x231400c801f0046)) (q (w 0x11541c783c490b3 0x16bc22885f090df 0x144c28e801e90e7 0x21e6141829c90ef) (w 0x21fe0c2828f0559 0x150a440c5cd0be5 0x223628e8889888e 0x160c2d881a713f5))) (q (q (w 0x19142e688810d5e 0xcfc1b54a518aa6 0x118c23089c294d3 0x262e4c5829c9387) (w 0x65e0cb819d1389 0x7fa548c66b0d61 0xd8a134c27304d2 0x66c2b94273864e)) (q (w 0x261627f89849537 0x2a2a55ec0e70f8d 0x58c0e14ac5851a 0x11bc4ea4ac782ca) (w 0x34a4eac66d0a4a 0xa3c564c4710222 0x162a565c0e70256 0xfbc2404acd874a)))) (q (q (q (w 0x2b4614582bc959f 0x11ea569c0d508fd 0x13fc29d4ad58992 0x14b45484ad78992) (w 0x2a4256dc64715b3 0x7bc3a94add8c8e 0x26c0ab43038606 0x14b41a08adc8ea7)) (q (w 0x13ec3514adf8d7e 0x2b8e0cd857495c3 0x2b96295852510b1 0x6400f80230f91) (w 0x2ba630082ba95cf 0x1f32575c199057d 0x2bb64668019003e 0x2bbe046807d0175))) (q (q (w 0x1a44578c4c708f9 0x2bd61a0836895e7 0x24f257bc08f0165 0x1a044634af98226) (w 0xbfa57dc5990b3e 0x7bc3ae4afd8e9e 0x19fa57fc2d7066e 0xa243044b018b3e)) (q (w 0x2c1629584a09607 0x1ada583c6630d05 0x18f407e4b098c8e 0x444089888481fb) (w 0x8ac11686a09617 0xdd41b8847a961b 0x8ac11686a4961f 0x167c2cd86a09623)))))))) (q (q (q (q (q (q (q (w 0x8a45748b0c9627 0x1b2457a4ae98456 0x1d26374874895eb 0x1cfc3c44b1584c6) (w 0xe9424f4789887e 0x1aec4e04b178c92 0x2b7258dc5cd1633 0x91c4e44b1d8d76)) (q (w 0x15d258fc16d0b46 0x8a41604b218c0a 0x16645804b238456 0x5940b181c49603) (w 0x2c9e1028684964b 0x21aa594c2f3160d 0x14c2ba4b2b8a5a 0x2cbe2e688be965b))) (q (q (w 0x234a596c0511659 0xb7c19b4b318a5a 0x2cd62e685f89667 0x2cde44386d110ad) (w 0x2ce62cf859b0d3d 0xcac59dc6670d45 0x218c48f88ca967b 0x1b444354b3f918e)) (q (w 0x1b244694b418d76 0x1aca5a0cb4110d2 0x11642fa4b438b9a 0x2d1e1d28580968b) (w 0x1aec56c4b498b9a 0x11a448d4ad98c8e 0xde25a5c63d1237 0xbc0e24b4d808e)))) (q (q (q (w 0x2d461f783d0969f 0x1ada593c207164d 0x207c5314b538b9a 0x17342c44a63862a) (w 0x5ac5a64b558c8e 0x2b9e4328ae6969b 0x24e25abc6670d41 0x18dc18f8b598b6a)) (q (w 0x2d761ff804896b7 0x2d7e04f8449016d 0x2d8631b86bb1239 0x23825b1c02306f5) (w 0xda25b2c3e707d6 0x1b241a08abf04ea 0x2da63e285c896cf 0x1d125b5c5cd0b05))) (q (q (w 0x2d6a5b6c25304b2 0x7c3e74b6f8d76 0x2dc645280230032 0x173425486230b01) (w 0x187435b4b73874a 0x2dcc2c088ef16eb 0xe9432485cd16aa 0x2d56230847a91df)) (q (w 0x2dde27b84e310b1 0x12825bcc66f0d21 0xaf25bdcb0b15ca 0xcec55549bb9376) (w 0x2aae364827504d6 0x29125bec66d10b1 0x17345558b7f8b9a 0x11a458b4b818d92))))) (q (q (q (q (w 0x3fc1cb84a0962f 0x2e161d283c29707 0x2e1e221844d10b1 0x2e2604f84490169) (w 0x2b0a5c5c66f0d15 0x2d6c56e89c10496 0x27242da868a96b7 0x7c5a64b8d83fe)) (q (w 0x1ab430e8582971f 0x16025c8c6c10b9a 0x10a45c9c6ad0c3a 0x2e463608b910b9a) (w 0x2bb256ac46115a9 0x2272576c8cd0046 0x17043524b958a5a 0x2e66296888a972f))) (q (q (w 0x2e6e292852b15cd 0x14fa5cec4c70a75 0x9ac0ff4b9f8876 0x5ac1544ba184ea) (w 0xe5c2544ba382de 0x2e8a5d3c0ff174b 0xe9c5b14ba98626 0xe241e24b638742)) (q (w 0x2eb617d83589757 0x6b24ddc32f1375 0x2ebe2c38581048e 0xf61e1803d0775) (w 0x5cc5d8c19b0385 0xe2422783bc9767 0x11c41be407d80fa 0x9b404e80b6976b)))) (q (q (q (w 0x17541a286ae976f 0x18fc36086509773 0x2ef629686b69777 0xe725dfc17303bd) (w 0x1db43db4bc180aa 0xc43dbc5ab0706 0x9825e1c47d0422 0x67c15d47498e92)) (q (w 0x68415f4bc5865a 0x10442068570978f 0x2f2e2d486849793 0x2d225e6c523093d) (w 0x27c42c14b498c8e 0x18fc34a89f18b02 0x2f4617c8680979f 0x19624dbc38b136d))) (q (q (w 0x16b43484bd38dae 0x147c220854a97ab 0x54412480a497af 0xf6c28a8bd982a6) (w 0x1956361865497b7 0x1f025eec62f0911 0x47409080e300ee 0x204078812297bf)) (q (w 0xac631b82b097c3 0x42c3e04be38da6 0x1b3c3444be5820e 0x2fa623a862897cf) (w 0x2aaa5f5c12b0f81 0x1562555c6450b9a 0x16c54b4bed8b52 0x2fbe2d785fa952f)))))) (q (q (q (q (q (w 0x28a25f8c1090f81 0x26043454bf38d7e 0x26064fe831b06ce 0x23a25fac07706f9) (w 0xa3c3e04bf78c76 0x2fee03d87c097f3 0x2be25fec1070f81 0xcec1b34bff89f6)) (q (w 0xbbc5e54c018622 0x47402c81229797 0x301636489629807 0x2ea603ca9f0ab5) (w 0x10541cf4c09811e 0x182c30b855a9817 0x303e0c582a6981b 0x30462d8818b0aad))) (q (q (w 0x10a62c084290b05 0x194a609c5530aad 0x1ec08c4c158d82 0xe2c2424c1781d6) (w 0xc6c27a89189833 0x10ee21d85aa9233 0x306e32085530851 0x120a20fc41d083d)) (q (w 0x9045334c1d88d2 0x27f41a083670d66 0xbec5938358983f 0x308e22a854a9843) (w 0x12c625684b108f9 0x30960b281670575 0x309e36d851b1845 0x26c2614c32f1115)))) (q (q (q (w 0x4342514c2b80fe 0x30be2688b0e985b 0xdba618c31b0d19 0xa0c3044c338192) (w 0x30de1bb8375186b 0x55a61cc5d50d65 0x30ee359824d849a 0x222a619c0f31865)) (q (w 0x18e42434c3d939a 0x150e22a8542987f 0x28d2620c6330d19 0x7bc3d140f981f2) (w 0x1aec61483548f47 0x28d6348868905de 0x46a614c45b0a91 0xe8c2c04c4380f6))) (q (q (w 0x311e32285d9188b 0x31261648185054d 0x312e32285cd0d59 0x31361ba83731399) (w 0x14d459382291369 0xd541a9829d0cc6 0xa0c17c89d90c12 0x1c43d87f906ea)) (q (w 0x1d02003c3770022 0x123417881050e1a 0x44006887b0ff2 0x4616d8b02801b) (w 0x23fa4dac37706ea 0x313e4368b0388d2 0x46a621c0eb1885 0x11042a24c518102))))) (q (q (q (q (w 0x2d1e3248b4698a7 0xdcc24c4c558aa6 0x18cc3444c5786ea 0x316e3358c598b5a) (w 0x1aca62ec1cb0b05 0x263262fc5d30a3a 0x131c587498d8d8e 0x21b2631c86d18c3)) (q (w 0x21fa630cc6109d2 0x204091487f8c76 0x3146628836e98cb 0x11a4633c63912dd) (w 0x31ae6318c3318d3 0x25ba636c21f0321 0x3fc31c8c5101a2 0x30cc1ba83730932))) (q (q (w 0x318c635887112df 0x31ae18d868e98c7 0x30fa637c27b12c5 0x30cc4b7887108d2) (w 0x30ce044811e92df 0x21c2638c2cf1481 0xdcc07f810d0932 0x4ac6284c7386ea)) (q (w 0x24be324892e98a3 0x30c635f86331861 0x21b45698c7318a1 0x318c1b8837512de) (w 0x61416182a692df 0x314629086b295a7 0x318e2e9852f0d65 0x5ea46bc63511ad)))) (q (q (q (w 0x154c4b94c738e56 0x31de169865698eb 0xdd463cc65d0c11 0xdc08d4c7b86ee) (w 0x2ee263ec0eb028e 0xcbc1a94c7f8cd6 0x320e16682aa9903 0x1942642c0850231)) (q (w 0xffc2444c878c82 0x30bc4364489890e 0x322e12f83569913 0x3052641c6311905) (w 0x18b45dd4c158c5a 0x323e32f893e991b 0xb44648c6d90cb1 0x3256647888a9927))) (q (q (w 0x128a64bc4c70a89 0x128264cc49f00ca 0x323c5cc4c9b875a 0x293a64ecaf909f6) (w 0x327442b8a4f8c86 0x18ac3668650993b 0x25bc64e8887193f 0x11bc00f4c9d8c86)) (q (w 0x25c425284a10846 0x16c03186430786 0x328e2d685569943 0x155a652c1850559) (w 0x42c0ab4ca78546 0xf0c4c883c49953 0x25bc43e845500ee 0x215a655c8750daa))))))) (q (q (q (q (q (q (w 0x140c32f82d1127e 0x32be31f89ee995b 0x221c32c8cad1116 0x32c61c58554995b) (w 0x222a4dfc19b137d 0x18ac328863f189a 0x32ac64e8871195a 0x32ce13e85f8995b)) (q (w 0x30f265ac503191d 0x30f61ba83730d82 0x18fc65bc62d18ed 0x5cc06a87fe9973) (w 0xa723ffc29b053a 0x30f46564cbb81aa 0x30f664e88711956 0x3fc64ec0ef0235))) (q (q (w 0x3fc08d4cab98ae 0x30bc35d8886995b 0x31344458cab10da 0x7a626c96f00ee) (w 0x18d42784cab8a56 0x3418144f188d2 0xd5457489b5040a 0xcbc43d87f906ae)) (q (w 0x18d40778a3a801b 0x19e400649b588d2 0x28ee06a811a801b 0x26d44368cbd88fe) (w 0x340ac87db00e2 0xdc41ba83490dba 0x222c438810f0a66 0xdc41ba8cbc801b)))) (q (q (q (w 0x43c65ec0770fb7 0x12842608caa997f 0x32fc43683a709e2 0x472260c10f10fa) (w 0xd8a278c2c501ea 0x13c46444cab922a 0x221c32f8c371082 0x43c00688570982)) (q (w 0x1282006c88b10e2 0x1a5408783a71732 0x25bc6268871001a 0x1744bb400d987a) (w 0x131c06a811b0636 0x221c3358b0f08fe 0x43c1b88375185e 0x221a260cc4f0c8e))) (q (q (w 0x30dc32f8977936a 0x222c08784f11082 0x32fc43644c18982 0x12f400f44c18982) (w 0x18f449d83ad0912 0x13ec42084a101ea 0x21f432f8c8f186e 0xeb64bb8469021e)) (q (w 0x215c1d68b031115 0x1d416a43ad8982 0x25bc19087db023a 0xdc461e847f01aa) (w 0x26a444544f186ea 0x185432e866b1932 0x25d23edc6330d1a 0x43c27887db0c3e))))) (q (q (q (q (w 0x215c58784c712de 0xeb44368c2f110e 0x36006896f0982 0x21c462b80ff1979) (w 0x21b40858c9c875b 0xb1415844c180ee 0x341d684c08563 0x1dc08d400d92de)) (q (w 0x1306551868e875b 0x24f2278c6d30a8d 0x21b23edc10f0a36 0x3544bd893d81de) (w 0x1f6c438837112eb 0x26a6085811a92ef 0x3443a807712ee 0x42c08c400d92de))) (q (q (w 0x25de225854492df 0x54a4dac5191845 0x9042f84aa381fe 0x215c64a88869733) (w 0x13ec36d86cf0d8e 0x30f622a85450a9a 0x38c147847101a5 0x11b42434c4d8212)) (q (w 0x30f66308c3c989f 0x2e2a630c66f1741 0x8f42fb4b8b8b5a 0x32560878c9a9913) (w 0x319a437c08110dd 0x154c2ad4c9988da 0x327628f85449937 0x257a5f1c2c517c5)))) (q (q (q (w 0x18cc549495f8da6 0x246631a89189527 0x15c21380af17b1 0x1622057c1510236) (w 0xaf265ec649074a 0x33061418cbf865e 0x1962262c4df0989 0xbe414d4cc385a2)) (q (w 0x29646508bae998b 0x331e238892e9943 0x154c1d286431941 0x3326076811c9943) (w 0x330a665c0ff0579 0x24405d4cc38dae 0xc844aa4ccd88a6 0x19ac1908a92999f))) (q (q (w 0x17ec21285f299a3 0x191c35d8c7e99a7 0x21ec3fc874898ff 0x2d6e35d8b5a8e93) (w 0x17ca66ac5530aa9 0x4241b74cd78bae 0x1c42b4cd9821e 0x12545818870800f)) (q (w 0x241a581c37506e6 0x191c2518cd901e6 0x1a66cc63908d2 0x30f443a83270682) (w 0x21c462b80ff02a6 0x3458184fb19b2 0x30dc32f888b08ee 0x26da003c4f5110e)))))) (q (q (q (q (q (w 0x125443889b788d2 0x1bc2581c37506e6 0x15c040836f08da 0x315c07f81510236) (w 0x3d400689b710e2 0x1c4208b0309f6 0xc4c0768ad2800f 0x1c23d886c80af)) (q (w 0x1e1b88375098e 0x160a4dbc0ed0285 0x134423d4ad3835a 0x221c617893c9607) (w 0x306249ecc3d10ea 0x30bc436893d000e 0x24f661e8875110e 0xd144ed89750285))) (q (q (w 0xdc443e87fd02a6 0x222c49e8007001a 0x13ec62b80ff139a 0x30f443a8373092a) (w 0x31fc4ed497586ea 0x21f43fe86bb0d1e 0x25d4438893d000e 0x1d261018748985f)) (q (w 0x11fc06a83210285 0xdc41ba891b10da 0x25d44388007001a 0x1d22006c93d0c66) (w 0x5641a982290366 0xa6c51a832f13ce 0x1a2433382ef166e 0x30dc63d888b0d22)))) (q (q (q (w 0x344208283185e 0x19e40038c3d10ea 0x1e49e85ad0c66 0x128a006c38b1839) (w 0x128a3a4c46f0a4a 0x31b42aa491b88de 0x24f630886230ab6 0x32624bac4550789)) (q (w 0x1dc0904a3581ca 0x30763678954966f 0x19ac2d686bb0d11 0x2241e24c2f8c66) (w 0x3d431e82ac986f 0x61407182ac987b 0x2240904c7b8c76 0x326610e819098ff))) (q (q (w 0xafa5a4c5531691 0x8c3e34cd991ee 0x336e44b801f0032 0x2854562c3431589) (w 0x9dc13681ff13f6 0x128c1d78bb499bb 0x1f1a5dac6490942 0x271266fc0e101d6)) (q (w 0x2f1415f8329017a 0xa3415449c58576 0xe645004ce1830a 0x251e132894699c7) (w 0x276c2e882670be5 0x18ac32b4ce58d1e 0x19142c04ce78c82 0xfcc25683d099d3))))) (q (q (q (q (w 0x1734322858899d7 0xccc19a895899db 0x11e023819099df 0x33c62ab899f0436) (w 0x782679c0d51949 0x272415281e50476 0x7fc4ed8b7899eb 0x35c06c86ee96f3)) (q (w 0x33e62688a1899ef 0x33ee220844b003d 0x33aa67ec2e303fd 0xa74340802f0dde) (w 0x76a675c29b0d06 0xa7201bc03f006e 0x18e400641db9086 0x191c2378bcc801b))) (q (q (w 0x2f3617e86829087 0x1e2267fc0870231 0x14e433083eb081a 0x13443418685092a) (w 0x11e443c4d0188be 0x40c575817a9a07 0x1d143a086eb0e56 0x33dc25987a69a0b)) (q (w 0x15b4304829d11ba 0x8343424d0788be 0xf443a284d51a13 0x36406b8cf70dd6) (w 0x104c683829d0536 0x289c2b686090966 0x1e8a683c8dd08be 0x12cc68382f705f2)))) (q (q (q (w 0x289c22f856d0c12 0x342414d47a391ba 0x15424c4d0785fa 0xe7a685c103057e) (w 0x59c6624d0d881a 0x140c46e4cc582c6 0x59c0b282be9a1f 0x344e08e8d1181fe)) (q (w 0x5944d54d1585a2 0x117c3044d1782ce 0x346e68b87f49a33 0x1fc268ac0d51a2a) (w 0x35408e4d1d998a 0x345436088209a3f 0x34861cb849a9a2b 0x1e7a691c0d511f5))) (q (q (w 0x125a692c0e301e2 0x17d2693c6b709f6 0x1dd43de4d2988aa 0x261e36789869a57) (w 0x34b6304865f1041 0x482498c931092d 0x349408e4d2f81fe 0x349607f8d2f00ea)) (q (w 0x2a7c54e808919e9 0x204c0b085ad0aae 0x208267ac1850c6e 0xb3432c4d2f9356) (w 0x34ce0c582929a63 0x28a269ac3151525 0x1b269bc5cd0c8a 0x172c12f87c50dee))))))))) (q (q (q (q (q (q (q (q (w 0x15d41cc81c5158e 0x203437bc58d0ae6 0x208456d88051a6e 0x1fd461289ab064e) (w 0x59416482c50fda 0x58c005800502ce 0x34c440c81eb02d2 0x140b286f69a73)) (q (w 0x7ac0b481630016 0x2c67a87ec8017 0x208469c8adb100a 0x1fd46988819064e) (w 0x3094410866b1a6a 0x33d61938c248def 0x208437b880d1a6e 0x34d463083648def))) (q (q (w 0xc5469c881302c2 0xd9637b8d1b19ea 0xd9237bcd171041 0x1aec37b4cf58da2) (w 0xd961b28cf50fea 0x12a237bc58d1019 0x128a67ac6b70c3e 0x190c5254d1b8c3e)) (q (w 0x19546974a4b859a 0x1fd4318816702ca 0x59c68c46559922 0xb3432a4c9182d2) (w 0x197c281869e8cab 0x2eec65a88209a33 0x202452588050c62 0x19561b2881d0caa)))) (q (q (q (w 0x19543fa82c717a5 0x34be26888fa8cab 0x34c606a80f51002 0x34d6236812b0de1) (w 0x13ec2488c790d6d 0x1a0263cc16902ce 0x2e7449d4d398b56 0x1824400845d0922)) (q (w 0x59415f81691922 0x2243f6449182ce 0xd643c4825f0236 0x134433e840d12da) (w 0x1fe429d849509a6 0xafc07f82951022 0x19842ff816502ce 0x12461b2881d0922))) (q (q (w 0x17042e685791019 0x12443fcc49318f2 0x59c0b282bf02d2 0x30941938d171042) (w 0x12443fc853c8923 0x59c0b282bf02d2 0x30941938d171042 0x1fe6076899c8923)) (q (w 0x3fc24881590faa 0x12460b28167057e 0x20323eac2c91909 0x208424886450016) (w 0x204632a88191a2e 0x124430d860b1949 0x34c440887ed0592 0x1ac21b2c365103a))))) (q (q (q (q (w 0x349415f44918c8a 0x20460b381650592 0x14843638b431019 0x309441083270016) (w 0x206440887ed1a2e 0x2e1b288090caa 0x15e21b2c58d0ae5 0x20262e0861f174a)) (q (w 0x2014296864716e5 0x59415f80ff0016 0x204668b882102ce 0x59435988090d61) (w 0x2772404c64702d2 0x12a43f686110c46 0x15e42b983970b1a 0x5a40b285c10bc6))) (q (q (w 0x1ada2bcc6551032 0x191c40485791a36 0xc9c00588050a5a 0x59415f80ff184a) (w 0x2e68b882102ce 0x2e00588111019 0x15e607a83131891 0x332232ac42f003d)) (q (w 0x204607f8809858a 0x1fd40b38165057e 0x3b4624400b8016 0x2dce07681189277) (w 0xc4424e833b14e9 0x3bc6334a759802 0x182422e8801173b 0x34725d2c16702d2)))) (q (q (q (w 0x9445634c018016 0x1d5c19b8c24958f 0x59c14f80dd0e02 0x7ac0b1800f000a) (w 0x197c00587f103da 0x1fb2007cba51802 0x1bde13d8aab0dee 0x5a40b3863f1a59)) (q (w 0x27d23abc00f08be 0x324432f88210d8a 0x1d5c0078c010fea 0xb4466287f48d8b) (w 0x1b1600587f10d8a 0x20823abc5cd179d 0x2aac40649f593ce 0xf1c2e58af50ae6))) (q (q (w 0x1d743b387ab0706 0x208419b847b0eb2 0x197c3fa82ef0cfa 0x5946488c010536) (w 0x14409816102ce 0x7b40f5816902c6 0x3c22f800b0fe2 0x208437b8af4800b)) (q (w 0xa6c32f87f505de 0x5840b38c911802 0x2c3f881631026 0x20646128005001e) (w 0x131c50f40058d8a 0x154c3448555001f 0x163440686330b5a 0x7b63678c5883d7)))))) (q (q (q (q (q (w 0xe7a362c0ff1865 0x18cc5ea46f78ee6 0xe043d5c47b098e 0x7ac5638368974b) (w 0x2b1e0ad853c83d7 0x309419386d103d5 0x1440e87ed05aa 0xbbc0b486090cba)) (q (w 0x1fc468981630536 0x59c40c845f0016 0x2f3e35d8a9283d7 0xb3c3fa89e71042) (w 0x344c14d82ef03d6 0x1440e816302ca 0x5a40b386090cba 0x5a622f800b0fe2))) (q (q (w 0x1fc40b18167053d 0x5a60b480d50016 0x58432986151301 0x20740b4862b1026) (w 0x7ae0b482d1000a 0x594328863f13e9 0x7ac3fa81690c56 0x1440e800b0fe2)) (q (w 0x59c68a829e83d7 0x194e00587f102c6 0x1a320b4c16903d6 0xd9a0f5c2ef09ea) (w 0x18d40f54981859e 0x27d6290854683d7 0x208433581eb0535 0x1440e816313ce)))) (q (q (q (w 0x2c3f881691002 0x2ac20b4c16702ca 0x318454941eb8baa 0x58414d82ef06d2) (w 0x2c3f881631026 0x5a43fa8c25064e 0x586002881d02ce 0x5a600286d11039)) (q (w 0x2082400c0890235 0x5a43fa89e70d76 0x1440e816502c2 0x1532002c00b0fe2) (w 0x331440e41618846 0x5a61cb83c082cb 0x20760028a4f1009 0x194c328862b02c9))) (q (q (w 0x1fc4321881d0fea 0x59600288050016 0xb3c329c07f0245 0xe3c04083c08feb) (w 0x20860848cc6903b 0x12844b8846f0ca9 0x1e7c0878a97125e 0xe942c0881d1042)) (q (w 0x201440986490aa6 0x10942f04005800a 0x1a2232ac5f30bf6 0x13ac260479f89ee) (w 0x201618d89788983 0x18a2409c5a90be1 0xbac067812f0cee 0x18a606a880085d7))))) (q (q (q (q (w 0x1fc40b1894d1a22 0x1440646778016 0x1fb40b288190b1a 0x344408d40058cee) (w 0xa7c06a8b2500d2 0x1fc40b386770fda 0x1600281630016 0x1e0a005c3770f49)) (q (w 0xddc3c2416386ee 0x59e1bb855082cb 0x34da1bbc3770f0d 0x1b4440245518d76) (w 0x1e0e363888c8cef 0x10a23c2c6451721 0x18cc5c544298c82 0x1e9631b895e8f0f))) (q (q (w 0x26da3f6c6bb19a1 0x18ec67047f18626 0x20361648c7a900b 0x29d240cc6451701) (w 0x18dc5c6488d8d92 0x26de3228b5292bf 0x16162c286170b11 0x20322c4c63f1829)) (q (w 0xf5c40c480d851e 0x293e26a8b649033 0x51253ac64716b5 0xf420a2c3ff0806) (w 0x333a201c4c9099e 0x8c5c74b2589de 0x2d6e0b2860896a7 0x1b7a5b2c0d905fd)))) (q (q (q (w 0x1af44e046df800a 0x2e2e3638c289703 0xaea200c4010d1d 0x15ca5c6c2d705b2) (w 0x8b41158a0f941e 0x19ac35f8490971f 0x43c08487cc8923 0x1d0c3cb850c9723)) (q (w 0x300644588cb17ab 0x30561e884cd08f5 0x309600286ef0dbe 0x30a6080828b057d) (w 0x318626a8a0508f5 0x14370870101b5 0x31ee1648c3298f3 0x5f2648c20302f9))) (q (q (w 0x38c08e4ca58e4e 0x176c35b4cc58212 0x42c08387d2998f 0x162c2d18a5c99a3) (w 0x5842a3458b8c8a 0x4040818c7882c3 0x3386277869094bb 0x344632385190951)) (q (w 0x344e22884ed0a91 0x295268ac2fb0d05 0x88467e4a55868a 0x5440a081430492) (w 0x144082422182a6 0x1282124c2bd0576 0x297a02cc05900ba 0x1a7a52fc649074a))))))) (q (q (q (q (q (q (w 0x1a8267ec6650a0e 0x1dec1cf4d1791e6 0x347657885449a37 0x349629e83e90a75) (w 0x280a696c643193d 0x1451c4a03800a 0x65e00281969473 0x4a370c0050dc1)) (q (w 0x143714013800a 0x270e00289c28dc7 0x1b92377c0050ddd 0x1437546e5800a) (w 0x1d1600287448dd7 0x1d023a3c0050e8d 0x143744741800a 0x1cf6002873c8dd3))) (q (q (w 0x25620f7c00503dd 0x145b64959800a 0x2c560028b1496db 0x2bfa181c0050605) (w 0x143d14aff800a 0x271600289c48f47 0x76a677c00519dd 0x1467541db800a)) (q (w 0x33de0028cf699d7 0x17ea002c0051a09 0x1aa2682c251086e 0x3ac4424d3185f2) (w 0x1ce40d14d3781c2 0x1bac3a24d3b8dd6 0x1e2412e89589a7b 0x87c10985f49a7f)))) (q (q (q (w 0x350e37086f29a83 0x35160bd86eb0e5d 0x1a926a3c5090d49 0x19044604d498a06) (w 0x7c3e94d4b8c7e 0x353645880230032 0x353e2d9844d0be1 0x2db26a8c6ef07a1)) (q (w 0x354e1aa83590652 0x13442408299142d 0xafc30285729aab 0x27626acc19b1aaf) (w 0x17ea6adc19f066a 0xffc2004d5d8b5a 0x7ae0f58bf28803 0x2a3e3128613151d))) (q (q (w 0x2fce1128223028d 0x1614505c16d1415 0x1cfc3c784d69abf 0xa740178d4489af) (w 0xb145f04d618536 0x2aec11989d89ac7 0x13542668cef12b2 0x31e26b2c2fd05ea)) (q (w 0x13f43c04d67817a 0x8b42e44d698a02 0x187431282ec9ad7 0x35be13d88369adb) (w 0x21c0658097027d 0x300c091811d0ec6 0xf5c0fa80d51506 0x168c22a85f08197))))) (q (q (q (q (w 0x35ce1b08d718b42 0x11f26bac0ff0239 0x1a3c4644d7789a2 0x35e62d084c709a2) (w 0x35e45a388fb1149 0x168c6b98d4d0196 0x16941f083dd07ae 0x32e1ad836106ba)) (q (w 0x16942d086391961 0x35ce28188da9963 0x32c6bcccb1112d 0x35ee06a894c8197) (w 0x31762d285a318b9 0x168c2c180670b01 0x1dd41cf4d7d8b4a 0x58c3c04d7f8f02))) (q (q (w 0x360e0788aa69b03 0x16842d386370d15 0x361e30d88e89b0b 0x1d8a6c4c19b0575) (w 0x300c08e82ab019a 0xd6c6c1863b01da 0xa0c6c440cd86ba 0x12326c1c32706b7)) (q (w 0x20dc03a812101fe 0x22ec1ae83271b06 0x32e066884f0196 0xaf407f80e10239) (w 0x213c1ae83270506 0x32e0658763019a 0x31e09080c70245 0xe407f83270579)))) (q (q (q (w 0x213c14180cb06ba 0x16346b740cb819a 0x35be30884a8819b 0x155c02382c70cb1) (w 0x7d436b862d133e 0x155a163c5a50b42 0x16942d082511766 0xb1c46280cd106e)) (q (w 0x140c6168b709b07 0x3534268853909f6 0x168c2f88d71086e 0x16841f083dd07ae) (w 0x168c2d386af119a 0x15641c08480985b 0x66c0e181730532 0x353446684d10d52))) (q (q (w 0x232461686db0d92 0x18e4319884f112e 0x360c30586110c76 0x94416388c5019a) (w 0x16841f083dd07ae 0x11ea066c8370196 0x33fa163c4d11aaa 0x15721ebc0ff01aa)) (q (w 0x18e42d285a10716 0x35560cd8a2a985b 0x71a6b8c0e50ec5 0x3cc0914d838336) (w 0x16942d089dc9b13 0x362e17a887893bb 0x1aba066c27b0199 0x18c0ab4d8d8c8a)))))) (q (q (q (q (q (w 0xe5c2c24d8f80be 0x364e3778d1a9b23 0x2322566c6491599 0x35f40d648d791ae) (w 0x7e45318d849afb 0x11c2aa4d959192 0x16840fa80478aae 0x35f42c14d978b4a)) (q (w 0x9ec6cb860b1afb 0x33445d829503f2 0x225a6ccc5a30b4a 0x58c3044d9b81ae) (w 0x367e34d86089b3b 0x125a6d0c0eb0231 0x3c43b14da38202 0x1840ab4da581c6))) (q (q (w 0x41c08e4da780ca 0x205c5f0837b01c6 0x36644274da9858a 0x13ec6d34da99b52) (w 0x22941cb80cb1242 0x33445d8da9075e 0xb1407a81188197 0x19402e8d99109e)) (q (w 0x17606588971b52 0x213c2c0860b1b0d 0x22ec2d285a31b32 0x29c202ec05d019a) (w 0x16946be40cb80c6 0x2972066c1f90b46 0x289c68e847b0062 0x131c274889708be)))) (q (q (q (w 0xd4c27d82f90a8a 0x1924452832f191e 0x94443e8397019a 0x233443286cf1192) (w 0x168422d85f10d8e 0x7d402e827f0b46 0x13ec4ef40cd83f2 0x6b4647806300be)) (q (w 0x219436788c90b0a 0x116c2f886c7119a 0x17413f85a30b42 0x277a22dc1f903ea) (w 0x116a030c06500c2 0x14c46c740cd819a 0x33a43248347035a 0x7f42d185810b0a))) (q (q (w 0x3342d283e107ba 0x18222dc05d03f2 0x3241bd406183f2 0x140c24d4045808a) (w 0x54c022899c94e3 0x21c1e28a7101fe 0x123c298806108b2 0x22c41f083dd102e)) (q (w 0xe5c0fa827f019a 0x7f41a388cd08b6 0x2b4a022c05d03f2 0x1144528649075e) (w 0x116c2d281f90b46 0x3ac070837a808b 0x19146be40cd8236 0x7e42d285a3008a))))) (q (q (q (q (w 0x219412889d0808b 0x25ac35b43af80ba 0x169c1d788cd0c8a 0x17443285a304a2) (w 0x3fc07687d4875f 0x64c4ec82c1109e 0x191435b8583064e 0x116e2d285a30b4e)) (q (w 0x23342818b471149 0xebc0ac87e508b6 0x17443285a50b46 0x3321d7c8b1008a) (w 0x1844528a7101fe 0x160c2c28649072e 0x5643f28085102e 0x168c466832f06ae))) (q (q (w 0x219445882510b4a 0xaea030c04500ba 0x29c60c9896b943a 0xebc466832f00c2) (w 0x213a030c05d10ca 0xd4c4ec82ef1512 0x160c1938193039e 0x18432286b718ba)) (q (w 0x9442d285a30b4e 0x186022805d10ca 0xd4c1778da5054d 0x169c32286b7064e) (w 0x17443282510b46 0x1140e581cf0352 0x32407b837a875f 0xaa430581530b02)))) (q (q (q (w 0xbbc14080ff054e 0xcbc64089ab0582 0x72c1d788cd068e 0x168c0c981a9039e) (w 0x16940fe81f9102e 0x174432804504a2 0x160c30589dc8193 0x1142d285a30192)) (q (w 0x160c3058ce08193 0xbbc17c81931192 0x168c2d3835313b2 0x219412885a50b42) (w 0x191435b434780ba 0x169c193832f119a 0xd1c42743af8b46 0x21941d780610192))) (q (q (w 0xcbc4b2406180ba 0x1612064c645119a 0x26f446643478b46 0x168c1a3819319d2) (w 0x13ec02e88650b4a 0x3cc6b8434780c2 0x248407f8897023e 0x22941cb84fb19b2)) (q (w 0xea40c981cf03a2 0x1141a38061074a 0x1140648582808b 0xd1c1cb83a5114a) (w 0x16942d1806109f6 0x235a022c05d10ca 0x16842d382ef05f2 0x1554007869080c3)))))))) (q (q (q (q (q (q (q (w 0x232444b863308be 0x169c17782f900c2 0x26ca007c5a50b42 0x1941d840c982e6) (w 0x2c404283c30236 0x35426381470082 0x2324192897b1432 0x18e43198381112e)) (q (w 0x3c06485570ab2 0xf740fe81f5091e 0x11414a85a50b42 0x102032c05d10ca) (w 0x131c06a814704fa 0x23241928a191316 0x18e43198381112e 0x7d406485570ab2))) (q (q (w 0x1742d285a103fa 0x4243b140b1852a 0x120406a811f021e 0x75c0c38381098e) (w 0x155c2aa869103aa 0x18446488970c66 0x229405882ef05f2 0x16942d085a700ca)) (q (w 0x2332032c05d10ca 0x18ec4ee40b1977a 0x74624982c08193 0x13ec290853d1161) (w 0xcbc1a688cd0d6e 0x75e2d185a7064e 0x169c193832f0161 0x43408c40b18b46)))) (q (q (q (w 0x235e16480ed068f 0x19603280c9109d 0x2c419786471199 0xbc417b87468163) (w 0x26f6366865892cb 0xbe464049dd85a6 0x2ef607682ac95a7 0x22c262ec0870785)) (q (w 0x195c36a8643145a 0xb3402e88650cb2 0x22ec0cd862d1b2e 0x28b60328837008a) (w 0x26aa670c4590be1 0xefa590c19b1642 0x2c826b8c459010e 0x22ec41b8d7d8b1a))) (q (q (w 0x219451688c5008a 0x3172516c05d00ca 0x9fc22c8a2d072e 0x17403281f903ea) (w 0x25163718944945b 0xb0442780ff0ff1 0x17443280b113b2 0x350e6a1806c8ff3)) (q (w 0x29ae1cd810314d5 0x1fe44528c291a86 0x11445d80a710fa 0x9440e181c70056) (w 0x11445d88370b1a 0x7e40fa806504fe 0x11445d819b00ba 0x3382022c065106e))))) (q (q (q (q (w 0x233402288c50d82 0x7d4032827f145a 0x1742d081f90b46 0x1760708762808b) (w 0x19607081071909 0x4dc0a786ab02a1 0x26c08580b50232 0x1984266867e826f)) (q (w 0x1aae07f8a3a84ff 0x1fe622f88dd08fa 0x25aa516c10d0941 0x7444b54a3b89f6) (w 0x7460cd832f1642 0x51a670c7470f89 0x5cc14d4d87898e 0xb4c1668d969b1f))) (q (q (w 0x366632f86809b2f 0x36a632c862d1b2d 0x190c32b4dab8dae 0x36be19786a49b5b) (w 0x21926d8c6cd1b51 0x36ac6d888c9191e 0x36b66d688a50a06 0x36ce2c488cd0c62)) (q (w 0x36b62c48dad1199 0x225c6dac4d10d51 0x232417c8dad0c5e 0x23346d588651b62) (w 0x36ae6d9884f0b12 0x36a46d5864f1b2d 0x193c36a88b08c9f 0x117c23d464f9b52)))) (q (q (q (w 0x36a62658a389b2f 0x225a6d5c2f91365 0x140c29c4b4b9696 0x36c60778bdc9b5b) (w 0xe608680391769 0x16842d180450be5 0xa1414d4db38d92 0x36e614482ba9b6f)) (q (w 0x36ee28285c30d3d 0x7126dec6e90f65 0x10dc2fa4dbf8ade 0x1d2e371874a9b83) (w 0x1b926e1c4570a89 0x1a426e2c7410332 0x3545304dc78c66 0x2d1e5a388ba94c3))) (q (q (w 0x1df63be879309b1 0xfb43be4dc98a12 0xb7616e81289b97 0x37360d1873d0e65) (w 0xcae198832b0e89 0x1b926e7c8e702ad 0x70c0e381030056 0x117c6304dd19852)) (q (w 0x375618983629ba7 0xb1408e4dd7864e 0x1d8c140857e9bb3 0x2b3656688ba9bb7) (w 0x31aa6eec097028d 0x26a2635c6d309de 0x20343b149a980e2 0x258a6efc07500fe)))))) (q (q (q (q (q (w 0x168c6944de18d96 0x22c645880450b42 0x116429e81590fc9 0x17d4694c8b1086e) (w 0x378e02285a10b46 0x379646688b10a06 0xb140228dd711b5 0x23243688d949baf)) (q (w 0x140c6f288651bae 0x31ea6cac8b1119a 0x237407f8dd781da 0xbdc0bc829a9bcf) (w 0x68c399873d0dc6 0x1a944e682330ade 0xcbc080810311c6 0x165c14189bb13ce))) (q (q (w 0x22c42818b3d10fa 0x146588d9a82f3 0x21e414d802f02ea 0x366e141887d0b2e) (w 0x37a6374874f0601 0x146f5c19b1851 0xccc6cd4ded9176 0x369c2c24def866a)) (q (w 0x17d422c80a511ce 0x16841ee81f90b46 0x2d9444b4da7808a 0x1bac0bb8cb1129a) (w 0x21f40cd8a6b1852 0x10544f0815696cb 0x2d9445d85c91b4e 0xf841ee85330a62)))) (q (q (q (w 0x22c468c8503091e 0x1d3c3a387c50e8a 0x1b4446482fd0dd2 0xc9c02282ef06d2) (w 0x213c6f78de510ca 0xccc19a85971b2a 0x364445d49e1919a 0x238c1ad8193139a)) (q (w 0x140c2d189e113b2 0x365442788b1119a 0x3fc6e749e1906e 0x276415f8459064e) (w 0x2244cb81930bea 0x1142d083dd0b46 0x14cc2988283059e 0x22c424783e107ba))) (q (q (w 0x21944f08d95109e 0x1fc6d043e19bca 0xabc5d988ba8a63 0x36124cbc61b0c8a) (w 0x213c1f086bb0642 0xf84305899693c3 0xae4690858a932f 0x7f440b81f50326)) (q (w 0x16942d089b90b4a 0xac6a141fd87c2 0x29ac6c18c290386 0x18f40fe88bb0336) (w 0x5641a78d01112e 0x7f6458887d0b2e 0x103424d80871959 0x97c26587e50efe))))) (q (q (q (q (w 0x354c29d853d1a4a 0x21f42cb81fd06b2 0x34f20fec8b101da 0x70c342802b041a) (w 0x165c1a785351b06 0xcb419488b110fa 0x13ec1d788bb0336 0x14fc1f58684902f)) (q (w 0x205c6a9877f09a6 0x22ec0cd8a6b1852 0x13ec28084fd075e 0x22c443e859703fa) (w 0x6e401a86ea83fb 0x40467c80df0366 0xfdc38382bb1a16 0x256430088f307de))) (q (q (w 0x285c341868516da 0x140427e85351652 0x2784464887d0b2e 0xd541a9825304b2) (w 0x23240fe8de31162 0xd6427883713c2 0x5343f280870171 0x132c4ac81430872)) (q (w 0x13ec29d8d25098e 0x265c0eb86b7086e 0xc9c196834b069a 0x21f42cb85a30b4e) (w 0x22c407683e1008a 0x37e17d82f305de 0x2d120dcc4c70285 0x75e02285a10b46)))) (q (q (q (w 0x7f645881590fca 0x25642698dc10a7d 0x13f40fe835704a6 0xbec06f8de30a02) (w 0x165c2d1803505e6 0x213c022887d0b42 0x20dc4f088c91162 0x1d8c0c181e4806b)) (q (w 0x19404287d50216 0x1140ac87e501bf 0x17ca0fec2c91162 0x16842d183f78d76) (w 0x11406f47d5808a 0x134c5cf40df8592 0x9741948958902f 0x165c1ac83550456))) (q (q (w 0xcb41ab499790fa 0xbcc17d874704ae 0x13f440b83d1132e 0x37c3f28de30a02) (w 0x1f5446480ed03fa 0x21f42cb8865006a 0xd642783e11162 0xb1402283411ba9)) (q (w 0xd642783e1006a 0xd4c194832d1b35 0xc6c1b440df806a 0x95e08186e483fb) (w 0x1d023eacc2919b2 0x1f544ec89978652 0x5dc0ba82530366 0x21f42cb829b01be))))))) (q (q (q (q (q (q (w 0x232206fc0350506 0x219406f82f907ee 0x20dc02285a10b46 0xf8206fc3e1006a) (w 0xebc6f643f79b66 0x21f42cb8329065a 0xd4c0d989d88fab 0x5dc0ba87d51373)) (q (w 0x1a2a3eac2830536 0x232435d86ad0c16 0x1f544f0c2ef05f2 0xfdc43280df09f6) (w 0x16842d185a7106e 0x258a06fc03507c2 0x219416786c9008a 0xfde06f83e11bc6))) (q (q (w 0x165c3eacc730e81 0x2d960d08a6a968b 0x80c683853506b1 0x1acc35d88c9168a) (w 0x168c1938329065a 0x2d1645884fb0506 0x40c080874b04c1 0xaf4114820302b2)) (q (w 0x2d141a9835513b2 0x21f414e829b005e 0x6c401a828307c2 0x22c443283f701be) (w 0x168c2d3886513c2 0x13ec01a83e10b42 0x1b24359403587ee 0xfdc27d80350682)))) (q (q (q (w 0x47a01ac5a307c2 0x4344ce40df81e6 0x56407687e504c3 0x229405888b106aa) (w 0xa6a1f0c865006a 0xd4c1fbc9d90366 0xf84427874b8506 0x219401a88a50162)) (q (w 0x924009870e87c3 0x14405e802f0e1f 0x21e424689d90536 0x235c42789e18506) (w 0xd540ac87e5010a 0x229405888b110fa 0x21941f08837006a 0xb140228dd487c3))) (q (q (w 0x29451e876291af 0x267408d80770102 0x28f619383dd03f2 0x26743f24b9f81aa) (w 0x21e40868b9e9767 0xf8419388d7109e 0x1a0a46bc035114a 0x20241f04b9f89a2)) (q (w 0xaf46d28dda995b 0x32b407f810f0212 0xb1446b8035114a 0x21f44f043e187c2) (w 0xf8442788d7006a 0x64c0cd8acc87c3 0xc0a46bc5a50b46 0x14ec102825309a2))))) (q (q (q (q (w 0x20dc458859706ae 0x22c40ac8bb293c3 0x27842638b4a959b 0x235c5c68acd0a76) (w 0x3b405888371162 0xf8401a88a5109e 0x278601a88a5021a 0x27841f082ef1275)) (q (w 0x1174579493b909e 0x27862d085a70c22 0x24bc45d80b106b5 0x20dc44b80d513c2) (w 0x14ec2638dc693c3 0xbbc2d085a7159a 0x22c41f082f91192 0xd445289e11276))) (q (q (w 0x18417c88c905de 0x2294086893b07c2 0x2efa030c865006a 0x2c44ec894d0326) (w 0x1d8c03a8865008a 0x229406a80eb01c2 0x1fc08c45a7806a 0x169e2d3880093c3)) (q (w 0x18603088651276 0x18407f80b10919 0xd445288651276 0x1d8a49dc80900c3) (w 0x43c0848da5154e 0xd445282c51276 0x24ee03083e105de 0x1d3c46683350dd1)))) (q (q (q (w 0x165c46483010d7e 0x10dc1de4aa78692 0x134416385390702 0x3843b183a7154e) (w 0x45c1b48035114a 0xbbc022832706c6 0x24ec42788b107c2 0x235c4ec8b8d00c2)) (q (w 0x3ac0ba8035114a 0x213c14180d5053e 0x2762163c3e11276 0xd445288d7147a) (w 0xb1e49d884f058e 0x7d407981911859 0xb1c44b846918ce 0x24ec41b8035114a))) (q (q (w 0x7d601a88a5021a 0x7d4163c2cf18fd 0x9cc15e489780c2 0xb3c1f082ef008a) (w 0xa0c07f806103ea 0x18649d884f112e 0xe9430285751175 0x235c25082bb072e)) (q (w 0x18427d8035114a 0x1d8c62180a483eb 0x22941ee81f915f2 0x4ac03084fb006a) (w 0x1721f0c15302ae 0x564645405d81d6 0x18427d83e0912f 0x18419381f480c3)))))) (q (q (q (q (q (w 0x377c08c4061906e 0x7d603082c901da 0x1840fa85a7109d 0xc9c0c989d883eb) (w 0x18416381f487c3 0xd601a88a5021a 0xd5c69484fb075d 0x75c3f2815904be)) (q (w 0x20dc2c688bb0bea 0xd402285a10b46 0x186458864f118a 0x213c141800f0539) (w 0xa6a0ebc0d501da 0x24240ef8173001e 0x4ac5ec815308b6 0xa0c02283dd0ec6))) (q (q (w 0x6c44278179119a 0x116457741f580c2 0x34f222dc045075f 0x40412e822905e2) (w 0x123415d835706aa 0x2940ac8157064e 0x7d4013845b0fca 0x21f42cb83dd03f2)) (q (w 0x213c22f82831a16 0x13ec03080891162 0x22940eb8c7b1bc6 0x116405c41f580c2) (w 0x18403a80450136 0xa6c06c8b4483f3 0x5640078355053a 0x7d46f181f90fca)))) (q (q (q (w 0x213c1418179119a 0x1840d881d718f6 0x2efa007c8b1114a 0x35402e894d00ea) (w 0x3643724179808a 0x64c0bc880083af 0x375c42780b113b2 0x36b2007c061001e)) (q (w 0x1b2446488cd09a2 0x17d42f984370da2 0x22c402285a10b46 0x5e60b9894c8163) (w 0x35402e807503ca 0x213c61982cf008a 0x17641b82cf1bae 0x3c43280b11149))) (q (q (w 0x168c2c68b4683eb 0xd432788c50b4a 0x3c43281f500ba 0x1840588864801f) (w 0x22ea02ec0c9006b 0xafc194832d0f46 0xa0c2468ce91a16 0xe5c24b8503119a)) (q (w 0x16942cb85a3144e 0x117c00780ff10fa 0x17442740619162 0x28ac427406180c2) (w 0x1140f1819300ba 0x2194167800f01fe 0xd4044803500c2 0xd408688a4806b))))) (q (q (q (q (w 0x71a007cd79001e 0xd61cf804f00aa 0x1254022c0531acd 0x176003845f11ba) (w 0x2a42030c0330391 0x1b7c23d40b18d7a 0x7d61cd84988193 0xf441c184ad16a9)) (q (w 0x13451341f98ede 0x6760ce839b038e 0x9763b783831829 0x12541eec41514f5) (w 0x26c1d8445b8a12 0x165e1df80b9085a 0x12522d0c3cd09b1 0x35ac5ab45a39a1a))) (q (q (w 0x169e19585090b4b 0x16963de85a50e81 0x193e26686610d05 0x1e023b1c79b0a19) (w 0x349429d840d0992 0x1ef622f853d092a 0x4bc22b8cfb0d69 0x259c0a985490d66)) (q (w 0x115e00785210d96 0x1f9626f84ed15cd 0x124241bc0550389 0x1e3c26c44918682) (w 0x213e0c985868f1f 0x2196348865d0d3d 0x22dc43ec6cf1649 0x1ecc3318d38914b)))) (q (q (q (w 0x22c6266873f12b2 0x161a45dc6630d01 0xdc436f48c58c2a 0x1cfc458878e9193) (w 0xb040cc8d928f1f 0x1a82458c32f03a2 0xf240fc48cd865e 0x104c62b88b091af)) (q (w 0x712458c45f0932 0x1cbc0cd8d831922 0xe0a49dc6eb1b26 0x32440e34a3d87ce) (w 0xfb436f4aa7838a 0x2bce01686de959b 0xcbc68b856f0581 0x1b8c6c987970a1a))) (q (q (w 0x79c19b4b258826 0x1bac3ac875505fe 0x2f4443147558dc6 0x37a25a2c5990b3e) (w 0xc5c55f4b47840a 0x374c1e84b4b96ce 0x2ece28385090cbe 0x1b7a46bc3cd11ad)) (q (w 0xd145144bbf87ce 0xeea514c6450bb6 0x1af44fa4c1588aa 0x30b6363894a93eb) (w 0x115a621c0770f95 0x15a430444578682 0xf342578cfd073e 0x1da43b8879109b2)))))))))) (q (q (q (q (w 0x1b7c1c180c30eca 0x125402983ed000e 0x315e08086de8ed3 0x1da646e845f0ed1) (w 0x35fa645c00718ad 0x278c01680331b7e 0x32b62668a7b082a 0x66c4308b970b09)) (q (w 0x117c24a83970572 0x302c3524b978326 0x2db43bc832f03a2 0x7240e28b97167a) (w 0x14c3b4802d0066 0x32b446e845f092a 0x125402983ed000e 0x322a3b4c8dd08be))) (q (q (w 0x2152605c05307da 0x322e424885313ea 0xe7c30487790015 0xf361e684af195b) (w 0x22dc658cced1159 0x7140c9819b182a 0x2374605802d0066 0x117c24a83970702)) (q (w 0xbcc3c747698ed2 0x22ea3c7c4cd12b2 0x272c36f48bb85e6 0x217a4e5caf30336) (w 0x11fa605c86b185a 0x1da622f847d0ed2 0xf346bf84151a8d 0xcc0e282b9056e)))) (q (q (q (w 0x4044e58af30dbe 0x117c24a83ed00a6 0x1db41c143cd91ba 0x1b4c1b6476d8e5e) (w 0x37844694d01862a 0x22da680c2c51a02 0x340668088b5123e 0x214c42a852109e1)) (q (w 0x7241288d011092 0x40457986df0066 0xfb42638007079a 0x237422f849500a6) (w 0xcc6df839e879b 0x10543c089e30eea 0x117c24a805314f6 0x115c42a4d0191ba))) (q (q (w 0x340422bc8091092 0xfb426380ff000e 0xf361e684cd11ba 0x1da41e6810115e5) (w 0x11f423f83ed000e 0x237422f849500a6 0x5cc15b81c4879b 0x1a0407682ef055e)) (w 0x232c3638c5b118e 0x11f426388dd1672 0x1824140863b0b32 0x1da62cf845f0b3a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17614035677211269466238532514847277060),(3,67),(5,27112816739),(6,14765711573),(7,235),(8,53881573187643),(9,1805979735667294212),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,810728206269186100),(26,98531291680769657035685929),(27,6789194545579405975685),(28,1040453574143180962),(30,13960265861),(32,108313439240333),(34,2619734924631008780292),(35,9003074081739215569064),(43,12953493673),(44,122060220211335),(46,3468379745757710950404),(48,3837233542096905895941),(50,101166412357777),(62,112713230590085),(87,999914026577346708),(88,9408979023552627589310),(95,155035032051733),(99,12349235336),(100,227806659927785119396539711492),(101,12349399175),(102,896305396356022406),(103,12081062043),(111,959367885767114885),(124,14765695109),(126,117112082702469),(155,77682892686567403640914055),(162,112713163833498),(176,140752589652175),(177,26643054691),(178,27381252195),(179,26106183779),(180,13154451527),(188,11073396756),(189,1315075283132653572),(190,1315079681447600132),(200,810742502202318980),(203,2150190453584585897409895756611588),(206,31435871731119442756968455),(209,10847144907794660253702),(214,95668787273862),(215,126455515504774),(220,103364428988509),(232,4685941425714160476201),(235,119989023840511190087385094),(237,2150098844208105591415719610859524),(245,631425893670486598187381924002),(246,139104999973084),(247,1806001728584532012),(250,463918595878076423),(252,1010191112096354314850010677252),(254,1153060605781328048),(268,140753461969069),(272,70730351792705522560581780),(280,3355828239),(292,1252047979570151442),(294,1076482369484349590),(295,9408695258289840373902),(299,14647106643978392584196),(302,8275532635339373413657462557917188),(304,14429618321),(308,8633945523490613641361),(313,869298094524989503),(319,68726725238869),(329,139103388934308),(339,846777897163456660),(344,9445872482560035274900),(355,12953395350),(357,9482747974450886811784),(366,155037179830299),(372,1053947328648847525),(373,628949711360505988119847665819),(385,37480611392548597437677612),(392,1153027619828441261),(405,14905541226988472623148),(413,9408893426020367302818),(419,118209849229448),(429,56629010014249),(434,4464607518428148080678),(439,80273342496835),(443,26374619235),(444,887298196832829572),(445,896305396087570564),(446,950348591616016516),(447,124804368744580),(449,178125984538628),(462,1468220762757849094),(463,1468229558850871302),(470,10067542151),(471,11812348037),(472,1035945575865442438),(486,2150192938532936474532445558218772),(488,15053020595190753755202),(490,923326993851793540),(491,101164800729109),(492,932334193106534532),(494,572025878461669447),(495,986377388634980484),(496,12819161141),(497,119860593524899),(507,2287666510258040610857),(512,1153060606586691772),(513,123314344747336099095494722),(526,69824827482127),(527,38387453479846891496267846),(532,1121527164602957921),(541,13429720631351687086097),(555,8117436669632113803316),(557,572025877991931983),(570,981902380739747986),(578,120960574849172),(580,1098995421161300116),(582,4161183766),(584,1148557008704356545),(590,8633945525140149616802),(592,122060220711062),(595,17114521735),(600,52232909922324),(607,5213203264276220065956782671282351),(608,1153060607928934588),(610,9224385468831423414426),(619,262472305979671137239970709570),(632,1139534415682830529),(664,101166412382341),(673,140752589668572),(680,140204712976574),(684,15839297700),(687,21103644531929143014340069997037010948),(700,117110941851817),(702,436899746759057425),(703,828761849185075333),(706,130857387475110),(708,17114800312),(709,631419243840446821342454792354),(715,69521130771161211678630024),(720,12839492374438441771084),(721,98531217857769513719308294),(722,8032148671856337681366504849129516),(723,549957119701172210641203032638279221911596),(725,200118431744044),(739,1648386740300070990),(740,1648378493358686254),(741,1648386740299874350),(752,1144045712428351662),(788,11342626837),(807,68725584339004),(809,101166412365957),(810,9445877009802451091630),(812,17181909176),(813,12950091770787864870978),(820,14905536733288342437946),(825,1148553160883421371),(826,74357940935341590908985522),(827,16980222145),(839,1153060608667254972),(841,9002880406064584867988),(852,69827377725500),(853,9126993941),(857,1153061708313116862),(858,131401304367238),(866,101166412365847),(879,2804215883863232135172),(880,1751936540138848260),(881,1769950938648330244),(882,1787965337157812228),(883,9187496452391485522012),(884,1751958533056086060),(885,1823994134176776196),(886,3318039),(887,1842008532686258180),(888,7748447747163028619411),(891,1765467134257324038),(897,3252501),(899,3318037),(900,3350805),(902,3252503),(903,25994340371182922812669956),(904,139104663568468),(905,3350807),(906,3186971),(908,3318043),(909,3350811),(914,3318049),(916,3219749),(917,3252517),(918,3285285),(920,3350821),(922,3252519),(923,3285287),(925,3350823),(926,1769972931565568044),(927,14352044320389790793794),(928,1783483730447679532),(929,14499618272979467206722),(930,1819512527466643500),(931,1842030525603495980),(932,135254628819094),(933,292768064666509353),(937,999903580948406407),(938,20936679731121633869434561674052943876),(939,140204444541154),(944,3350847),(945,14757962765303624187982),(947,3219781),(948,37388208762539623824527412966795149320),(949,3285317),(950,161083554308100),(952,3187015),(954,3252551),(955,3285319),(956,3318087),(958,307041169819187842248950251586),(959,14942340130748496445506),(960,14610298737421724516418),(961,140202833838287),(962,1148554809681100897),(963,140754468438203),(964,32039854998555396720312336),(965,3318097),(967,170158797678754986357422421785728759742508),(974,3318111),(975,9445872513900345131213),(977,94294077224445336403391048912892987858681093609930758),(978,9335178524913699397813),(979,15053110685878018850874),(980,14499708363666732302394),(981,9335178504563673677892),(987,490934145456111620),(990,980480551227332701892322541600),(991,80273342496875),(992,756685010740740136),(995,954843394345042004),(996,864771401797632064),(997,1134987379439861884),(998,1143994578694602878),(999,963850593599782998),(1000,1035908187637710950),(1001,1008886589873487968),(1002,32038674249289998237212676),(1005,15101255815),(1010,1013431426019229760),(1014,17114833077),(1016,120959232549018),(1018,106114214690949),(1020,612541232543621205),(1021,77078356106882334946926754),(1023,7859195749650737307698),(1024,11342626964),(1026,846779546632364201),(1028,12953493654),(1030,12148088979),(1032,12953493527),(1033,140753461969005),(1035,563003284902903825),(1036,1148544912331382946),(1038,1622149),(1040,15503909011),(1045,15503990919),(1051,3837242545447534395399),(1057,140202431144134),(1063,1108012517094375463),(1068,1117012568181407864),(1074,626471413061253009550160543838),(1079,1843333),(1081,140753462108365),(1083,9408893443614701092999),(1084,4026966036),(1086,16980385973),(1087,828761848581095571),(1088,1153061708178972848),(1090,1116972980930379896),(1092,1153045214564942031),(1094,9408893426019897614498),(1099,436884902143926289),(1106,1144053405720756320),(1112,21103604038919223993110147059335446532),(1117,68726725025851),(1122,1130530515231228070),(1124,342311506039324676),(1126,69827176546369),(1130,463924093772251215),(1131,123314344738327800329027588),(1132,846777897163497605),(1133,69827377741886),(1134,51682885672982),(1135,95118830026900),(1136,563009333223923780),(1137,69825297276990),(1138,17181909223),(1139,113260906021007),(1140,134153372082354),(1141,1148536116574019782),(1142,468430990793293846),(1143,1148544913472413864),(1144,1153061708313116883),(1145,8254898198),(1146,1013432525396541492),(1147,51682885394454),(1148,17181909161),(1149,50583374045204),(1150,1148539965200285846),(1151,17114521810),(1152,103366240919692),(1153,116558367064148),(1154,123709488226454),(1155,1098995421160833157),(1156,126456656355462),(1157,101712879157288),(1158,130304208502836),(1159,130306355986516),(1160,134702322122872),(1161,101716972797992),(1162,1053948428495978658),(1163,106114214707336),(1164,140204712829121),(1165,1108007568822427798),(1166,9445881522748867182780),(1167,1148557007965921461),(1168,51682885673030),(1169,140754200477909),(1170,1148541614937571521),(1171,101716973256744),(1172,77380661348783180349800610),(1173,139104597328068),(1174,1108012517094514854),(1175,127008023134358),(1176,572017632124526614),(1177,968383332164452484),(1178,274854729019115366590001463342),(1179,101712879058984),(1180,9445881522748867313852),(1181,17281546148960425951236241232960208900),(1182,950367285595668612),(1183,69827176415297),(1184,9408979022453115945148),(1185,9113790554088039424148),(1186,3173137230899041058820),(1187,8633945523490613698722),(1188,14295867540),(1189,17181712604),(1190,3557064724),(1191,136905774579798),(1192,81919790981202),(1193,140202162569366),(1194,140754468700348),(1195,101709120962600),(1196,262470492037476332793191841836),(1197,9408915966558156980386),(1198,1153061708178522287),(1199,633901773896631307477961785506),(1200,9445872513898734166197),(1201,1153061705292906672),(1202,15089914069593136472110),(1203,1148541612990840974),(1204,1153060609606779061),(1205,69825297104934),(1206,9999908916),(1207,101165002981511),(1208,13758939272),(1209,15168348324),(1210,15101100168),(1211,123709958095053),(1212,140754468577468),(1213,47834460618772),(1214,9003002016999425859732),(1215,101166412488840),(1216,1153027620231151785),(1217,123709488152726),(1218,69825498669118),(1219,139104194666704),(1220,140754468847792),(1221,382843355748802580),(1222,17114603728),(1223,1144045712428294318),(1224,9445786931761113522373),(1225,1126021967399051411),(1226,10134519894),(1227,14610298723676822290476),(1228,1153060605781278896),(1229,1099002567046897797),(1230,10067542161),(1231,136905037201604),(1232,134155586904269),(1233,1121512867863625780),(1234,130855844028592),(1235,130855642464337),(1236,9933299847),(1237,69823350849574),(1238,16712122552),(1239,123709823836368),(1240,12349145221),(1241,4026966052),(1242,140754602959063),(1243,1148555359436914878),(1244,2398355985748044619813),(1245,69825297129494),(1246,16980582584),(1247,4685936918815998222377),(1248,9445881522749001547998),(1249,262468981064678267941168398340),(1250,17614360195767043513140630773060124676),(1251,9003074081733309276242),(1252,9335106447525834768546),(1253,257522660815430057745042259974),(1254,572010484829143110),(1255,9003029029246710292572),(1256,69823350833184),(1257,140202498285778),(1258,16980336855),(1259,1139544861311606980),(1260,4161183782),(1261,1139539361270186146),(1262,16980582569),(1263,9371945894126522908814),(1264,828755250236260485),(1265,32039854985043497856811012),(1266,69827377856604),(1267,69823350874150),(1268,134155586797605),(1269,9445881521099734106327),(1270,12818202662),(1271,17181909238),(1272,9187586565073077551230),(1273,9445804942310728138925),(1274,140204712927452),(1275,562985691710398496),(1276,101716705206406),(1277,1148555905367113890),(1278,9445786914167316676770),(1279,122058542899350),(1280,572010484829167686),(1281,314473646127153998484904353836),(1282,563017029805252677),(1283,32947139699609123953328172),(1284,81919790981188),(1285,8634116660276118233255),(1286,67623992074260),(1287,495453140528119846),(1288,563009333223923732),(1289,13960249477),(1290,1053946228801650850),(1291,68725651431484),(1292,563000536661000252),(1293,108307600261140),(1294,69825297104947),(1295,108308070047826),(1296,122602056810528),(1297,563003286044188704),(1298,1148553160883396798),(1299,47834460635158),(1300,1153061709319823535),(1301,3557081110),(1302,14899929286),(1303,47833453846550),(1304,563000534983155732),(1305,936843839980814476),(1306,1745043),(1307,9371909852130196578344),(1308,314470321470415540720478142508),(1309,122604069830694),(1310,178126320082948),(1311,9298023808193998979227),(1312,12349415572),(1313,16711491732),(1314,140753461944496),(1315,292766963879641105),(1316,17114767575),(1317,16711868597),(1318,16712122549),(1319,68725181653069),(1320,77380661335249838392287394),(1321,8633945526239661170850),(1322,1148539964663128218),(1323,936845491261546632),(1324,136904701427878),(1325,990895283725566097),(1326,3210030734989714432004),(1327,127008694296791),(1328,846777897163571221),(1329,869298644079460476),(1330,9002857885867424759829),(1331,1053948428361777314),(1332,9445881489759491457199),(1333,468430991934144519),(1334,1153045214564843613),(1335,495453140528185385),(1336,91817744515134),(1337,1098979476296319109),(1338,77078356106898279945904290),(1339,140752589652173),(1340,140754468741325),(1341,69827377872990),(1342,9445786914167585177762),(1343,140752589553869),(1344,140752589668571),(1345,1507461),(1346,16711999672),(1347,16711950520),(1348,103366442524836),(1349,1126004373065261234),(1350,1108012517093662791),(1351,107764153352301),(1352,9445881522749001416894),(1353,140754468946108),(1354,1035945576267300947),(1355,1108012517093875847),(1356,999903582626168967),(1357,495453140528414761),(1358,1022420481855627428),(1359,1022418282630906004),(1360,8781690634858913120422),(1361,122058542628887),(1362,1148548762367180966),(1363,88255421988844984502124548),(1364,127007552766087),(1365,9408893446911222489250),(1366,15101116552),(1367,77379886400858658216181922),(1368,9335106449725394895010),(1369,74357461319945091019423815),(1370,113812809744520),(1371,135255904018630),(1372,9002970490149545255045),(1373,69827377872958),(1374,7822234720708013883476),(1375,77380661402821425928437922),(1376,1130537662727880868),(1377,633902378211967181993612247202),(1378,1148555356550946997),(1379,10625761487302972407824),(1380,968371786755506323),(1381,14429888659),(1382,3431405182369356890116),(1383,490942942623146004),(1384,4160929811),(1385,572025876515299376),(1386,53332421550148),(1387,572010485097603104),(1388,140204712845502),(1389,1153061709319692478),(1390,9445881522747390746814),(1391,140204712845505),(1392,122604070322238),(1393,468430992672604201),(1394,1117015317564457080),(1395,981897982156210240),(1396,8523227183),(1397,27490542338055),(1398,1144034165945630846),(1399,114361021636741),(1400,121501739794452),(1401,2804215883863232159750),(1402,140200686092464),(1403,792728651904958600),(1404,14899929223),(1405,16912310332),(1406,14314961665113761153068),(1407,38085074315869460290191404),(1408,8389484636),(1409,563003285440184388),(1410,118211393142934),(1411,68725651243067),(1412,9408965508355497582782),(1413,1117010915222388856),(1414,69827176046639),(1415,6174711875),(1416,69825296998447),(1417,8523702334),(1418,32038895664264827462058000),(1419,127008492937429),(1420,1148557009711120606),(1421,1148557009711063262),(1422,1148557008100319422),(1423,1139542110049312935),(1424,4685941425713019625513),(1425,3288719382),(1426,15952663001182005323465532663205511172),(1427,68725651152941),(1428,68725651284027),(1429,1004420927289540672),(1430,468430992672219143),(1431,1148556459484610662),(1432,1135029716073300092),(1433,11732696752056584101934),(1434,1153061707843240112),(1435,12349259911),(1436,8523702366),(1437,69825297104955),(1438,69825297129531),(1439,8117382613242311696448),(1440,141295700901952),(1441,1153061707843354814),(1442,105561505751093),(1443,37480611406061045989908526),(1444,17114652887),(1445,77380661402821426129911970),(1446,108312969494662),(1447,3837107435808439205893),(1448,123314455468331288261861442),(1449,8634058124478226407589),(1450,50583642480708),(1451,69826370846779),(1452,9445881522748866920621),(1453,1837535725022232626),(1454,66800715437450194964250757),(1455,113811265822860),(1456,1148557007965880501),(1457,70730204196258027511496836),(1458,57181517570055),(1459,9408947485158948700322),(1460,1837529677708247086),(1461,1148553160413692070),(1462,14905446628855839596585),(1463,140204712566957),(1464,981902380337037398),(1465,101167217688712),(1466,9408947493957323702462),(1467,1139547059999326328),(1468,626471413061316077540284399778),(1469,9150553446643296927864),(1470,9335183041156771053688),(1471,1153061707843215536),(1472,9408979023553500029150),(1473,122060219670551),(1474,127008023117960),(1475,136354073288824),(1476,113809185407112),(1477,1148541614937571473),(1478,4094124070),(1479,468430989384081446),(1480,1144032512986611838),(1481,77380661402830224773333190),(1482,1004420928631717972),(1483,3894537109084066085241463142408215),(1484,1153051260939018415),(1485,1004420928095387712),(1486,1745106),(1487,563017030140862524),(1488,1053948428160475298),(1489,1098981675520925859),(1490,9335178509518388240466),(1491,9076798001593969074199),(1492,1098984424299995299),(1493,114362967720069),(1494,562985690770808864),(1495,9076838540037124849798),(1496,468430989316923428),(1497,1010197460063806521014512951362),(1498,8523395679379461947524),(1499,114360954527884),(1500,1153061709118619823),(1501,17114800372),(1502,1098979476296319140),(1503,2988683324600327651332),(1504,1468220762757849127),(1505,32946623168259260972310589),(1506,56629211316271),(1507,56628204453895),(1508,468430992672694351),(1509,130304812490844),(1510,563017029805056045),(1511,140204713132220),(1512,563017030878896181),(1513,16711688376),(1514,311992929976338370547801489474),(1515,17181712591),(1516,8191282194922742087814),(1517,8302021206160155213958),(1518,1121513419298078868),(1519,6789217063026713198632),(1520,12349513861),(1521,9335065917328211591316),(1522,92369111253032),(1523,9335178535360133865692),(1524,5071211541165059919798140304507026),(1525,756689958543065128),(1526,13154680941),(1527,140751448678576),(1528,7932856639454627004456),(1529,130306893258900),(1530,950348591616041092),(1531,12953493682),(1532,6678527591384127406120),(1533,6198763614035793461288),(1534,756687759519809576),(1535,14429511775),(1536,76771438557433324471173196),(1537,12349243527),(1538,140200686059696),(1539,9002893914664443609236),(1540,936845491127328904),(1541,990897479594278976),(1542,16577495204),(1543,846777897163530388),(1544,134155586674861),(1545,134156258173092),(1546,15101116612),(1547,101165137272965),(1548,14765695124),(1549,136905171460193),(1550,139103322210492),(1551,77380661348778230601416866),(1552,563000535318634528),(1553,17181712606),(1554,20771337580031890127038055711911231492),(1555,15101255873),(1556,5838782483),(1557,12349415557),(1558,17114603740),(1559,17114833116),(1560,1148557009979408577),(1561,101166412382356),(1562,67076786634805),(1563,13960249513),(1564,1153061707239112879),(1565,9445881505702812704918),(1566,959367887847833764),(1567,120960574963860),(1568,1153060609606779068),(1569,1134987379641188476),(1570,1108016365720846543),(1571,140203236540623),(1572,103366241099924),(1573,1153061709118496990),(1574,118209647952019),(1575,1098999269652856979),(1576,1153061708313141438),(1577,123709958095055),(1578,15973802199),(1579,26296940792502048117538820),(1580,140754468946140),(1581,140754603188444),(1582,13960265873),(1583,1153061707440578750),(1584,563017029335531597),(1585,140754602811582),(1586,12349243525),(1587,14295908500),(1588,14430150804),(1589,139104060448961),(1590,1067452079008948356),(1591,1153061705292906665),(1592,12953395348),(1593,1787953244006555652),(1594,15503892644),(1595,136905708437673),(1596,2435204416456364179460),(1597,99517144940692),(1598,120958896750725),(1599,12349415574),(1600,69823350931504),(1601,1121499673456427156),(1602,828755250236260497),(1603,140754200461543),(1604,9445804952206936891567),(1605,8117378109642684235828),(1606,2089209),(1607,69827377741889),(1608,1315079681783144452),(1609,16711950529),(1610,122060220784775),(1611,123709957996637),(1612,810740302977540228),(1613,134155922342052),(1614,123709823779023),(1615,16980582646),(1616,1121524965579612328),(1617,139104597328036),(1618,1747425245675167748),(1619,9003074081739819655349),(1620,122058542530695),(1621,70729281737446155435212962),(1622,36876001003375281740070918),(1623,17181958393),(1624,9408848392771194372192),(1625,1153052360450580625),(1626,572025878663061569),(1627,16712122537),(1628,17114800297),(1629,81917643235378),(1630,130857387614374),(1631,69823350849558),(1632,69823350874134),(1633,2040001),(1634,118209849499795),(1635,77078245480481981489201327),(1636,12349513878),(1637,10133946418),(1638,112711754195080),(1639,140754468700341),(1640,123155436830816),(1641,140753327743152),(1642,134156258173124),(1643,1153051260871901359),(1644,51682885287958),(1645,981901280825409620),(1646,9408893419422357930129),(1647,116558232862804),(1648,1652879341253935148),(1649,4685936918815998386255),(1650,633901773380122498155723169954),(1651,139104932913336),(1652,1148548762367180998),(1653,170161456337575601869779096912309474443270),(1654,140203236311206),(1655,314468809833471633322033012780),(1656,75264635345092405945073832),(1657,9002839869819446435861),(1658,631423777755100336306609701014),(1659,15089819494550180372486),(1660,563003285440069692),(1661,1053966022494265479),(1662,69826371084375),(1663,101165137297553),(1665,418881499220639797),(1666,140753326710833),(1667,563000534513369133),(1668,563000534983090213),(1669,47834259144711),(1670,1468229559052197894),(1671,572010484829167638),(1672,9408852905719624155286),(1673,140752589668557),(1674,563017029805154349),(1675,69826370846742),(1676,572025879535558743),(1677,1837524728295251974),(1678,8302034746641488691220),(1679,12349259797),(1681,81919790997589),(1682,53332622811168),(1683,631424986976139899957829845014),(1685,3006791),(1686,16980582615),(1687,563003285574426644),(1688,572025878327337013),(1689,139103388999853),(1690,959366236499771539),(1691,136349442162808),(1693,252559716987521837668862312452),(1694,262463237744553761983627837444),(1695,17614096561584327188230061121174118446),(1696,130855843766437),(1697,2435051291319650533380),(1698,19948899517284195091136516),(1699,572017631654699070),(1700,572017632325853246),(1701,136905774579814),(1702,1008926177124515936),(1703,140754468847821),(1704,262470492037476332790507159556),(1705,14905446628855973748768),(1706,56628405936150),(1707,495453140527923222),(1708,495453140527947798),(1709,69825901010991),(1710,140754468602032),(1711,71939720383737310022566057),(1712,163426221028544491710826299398),(1713,12953493637),(1714,2576175536713549185944262510354485),(1715,2435204417556077133828),(1716,119687567288493311217205314),(1717,1648378493358686257),(1718,1022421581635739802),(1719,9076901588234025877654),(1720,13289160849),(1721,572025878663061566),(1722,12349243415),(1723,563003285440184340),(1725,9999654948),(1726,4686017986906684923945),(1727,262474119257666047147430658054),(1728,32040297801484556246286402),(1729,468430989316923400),(1731,103364026269789),(1732,117110337503365),(1733,68723436593172),(1734,9445881521099197178046),(1735,90713736257586),(1737,30830486412040401280090116),(1739,50583374045252),(1740,69827377856572),(1742,1787996129121157170),(1743,4685914399718014181426),(1745,51682885648403),(1748,21104030009139818081447655068085469228),(1749,68723839246372),(1750,572010485164728400),(1751,69826371108929),(1752,136903493566660),(1754,572025878663045180),(1755,32989308690468),(1756,4161232934),(1757,572024229798355023),(1758,1643872141999194156),(1761,123709958094993),(1762,2150098843603384418182525842767876),(1764,21104009714348698342952134173939826754),(1765,307041169819187842248950194242),(1766,262474118076930293647676858374),(1768,982955826473932651420346269719),(1769,563017029469773901),(1771,12148088982),(1772,106115020013716),(1774,66498447197157975984832644),(1779,815244447595552853),(1780,37480611406061045989883948),(1781,56630687637523)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573448,get4 s2573448 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573448 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaa41b3866f05d1 0x30c57987688553 0x1674457884d0c12 0xfb400383cd0b3e) (w 0x1254029847d08fe 0xeea174c8dd08be 0x197449f43bb8bd6 0x71415c8d46879b)) (q (w 0x1b7c6bf8033082a 0x14c08089cb15e6 0x18601680608ed3 0x125426483ed0ed1) (w 0x340600388dd08be 0x20fc43487ed10d5 0x34a66b887ea9a43 0x30bc69ccced117d))) (q (q (w 0x71412f81931a52 0x2bcc36f80330392 0x131c00381011396 0x14c1cb83ed0702) (w 0x12546808d2109a2 0x340626888dd08be 0x1da2690c4151afd 0xdb23b4c495000e)) (q (w 0xcc0e482511682 0xb140808af30dbe 0x14c1f680070626 0x134446e845f092a) (w 0x19ac6184d718692 0x35c442988551863 0x117c46e8d010ed2 0x134426483ed098e)))) (q (q (q (w 0x5cc57981c48ed3 0xa0406182af056e 0x182431b80ed0642 0x167c2ce884d118e) (w 0x14c17484d10ed2 0x11f423f849507da 0x30e003845f11ba 0x712174c41510c9)) (q (w 0x2374014802f172e 0x125402980071ace 0x1da606188dd08be 0x722579c029169d) (w 0x35aa5a7c029005e 0x1745a7825919c2 0x1a944b584150466 0x117c24a81d1065e))) (q (q (w 0x1da45cbcb3d1672 0x131c60547698186 0x34061908b609817 0x26743f548a5914a) (w 0x167c2ce86089ae3 0x35c46168cb09af3 0x71412f81930336 0x174014802f169e)) (q (w 0x237407f84c701aa 0x32c622f8495072e 0x1da606187691816 0x2fcc09685530b15) (w 0x66c34888610286 0x21a433586370642 0xe5c06a87f710d6 0x162e0c9845f092a))))) (q (q (q (q (w 0x35c636982c51331 0xa9c1b1816b14a5 0x2d3c12882c50626 0x1da406180d500ba) (w 0x1d023b4c00f052a 0x1dc3e9425584aa 0x35c465581190312 0xaac14782a71746)) (q (w 0x3c31b8315058a 0x1254018804494a7 0x1c22f88dd08f6 0xa545d1c0c3008b) (w 0xbdc15047698ed2 0x2e5c41f4d8582ea 0xf425cbc7690186 0x1a9435184150cca))) (q (q (w 0x12540298c569b23 0x11f423f83ed11ba 0x366e0038d9588be 0x366c6d0c1771299) (w 0x192c16a8d1e9b37 0x366c46e80ff0ed2 0x1a449d4b97972e 0x1dbc1c183c70ff2)) (q (w 0x1c23c80310dde 0x2f422f849500a6 0x359a49dc0c311ba 0x36960298d67800e) (w 0x2454095801d0049 0xc6c1b48bf30286 0x9c5a7825118d6 0x24ec23d84c700ba)))) (q (q (q (w 0x30c42480d50da6 0x3c5cb876908be 0x25340bb8d949277 0x369e0568d429b2b) (w 0x1c102820f0392 0xccc33386a69b67 0x105420b8db30602 0x1b943a88d0d1b26)) (q (w 0x36cc14d46a7800e 0xccc3a0809902ea 0xf9c6c9835b066a 0x33dc3b78383078e) (w 0x35c06c86e50dfe 0x117c1418d79000e 0x37061998b3a9b7f 0x371e14181750abd))) (q (q (w 0x594304865d1881 0xc0410281c30336 0x37046e3829b05de 0x35e46df847b098e) (w 0x1c843a8828302be 0x36406b8cf70dca 0x14c00386d31b36 0x19e446e845f092a)) (q (w 0x310649d8b970692 0x8140e1819b0d4d 0x371c14d86a78602 0x1d441418dc102be) (w 0x33dc372877b0e42 0x22bc6cd80d901ae 0x2e5c1a4893b1882 0x125402980070cf2)))))) (q (q (q (q (q (w 0x59249dc8dd08be 0x18242b48af30dde 0x236c53d82b9056a 0x30c42980bd0cbe) (w 0x12540298769000e 0x1da649d88dd08be 0x31062cd8a7b118d 0x236c17e83350e81)) (q (w 0xd240af86a69b9f 0x371c14d8dcf172e 0x1dec39087511b82 0x365406c8cf70dca) (w 0x1da462082830202 0x237424a80531276 0x35aa353c00708be 0x1a9420a877f0f86))) (q (q (w 0x2b5415c819b099e 0xbc5a781c508f6 0x30c02e80290062 0x117c24a88dd000e) (w 0x1a8a353c6a71672 0x70a3b4c66705ae 0xcbc15c8301040a 0x1a9420a8d929277)) (q (w 0xa6c6e7893b06b6 0x1b943a88dc11b8e 0xa0c0808d9501b2 0x14c59c80070d4e) (w 0x1a9e46e845f092a 0x24ee2e6855319d1 0x2b3623e8acd08fd 0x13643c9876b0705)))) (q (q (q (w 0xe640b3476b87da 0x18241c189e30eca 0x59e1f6876b0cfa 0x71c036843d0159) (w 0x1354266878080db 0x95612d8254815b 0x156212dc6331239 0x350c0e247938b5a)) (q (w 0x1b943a082550452 0xbd46db4229800e 0x16861e385a0923b 0x10f4054c0a904c5) (w 0x10f66d381c684c7 0x1c0cb82290385 0x10f6003843c832f 0x70c5cbc1950e81))) (q (q (w 0x36560cd89c49883 0x3261e385a10191 0x12be25782db0f4d 0x36826d3c1950385) (w 0x117c5664da181b2 0x2db46204db79b42 0xa0c14d82f705e2 0x1bbc3ca80c89883)) (q (w 0x1b6045806c8193 0x1b41fa83e90879 0x1bbc3c6823100db 0x1b8c37a86e50df6) (w 0x2640364dd5800e 0x1bec377878d1baa 0x1b8c37a86e50dfe 0x1b60038d930336))))) (q (q (q (q (w 0x2a2131c08b04c5 0x26413183f507d2 0x1e340368b8f037a 0x1d3437f86fb0dde) (w 0x1c840af8d930336 0x262036c0070dca 0x6f40544235846a 0xf9c1f8843d171e)) (q (w 0x57c036847b0dbe 0xa0c6bc81751b2a 0x8d40cd874d0e42 0x117c0648d9306b6) (w 0x1b600386e50dfe 0xa6c1028b8d0451 0x364c0cd806d0386 0xa0c6bc80070192))) (q (q (w 0xcb43a0406d88be 0x97c304835305be 0x354c6ca815d0016 0x1c62082f902ea) (w 0x2a639082831af2 0x22c3318b970879 0x2c1e384170c12 0x1bac6bc8d931a1a)) (q (w 0x1b9437d86ef0ef6 0xfbc34241bd800e 0x2b4612847b04c7 0x8ac3a046ff8dca) (w 0x18240d9866313b2 0x1bfc1cc800b037a 0xa0c6bc81750532 0x1c37586e508be)))) (q (q (q (w 0x8a40cb81bc8dff 0x1bfc14d82f505fa 0xa0c6bc80a902be 0x1b9439086eb08be) (w 0x36846db806d000e 0x1b60818101000e 0x65e15d82df0c11 0x217c4248a531169)) (q (w 0x8a659f884c837b 0x1254036805d0185 0x19fa37fc8dd08be 0x115c605474d8c02) (w 0x11ec26380ff1962 0x1b406186ff0062 0x117c35388dd092a 0x115e62d886880db))) (q (q (w 0x232c4318c31118d 0x232c61788c68dff 0x294e23c8d9a8f1b 0x71c14c82b906a5) (w 0x1ef40ac8d431882 0x2f406c86eb0dca 0x117c24a8053000e 0xa0c6bc4b3f91ba)) (q (w 0x2cfe22f8b3f172f 0xa14178834f07ed 0x1bac3728b6d0f7a 0x14c00380bd01b2) (w 0x2cfc3c6845f092a 0x294c23f84c711ba 0x2ac563478d88be 0xa6c4ec808b036a))))))) (q (q (q (q (q (q (w 0x1e9c25782df03d2 0x105c00582830c12 0x1bec37588d5081a 0x14c05e86e50e42) (w 0xfda0dac007092a 0x18243d384af05be 0x23540da800b0506 0x1bac3c686ff0806)) (q (w 0x11fc05e80d919ee 0x131c26484cf14a6 0x117c24a8053000e 0xf9c29c41b591ba) (w 0x11ec05e80d90dbe 0x14c00381b508fa 0x1b446e845f092a 0xf9c12e41b58d4e))) (q (q (w 0x14e406c8cf7081a 0x134423e847b1602 0x237424a8053036a 0x6d6036800708be) (w 0x97642a8c2f10a5 0xc842a988c51749 0xfde61788c11a52 0x66c1fb8d3911a5)) (q (w 0x97c0c9839704ba 0xbc0e481c5092a 0x1a9c22f805d0052 0x30c03684d1098e) (w 0xb141b643f7836a 0x2d0412e858b0626 0xbc0e48251038a 0x6d4061805d0052)))) (q (q (q (w 0x1b426884c707ee 0x115c435405d8d4e 0x1b65a0825d12c2 0x17602e81b51745) (w 0x256a061c2c5054d 0x185c55f89c105c6 0x1e4c2aa816b0436 0x19ac54985ad0c66)) (q (w 0xb8e35d81b5801e 0x20da1fbc4ef1295 0x1340e2458b809e 0x162e2c5849900a2) (w 0xd4c1aa825f02b9 0xcae0ba82990656 0x217a353c6cf1845 0x326237dc6cf0da2))) (q (q (w 0x1b4c45b46ff807e 0x1ef627785468f1b 0x20de35f86bd10bd 0x1e3641b878d10d5) (w 0x278a41bc1010189 0xfb43b588c58a02 0x368423e847f0962 0x1dae22f82831af2)) (q (w 0x3263d080c90a19 0x594304832b0966 0x35e462081751b2a 0x1c7437286eb19ee) (w 0x342c3b580d70dc2 0x3684003845f0506 0xafc0cd8d928657 0xa0c6bc88d692b7))))) (q (q (q (q (w 0xb7c3d348d788be 0x27642bb81650c12 0x235c06442df8506 0x258622f80d719ee) (w 0x157c199866705c1 0xb8614181750532 0x66c1ad869d0aed 0x79c04c8db294a7)) (q (w 0x59430482db0602 0xb8414d809994a6 0x142409383d107ce 0x57c4b08dbf0a0e) (w 0x33dc22f82831af2 0x1c5c370874f0e3a 0x35c37186fd0026 0x117c0644301800e))) (q (q (w 0x2d6a064c0d719ee 0xafc15e819b0d36 0x2584249809892c3 0x57c09382e10536) (w 0x13642d083e90192 0xcac180847b095a 0x1c7467b87951af2 0x4c38b86e10e9e)) (q (w 0x1dac06b86e30dfa 0xa0c6858da100ba 0xd4a04cc00708be 0x126416f82b90366) (w 0xa646ca839f0b8e 0x1dec3758c4102ea 0x140427e85030f8a 0x35c3728d7919ee)))) (q (q (q (w 0xa0c6858da10ed6 0x124c4ad40c988be 0x6ce2e68d8c824f 0x234c43488bf0682) (w 0xa6c0b98b410f26 0x182432e87a705b6 0x172a16dc28302ca 0x66c1ad8577046e)) (q (w 0xe04064812705b6 0x140c27e840308f6 0x33dc3e280990a02 0x174003876b01ae) (w 0xa0c6858d791b42 0x13bc456409988be 0x1ac430586450d1a 0xfbc2d540c98cd6))) (q (q (w 0xbe468381278d0a 0x12cc30442db8f72 0x19142a98b6a85c3 0x16ac0b187b48603) (w 0x1a0226cc6090657 0x1262195c6090656 0x134426a816718ae 0x11f423f84b1053a)) (q (w 0xa0c6858d791b42 0x8ac21e45c788be 0x22c002819513b2 0x1b8437c828302ea) (w 0x19f414d408b800e 0x59430486630116 0x1064054815f14de 0x2b4209840f0836)))))) (q (q (q (q (q (w 0x33dc6bc84d109aa 0x1b8438e86e50dd6 0xa0c68585c701ae 0x22e6d0800708be) (w 0x171c67b8da111ad 0x2a622f82831a16 0xbd412a8da70e89 0x341c342815b0532)) (q (w 0x14341f383ef0a7e 0x1e84141800707a2 0x57c1e3838282bf 0x22c23d82db0152) (w 0x1b943b78bb30e3a 0x35c67b86e10dd6 0x26402e80070b8e 0xa0c6858d791b42))) (q (q (w 0x1b3c424408b88be 0x1443b68aa68133 0x42098499009a 0x57e00089e30153) (w 0xc416dc00713c5 0x10f630e85548837 0x322a2e3c6170aa9 0x12c442684c71b92)) (q (w 0x117c23e847f07da 0x1c5e278883e8df3 0x2e0237cc0070df1 0x1d3e4e486450bb6) (w 0x30bc46085531255 0x104c20c8a6f0c6e 0x2f544fa88ae8ed7 0x2b423b5c76b1802)))) (q (q (q (w 0x169c5b6476d8202 0xcc01681c904b2 0x1dfc1e887c30dde 0x1db4589850902be) (w 0xe043b5832f03a2 0x1fdc3a788608b4f 0x3c31b891f1282 0x1d3c278886a8e9f)) (q (w 0x22dc48f885e8e9f 0x104c20c8a6f0e9e 0x13ec003822917aa 0xa2c6cf876c8e9f) (w 0xe7c15b84988ed7 0x1bbc019802d038a 0x117c005876b0c12 0xb40e247c58a12))) (q (q (w 0x235e61486ef0066 0x197448fc6fb12d1 0x1dcc46b819b0f8a 0x57c3bf874307a2) (w 0x2506284800708be 0x1e946b882c50551 0x218c14086d3062a 0x1d3c4a08d79115e)) (q (w 0x12c437c86370b4e 0x11f423f83ed098e 0xaa6007800708be 0x372445a8c2d11a5) (w 0x131c1f682a9118e 0x117c23e847f0962 0xc0442542a9800e 0xc46c945a790aa))))) (q (q (q (q (w 0x208c158886a8df3 0x13c55342b18f1a 0x12623d2c1990e9f 0x1b8c08181990e9e) (w 0x13bc645474f8e52 0x16ec0c849419092 0x15542ad808112b7 0x74442585530246)) (q (w 0xaa406a83811282 0x18cc325834905aa 0x16124a0c08b00ba 0x345c0c989e38b82) (w 0xcbc1cb84930582 0x27d46ba849893eb 0x131c64581d11096 0x192c16a894108f6))) (q (q (w 0x22c15480d508be 0xe7a4a0c34900ba 0x235c3b889f58336 0xe0c39887650f4a) (w 0x7e61e483cf03f2 0x1aca398c031000e 0x15d42e0860513da 0x1262529c19b14de)) (q (w 0x117c3988ac794ba 0xc4045805d000e 0x30a44fa84988e63 0x1d3c3bb80090202) (w 0x1cc428687970f36 0x22c02e800708be 0x2f436f47318062 0xf1c20980a90932)))) (q (q (q (w 0x117c018873113eb 0x17404582a9000e 0x11ec26388a48e63 0x1cc64a0873108be) (w 0x2974197876d1161 0x1cf2452c0070062 0x31e43dd8b4f04b2 0x6640ca859b0b92)) (q (w 0xaf41608d170512 0xd52458c32f000e 0x7bc181872302ba 0x16940b186090cce) (w 0x96412f82b71af2 0xbc5a781c504a6 0x7444588a5d0052 0x117c284832f0eda))) (q (q (w 0xc02181c2a9000e 0x7e428645a58326 0x199e22f874f0f2e 0x154c333884f1851) (w 0x1c8e1cb88d30c8a 0xe6c61481f91649 0x124c39188bf0336 0x2db44f481c28e47)) (q (w 0x154c3048289056e 0x18ec46388bf02ca 0xf241c1484f90a6 0x1bbc3cb876f0a1a) (w 0x126405e81030e9e 0x1cc4003845f0e46 0x22c15480310606 0x1974356472380ba)))))))) (q (q (q (q (q (q (q (w 0x191436385cd109e 0x2f445f86ef0dd6 0x1064054849914de 0xc439183c70826) (w 0x13ec003845f0702 0x1cc446988b50552 0x2a602e808b0606 0x11ec391c4c71859)) (q (w 0x1cc445a88d30152 0x174045845f0606 0xc0e00386668153 0x32432283211095) (w 0xac442a40c99522 0x1db419380c88563 0x1e3401884fb0606 0x1d8a064c0d50562))) (q (q (w 0xe6c614801303f2 0xc400380c90336 0xc4003845f158e 0xc4003845f13ea) (w 0x24343198cd48027 0x3c19d40c99096 0x7fe00781fe8607 0x245219dc00f1321)) (q (w 0x3c4fe4667801e 0x1d8e00789da8e63 0x1272427c00f1429 0x3c533449d801e) (w 0x1fee00787fa9163 0x24a248ac00f14f9 0x3c5574929801e 0x26460078ab09283)))) (q (q (q (w 0x2b0a4e4c00f1391 0x3c00c49db801e 0x9a600782688033 0x8a00fc00f003d) (w 0x3c43b4023801e 0x27a60078a7490ef 0x2e824afc00f12bd 0x3c44649f5801e)) (q (w 0x27f60078aaa911b 0x307a50ac00f16c5 0x3c4a34a67801e 0x29d60078ce4928f) (w 0x337253ec00f1941 0x3c67d4a91801e 0x2abe0078b789557 0x32aa110c00f0441))) (q (q (w 0x3c5a94ab1801e 0x2b460078d5e9587 0x7aa505c00f1415 0x2f8c431400f801e) (w 0x2c520f5c815115e 0x1cac59182550406 0x162c3d280350512 0x1d3c3b986f91a16)) (q (w 0xe7a12ac03108be 0x1dac0058b138ef2 0x7ac12a8b158012 0x354003845f0192) (w 0x4c24985090702 0x131c0364b258552 0xac4009866b08f6 0xaa406a80a908be))))) (q (q (q (q (w 0x6c402e808b0cf2 0x1b638b88488027 0x30740de42b1898e 0x29741908b4f04a2) (w 0x1c24c80ff0562 0xaa406a80a909f6 0x11ec263805d0116 0x6f622f81b10cf2)) (q (w 0x172430482b31a2d 0x247c1bb87c30cba 0x71459187730ef2 0xa40178b4f073e) (w 0x80c3a042b18002 0xd4144872b1646 0x1dcc685858b0f4a 0x1c158874f1b26))) (q (q (w 0x11ec26380130a12 0x7ac0de849308be 0x19e415480d50152 0x2c540d8805d0116) (w 0x6f422f80130a12 0x131c03681b100ba 0x22c27d845f08f6 0x6c402e86790152)) (q (w 0xc45928ac68027 0xaa4003845f0026 0x17433c80a90116 0x2bcc63c40138362) (w 0x66c6148a6b00db 0x1741548013037b 0x6c433c80070116 0x65e14481968027)))) (q (q (q (w 0x1c045803118f1 0x95424c41eb8362 0x22c22f81eb0206 0x1740098501000e) (w 0xb143fd41eb8362 0x7ac40a88cb10c6 0x6c402e80130a06 0x2154248884a83d7)) (q (w 0x2ccc3044255907e 0x1dec1bb87610563 0x12640ca839f0ee6 0x4040608c290eda) (w 0x117c12a81eb0012 0x140c28084fb0116 0x7ae0d8805d0026 0x1c6148a6b18f1))) (q (q (w 0x6c4018819b0116 0x2d0466741eb83d6 0x2bcc06d44918cf2 0x124412a47179852) (w 0x1c0438b82558336 0x131c26782290e7e 0x22c22f81eb08f6 0x140433c84fb000e)) (q (w 0x17400984fd0a06 0x95446b41eb8362 0x133c114815f0806 0x7ac23e847f098e) (w 0x13ec003808b08be 0x13f428185010cf2 0x7ae0d8805d0026 0x8a6018800718f1)))))) (q (q (q (q (q (w 0xf9c29f834f0069 0x6640af84990582 0x1d3c3b982290206 0x1404003808b08be) (w 0x7ac0d8805d09fa 0x95601884790026 0x1bdc1bb87a90c11 0x3043b684990652)) (q (w 0x117c12a80090202 0x13f428185010cf2 0x7ac0d8805d0026 0x22e43228b1a84ab) (w 0xacc30444919196 0x445b6866906ae 0x2c6a987170023 0x133c201877f0e12))) (q (q (w 0x117c12a847b0a6a 0x13f428080070116 0x4c28181eb0922 0x6c402e84fb0cf2) (w 0x354c00888d684ab 0x100c3bf815f0016 0x11f423f8535099e 0x22c22f849104aa)) (q (w 0x140433c84fb000e 0x6c402e84fd0a06 0x1b2008c01303d6 0x133c4e5406d800e) (w 0x29ac036847d08fe 0x4c008819b1852 0x6c4003808b08be 0x156c0b5888c8023)))) (q (q (q (w 0x4e2a9863b0702 0x65406082b10ed9 0x1d8401888d70dde 0x35a40b1815f00db) (w 0x13f4281850107a2 0x234c162801283d7 0x4e4298869117e 0x29740368d1b0931)) (q (w 0x374c30085fd1a16 0x1c045845f0026 0x17428185010022 0x231a009c0310362) (w 0x4c0f542559602 0x1c045805d08be 0x4423c82550362 0x1c14396817c8027))) (q (q (w 0xc4c5d48b6683d7 0x234c162863b0c8a 0x2c0c4298869117e 0x22c22f85030026) (w 0x440d8805d09f6 0x1440268aa68027 0x162c64880350932 0x208c180880e806b)) (q (w 0x7e424c42b182da 0x17422f810302be 0x7e60d880070116 0x1d8419b82d70d05) (w 0x2f54259860902ca 0x27941088cee8923 0x65424885070d52 0x31e40608c290eda))))) (q (q (q (q (w 0x297424c841303f2 0x1c045805d08be 0xc423c80130362 0x298a0fcc4791602) (w 0xd0435983670bb6 0x58c3b544918d96 0x57c1e887810dde 0x124446985070a12)) (q (w 0x21a445f88b5058a 0x117c0fc88c710a6 0x17427d80070116 0xc400980110362) (w 0x1ddc01a806c83f3 0x1e6c3d0872906ee 0xd6018850d0f2e 0x474036c1070f95))) (q (q (w 0x21a41628d631806 0xfbc01a89e510a6 0x117c0fc83c70792 0x6c4003808b00ba) (w 0x11e400980d50022 0x234c1628490806b 0x214c43488bf116a 0x13ec0038bd509aa)) (q (w 0x35ac35041f9895a 0x182463c82b3169e 0x58c0cc87c30ed6 0x2b438487170efe) (w 0x117c5d9865f09aa 0x17425680070116 0x1c3be43778362 0x17422f847b095a)))) (q (q (q (w 0x9a455844918362 0x4b401f821d012e 0x2ea43f88147054e 0x214c162863b0626) (w 0xddc434849107ca 0x6c4045805d03f2 0x131c00980d50022 0x7e622f803508f6)) (q (w 0x151408d83b70b0d 0x21ac43085530c8a 0x20242d3421d90be 0x29745798193043a) (w 0x35427d80070116 0x142423d84c70026 0x104c24c80ff006a 0x117c0d8805d03f2))) (q (q (w 0x218c1408bf68027 0x117c009884d1af2 0x3242009c1b10116 0x1c142c5819d0e5a) (w 0x22c22f80db18f2 0xd66f581b1000e 0x6c4003808b0379 0x112c68e40138026)) (q (w 0x3fc110812f15ce 0x2f5420584130932 0x218c3fb84fb000e 0x1354263805d0962) (w 0x22c41f80ed10be 0x4c22f847d09a2 0x6760d8801110d2 0x235c3ba819b0f89))))))) (q (q (q (q (q (q (w 0x2ecc056877f037b 0x57c0ce85090cbe 0x11f423f84b109aa 0x17422f886310d2) (w 0x440d880070116 0x204424c419d8026 0x12c40038bd50826 0x11f469784d500ba)) (q (w 0x4c0ce81b108be 0x232c3658a6683f3 0x17427d81f9115e 0x6c431d8ba91a5e) (w 0x7e6009819d058a 0x215210ec0190049 0x131c0fc8849124a 0x22c22f8d2f08fa))) (q (q (w 0x4c0d8805d09f6 0x2d041b341f9833a 0x234c16283410626 0x6c404581f910a6) (w 0x6f20fcc19d0022 0x2ecc056877f02be 0x141c003808b08be 0x197c0d8805d0a12)) (q (w 0x2fdc42641bd89aa 0x11fc0de8d790502 0x4c045845f11f6 0xaa40d881f9033a) (w 0x17400981f90a06 0x8a2009c1b10116 0x6663b682c10332 0x1a120cec4fd1189)))) (q (q (q (w 0xf9c1f7853f069a 0xc452e8199033a 0x117c2688b0304aa 0x44003808b00ba) (w 0x36a0ccc0130362 0x676004858b03d6 0x7ae24c841317a9 0x1e6c0b182e10a19)) (q (w 0x30a40ca81ef0e82 0x104c0ce8c790182 0x6760038a5d0932 0x193c34283ef17a9) (w 0x2ca40cc819d05f6 0x297424c8413006a 0x1c045847b0062 0x6c402e845f0026))) (q (q (w 0x117c52e81ea833b 0x12b40cc80070116 0x67426a81b100ba 0x19f46ce874083d7) (w 0x1c945b641f985e6 0xcac1aa866302ba 0x7e615b82b903f2 0x66c3c784130932)) (q (w 0x2bcc129825904be 0x67426a81eb169e 0x6c4003805d08be 0x37720cec1990026) (w 0x62c0c78d131716 0x131c17782af0d8e 0x2c0457d82810c76 0x21346bc88af1196))))) (q (q (q (q (w 0x13ec045845f033a 0x3540d8801100ba 0x166c1bb41998332 0x22940e886a108f6) (w 0x664284865f065e 0x6c4045805d08be 0x5741ac41998026 0x1d643b38382833b)) (q (w 0x8a6196874483d7 0x404045815f1599 0x6f45ea84130932 0x135469784b108fe) (w 0x174003819908fa 0x7e2154c45f0362 0x714129825904be 0xaa4019802d0392))) (q (q (w 0x104c20c849914de 0x12c423f81bd17aa 0x117c23e84d51a5e 0x1c02e81990026) (w 0x1a8446541bd8362 0x2846548327068a 0x62c0c781ff0f7e 0x50c096812b055e)) (q (w 0xa0431d82ef01da 0x166c4268d7915f6 0x131c0de88150b3e 0x22c22f819908fa) (w 0x6c4008805d09f6 0x6f62e68ce88333 0x126445f83971275 0x11ec0188a5d006a)))) (q (q (q (w 0x1c045845f08fa 0x4c054850311a6 0x66400881b100ba 0x66c18088be806b) (w 0xaa646981f98326 0x1c5c23f815f11ad 0x133c20187090552 0x140428184fd006a)) (q (w 0x4c0cc88c70152 0x22c02e845f0022 0x2bf2008c1b1000e 0x8c3e540138dd2) (w 0x11045558019006b 0x7c3e8405d8896 0x342a045c0190046 0x57e67b80a98506))) (q (q (w 0x1b6c13d83111281 0xaa604489748333 0xbbc1568a8f0d09 0x61431d8c06856f) (w 0xc4600f821c85c3 0x9bc181432b8046 0x15521bbc36706da 0x17544588af50bce)) (q (w 0x2d2c359860b0c2e 0x1fbc27d86c90682 0x20f41dbc47b0702 0x349a248c01108be) (w 0x3fc085861b0d6a 0x4b40a9815505da 0x9e4137894713f6 0xd04167836304ca)))))) (q (q (q (q (q (w 0x12c66838d6084cb 0x124606a8c710921 0x162e0c085b10ab1 0xa9a248c49111f5) (w 0xade0c2863b056e 0x2a8c59146f79226 0x7fc055812d0686 0x1bc113823102b6)) (q (w 0xf9c1f887410a7e 0xf4439086f305ea 0x33dc37286e11ac2 0x117c14180a91a0e) (w 0x35c01887f710ae 0x3541c086f7107e 0x2c0c1c0858b104e 0x13ec22f850109fa))) (q (q (w 0x1c164348011104e 0x1c5e1e383c90a19 0x35c01887258dbe 0x117c0548cf70f42) (w 0x11ec1c086f7107e 0x215c22f80d50e0a 0x21ac4348011104e 0xd8a248c8fb0922)) (q (w 0x251a37bc667128e 0x1c164b183770612 0x1ca600c80230f81 0x1cb6181894706d5) (w 0xeda382c6bf0e09 0x26021dbc01108be 0xedc35f831b0682 0x60c3e643b78922)))) (q (q (q (w 0x31ec153828f0216 0xc54691874f8556 0x4441e82cf0c6e 0x2ac40c081e48ec3) (w 0x8d4055476b859e 0x94413c82bd0fd6 0x4643b583e701fe 0x1bf41f8806f0112)) (q (w 0x1b8437183d10de6 0x11ec14180a919ee 0x35406c80d70636 0xb3c411800708be) (w 0x13f42808011107a 0x8d647d876110aa 0xd9c0a182e7128d 0x35418d84ef1332))) (q (q (w 0x22dc3c682cf1046 0xedc41e823508fa 0x8d6248801108be 0x30e2173cbb913b5) (w 0x1bf64e483b7868a 0x2dbc173861b0556 0x7fa3b0c6370cd6 0x2d040da4775868a)) (q (w 0x13ec22f847b0702 0x8d443584910cf2 0x8d63058942836b 0x2c8a0afc45f02bd) (w 0x1db41ab86e50206 0x30843a24491865a 0x35c14184b08f1b 0x1e323c7c2f90152))))) (q (q (q (q (w 0x363c2ac478d9652 0x1e6e34185a90c02 0x20ec3d2c4910f19 0xc41c080d505c2) (w 0xf9c29b8d690efe 0x23ec27e85010022 0x1ea622f847b161e 0x41c08583af0f81)) (q (w 0x1fbc3eb8cff1522 0x13f4280841a875f 0x56417083ae8f87 0x35400887a90a7e) (w 0x23ec22f847b0702 0x341c63943af836a 0xfbc3008d690536 0x209417c86850d06))) (q (q (w 0x1e3442947a99076 0xc4587815f0922 0x1dfc47d845f08f6 0xf9c29b8d6907a2) (w 0x11ec58784fd0a02 0x1f0c23d449188be 0xbe4342478d88be 0x1a141a688f28f8b)) (q (w 0x214c52e87f19ba6 0x11ec1f78031161e 0x2bbc1bd47fb88be 0xefc032827d026e) (w 0x1fa4044845912fe 0x1e341f787fb0f8a 0x2c3c01887a90702 0x14fc0ac845f08f6)))) (q (q (q (w 0x23ec00883af0922 0x29744794065836a 0x374c29f8685069a 0x20ec3e183e707de) (w 0x2c3c14a82c9026f 0xebe22f847b0062 0x117c23d87c311f5 0xc043398a0a8f87)) (q (w 0x9f42cb86450b9a 0x1fa42c5808908b2 0x14fc0ac87fb0f8a 0x1ea43e183e707de) (w 0x442478065075e 0xc41c08b0f09f6 0x6d447d845f08f6 0x2c3c008813680cb))) (q (q (w 0x23ec22f847b0062 0xfbc3f84137836a 0xb823f8c45f08f6 0xe0447d880981aa) (w 0xa5409b845f08f6 0x2046300829a826f 0x1be419683290f45 0x1e8e24c848d057e)) (q (w 0x1f143f48c8501fe 0x1fec06b80a90506 0x14fc0ac878d07de 0x1ea406a85010922) (w 0x2c3c47d8031026e 0x440da845f08f6 0x23ec00883ae826f 0x117c3d14491836a))))))))) (q (q (q (q (q (q (q (q (w 0x165a3c6c28301ae 0x9f422c85f90b9a 0x1fec3e287e9010a 0xf9c1f7853f02b2) (w 0x123c24887a90f86 0xc41c08b0f0022 0x6d447d845f08f6 0xada032c13700ca)) (q (w 0x11ec1c080d5075e 0x4de469883d08be 0x21540af8b510f89 0x4403288d3026e) (w 0x2c3c22f847b11f6 0x1960da850109fa 0xa5409bc413158d 0x23ec22f847b0062))) (q (q (w 0x1ba419682c0856f 0x36c63c870100aa 0x12463a38164875f 0x30a4304832d0ada) (w 0x12641d780c10eda 0x2f542598d1514ba 0x6d459482b7075f 0xc414a800700ca)) (q (w 0xade47d845f08f6 0x4415b8a411075 0x1e923d1c8fb01aa 0x14343f887990f3a) (w 0xf241e3803114ba 0x20223ccc45f08f6 0x1e9622f847b0702 0x1c3d287991075)))) (q (q (q (w 0x6d400887a3052a 0x4da3d1c8fb00ca 0x23ec22f847b0062 0x1e6415b4137875e) (w 0xa540038065036a 0xb2441d42b791f6 0xade00887a3056e 0xd600c801f0069)) (q (w 0xebe22f878f08f9 0x1c0328011026e 0x117c23e847b0062 0x1e6209bc1b51652) (w 0x19409b83ef0f8a 0x6d423d847d000e 0x80c1a9413788be 0x2a3c7c29b1ac2))) (q (q (w 0x19a43a08609033e 0xae43c782f105ee 0x104c20c849905be 0x1b94008845f17aa) (w 0x1e8414187170dd6 0x1c5e2b681a285bf 0x124c15e82bf065a 0xbc417b87448f33)) (q (w 0x126407f88008f47 0x12cc30487990f4b 0xa0c375873905be 0x214c06b815f0152) (w 0x19400881371076 0x11ec01880d5000e 0x117c0da82b708fa 0x4de408868280cb))))) (q (q (q (q (w 0x182215bc0891559 0x12643cc83290cd2 0x297400480c10eda 0x1d82004c00701b6) (w 0x1fb403240c18d76 0x312216fc011107a 0x35416f84b38642 0x30ea16fc06511f6)) (q (w 0x5a424c4669868a 0xd14663416981fe 0x5ac0ff47618c8a 0x1cd40af80088f33) (w 0x35a43bf83d10e06 0x1c0e27e850108be 0x33fc05480ff0f19 0x117c16a88250fae))) (q (q (w 0x35400383490c96 0x11641df473582b2 0x1f640448499072e 0xc3c3cc47a994ba) (w 0x2a4c3c9858b0cd2 0x1e3407f866b0d76 0x56439a87a90152 0x4438183e70a7e)) (q (w 0xe04003867909f6 0x117c23e847b0062 0x6d403282df0a02 0x1e3635e87bc8e6b) (w 0x5a440047999062 0x1e3442447a98112 0x1cd416f806509f6 0x162c2e382e68f1b)))) (q (q (q (w 0x18cc33586bb0b5a 0x1e84392458b9016 0x1e340af80a901ae 0x11ec01880070e6a) (w 0x15522e3c45f08fa 0xefc2cb85f50af6 0x1fac22c827d0b5a 0x14fc31981590112)) (q (w 0x19e4247870307ce 0xc41c0800700ca 0x11f4008883d08f6 0x1c942e3845f036a) (w 0x57c05480d70f42 0x11ec01885c710aa 0xb7c22f800708fa 0x6d63b1825a80cb))) (q (q (w 0x2364189800910d1 0x41c08587cb004e 0x35441d82c918f6 0x131c008845f1a02) (w 0x133c256877f09a2 0x1c20187090e76 0xda004c50100ca 0x29540aa823f11ce)) (q (w 0x213c09e808d068a 0x1fc0c188d90092 0x41c08587cb002e 0x20ec16480ed18f6) (w 0x1aec37e8b60806f 0xe0468080368093 0x4422f800908fe 0x19426884c709f6)))))) (q (q (q (q (q (w 0x7fc1a28a988013 0x4f60768a40806f 0x20ec11fc2c91481 0x96c259879884b7) (w 0x13541f6847f01aa 0x13ec008845f17aa 0x240038065095a 0xb7e63d883084b7)) (q (w 0x46c55580810f81 0x884095812f0a8a 0x13ec00887ef0967 0x104c51380ff098e) (w 0x4407682df047e 0x96c2098a2701fe 0x1cb2004c00900ca 0x8fe1bb8307062e))) (q (q (w 0x3ac070810b0049 0x3ac01280750242 0x2004412425b81c2 0x1b1c2a342df8022) (w 0x13ec2688849060f 0xc5e0048065098e 0x2418b84c704b9 0x274059400980ca)) (q (w 0x6d635e81b48167 0x12b426a887517a9 0x1f4a18bc06509a2 0x4ac09c80a113c2) (w 0xd040a981571162 0x104c24c826501fe 0x13ec22f82cf062e 0x134440580111062)))) (q (q (q (w 0x9c40ff413980ca 0x804505426584ce 0xcb419488ad0e8a 0xdde0c989d90aee) (w 0xddc2bbc26503bd 0x884375812d0112 0xa6c06a80d902e6 0x2a4141810110f2)) (q (w 0x20c443a84c709f6 0x106417c880b0022 0x104c24c80ff09a2 0x4e442f831708be) (w 0x4e6004806509a2 0x1b943b682dd106d 0x57c14f847f0066 0x1c6c22f80a90506))) (q (q (w 0x1c6b4840305bb 0x1942568501099e 0x33dc23f43178012 0x2f5428683ed0f42) (w 0xb743c84377895a 0x12b41bb85a10f2a 0x1c1bbc45f0152 0x240328139062e)) (q (w 0x4e6393817a8013 0xc5e10582030155 0x26004872300c9 0x31fa286c7170c11) (w 0x104c24c857b81fe 0x117c43582cf17aa 0x1354008883d095a 0x24445806509a2))))) (q (q (q (q (w 0x20f4164813c8b43 0x1e922e3c0090022 0x2f5443c841301aa 0x16842e3885505f2) (w 0x12b422f84d109aa 0x222c008883d00ca 0x3b43a745a18012 0x215416486370642)) (q (w 0x133c2018d6905ba 0x20f403284ad0a02 0x1684469888b0022 0xddc42a42dd8012) (w 0x222c2d082dd0b8e 0x2a2a004c0650012 0x11423e40658c26 0x2241df404588be))) (q (q (w 0xb7621b8381072e 0xdde47d80d51865 0x14e22d0c4e315cd 0xcc56645c7947a) (w 0x1c0e4a6847f0dfb 0x272216ec2dd0a71 0x1a2c2fd87178482 0x18dc2d9844d1a9e)) (q (w 0x2f40188bbe8e37 0x1c47d853908f6 0x237422f849500a6 0x20ec6eb88528e47) (w 0x1aec4b4472581fe 0x972396c66b104a 0x1344392872d1bae 0x3fc39184c70022)))) (q (q (q (w 0x22fa12ec00911ba 0x33dc20188d51276 0x13441cb81010e06 0x117c24a88dd00a6) (w 0x1c004872304ba 0x33b41f0855084bb 0x1c962638c2e87c3 0x97612e80090e46)) (q (w 0x882391c0ff11b9 0x198425a472d8256 0x1d3e6eb88308e6b 0x12ca3c6c0ff1991) (w 0xb243f780ed0a42 0x3fc008874f0f1a 0x12ce02284c711ba 0x1fc03a812b0049))) (q (q (w 0x8863f981190442 0x3ac01280750241 0xf02110c22101c2 0x35408b847f0702) (w 0x2124290822105be 0x11426384b3104a 0x237407f8495072e 0x3532022c01108be)) (q (w 0x11208bc5270a5e 0x6d2022c00904ba 0x13340b341b58cd2 0x11f423f84950066) (w 0x22d406a894d053a 0x1c8c14187051866 0x21d422f885f059e 0x59e40580111062))))))) (q (q (q (q (q (q (w 0xa8423f82870df9 0x672110c45f053a 0x1bc10582030156 0x2b420684171ac2) (w 0x1c7c14183af0536 0x36437186e50dea 0x67617c8221017a 0x82e029801110ea)) (q (w 0x88623f86fd053d 0x162c22185271a99 0xe0436f83e5077e 0xe5c008883110ea) (w 0x1d12143c0d9116a 0x11ea16fcd6105e2 0x117c04482870e4a 0x88445a80111062))) (q (q (w 0x14c10582830202 0x21d40b388dd092a 0x11412e800908be 0x6d627781b482cf) (w 0x2940a384ed003d 0xda40ff8269042e 0x10cc458812d025e 0x259c33481530d66)) (q (w 0x209c36585210682 0x237407f88010fde 0x59c06a80090022 0xcc1048d44814b) (w 0x4044a6829d08fe 0x29414180a911ba 0x114004801108be 0x2ac0ae40a5800e)))) (q (q (q (w 0x1c008819c8417 0x14840da419d80a6 0x20043f7883b0d7a 0x35407f8011033a) (w 0x23740b3845f092a 0x9740228009014a 0x67600f872882cf 0xa7401982f71a89)) (q (w 0x11fc1418101129a 0x237424a805302ce 0x117c0228007014a 0x882022c0090022) (w 0x30cc41e40a58202 0x2446e80ff0022 0x20f416480ed008a 0x20f20b3c0450022))) (q (q (w 0x35407f80111002 0x6d6022800911ba 0x14c44582830149 0x215446e845f092a) (w 0x6d4004804502ce 0x2f846018bfc8013 0x209406a8045823a 0x1dc5fc40a58022)) (q (w 0x3b408c88e90102 0x237441d80ff0c6e 0x59e00885031a5e 0xa9c0a3818b012d) (w 0x370c22580ed0626 0x117c23e84c71a3a 0x3fc5ef41b597c2 0x2f840da84fb11ba))))) (q (q (q (q (w 0x209405281671062 0x8bc0d140a58022 0x209c4ab80a482cf 0x1bda052c0090022) (w 0x85e0a181b5825a 0xd8c2038279012d 0x6d43338217027e 0x1a6c19a850c836b)) (q (w 0x35fa10bc2bd057e 0x105415a86090ad2 0x125434f837100a6 0x237426a84cd08fe) (w 0x117c32f88db11f6 0x15c052425d8012 0x9a603a896e80af 0x1f2213cc1070e59))) (q (q (w 0x131c13482790ca6 0x13ec62482ef0d52 0xa1e07680090fee 0xaac0c1828f0f91) (w 0x18dc1348321054e 0x15c076828710d2 0x15e0088957014a 0x29400889571481)) (q (w 0xdb413786668307 0x251c4a042699302 0x9be13483190612 0x29402b825b0305) (w 0x1f2a02bc01112ae 0x96e03a807f101a 0xa1e02b8de70149 0x9a21d7c90d0be5)))) (q (q (q (w 0x444ab831b0da2 0x214c052883f0fe6 0x15c0c180d504ba 0x8cc0d14057850e) (w 0x68c39d8b68814b 0xb042b7823300aa 0x142422f84991a2e 0x60e0088009065e)) (q (w 0x23ec12ec4c704f1 0x11ea134c0110fde 0x117c134803104ba 0x1f0212ec0110fde) (w 0x1bbc013825d075a 0x2427d88291766 0x13bc13c425d8022 0xeb408d80810f82))) (q (q (w 0x13ec12e883b0fde 0x4400485031062 0x60c07f810301da 0x2402b832f0eda) (w 0x68c589873884bb 0x25ac20a856f0466 0x14c008832f0d4a 0x2446e845f092a)) (q (w 0x97602b825d0347 0x31ea134c02104f1 0x15c0c1825d01fe 0x97602b81a301da) (w 0x200406a84551a39 0x140c0c1884901fe 0x97441281a309f6 0x24008845f00ae)))))) (q (q (q (q (q (w 0x60e367888880af 0x97636d86cf10d1 0x372a13ccb0d06a5 0x140c1b885090a0e) (w 0x1b9405642878012 0x11fc23d80d701b2 0x16b4319843c86e3 0x15b41cf441798b2)) (q (w 0x1ce434d87790c12 0x124c10b82bf057a 0x82c1ab42178a12 0x82e1978ae90462) (w 0x82c3c782f705bd 0xfd439086f300de 0x1b9437086eb07d2 0x11fc1b880d90efa))) (q (q (w 0x82e141832f000e 0x82c1438d651a05 0x4042848507000e 0xa0c05482170932) (w 0x117c02b80110012 0x197c6b28cea8417 0x3542143c0070506 0x11fc14f83ed0066)) (q (w 0x126407f81010c52 0x442838509042e 0x1c22f80a90506 0x1a9216fc0570012) (w 0x11fa052c9d9014a 0xcd46c843e98c52 0x82437786e50e82 0xa7c1fac7690066)))) (q (q (q (w 0xfa423c83ed1a06 0x248446e80ff0202 0x117c054828305be 0xb7e02b8009000e) (w 0xdc653d841506e1 0xa7c14e83ed07e9 0xfa6003828308fe 0x83e10782050155)) (q (w 0x56c10783170535 0xcd4199853d0e82 0x100c6c8840d083a 0x24840038283099e) (w 0x85c3d2420f8e42 0x35400482830022 0x117c16f847d0152 0xccc6e7431780ae))) (q (q (w 0x18a21fac8db0d52 0xc5c46e841d81fe 0xb7e22f82df08fa 0x13c408082871075) (w 0x82c10b88270932 0x117c0548283098e 0x20c428484fb00ae 0xb7c00880090a06)) (q (w 0x2ecc353883a8417 0x20c4105847d02be 0x117c00884fb0a06 0xb7c02b8009000e) (w 0xeb463e87c08417 0x20ec18d81430256 0xfa406a847906e2 0x248422f80a9098e))))) (q (q (q (q (w 0x209c46e810101fe 0x24003820b0346 0x85e16f801100ae 0x29e463e8bf31bb9) (w 0x267463586d309de 0x171c41842878636 0x1dbc1fa883b050e 0x35406c815f0dca)) (q (w 0x40410b847b08fa 0x68c46e882701fe 0x2a400882df0416 0x15c004800708be) (w 0x218c16181988013 0x1a84281832f115e 0x166c2cf88150d3e 0x21340088009106a))) (q (q (w 0x298423f40578012 0x117c07687a88333 0x1a0417781990702 0x213400888350b32) (w 0x117c2cf86090502 0x11fa0ccc0090b3a 0xc436f41a399e6 0x232c40a80488417)) (q (w 0x23ec024c4c709f6 0x231c31b81a30416 0x20d443d83cb0332 0xa0402b884d0022) (w 0x16742cf86090516 0x22ba0ccc45f0012 0x166433f84d1056e 0x4400488350b3e)))) (q (q (q (w 0x11f44e48a648347 0x19ac31b80490ec2 0xe6c45c81a3118e 0x6640818499072e) (w 0x13ec02b88cb102a 0x16742cf86090502 0x126004884d08be 0x4441a82c91099)) (q (w 0x21346f380090092 0x460088009106a 0x16742cf845f1869 0x4a004c0110012) (w 0x60414940118422 0x41c08588848093 0x6662e8858280af 0x68e0ff89fb1589))) (q (q (w 0x2162105c1a503c5 0x147c0c142178a3e 0xa1e0998bda8307 0x2a22161c52710b1) (w 0x16ec0ff42df8642 0x8f611e8156862f 0x201454e829303fd 0x7840f2823b1392)) (q (w 0xdc60c280890527 0x1f2a1e5c0750f99 0xa9a1f4c07f00ea 0xa4a1fac0ed109e) (w 0x364a149c18512fe 0x41c012444b80aa 0x137c27680228967 0x42c075802489e3)))))))) (q (q (q (q (q (w 0x22463f8a43018e 0x4f609e800910a2 0x143654180c70049 0x21622b6c2330d41) (w 0x323c42a458b93a6 0x18fc36186508b77 0x2449b813c8b8f 0xe1c2ac413d8362)) (q (w 0x14bc16146538b5e 0x137c27883108587 0x9942ea83ae8623 0x19e43f9830f0ec6) (w 0x1374275832a875f 0x9e619882788d37 0x22461580570241 0xbe45068bd08d4f))) (q (q (w 0x47407083e88d7b 0x42c03646df8242 0xf1421083b080db 0xe3c2ac46f78782) (w 0x4ac44246fd830e 0x330436388d08e0b 0x1c96004813d01fe 0xa0c17c8cbb1001)) (q (w 0x4f400488cf0e4a 0x1ca6019898a8e4b 0x1cb607f8cc10279 0x2a0c063810b0f99) (w 0x1cee39682d30112 0xa0c19781030f1d 0x1d3e00382f901ae 0x1d3c3bec2f910f1)))) (q (q (q (w 0x1d3e09e81b11982 0x3ac07083cb0241 0x1cec3a782d3023a 0x234a1e5c7250d86) (w 0xb4c36f472d8e5a 0x1c9436183cb0e5a 0x61c1c78c0c8797 0x42c08387cc8dbf)) (q (w 0xafc209844a8e4b 0x112e22f849911ba 0x15c03f838f02d1 0xe6c258472d88be) (w 0x12c608184b08737 0x134439686291461 0x2446788b305f2 0x112a314c3cb027a))) (q (q (w 0x1344698472d8506 0x47c06a8a308e77 0x47e16982f90112 0x3fc6608cb9116d) (w 0x1d3e1e58629027a 0x31fa3c6c63f18ed 0x18a43a7879185a6 0x6be11d81ae8e9f)) (q (w 0xe6a3cac1e503c2 0x35c14184d10362 0x35c396439b827a 0x134417c8a3101b2) (w 0x28c424c839b0e5b 0x134400382f908be 0x1e6607f813d0e9e 0xafa08fc4d1023d))))) (q (q (q (q (w 0x47c09e47a18326 0x117c1cd8498823f 0x4f426882f91462 0x35c14181b10962) (w 0x4f426882f91462 0x1d3c3cc811e8737 0x1e34469411f8c52 0x31fc31680ff1a1e)) (q (w 0xf2c45a862905a6 0x30ac02b411f823e 0x242c1e5cc7f0012 0x1f22314c0090362) (w 0x1b6408581071856 0x41c61587d28db3 0x6c448586d90216 0x31fc08f86290012))) (q (q (w 0x47c0d880091216 0x135426689588c53 0x1d3e17782728db3 0x3fc68786c911a1) (w 0x24314811f10ce 0x1e661178afe8f1b 0x13441bb47a5857e 0x1e340d8890b119e)) (q (w 0xdde004811f0c52 0x343a3c6cdbd0b55 0x6c4004890b0af6 0x32e4314811f10d6) (w 0x47e1bb86d706ee 0x115415b833b0551 0x24459811f06ef 0x18a61a189fe8af7)))) (q (q (w 0x1cb22d1c5a30a71 0x28c406b839b0962 0x6c42bd84d10506 0x233c43382f91106) (w 0x1a9a1cdc13d0012 0x241a481b11216 0xb4c543439b8736 0x15ee09781408963)) (w 0x47e1cd811f11f1 0x1b6c8b106d9 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17614035677211269466238532514847277060),(3,67),(4,66527433515093),(5,27112816739),(6,14765711573),(7,77078356160925530878091426),(8,32947139582506186584784942),(9,32038895677780574549164076),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,810728206269186100),(26,1135026966690889852),(27,77077212192565436492202119),(28,1040453574143180962),(30,13960265861),(32,108313439240333),(34,828761848513986600),(35,9003074081739215569064),(36,139103388934313),(43,136349576364152),(44,122060220211335),(46,1135030815786934396),(48,468412297619251205),(50,1126034609769251003),(54,138548599619708),(62,112713230590085),(69,1035947774888738918),(76,1157564204535513140),(82,727947130258135529607120879622),(84,47834259169287),(86,119688268305299409180672066),(87,999914026577346708),(88,9408979023552627589310),(89,792729751416569992),(95,155035032051733),(96,77078356052834191414673556),(97,869298094323564692),(99,12349235336),(100,9334935305788366569524),(101,12349399175),(102,896305396356022406),(103,12081062043),(111,959367885767114885),(124,14765695109),(126,117112082702469),(139,1148541065248735328),(143,1135000021809946709),(147,13429792686196140769324),(155,563000534983155748),(156,1747420847360221188),(158,761165517469425716),(162,112713163833498),(175,15089828512195668254741),(176,140752589652175),(177,26643054691),(178,27381252195),(179,10847144917140509089798),(180,882788549220032594),(188,11073396756),(189,1315075283132653572),(190,1315079681447600132),(193,139103322210511),(200,810742502202318980),(203,53881573171238),(204,1108012517094187174),(206,981897982156013608),(209,9408686253839297642658),(214,95668787273862),(215,126455716831366),(217,1153061709118496958),(218,477901681466855204862901256324),(220,103364428988509),(222,140203236540614),(232,4685941425714160476201),(235,119989023840511190087385094),(237,2150098844208105591415719610859524),(245,175377205469188),(246,139104999973084),(247,1806001728584532012),(250,463918595878076423),(252,1148556451766411303),(254,1153060605781328048),(255,102266259734690),(261,6789194548878142144647),(263,4549891048873094496091719882022287885786849288),(267,9150598493086273863800),(268,140753461969069),(270,65894058146388948185825332),(272,210474592093025682629977063430),(276,14905446628856175214636),(280,3355828239),(282,1112492474403037332),(286,999896435800588430),(287,9445881489759491399842),(292,1252047979570151442),(294,1076482369484349590),(295,9408695258289840373902),(298,16912310364),(299,14647106643978392584196),(301,1135006623242199164),(302,141302344679488),(304,14429618321),(305,563000536124137532),(306,102266461036706),(308,122060555845779),(311,9445872482560236658850),(313,869298094524989503),(316,572024227247915055),(319,68726725238869),(323,8302021203960930631814),(329,1139511872942579848),(339,846777897163456660),(340,15101100201),(344,10939777126),(347,15101116585),(353,1148554259388268664),(355,12953395350),(357,9482747974450886811784),(365,3911115110478942609412),(366,6235436397760904486981),(367,139100570427556),(368,882806694182461588),(369,140204712902852),(371,77380661420849020724936866),(372,5132053815797784654234914101256263),(373,628949711360505988119847665819),(384,17114652838),(385,1148524020670759074),(387,140202833854684),(392,8302030241950336450612),(395,1139541010336301218),(405,981897982156111924),(413,1153045213625245893),(419,118209849229448),(429,56629010014249),(434,4464607518428148080678),(438,9445602261634255274146),(439,80273342496835),(440,1139511872942579874),(443,17181712553),(444,887298196832829572),(445,896305396087570564),(446,950348591616016516),(447,124804368744580),(449,178125984538628),(462,1468220762757849094),(463,1468229558850871302),(470,10067542151),(471,77380661434328480707059764),(472,1035945575865442438),(475,140754602934447),(477,141303150592196),(485,9150413815807086354517),(486,137997232881729),(488,15053020595190753755202),(490,923326993851793540),(491,101164800729109),(492,932334193106534532),(494,572025878461669447),(495,986377388634980484),(496,1148557008704159797),(497,119860593524899),(500,1135000024628928636),(506,828761848916770978),(507,17181941985),(512,1153060606586691772),(513,123314344747336099095494722),(523,140754468700356),(525,3911115110478942609429),(526,11341586453),(527,38387453479846891496267846),(532,1121527164602957921),(541,13429720631351687086097),(542,138005085782212),(549,252566065287037951859268665348),(555,9445881504603434876992),(557,572025877991931983),(570,981902380739747986),(578,120960574849172),(580,1098995421161300116),(582,4161183766),(584,3911169165218134999084),(590,869298644079460514),(592,122060220711062),(595,17114521735),(599,15053110685878018875453),(600,16711950505),(601,810730955048255540),(607,5213203264276220065956782671282351),(608,1153060607928934588),(610,9224385468831423414426),(619,262472305979671137239970709570),(620,36876259347866505580003372),(632,123709890871443),(646,828761296610574388),(664,101166412382341),(673,140752589668572),(680,140204712976574),(684,15839297700),(687,21103644531929143014340069997037010948),(694,572024227046481959),(699,6862949995027451101320),(700,117110941851817),(701,120960977109132),(702,436899746759057425),(703,828761849185075333),(706,130857387475110),(708,17114800312),(709,77078171576400550393643128),(715,69521130771161211678630024),(720,9335047910078071439424),(721,807167736801559851526183862278),(722,17114652711),(723,810739200848347188),(725,200118431744044),(733,9371756706103164411956),(739,140204444647649),(740,1648378493358686254),(741,1648386740299874350),(752,1144045712428351662),(788,140202632241302),(807,68725584339004),(809,1679524),(810,9445877009802451091630),(812,17181909176),(813,12950091770787864870978),(819,106115691282594),(820,1153061707238989974),(825,1148553160883421371),(826,74357940935341590908985522),(827,16980222145),(839,1153060608667254972),(841,9002880406064584867988),(845,9335065932723052249140),(852,69827377725500),(853,9126993941),(857,1153061708313116862),(858,131401304367238),(862,563009331411722260),(866,101166412365847),(876,2535563671855448907461402672087084),(879,16577273989),(880,1751936540138848260),(881,1769950938648330244),(882,1787965337157812228),(883,9187496452391485522012),(884,1751958533056086060),(885,1823994134176776196),(886,3318039),(887,1842008532686258180),(888,7748447747163028619411),(891,1035945575193837702),(892,252563344687448504474666156038),(893,141304223498304),(894,15839076485),(895,98967322140813),(897,25692699230105672135884806),(898,1116977928732704888),(899,3318037),(900,3350805),(902,3252503),(903,25994340371182922812669956),(904,139104663568468),(905,3350807),(906,3186971),(907,9335128965523971645602),(908,3318043),(909,9445872513897727434914),(913,83019436843093),(914,139648111247486),(916,3136216737647807332357),(917,3252517),(920,1153027619828400290),(922,4612109407376003186714),(923,3285287),(925,4686035998007666155573),(926,1769972931565568044),(927,14352044320389790793794),(928,1783483730447679532),(929,14499618272979467206722),(930,1819512527466643500),(931,1842030525603495980),(932,135254628819094),(933,292768064666509353),(934,68726725247027),(935,869295894963937341),(937,999903580948406407),(938,20936679731121633869434561674052943876),(939,140204444541154),(944,1148555359436914863),(945,139100905914530),(947,3219781),(948,69825297096763),(949,7121289985950198546568),(950,5838979091),(952,3187015),(954,1148522920823586978),(955,3285319),(956,3318087),(958,68723839246356),(959,14942340130748496445506),(960,14610298737421724516418),(961,140202833838287),(962,1148554809681100897),(963,140754468438203),(964,32039854998555396720312336),(965,3318097),(966,4021867631414518071340),(967,1338799984786681399450123550998534),(968,16711491734),(969,16980148388),(970,8486331029157569429638),(972,38085074315869460290175015),(973,7231686686777123766325),(974,3318111),(975,9445872513900345131213),(976,11207589910),(977,14905446628856040955950),(978,311992928795602618697516417046),(979,15053110685878018850874),(981,9335178504563673677892),(987,490934145456111620),(990,140754468741342),(991,80273342496875),(992,756685010740740136),(994,563009333223759925),(995,954843394345042004),(996,864771401797632064),(997,1134987379439861884),(998,1143994578694602878),(999,963850593599782998),(1000,1035908187637710950),(1001,1008886589873487968),(1002,32038674249289998237212676),(1005,15101255815),(1010,1013431426019229760),(1014,17114833077),(1018,106114214690949),(1020,612541232543621205),(1023,7859195749650737307698),(1024,11342626964),(1030,12148088979),(1032,67623992074276),(1033,140753461969005),(1035,563003284902903825),(1036,1148544912331382946),(1038,1622149),(1040,15503909011),(1045,15503990919),(1057,140202431144134),(1063,103915996954786),(1068,1117012568181407864),(1074,626471413061253009550160543838),(1079,1843333),(1081,140753462108365),(1083,1148541615004549255),(1084,4026966036),(1086,16980385973),(1087,828761848581095571),(1088,1153061708178972848),(1090,1116972980930379896),(1094,1148524020201070754),(1099,436884902143926289),(1112,106115557081250),(1117,68726725025851),(1124,342311506039324676),(1126,69827176546369),(1130,463924093772251215),(1133,69827377741886),(1134,51682885672982),(1135,95118830026900),(1136,563009333223923780),(1137,69825297276990),(1138,17181909223),(1139,113260906021007),(1140,134153372082354),(1141,1148536116574019782),(1142,468430990793293846),(1143,1148544913472413864),(1144,1153061708313116883),(1145,8254898198),(1146,1013432525396541492),(1147,51682885394454),(1148,17181909161),(1150,1148539965200285846),(1151,17114521810),(1152,103366240919692),(1153,116558367064148),(1154,123709488226454),(1155,1098995421160833157),(1156,126456656355462),(1157,101712879157288),(1159,130306355986516),(1160,134702322122872),(1161,101716972797992),(1162,1153027620096901282),(1163,106114214707336),(1164,140204712829121),(1165,1108007568822427798),(1166,68723436593188),(1168,51682885673030),(1169,140754200477909),(1171,101716973256744),(1172,9445881510652762488994),(1173,139104597328068),(1174,1108012517094514854),(1175,127008023134358),(1176,572017632124526614),(1177,968383332164452484),(1178,274854729019115366590001463342),(1179,101712879058984),(1180,9445881522748867313852),(1181,17114652870),(1182,950367285595668612),(1183,69827176415297),(1186,3173137230899041058820),(1188,14295867540),(1189,17181712604),(1190,3557064724),(1191,136905774579798),(1192,81919790981202),(1193,140202162569366),(1194,140754468700348),(1195,101709120962600),(1196,262470492037476332793191841836),(1197,9335119953376042066052),(1198,1153061708178522287),(1199,77380587633839737786450082),(1200,123315119501573945978855446),(1201,1153061705292906672),(1202,15089914069593136472110),(1205,69825297104934),(1206,9999908916),(1208,13758939272),(1209,15168348324),(1210,15101100168),(1211,123709958095053),(1212,140754468577468),(1213,47834460618772),(1214,9003002016999425859732),(1215,101166412488840),(1217,123709488152726),(1218,69825498669118),(1219,139104194666704),(1220,140754468847792),(1221,382843355748802580),(1222,17114603728),(1223,1144045712428294318),(1224,1139516821281816738),(1225,1126021967399051411),(1226,10134519894),(1227,14610298723676822290476),(1228,1153060605781278896),(1229,1099002567046897797),(1230,10067542161),(1231,136905037201604),(1232,134155586904269),(1233,1121512867863625780),(1234,130855844028592),(1235,130855642464337),(1236,9933299847),(1237,69823350849574),(1238,16712122552),(1239,123709823836368),(1240,12349145221),(1241,4026966052),(1242,140754602959063),(1243,1148555359436914878),(1244,2398355985748044619813),(1245,69825297129494),(1246,16980582584),(1247,4685936918815998222377),(1248,9445881522749001547998),(1249,262468981064678267941168398340),(1250,17614360195767043513140630773060124676),(1251,9003074081733309276242),(1252,1139514621721690274),(1254,572010484829143110),(1255,9003029029246710292572),(1256,69823350833184),(1257,140202498285778),(1258,16980336855),(1259,1139544861311606980),(1260,4161183782),(1261,77380661402821424854696098),(1262,16980582569),(1263,9371945894126522908814),(1265,127006881923183),(1266,69827377856604),(1267,69823350874150),(1268,9408979010357816631458),(1269,9445881521099734106327),(1270,12818202662),(1271,17181909238),(1272,9187586565073077551230),(1273,9445804942310728138925),(1274,106115355779234),(1275,562985691710398496),(1276,101716705206406),(1277,1148555905367113890),(1278,1148544911525945506),(1279,122058542899350),(1280,572010484829167686),(1281,314473646127153998484904353836),(1282,563017029805252677),(1283,32947139699609123953328172),(1284,81919790981188),(1285,1040433780048076967),(1287,495453140528119846),(1288,563009333223923732),(1289,13960249477),(1290,8043748802220791185540),(1291,68725651431484),(1292,563000536661000252),(1293,108307600261140),(1294,69825297104947),(1295,108308070047826),(1296,122602056810528),(1297,563003286044188704),(1298,1148553160883396798),(1299,47834460635158),(1300,1153061709319823535),(1301,3557081110),(1302,14899929286),(1303,47833453846550),(1304,563000534983155732),(1305,936843839980814476),(1306,1745043),(1307,9371909852130196578344),(1308,314470321470415540720478142508),(1309,122604069830694),(1311,9298023808193998979227),(1313,16711491732),(1314,140753461944496),(1315,292766963879641105),(1316,17114767575),(1317,16711868597),(1318,16712122549),(1319,68725181653069),(1320,77380661335249838392287394),(1321,77380661294670157846200361),(1323,936845491261546632),(1324,136904701427878),(1325,990895283725566097),(1326,3210030734989714432004),(1327,127008694296791),(1332,9445881489759491457199),(1334,1153045214564843613),(1335,495453140528185385),(1336,91817744515134),(1337,1098979476296319109),(1338,77380587570814084632092834),(1339,140752589652173),(1340,140754468741325),(1341,69827377872990),(1342,136904701567144),(1343,140752589553869),(1344,140752589668571),(1345,1507461),(1346,16711999672),(1347,16711950520),(1349,1126004373065261234),(1350,1108012517093662791),(1352,1148517422661386385),(1353,140754468946108),(1354,1035945576267300947),(1355,1108012517093875847),(1357,495453140528414761),(1359,1022418282630906004),(1360,8781690634858913120422),(1362,1148548762367180966),(1364,127007552766087),(1367,76473561164703735578198178),(1368,7121289990348714901666),(1369,74357461319945091019423815),(1370,113812809744520),(1371,135255904018630),(1372,9002970490149545255045),(1373,69827377872958),(1374,7822234720708013883476),(1375,77380661402821425928437922),(1376,1130537662727880868),(1377,981897982156251301),(1379,26297162157934534205808644),(1380,968371786755506323),(1381,14429888659),(1383,490942942623146004),(1384,8781690619463803961513),(1385,572025876515299376),(1386,53332421550148),(1387,572010485097603104),(1388,140204712845502),(1389,1153061709319692478),(1390,9445881522747390746814),(1391,140204712845505),(1392,122604070322238),(1393,468430992672604201),(1394,1117015317564457080),(1395,981897982156210240),(1396,8523227183),(1397,27490542338055),(1398,1144034165945630846),(1400,121501739794452),(1401,468396903785209861),(1402,140200686092464),(1403,792728651904958600),(1404,14899929223),(1405,16912310332),(1407,38085074315869460290191404),(1408,8389484636),(1410,118211393142934),(1411,68725651243067),(1412,9408965508355497582782),(1413,1117010915222388856),(1416,69825296998447),(1417,1824013929413140486),(1419,127008492937429),(1420,1148557009711120606),(1422,1148557008100319422),(1423,1139542110049312935),(1424,4685941425713019625513),(1427,68725651152941),(1428,68725651284027),(1429,1004420927289540672),(1430,468430992672219143),(1431,1148556459484610662),(1432,1135029716073300092),(1434,1153061707843240112),(1435,12349259911),(1436,8523702366),(1437,69825297104955),(1438,69825297129531),(1440,141295700901952),(1441,1153061707843354814),(1442,105561505751093),(1443,37480611406061045989908526),(1444,17114652887),(1445,77380661402821426129911970),(1446,108312969494662),(1447,468400752277233669),(1450,50583642480708),(1451,69826370846779),(1452,9445881522748866920621),(1454,66800715437450194964250757),(1455,113811265822860),(1458,57181517570055),(1460,1837529677708247086),(1462,14905446628855839596585),(1463,140204712566957),(1464,981902380337037398),(1465,101167217688712),(1466,9408947493957323702462),(1467,1139547059999326328),(1469,9150553446643296927864),(1470,9335183041156771053688),(1471,1153061707843215536),(1473,122060219670551),(1474,127008023117960),(1475,136354073288824),(1476,113809185407112),(1478,4094124070),(1479,468430989384081446),(1480,1144032512986611838),(1481,77380661402830224773333190),(1482,1004420928631717972),(1483,7181320245),(1484,1153051260939018415),(1485,1004420928095387712),(1486,1745106),(1487,563017030140862524),(1490,9335178509518388240466),(1491,9076798001593969074199),(1492,1098984424299995299),(1493,114362967720069),(1494,562985690770808864),(1495,9076838540037124849798),(1496,468430989316923428),(1498,8523395679379461947524),(1499,114360954527884),(1500,1153061709118619823),(1501,17114800372),(1502,1098979476296319140),(1504,1468220762757849127),(1505,32946623168259260972310589),(1506,56629211316271),(1507,56628204453895),(1508,468430992672694351),(1509,130304812490844),(1510,563017029805056045),(1511,140204713132220),(1512,563017030878896181),(1513,16711688376),(1515,17181712591),(1516,8191282194922742087814),(1518,1121513419298078868),(1520,12349513861),(1522,92369111253032),(1523,9335178535360133865692),(1524,5071211541165059919798140304507026),(1525,756689958543065128),(1526,13154680941),(1527,140751448678576),(1528,7932856639454627004456),(1530,950348591616041092),(1533,6198763614035793461288),(1535,14429511775),(1537,12349243527),(1538,140200686059696),(1540,936845491127328904),(1542,16577495204),(1543,846777897163530388),(1544,134155586674861),(1545,134156258173092),(1546,15101116612),(1547,101165137272965),(1548,14765695124),(1549,136905171460193),(1550,139103322210492),(1552,563000535318634528),(1553,17181712606),(1554,20771337580031890127038055711911231492),(1555,15101255873),(1556,5838782483),(1559,17114833116),(1561,101166412382356),(1562,67076786634805),(1563,13960249513),(1566,959367887847833764),(1567,120960574963860),(1569,1134987379641188476),(1570,1108016365720846543),(1571,140203236540623),(1573,1153061709118496990),(1574,118209647952019),(1575,1098999269652856979),(1576,1153061708313141438),(1577,123709958095055),(1578,15973802199),(1580,140754468946140),(1582,13960265873),(1583,1153061707440578750),(1584,563017029335531597),(1585,140754602811582),(1586,12349243525),(1587,14295908500),(1588,14430150804),(1590,1067452079008948356),(1591,1153061705292906665),(1594,15503892644),(1595,136905708437673),(1598,120958896750725),(1599,12349415574),(1600,69823350931504),(1601,1121499673456427156),(1603,140754200461543),(1604,9445804952206936891567),(1606,2089209),(1607,69827377741889),(1609,16711950529),(1610,122060220784775),(1611,123709957996637),(1613,134155922342052),(1614,123709823779023),(1615,16980582646),(1617,139104597328036),(1618,1747425245675167748),(1619,9003074081739819655349),(1622,36876001003375281740070918),(1623,17181958393),(1625,1153052360450580625),(1626,572025878663061569),(1627,16712122537),(1630,130857387614374),(1631,69823350849558),(1632,69823350874134),(1633,2040001),(1634,118209849499795),(1636,12349513878),(1637,10133946418),(1638,112711754195080),(1640,123155436830816),(1641,140753327743152),(1642,134156258173124),(1643,1153051260871901359),(1644,51682885287958),(1645,981901280825409620),(1647,116558232862804),(1648,1652879341253935148),(1649,4685936918815998386255),(1651,139104932913336),(1652,1148548762367180998),(1653,170161456337575601869779096912309474443270),(1654,140203236311206),(1655,314468809833471633322033012780),(1656,75264635345092405945073832),(1658,631423777755100336306609701014),(1659,15089819494550180372486),(1660,563003285440069692),(1662,69826371084375),(1666,140753326710833),(1667,563000534513369133),(1668,563000534983090213),(1669,47834259144711),(1671,572010484829167638),(1672,9408852905719624155286),(1673,140752589668557),(1674,563017029805154349),(1675,69826370846742),(1676,572025879535558743),(1679,12349259797),(1680,274854729019115365490154291206),(1682,53332622811168),(1685,3006791),(1686,16980582615),(1687,563003285574426644),(1688,572025878327337013),(1689,139103388999853),(1690,959366236499771539),(1691,136349442162808),(1693,252559716987521837668862312452),(1694,262463237744553761983627837444),(1695,17614096561584327188230061121174118446),(1696,130855843766437),(1699,572017631654699070),(1700,572017632325853246),(1701,136905774579814),(1702,1008926177124515936),(1703,140754468847821),(1706,56628405936150),(1707,495453140527923222),(1708,495453140527947798),(1709,69825901010991),(1710,140754468602032),(1712,163426221028544491710826299398),(1713,12953493637),(1714,2576175536713549185944262510354485),(1715,234199826416320516),(1716,119687567288493311217205314),(1718,1022421581635739802),(1719,9076901588234025877654),(1721,572025878663061566),(1722,12349243415),(1723,563003285440184340),(1724,7181320242),(1725,9999654948),(1726,4686017986906684923945),(1727,262474119257666047147430658054),(1728,32040297801484556246286402),(1729,468430989316923400),(1730,292763115857453076),(1731,103364026269789),(1732,117110337503365),(1733,68723436593172),(1734,9445881521099197178046),(1735,90713736257586),(1737,30830486412040401280090116),(1739,50583374045252),(1740,69827377856572),(1744,46732801286149),(1745,51682885648403),(1746,319784162389303300),(1748,21104030009139818081447655068085469228),(1749,68723839246372),(1750,572010485164728400),(1751,69826371108929),(1752,136903493566660),(1754,572025878663045180),(1756,4161232934),(1757,572024229798355023),(1760,8523595835),(1762,2150098843603384418182525842767876),(1763,21103644531929143125007023640412209156),(1766,262474118076930293647676858374),(1768,982955826473932651420346269719),(1769,563017029469773901),(1772,106115020013716),(1780,37480611406061045989883948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573448 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28e21cdc39713c5 0x1c5439346a7899e 0xbc40bd84c90252 0xc08080c505ee) (w 0x88414e829f08fa 0x6c4062c45f0506 0xbdc0bd41299106 0x22ca38ac29d053e)) (q (w 0x1cb6004811f0d9e 0x140c3d4c6bb11a1 0x1f0e004811f0e5a 0x2804352856f0149) (w 0x234446e810313ce 0x1b8c39981b10d76 0x220c06c88dd0206 0xcbc3d440a581ae))) (q (q (w 0x242c08f813d014a 0x1cb400483cb0362 0x40c06240a58f86 0x29444181b111ba) (w 0xf2c485872d0f86 0x296004813d0362 0x34f209ec7bd1165 0x22ca1e5c329065a)) (q (w 0x145442c472d94f2 0x353c161473397ae 0x1ea63358c4b0b9a 0x2df2114c3290451) (w 0x1ef60c181ed08a2 0x7b42fd866f04c9 0x1ef640d85ad0f7a 0x22cc09e872d0e65)))) (q (q (q (w 0x2408f80a5027b 0x18642ef858a8e5b 0x1d8c1a286b10d66 0x206c344868d0b72) (w 0xf022c5c66b0c66 0x15c03f838f156a 0x162c27b84e310b2 0x29408f850311a2)) (q (w 0x177e004872d09f6 0x18a43b18b5903fd 0x177c334c6330cd2 0x47c27d850311a2) (w 0x1cb400480a51036 0x2941e68c588bbf 0x335a1e6c5df023e 0x1cb6187876304ca))) (q (q (w 0x1cb43c3826519a5 0x216440d80a50b5a 0x47c1e684f709c6 0x16e416143cd8012) (w 0x19ac319858b0d12 0xb0c39186688b17 0xf34468858b09ee 0x29440d811f0bbe)) (q (w 0x242c13743cd8012 0x47c0d883cd10ce 0x29605280091036 0x1f2208fc2091bd1) (w 0x2fa21e6c1070216 0x1682067c0cf0256 0x5dc6e3458b89ee 0x7d608181f48b43))))) (q (q (q (q (w 0x339a2efc45f0e05 0x65457f4669859a 0x1c8e2e785848e07 0x2a4a2dac5b50605) (w 0xb4c16685ad19e2 0x185c30a862b0c9a 0x2132326cc9f137a 0x2840ff4733972e)) (q (w 0x1f0e08184968143 0x156a3f8c23b0b09 0x1fee319855512b6 0x17342a885b50be5) (w 0x63c2ad45b593fa 0x18c2c34805871e 0x168c67b877a80c7 0x1602404c45f08fa))) (q (q (w 0x1a342f3860b0c1e 0x1a7c193865d06d2 0x1a3c6bf84151a8e 0x202426384cf0992) (w 0x273446e839700a6 0x2b0a2f3c45f0a06 0x19b44fa838719a6 0x1e1c41bc5570aaa)) (q (w 0x18cc2a985ad1526 0x13745eb83e290f7 0x21ec405894b09d6 0x26222f3c0070bce) (w 0x1e1c4fa487b8ba2 0x22963198ca29113 0x21ea462c16b02e2 0xc2443dc99113ea)))) (q (q (q (w 0x9ba2f3c8c50bce 0x9be167808912fe 0x2a4c3c3861d106d 0xc6c41bc5ad0c66) (w 0x20da2f3c5e7101e 0x13dc0ce48d7918a 0x231443d48d989c6 0x25fa47dc8d70612)) (q (w 0x176c2c1490d8112 0x26444fa895c8bb7 0x203c2d68a930612 0x179c47d88c10cd6) (w 0x1be620a86f88bcf 0x247e4fa85d10be5 0xc2418a87f310f5 0x243243dc5e711ae))) (q (q (w 0x203c41b48d7859e 0x179c43d884b062a 0x205441b43158da2 0x140c59c45e7862a) (w 0x1b4c35f88af1196 0x247a2f3c3150bce 0xc244c885ad0da2 0xc5445c88150bce)) (q (w 0x193440d88368613 0x1fbc41b43158da2 0x242c686d104de 0x9be18d8309062a) (w 0x2a4c263861d138d 0xc2631985ad12aa 0x24e218aca1b0aa9 0x11546ae45e78b72)))))) (q (q (q (q (q (w 0xe0457884168d7f 0x2b9a43dc45f12f6 0x2a4c2f9866d0b9e 0x155410d82130802) (w 0x16b42a98557008e 0x6c42c688610c66 0x1bd4037820e8803 0x57c37186e51012)) (q (w 0xfdc42f85030152 0x215c22f80d901ae 0x20fc004840110c6 0x83e326826f10ce) (w 0xc221bbc37710bd 0xe8c39146f588be 0x100c50f84168e47 0x57c396858b19c6))) (q (q (w 0x117c1bb887b041e 0x20fc3fb886310ae 0x219c0048401104e 0x9bc2d686f50c9a) (w 0x1fdc396858a841f 0x19e422b85ad1526 0x21ac3358401104e 0x19344338009041e)) (q (w 0x282c2ed420f84de 0x275a1bbc64503fe 0x110c2f84401870e 0x19b40ff8ae70ba2) (w 0x16b43fb8a930f0e 0x17cc1d987f0882f 0x105c4e485d10be2 0x154c6998555070e)))) (q (q (q (w 0x18dc3fb858d10c2 0xee42bb44178b5a 0x99c2f985fb163e 0x187454989c9061a) (w 0x209c0c287930aae 0x243fb85ad082e 0x18dc326826f10ce 0x17742c1420f841e)) (q (w 0x19bc57381ff1416 0xee63fb86150cda 0x209c3fb891306e1 0x14c6908864882f) (w 0x273446e84c7099e 0xe04191847b15aa 0x21842a98555008e 0x215c22f81b10b1a))) (q (q (w 0x1934433800910c6 0x140c13785ad0c66 0x19e41078b410df6 0x17d41d98ad088af) (w 0x1d8c18785d104ce 0xee46cb84c70d22 0x1242aa8381070e 0x16b431987f70aa6)) (q (w 0x11ea1dcc26f104e 0x158c43284c705ba 0x219c004845f139a 0x1bec281864d04de) (w 0x18cc33c820f1682 0xee443088270b5a 0x287a16ec26f08ae 0x5cc0af87930806))))) (q (q (q (q (w 0xa0c14d887911aa 0x2184431885708be 0x115c16e82ef0772 0x9bc107883f0df6) (w 0x185432e8ab285bb 0x117c1908ba5139a 0x83c5a086fb0a06 0x154c2d685550cf2)) (q (w 0x219c004858d10c2 0xb7431b864d04de 0x83c20b82dc841f 0x173c576420f84de) (w 0xd0c0ff426f8b9a 0xee61368a5685bb 0x17ca20bc5cf1889 0x175c2f844578476))) (q (q (w 0x115e12384568aef 0x155a2edc2130bf5 0x185c54980470436 0x1b342d686330c2a) (w 0x24e45dc87628bbb 0x19362d686330cd6 0x18cc36685dd0ca1 0x11c2ed85568bbb)) (q (w 0x1a2c271861d170e 0x176e2d686330d1e 0x1a2e02382130aad 0x138c5c3857710b1) (w 0x11c30e8c5909ee 0x18cc2ed83230ec6 0xc8e2ee881b0b5a 0x15de33684e30d21)))) (q (q (q (w 0xe6a2edc23b0be9 0x347c110439b8326 0x343c3e180ff0202 0x234428182d50506) (w 0xc8c36786bb1166 0x117c2ee888310a2 0x1dd2191c20f0692 0x89409f45dd8686)) (q (w 0x1bd621c853c844b 0x194237dc6eb0f45 0x19bc18b472d8c7e 0x1dd62dc879e862f) (w 0x1cb23cfc1750535 0xcbc1ad472d8d72 0x21ee2d0829a8fe3 0x1d8c34683170d1d))) (q (q (w 0x7fc2df868e862f 0x13bc18b45bf8ec6 0x113c0488408862f 0x113e2dc838709ee) (w 0x2041c7899b0235 0x1a3e28a85448d1b 0x34606884c308e9 0x12ba23ac0ef19bd)) (q (w 0x1b3c1fb44af8cfa 0x130e36a8c2287ef 0x1afa33ec63b1009 0x18cc3ba46bf8d9e) (w 0x20161ba89c28eeb 0x360a489c52d13d1 0x19e4064491f8b1a 0x24961b98d928193))))))) (q (q (q (q (q (q (w 0xa1a0d1c84f0345 0xb241b842878036 0x8fe167823e86e3 0xc5a2dac6c90b69) (w 0x146c01c43178c66 0x25061b98d7e8073 0x2e3a326c6bb0c99 0xd045a54943833e)) (q (w 0x25561678c6e928f 0x280a1d7c6bb075d 0xb5c3aa495b9672 0x5a608a81688eab) (w 0x112a4aec8051849 0x384134444b800e 0x251e364894684d3 0x8d21d7c321075d))) (q (q (w 0xb34526832101da 0xd0c4af49678646 0x16b46538a9292d3 0x110c2eb85f892df) (w 0x25fe4ee89668baf 0x932067c12f019d 0x145410b424b8496 0x93635d87a8842f)) (q (w 0x343c08188830189 0x3164bf820f0362 0x18cc2dc81450aa9 0x3ac5bb8142828b) (w 0x18a433980570bb2 0xddc18781450586 0x154c3228049019e 0x33e33586331036)))) (q (q (q (w 0x33c45e81f50251 0xc8c45980c511a2 0x21441078477091e 0x1ef2062c45f12fe) (w 0x7d411040cf8d9e 0xc8c27780ce8253 0x1a42062c97f018a 0x33e2638381087a)) (q (w 0x50a0a2cd2b0b91 0xc8463e83ad0e0a 0xc52187c0ed09de 0x22f218ac45f0aa6) (w 0x20e418a843d937e 0x83c468881b06e2 0x25fc06285ad0c6e 0x22cc367813c862b))) (q (q (w 0x6209ec97f062a 0x524097809318a6 0xc3c0a3814300ae 0x52607684ef0642) (w 0x25bc2ab82a50181 0xb9c30b85ad1526 0x1c6c5b786370586 0x4f435d866b1036)) (q (w 0x1542060c97f018a 0x1aec3358a2912d2 0x4f60978152818b 0xafa152c7170be1) (w 0x35d41908c830502 0x35441e88c10336 0x343a173c669059a 0xb3406a82e71aea))))) (q (q (q (q (w 0x1f4c1cb881c85cf 0x3fc08581070932 0xc8c16682e7023a 0xb9e06080d508be) (w 0x1dc4205839f1399 0x163c20087ad10b2 0x117c21e85610aa6 0x83c28188dd0206)) (q (w 0x2e92187c5ad0aee 0x155442c84170c2a 0x15dc22f85530802 0x66c0e243158b5a) (w 0xa41878315117a 0x3041908d67005e 0x23740818637052a 0x22cc46883230a06))) (q (q (w 0x2322173c2e71072 0x1fb4191430f87ce 0x8f44ef42e785ce 0x259c0a482e6847b) (w 0x1b3464341498646 0xc56315872c85cf 0x144c43b80230439 0x1e41bc421d8a3a)) (q (w 0xb8443f8293071e 0x1b8c0818d0e80f3 0x164c12687af11a2 0x29444181b1117a) (w 0x3040a480d901ae 0x1ec42ca424d92fe 0x117c12681f519ee 0x52405288830362)))) (q (q (q (w 0x2144459897f0182 0x6c449340a592fe 0x35403c80a50292 0x25fc0a4881b0182) (w 0x279a03cc3f7014a 0x33c23e40a59a76 0x22b2060c45f12f6 0x2302067c8310b1a)) (q (w 0x25020a4c83d0b1a 0x14c40484cf0992 0x1a92126c45f092e 0x140c4e6896b0736) (w 0x10042bb8aec8527 0x154c023821b082e 0xb8631985ad1826 0x2734432841512b5))) (q (q (w 0x1974107845f0a06 0x10046a643238d22 0xdc62a98633082e 0x1854336841715d9) (w 0x27e41d985f487cf 0x17440cc85810356 0x1eac30a866f03fe 0xe0416a8d330546)) (q (w 0x117c2a98c130aaa 0x231410783490c96 0x6ae2d6863300f2 0x19743d586f90181) (w 0x24fc08083210d4a 0x14c2d68633065e 0x83c2818497139a 0x158c6d7443d88be)))))) (q (q (q (q (q (w 0x140c4e6843d887a 0x83c003800908be 0xa94184458f80f2 0x33c36784550d7e) (w 0xb543f681490b1e 0x192c22f85ad0356 0x24462820f0692 0x14542a341ab80f2)) (q (w 0x110464e42a589ba 0x164e19782928b1f 0x18cc345888105c1 0xb8435d85530b5a) (w 0x86c30a87aa85c3 0x304c22f804705c2 0x18cc2a985550702 0x18540cc42e18b5a))) (q (q (w 0x2724263845718b2 0x15541c0830908f6 0x115e2d686330aa6 0xc843d5840107cd) (w 0xe0417084570d76 0x231422f85530aaa 0xc3a22bc5ad0c66 0x125429c80bd00a6)) (q (w 0xe0417184fb092e 0x131c23e847b0062 0x115c0678149185e 0xb8e03c800908be) (w 0xc8c30a866d06e1 0x1584100821b0f56 0xe0423d84c71826 0x16b431985530aaa)))) (q (q (q (w 0xba2187c2e308be 0x125c02989410642 0x273456a84cf1672 0x11ec26385610a06) (w 0x8d41b842e988be 0x6ac17483210aee 0x15541c0897b01aa 0x154c187804705c6)) (q (w 0x212a0d5c5ad0c66 0x2420a8563049a 0x2ce44e68daf06e6 0x240d580cf0a06) (w 0x1e422f820f05c6 0xe0419087aa846b 0xdcc21e8234849b 0x6ac0678503139a))) (q (q (w 0x83c004845f05c6 0x16340ce40cf80f2 0x137427585d30116 0x52422a8c2f0be2) (w 0x9ba0d5c6cf0b5a 0xf9c2f88be709ba 0x15541c384550fda 0x240d5855305c2)) (q (w 0x1b3c2d6863300f2 0x86c02341ab819e 0x55211ac5531826 0x7fc217832705ca) (w 0x9042f0843306a6 0x1afc2f88251042a 0x18cc462823508aa 0xbbc34a86cf0b5a))))) (q (q (q (q (w 0x11545cc86be842b 0x6ac18482151392 0x117c2d680cf0d9e 0xdda067c8c5041e) (w 0x33a4293826513e6 0x15442e68c4b0686 0x289a0d5c66b0d76 0x212210ac0ff072e)) (q (w 0x12bc61a42358b26 0x57c23d829b02ca 0x117c445897b0506 0x89c05241658ac2) (w 0x11ec2638aaf0152 0x25ec00380d701b2 0x6c4107845f02ca 0x304c0b980490ac2))) (q (q (w 0x18cc2d685550702 0x33c2a988c50356 0x12411a88548093 0x2314107845f0356) (w 0x29d2024c0cf0aa6 0x1b3c46285ad09de 0x100a024c0cf0092 0x232c46088d502be)) (q (w 0x25ec23d84c7185e 0x296003804908be 0xa6c06b80d90df5 0xa0c4a680a9178a) (w 0x1c22f88cb1182 0x6ae17789b282cb 0x5cc0b286bb1272 0x18cc05283810f26)))) (q (q (q (w 0x29610780490b5a 0x19320b2cd8f1149 0xa0c17781650c2e 0x22dc35d893902cb) (w 0x23142d68633014a 0x1aec1d78938814b 0x16b431980a510aa 0x5cc3c940a5819e)) (q (w 0x11fc17783810542 0x16b4319845f0182 0x8d62b184948183 0x1a942b382331a75) (w 0x26ec029832f13ce 0x2422f8503139a 0x83c00380cf0362 0x1bec3c7426f80f2))) (q (q (w 0x279c14180a9033e 0x9bc45688af065e 0x1c06080d701b2 0x12406781b108be) (w 0x2732060c20f014a 0x140c197896b0ace 0x294060884b1092 0x1e4107800908be)) (q (w 0x99c18b40498092 0x12436788c50d7e 0x18741264049819e 0x117c0c288a50f26) (w 0x2a92024c049019e 0x5b40b888230b9a 0x8c00c837e814b 0x42c25940c1803e)))))))) (q (q (q (q (q (q (q (w 0x83e3368688819f 0x1a1c126c0431831 0x25cc328899f0ff6 0x1aec45b426f8716) (w 0x27c0ab42e18d9e 0x13742758cda85c7 0x119433284b485d3 0xa1414e43098a0e)) (q (w 0xc3e1cd8930850b 0xa4e28188e30525 0x40c15f80550935 0x7c0118378862f) (w 0xc8e1ca839107c6 0x121b8c32f0525 0x16003828302ea 0x125a1b9c9930045))) (q (q (w 0x1c0406e437788ca 0xa6a1c8c0070dc2 0x368a1cdc391005e 0x2f41c843af88ce) (w 0xcd40ca89d887cf 0x3bc27a8c18887b 0x119604d80b488af 0xfe61fc8425003d)) (q (w 0xebc4b0822f0e8d 0x119c0808c290eda 0x21e410482830b42 0x40c5754209929a) (w 0x826141820908cf 0x21e2257c74716d1 0x336a1cdc2830736 0x13bc60e44b3825e)))) (q (q (q (w 0x1db4081839b05de 0x2244422832f1982 0xe6e0248457113a 0x50a25ac16119b5) (w 0x13bc0c186770966 0x304a0c1c2ef01aa 0x5cc48784b38c66 0x165633c894d0b27)) (q (w 0x16540c185930535 0x19e41cd885b0506 0x12422b88451122 0x130427784b48307) (w 0xb44435439b85de 0x93e04e824e896b 0x1252260c8d70fdd 0xc0c00745938c06))) (q (q (w 0x19b462c400f8632 0x16563d085868633 0x1a4a289c5131895 0x14bc1db45b981ea) (w 0x19461a08c628ba3 0xdf2332c4430785 0x9f40f1466987c6 0x1a1e19987448cdb)) (q (w 0xb7663185d105b9 0x17461c88b47169d 0x121c08d846d17e9 0x41c1bc446d81f2) (w 0x3e423684850216 0x5160a2839e890f 0x121e07784f5090d 0x119c1d7833310f5))))) (q (q (q (q (w 0x2cec2d044f58506 0xebc27a829b08ce 0x7fa27acb390506 0xebc1c8426d84da) (w 0x121e31a84868b43 0x172231acb391195 0x25022e4c69f046e 0x1a4e24a849700a6)) (q (w 0xe2c242c0ef0909 0x95e08082568d3f 0x165237ccd0506b1 0x1ce2249c3970926) (w 0x1be429f45958ef2 0x30bc54984c705de 0x1be635d866b0b5a 0x1bee0b5817112e5))) (q (q (w 0xcc619885c50d41 0x2f1a382c46b13a5 0x8a43a086eb04ae 0x113400c47178652) (w 0x25f42bf471b8886 0xcbc41e457f872a 0x1ce628c849e8e5b 0x291a06fc08101bd)) (q (w 0x166c1b2477182b2 0x173c55b43658b3a 0x11342f08d408b3b 0x37120f8c1f107a6) (w 0x1b5445a4779832a 0x1e8601787d48f27 0x164e5e4840f0b25 0x6b2032c60d00c9)))) (q (q (q (w 0x1ea62c1858100ce 0x1eae30a861b1515 0x211a26ec4dd0a8d 0x1c423d7c8450092) (w 0x1f1a03cc8a700f2 0x3052388c4570092 0x8c00c8379142a 0x12466d47bd803e)) (q (w 0x146c2a347d596e2 0x202636987fb89de 0x48226ec51109b9 0x191c39c481d821a) (w 0x1c1627087048e73 0xeae2ec83ab19d1 0x176622c82770175 0x2c632385190161))) (q (q (w 0xc0242cc0870fb1 0x1672432c93b00ce 0x1e7a2cec6490746 0x2b84251479f85fa) (w 0x185430f865d10ef 0x15742638bca90f7 0xe542bf8a9f054e 0x127a2aec63d031e)) (q (w 0x127a2bfc61b0c4e 0x135a30dc37b06fa 0x239226bc5070a12 0x2442e487f8daa) (w 0x243e17c83529103 0x249e02484571121 0x161a3c2c78511a5 0x19241d2816d02e2)))))) (q (q (q (q (q (w 0x148c1954939900e 0x115c3d7495b8a52 0x156c636899e92c3 0x137c1f149678c5a) (w 0x1dcc0cb873c92d3 0x1cf20cbc39d100a 0x2cb43dd82bf0512 0x65e00481970b96)) (q (w 0xe760b8816d1541 0x2ef22e5ca491775 0xb340b5816f0c62 0x20162f18c868f77) (w 0x155c0b686410b06 0x25be0b8862d02d6 0x2eec3e087f11045 0x7400b802118ee))) (q (q (w 0x3664411497d8c5a 0x25bc3e8897d0c7e 0x16a42d6881f05f2 0x5c40b5862d0aae) (w 0x206c3dd80250f92 0x1eee0108017003a 0x25a2259c5ad0965 0x196c285496989da)) (q (w 0x25be1978d168cb7 0x24e40048c750f8d 0x5ac00e80170042 0x25fe55d82b092fb) (w 0x1f244bf832f0149 0x203c00e80170042 0x1f344ca895292ff 0x8400b87cf065e)))) (q (q (q (w 0x1c4449c4953803a 0x842e0897f103e 0x25fe407801d002e 0x25ea1cec3a50739) (w 0xe041da8a270d56 0x160c63a8c0d1006 0x201c0b8816d02d6 0x16141cb880f073a)) (q (w 0xe764bf880f02da 0xbc38b8d871a0d 0x2f144d9835301ae 0x25c17c88790506) (w 0x94413e8025064a 0x22448681df0592 0x242c687ef0ca6 0x5ac0f986fb1006))) (q (q (w 0x20543fe81fb02da 0x1f24388881f073a 0x7ce00e80170042 0xe043f780890ded) (w 0x74004897b0b1a 0x7ee06a848f0ac2 0x7cc0fd89730f8d 0x841ce817102d6)) (q (w 0x5c63dd801d002e 0x1f3c3e3847518d1 0x7ce00e80170042 0xc415f8b2d1acd) (w 0x33e423e86010bfa 0x7ee2688a170d06 0xc1e34184c7060d 0xaec2ba839712a5))))) (q (q (q (q (w 0x146418386010bfa 0x5c3e7858d0336 0x2562183c01d0042 0x135412982590512) (w 0x26ac55d8419095a 0xcbc64786a91902 0x7ec40583071046 0x16340cd8321103e)) (q (w 0xab417782c90f82 0x1ff40b5816f055e 0x7cc3e4839d102a 0x5c3f987bb02e2) (w 0x1fca0fdc021003a 0x18ec0fd430781da 0xf8a0fdc7f3060e 0x2f3a183c5230a52))) (q (q (w 0x13b44bb44758cd6 0x35c06c870e8d57 0x5ac329470f8506 0x10b42198cf48e23) (w 0x246c1f144338c8e 0x55a38bc3070c8e 0xc1c38b84338866 0x84193832f0f9a)) (q (w 0xb52183c01d002e 0x21e238bc11d1002 0x192c4ca871701aa 0x1eec0b881fb052a) (w 0x35c0eb47bb802e 0x1c3c001871483af 0xd6c4ec81a10492 0x1d0439587a30dda)))) (q (q (q (w 0xa0c5e288150ffa 0x1eec17882f7073a 0x1f240b881f303f6 0x7ce00e80170042) (w 0x1c440f98995060d 0x843e481710f9e 0x11f20b8c01d002e 0x12820f9c0d708c6)) (q (w 0xc9c2958157085a 0xf8c292813c83f7 0x5ac329832703f6 0x265400e80210f9e) (w 0x10b40a841fb802e 0x1fba183c4a117b2 0x5c4ca8171058e 0x5c20fdc1fb06b6))) (q (q (w 0x2f4c0b842c791ae 0x242c684c0885b 0xb4421644c182e2 0x1bec40184c11036) (w 0x29da0fdc17103f6 0x13044ca442d89ca 0x5bc0b58c3d1006 0x332400b8171058a)) (q (w 0x7ec0b887f3058a 0x206c3188ba882df 0x7ec3f982c502de 0x330c0b8416f82e2) (w 0x13062fe8dba83f7 0x18c62b98bc10ae1 0x1c460b78939101d 0x4a3ddc4db0a8d))))))) (q (q (q (q (q (q (w 0x4344c147fd9286 0x205629684a89007 0xf0246bc0ff0941 0x4fa486c37b06f2) (w 0x19045d74953811e 0x25fe2ff849892ef 0x1f3a4c0c22906ad 0x1f3a078c0e301e2)) (q (w 0x1f3a4c1c07b00e2 0x11924c4c07500fe 0x1344469407380e6 0x24f24c9c04908cb) (w 0x16bc2aa499b8716 0x266e4cd8c669377 0x2152241c4f30905 0x31a40b98d7b01f6))) (q (q (w 0x143c29c49bd913a 0x18e0318bae8a1f 0x26fe108820706b1 0x10fa4e1c2f50ef1) (w 0x10fe29f853b081e 0x28d44e3c0770f99 0x4624e9c03b1397 0x36ac42a82c90e4a)) (q (w 0x5cc0c3845711a6 0x275e44e89d301de 0x277607787250235 0x7fc12880b30fd5) (w 0xbbc10d83590ee2 0x208c0a0814705ca 0x2d440b87ea8167 0x232c11380a312b2)))) (q (q (q (w 0x4dc42a488b9116 0x4b409f82ef0616 0x10dc445818d03fe 0x14fc57684fd0a02) (w 0x138429d8c211652 0x208c05984c709e6 0xfc22b88d302e6 0x22dc274824c8167)) (q (w 0x275c41e89dd0166 0x26f445580ef13a6 0xa8c2ae40b3913a 0x51c172821b064a) (w 0x3bc1a488d30282 0x2e243f5421b807e 0x138445b8aed02b2 0xfc10d84e909e6))) (q (q (w 0x277401fc4570076 0x2cc44e803f1396 0x50451f8146807f 0x86e02187f48167) (w 0x1c92126c7a50579 0xbbc0da42a3830e 0x208c09588df1366 0x46403a87cd02e6)) (q (w 0x215407782a30a62 0x21ac44e82cf0af2 0x4ac4e341b5807e 0xa8e14a819111be) (w 0x46c1518dd910a9 0xa8e0da803f10d6 0xe4461487030ed9 0xa0c14d879f08ce))))) (q (q (q (q (w 0x4641628855129a 0x232c15180270076 0x20f401f886b02e6 0x227422b88d3036a) (w 0x2272151c9bd1156 0x1e7c12642e581de 0x232c07f82831366 0x6d441e803f02e6)) (q (w 0x6d644e845711a6 0xb1422b855d11a5 0xd8c14689f4864b 0xe46162831311d2) (w 0x6d442a83250e49 0xa8c44e803f10d6 0x144448d403f85ca 0xa8e3168c9a836b))) (q (q (w 0x1512172c3a51829 0x352c4f8432589d2 0x1b1c59a44f38aa6 0x1344527853e8abb) (w 0x1c0e08484a48af3 0x1c9650a83a10031 0xfec19547a593aa 0x23d2211c4b70846)) (q (w 0x1fae2a3854d08a2 0xc4622884470621 0x13b447a47f58fd6 0x1b543f587f50a96) (w 0x1fd6075811a8fd7 0x43c445c1090049 0x23d6271832a91d3 0x1eba4dec9d110a9)))) (q (q (q (w 0x1ebe42984771a5a 0x2114243c7f3090d 0x186a3d7c8530f5e 0x4465da81130222) (w 0x186e352853506ad 0x271e22384510655 0x1d5e643860f0ead 0x1de24ddc3871375)) (q (w 0x14b44a349cb8512 0xdb24e9c7f313a3 0xb4442849d794d2 0xccc19a801293bb) (w 0x21444ee8bd293bf 0x2786229832a93bb 0x278e48a826b1161 0x1252068c0d105d5))) (q (q (w 0x2122175ca7b151a 0x27a627d85031846 0x40c20a83350289 0x237424a8a7b11b6) (w 0x124429845f13d2 0xcfc33886ae828b 0x2dfc2e681ad0656 0x19144fe8865188e)) (q (w 0x154c0a288550b4e 0x1fcc004858d1096 0x2fba0a2c1b113ba 0x5cc32945a7889a) (w 0x169c12881c313d3 0x215432389d293e3 0x22224e9c145108e 0x3352444c26b1322)))))) (q (q (q (q (q (w 0x256c47e49f98b5e 0x25842118a2c91fb 0x61c474495b8842 0x256c47a4a038946) (w 0xe3c37b48f587f6 0x23740188da492b7 0x11641834a0b892a 0x36b4423810d15f2)) (q (w 0x212421184c7086e 0x23d41fd84f9097a 0x17ac2f286ac941b 0x212c2c688250dfa) (w 0x128c42188e9074a 0x12ec25c84230c8e 0x215447a83fb09f2 0x8fc41244bb941a))) (q (q (w 0x15f441f86c9028a 0x10dc3f984590fb2 0x283442a84bb108e 0xc4442284c71092) (w 0x110452f832a828b 0x5162708144847f 0xfec0a284430655 0x187c48380ce828b)) (q (w 0xd0435b81570c1a 0x14e428188550c8a 0x14fc0ac883f01de 0x110422288490fb2) (w 0x10dc1958425084e 0x2c5c42383fb098e 0x127a188c4e10846 0x8fc1d284f90972)))) (q (q (q (w 0x211400488470c92 0x23d41fd84230622 0x1de415f423f828a 0x312a188c60708c6) (w 0x43448d44258d92 0x182c30b89ce8977 0x43447e891b10aa 0x1fcc39283b30972)) (q (w 0x214c1fd8423098e 0x12e62118a2d11ea 0x277a421c8f111d5 0x1d5434148eb865e) (w 0xb0415f8c290c02 0x9c54189570336 0x211c4208b65019e 0x109c1a0815701fe))) (q (q (w 0x108c26384e10656 0x211c004884507f6 0x214c0a286950972 0x20fc11f884b11ea) (w 0x1116222832a847f 0x10dc2be87d90e0a 0x211c004884507f6 0x8fc26381450972)) (q (w 0x1d562748848847f 0x211c0048845047e 0x1d5211fc1450972 0x211411f88551b5a) (w 0x51425c88470012 0xcaa0a2c4c7086e 0x137c424423f8882 0x8fe42483fb047e))))) (q (q (q (q (w 0x12e60a28caf10a1 0x211a25dc6430975 0x12e442a84bb1b5a 0x8fc21184c7086e) (w 0xfec222814510a2 0x131c21b857c888b 0x51411f89dd107e 0x12e422287d88973)) (q (w 0x190c234849e888b 0x1d5665a88548973 0x1d5247ac5b119a9 0x21443d7823f0d82) (w 0x11140a289dd107e 0x108425c84f8888b 0xcaa25cc3fb07b6 0x111442384b90976))) (q (q (w 0x1ebc33c823f0a66 0xfec211814510a2 0x8fe27d8a2c828b 0x20da211c9d512c1) (w 0xcaa222c6d11322 0x175c0a283198632 0x222422285a70bf6 0x12e62d687f30da2)) (q (w 0x17ec0a284430631 0xcaa18cc5ad0b4e 0x23f622684430846 0x1c942e088d712dd) (w 0x108c195842f0fe6 0x21542d688fd0bea 0x20fc4b083190d76 0x13ec50144238972)))) (q (q (q (w 0x1634412832f0d4a 0xe1c30b86230192 0x170421184010ca6 0x1aec42a88fd0bea) (w 0x25842d686330632 0x20fc33c87af10a2 0x14ac19543198972 0x163406444018a4a)) (q (w 0x16b437e838f104a 0x32633c87af10a2 0x1a2c2c685531095 0x5641ab4423904a) (w 0x212404c84dc91af 0x1be442a48fd92c2 0x241e0ac88d7065e 0x10bc48280591115))) (q (q (w 0x1fcc392832b0786 0x7b42f884eb08aa 0x212404c88fd08aa 0x108c132866f0192) (w 0x25843f986330b5a 0xc6433c87af10a2 0x108c13e87d9120e 0x12e441f831904a2)) (q (w 0x1ebc42886330b5a 0x241434d40598cf2 0x212204cc96103da 0x19bc41f8099120e) (w 0x99413d88e90fb2 0x25843f986fd04fa 0x2b8a04cc2510b5a 0x258402c84a5072e))))))))) (q (q (q (q (q (q (q (q (w 0x3264b08825021a 0x212a0f6c6d11111 0x188c2a785530192 0x18cc04c868b0c2e) (w 0x1be44de40998b5a 0x32604c86bf1092 0x116462e844f0f49 0x25843f981590fb2)) (q (w 0xc6604c86bf1092 0x17d44c7810d0495 0x14fc29d843709f6 0xe1c509424b92c2) (w 0x9a43928025089a 0xe9c3f984fb13aa 0x13045e4442392c2 0x2cf429e8b111a7e))) (q (q (w 0x92c26384cf0846 0x213442083a51096 0x1be442a8ad712c2 0x212418c80c900b2) (w 0x121c42280990d7e 0x10e442c40598b5a 0x2c4421b8d3f0786 0x8fc59e8d250a7a)) (q (w 0x2584426884100b2 0x1be442a8ad70192 0x26435f88490632 0x83a02cc487108a) (w 0x17ec2eb832b028a 0x20fc36884450b4e 0x1fcc2d6809900b2 0x131c51040598c66)))) (q (q (q (w 0x3260408bf48133 0xcaa107c95718fd 0x24c204424b813e 0x191c58c40938712) (w 0xe2622c8cb28633 0x13ec2508af91115 0x174c29483188847 0x10be2e486a28633)) (q (w 0xb3c13d820b1161 0x33c63f420b80ea 0x151a21cc015059e 0x1782222c54b028a) (w 0x121e2fa85fb0d92 0x182c20083850905 0x11a41d384a50942 0x3cc55c41138226))) (q (q (w 0x129651a80248907 0x46a089c1130102 0x44c23b84b992da 0x1b6c2164113821a) (w 0x144428b832a8983 0x151e270857a89d7 0x2d0a2a7c09b016d 0x164429457b8d92)) (q (w 0x172619788968b4f 0xa8a2ebc2d31075 0x74c0ec8587076a 0x164a0e9c6410aa6) (w 0x8dc67041d9881a 0x33f446d842f0ed2 0x19b2151c65f0a0e 0xd2217c08505a6))))) (q (q (q (q (w 0x19d22c9c58f0a2a 0x88c15745e188e6 0x17c631d818b0aae 0xaba336c63b1821) (w 0xc7e31d818b063e 0x19be4168049105d 0x211a191c3230aa9 0x19d642288510012)) (q (w 0x229a191c6390645 0x1022345c8990092 0x133439a469b8dfe 0x12b449a46f988c2) (w 0x1a8c350822d0832 0xfcc33c8afb06a6 0xbe4354865f17a2 0x136c272819c845b))) (q (q (w 0x18e41c588f489b7 0x1394509819089cb 0xf12272cc750716 0x1cd61c286fd889a) (w 0x1a1411583eb12b1 0x3084594835906aa 0x4616b80108f4b 0x16561cf859502cd)) (q (w 0xafa444c6011355 0x1a020b3c2bd02ce 0x81e17d8353040e 0x222e46d823714f5) (w 0x10d402f82450359 0x18ac03c48f58b0a 0xb9e31582e680f3 0xba2315c6c90ca1)))) (q (q (q (w 0x148408b42e989ce 0x139e2b084f2822f 0x12ea279c6c10ead 0x18f42dc44bb8a4a) (w 0x194623887028b73 0x20da2dfc4f70b7d 0x14bc21947038da2 0x44632481108867)) (q (w 0x423abc5291085 0x1542ca40118b32 0x12be2cd84ae8b2b 0x9ba1f1c3e30f79) (w 0x1c387426f8c5a 0xc461ba83108e1f 0x23221bacb010f49 0x1e6c3e247a587de))) (q (q (w 0x11e617c838108f2 0x289a020c0410165 0xe5c1c0897b083a 0x194a20ec2b70552) (w 0x308a34dc5af0d36 0x2c0420d479b8db6 0x151220dc47b08fa 0x115434987bd89f6)) (q (w 0x1ccc32f8dd30ac2 0x117c23d84cd098e 0x210e2d48cd4906f 0xbac349860b04fe) (w 0x117c22d85530ac2 0x30346368cd485d7 0x8140e048fd8c16 0xb6411381930e8e)))))) (q (q (q (q (q (w 0x178c6cc87a90b06 0xad455d42058b52 0x15640c88d410b82 0x250451388fd040a) (w 0xb42a185910c12 0x58c01380010066 0x1e0416d84c70f5a 0x141c20d873f07a2)) (q (w 0x20dc1c082eb09f6 0x154c2b084550012 0x197c6e98007083a 0x622f845b0e66) (w 0x131c0b1c5930a89 0x12422a845f08f6 0x58a102c381070e 0x1f2c1d184f10d36))) (q (q (w 0x1154437882b182a 0x10740248001040a 0x50c20380968003 0xd4c177812b1202) (w 0x1fa4434832f04be 0x41c08e899d058a 0x12441587cb01c6 0x147c1d188f482c7)) (q (w 0x27e2102c4550b9e 0x14542a442eb870e 0x58c41d440789be 0x19f4336841d0092) (w 0x1a4a000c0010aa6 0x106c26387bd0c6a 0x374c34a856108aa 0x58e22f845b0cbe)))) (q (q (q (w 0x193c13f82110545 0x422d8163079e 0x2d52000c56108be 0x1334327827f1786) (w 0x24ea0b1c45f0792 0x8c00f801906f6 0x29420e820515da 0x8ec3d440018002)) (q (w 0x1a6a102c5f50b06 0xe1c175863b09da 0x620e84550002 0xa8e36386710a25) (w 0x1b6c3cd84b71295 0x137c22a868e879f 0x106a000c0010a27 0x29ea2a4cdd308b6))) (q (q (w 0xe041544235846a 0x163441d845f08fe 0x1240048001117e 0xadc10a88008b27) (w 0x242c6883b01aa 0x445f85930092 0x131c3c142158092 0xe041c3847b033a)) (q (w 0xe5c15b8c150292 0x422f8495046a 0x242c682150a26 0x13ec22a8c96856f) (w 0x197c4c681488b27 0xec4205841b18c2 0xaa460a897500ee 0xadc2c9847b0702))))) (q (q (q (q (w 0x115422f848f02c6 0xaa600482150002 0x152215bcdd30835 0x308c36381490cbe) (w 0x117c00484fb0b26 0x8540b18001083a 0x135420586928293 0xe041c3847b0116)) (q (w 0x52424a8397182a 0x854289845f02c6 0x600082a91172 0x18744fd823b0b05) (w 0x111c21a41498c8a 0x4960928308842b 0xaa66bc8d810c11 0xa0c0af8d650539))) (q (q (w 0x26ca184c45f08b6 0x107617e8d99041a 0x167452f838707c5 0x12b434142e585ca) (w 0x16dc20443e38cc2 0x442e4095812a 0xaf2204c86710b6 0x24b221ac2d905ae)) (q (w 0x2a12256c6490aa6 0x3a46274513859a 0x6141d9820481d3 0x304c2a986490b02) (w 0x112a102c63b19aa 0x81c3bc43b38ace 0xa2c14486010566 0x12422b88928567)))) (q (q (q (w 0x22a2a4c8a10897 0x13bc4ea85450882 0x144404545938a92 0x145e2a485930a2e) (w 0x145c355851b0a91 0xf7620983dc8a2f 0xcbc15e82b30581 0x103c53d42b3800e)) (q (w 0x115c41644118822 0xbac01a45939076 0x4f22dbc60d0ce2 0xfa408d46358a4e) (w 0x77a330c1530256 0xfa440f826502f2 0x4b40ab805f01aa 0x54c09580eb0f96))) (q (q (w 0x17e33080ed10a6 0xd20bcc5150f75 0x1b0c657426589da 0x17428a8a808cc3) (w 0x145428f826480bb 0x17602e854d0a96 0x17602e85330f25 0x1fd2132c10d1151)) (q (w 0x2224350468f8102 0xcee19d89748d37 0x1b0e2c6819b11d9 0x1312399c6ab0e49) (w 0x6245ae44c5825e 0x4b409781ff006a 0x240409f81470f96 0x17a0c4c81f109e))))))) (q (q (q (q (q (q (w 0x156239fc14b029a 0xffe0a0840507fe 0x276410180511ac1 0x35c1938353091a) (w 0x151c25b889b00be 0x26cc0b983ff006a 0x4fc0a082ef10f2 0xb5414181b10e7e)) (q (w 0x221c08c818910a6 0x192c04d809f013a 0x176204dc0870692 0x44674119811e) (w 0x159c490414180ba 0xcbc1b8896b117e 0x233c46985030012 0x1cc20c4c141116a))) (q (q (w 0x163441d827b059e 0x233c004881f117e 0x9ec167836a87ff 0x13d41828852880b) (w 0xd9c1b582ef13ea 0x6e2182c81f110e 0x27d42d181b9825a 0x3540af83690ef6)) (q (w 0x214c27a820905de 0x101441d8305058a 0xccc50088dd00a6 0x221c4638293064e) (w 0x22d4281845f103e 0x21a41ff85610282 0xd20c4c8d30312 0x50c37f812f0ca6)))) (q (q (q (w 0x102c2d184c7028e 0x33dc17789250ef6 0x82427a80d501b2 0x117c44388c710a6) (w 0x163445f82930666 0x280402983af0012 0x234c281883b11ba 0x8264678141116a)) (q (w 0x207c104863b0721 0x163445f8293064e 0x233c469883b0012 0x5040c486dd116a) (w 0x1f2c105876a8413 0x14c461980e107d2 0x9ec16788dd01fe 0x140c0c486dd0412))) (q (q (w 0x50445a881f11a6 0x8260c98c288313 0x5cc05481e10442 0x117c443894d0112) (w 0x3b4429420b8506 0xeba105c0d50416 0x1cac26786e11ad2 0xcc38a847d0e4e)) (q (w 0x25344bd82830152 0xb3c164886910a6 0x221c46380d50416 0x6c40a088b508be) (w 0x2cc1fd80b48417 0x1fa404880850136 0xd642978159006a 0x804101863500be))))) (q (q (q (q (w 0x6c43c7817b064e 0x1c9c429828310d2 0x214c14c88870dc2 0x22fc0c98cec80bf) (w 0x1e8c1148bc513b2 0x1bac02f89b305ee 0xe5c07f85df01b2 0x231c24a88dd075e)) (q (w 0x2a41058189110e 0x50445a88cf08be 0x214c14182cf10d2 0x2f14005409b8592) (w 0x1bac3d38741186a 0x33dc17882f70dca 0x25344d980d701b2 0x2e1418887118e))) (q (q (w 0x11ec02f838102d1 0x231c377840308fa 0x13f4005820b110e 0x214c054809b0a02) (w 0x1a5416788690592 0x50445a88cf0312 0xcc4bd405f88be 0x159c2ca40b381b2)) (q (w 0x404614876d144e 0x2cc02f80b58012 0x26c28084fd0016 0xb2443488530152) (w 0x50445a845f059e 0x6c40c48695119e 0x2c10586c48017 0x2c1058c3280bf)))) (q (q (q (w 0x61c49d87948137 0x26c036810b00fe 0x62402f8a27072e 0xd04528400b8016) (w 0x1ea202fc27b0d92 0x125427d85b70ec2 0x154c49d8c47072e 0x163445f86450b9a)) (q (w 0x240c4800b1076 0x2a12005c45f119e 0x2eec469409b85a2 0x22d422f84970a06) (w 0x4a2059c00b0282 0x221c059810108be 0x2ce141800b0c5a 0x162446983330abd))) (q (q (w 0xd6c114886905a2 0x1bac0ba8283118e 0x2cc06b888702ee 0x214c0fa883b0016) (w 0xb4448a40b388be 0xbdc11441298dae 0x231c177812910d2 0x36437589b3103e)) (q (w 0xd6c4a68129910e 0x214c0fa883b0016 0x25320c4c0b308be 0x2cc0c4820b81ae) (w 0x140c3c240b390a6 0x2c0a088b509f6 0x234c2e08d488313 0x24841cb8ced0b0a)))))) (q (q (q (q (q (w 0xae40c48141116a 0x22fc0c488dd0326 0xa0c09482ba8443 0x2c1058221053e) (w 0x624141845f0f86 0x4a642980b3117e 0x18b460d88051825 0x2cc45f812902e6)) (q (w 0x2ce0058141116a 0x3322094c0811885 0x2cc0058189859a 0x195a105c8dd01fe) (w 0x2cc166864b1222 0x82c28188d30c7e 0x5060058141116a 0x82e33885270d61))) (q (q (w 0x175c3c88a8300d9 0x2e00581410362 0x1b4241862714e5 0x2cd20a0c11d0246) (w 0x18c25442218d92 0x18e23786490a4a 0x3d40a043058aa6 0x34d409441418c7a)) (q (w 0xef207ac0f50236 0x11ac24c83970e36 0xe3407e88a908ba 0x3fc08a806d021a) (w 0x992036c14101ea 0x3d6036889b0016 0x2c454825b068d 0x3b4164806d1136)))) (q (q (q (w 0x5060878b3681fb 0x358c0a08cc50f95 0x226c00588a9058a 0x247c45f425b80da) (w 0x1a4094825f1042 0x3b44ce811b0fd2 0x22a412d886901ea 0x1b444d883b0016)) (q (w 0x62446740f581fa 0x2c454810d01ea 0x922036c06d1136 0x118c1e88cef0e26) (w 0x2eea07ac60708c2 0x3f642288510c5e 0x131c07c80cf0971 0x30da094c089108a))) (q (q (w 0x1c14067838d0e36 0x209404488450972 0x96e22a898c8313 0x1dc01280e50239) (w 0x37e42284b901be 0x37c06780f318c9 0xd240c481b105aa 0x37e42280fd0c96)) (q (w 0x20407c81450789 0x211425c80cf071a 0x20403b84a481fb 0x140c4454189908a) (w 0x21640a0850c84cb 0x10b410e84448283 0x28bc15e421d8d8e 0x9b613b826c868f))))) (q (q (q (q (w 0x2eaa13bc60d0d59 0x23a443b436b8106 0x1ebc42a865f065e 0x190c32589dd107e) (w 0x32341d3802508e2 0x197c211893e871b 0x1ebc1c68c8d10aa 0xe3632589dd107e)) (q (w 0x1c6c2378401093d 0xe46321803d12e2 0x12ec00c871b06d5 0xe3404183910742) (w 0xe9c04380cc8107 0x13ec29685ba819b 0x192c4ee883f0f5e 0x33606684a086d7))) (q (q (w 0x192c4ee8c8f107d 0xe1c49e438d8f5e 0x434392868f0946 0x21541c6823f0976) (w 0x20c32187f3191a 0x2eec3aa408386d6 0x277441f87af0c5a 0x211c3f588490c96)) (q (w 0x13446cb40838106 0xf442d5827e847f 0x44341436b8f72 0x28ca008c65f13ca) (w 0x1b244e9438d811e 0x13ec19243918d2a 0x44c4b0885311b6 0xdd61ba853e864b)))) (q (q (q (w 0x134c29c83eb0cfd 0xfa64ff89f4877b 0xfae48a85f706ba 0xfac2fa836107d1) (w 0x2aec35185c109f6 0x21343f9814511d6 0xbbc33f82110b52 0x434268865f0d06)) (q (w 0x21141c8885510a6 0x9a401241459092 0x23ac35184fb15f2 0x844086884d0d1e) (w 0x134432f86830cfe 0xe4442a8145108a 0x16442988451092 0x58c3494145904a))) (q (q (w 0x163432f845b18c2 0x19d4059845f0a06 0x21540a2884712c2 0x2094424884d0722) (w 0x5160418851108a 0x24ec1cb8a5d144d 0x11ec42588550062 0x16342688cb508fa)) (q (w 0x258433a80b308be 0x21444228841108e 0x212a059c083104a 0x20c428858d1692) (w 0x20c38b4361904a 0x65a1c8c0d501fe 0x15a43008c611a2a 0x1b0c15f832d082a)))))))) (q (q (q (q (q (q (q (w 0x2bcc1c88d570582 0x214441f884d08fa 0x66c42284d10106 0xafc5d38574832f) (w 0xe46303845d0c06 0x23bc425819b032e 0xd84412852d0c8e 0x65e41f80b310aa)) (q (w 0x5021b0c32d0dd1 0x209416a81970b92 0x169c41f80b30106 0x3f2059c849028a) (w 0x2cc07ec4770312 0x79410d80ce8167 0x2cc16780890242 0x44c4238371107e))) (q (q (w 0xdc441f827b1092 0x2cc4248113108e 0x10e41c586f6819f 0x20fc05980cf0112) (w 0x214c0898847196a 0x32b2067c84900b2 0x116c46d8103056a 0x140c5008235092e)) (q (w 0x20c428800908be 0x212406788450cbe 0x420a0c05910a6 0x46268832f066a) (w 0x2cc0d8810d041d 0x94446b87d8828b 0xd2436e85f30712 0x17044f285a9028a)))) (q (q (q (w 0x50442380111576 0x214c067884509a2 0x20c34a80b300b2 0x11244f040119092) (w 0x5063648404819f 0x92a0a2c6c912a9 0x21405d80b90122 0x4a4059418984fa)) (q (w 0x2584429884909a2 0x33c0c44129891e 0x11642be87d8819f 0xe5c5634189886e) (w 0xe040188189077e 0x37c22f847d08f6 0x212400888551082 0x37e05980890252))) (q (q (w 0x2cc06f8145107d 0x200206fc01110aa 0x23fc086845d12a2 0x134400888550166) (w 0x2114424805910a6 0x4606f88470226 0x146422240b3843a 0x2cc4228001108e)) (q (w 0x44363808310a2 0x9403f811a8167 0x33c183812b0276 0x137c1958c95021a) (w 0x9600884ed09d6 0x11bc086887b0989 0x4428d8545138e 0x940598855065e))))) (q (q (q (q (w 0x271c2358c3e804b 0x13a446d84fb0a8a 0x211c000884512da 0x21541978011004a) (w 0x214c04188510166 0xaca012c83f00b2 0x213407f88e9004e 0xe946be884a819f)) (q (w 0x146c06784a1072e 0x214c008808310a2 0x2114000884700b2 0x214405988550022) (w 0xc9202cc8250106 0x164197801108aa 0x20fc0598855004a 0x2c845c182c0804b))) (q (q (w 0x166197819b0b1a 0x2792059c51b108d 0x2ca067c5c11026 0x111407e88450002) (w 0x9404188510db6 0x1fc3fa40118022 0xe4086811105aa 0x29e41528b70804b)) (q (w 0x44162888c8107 0x17342a987a88167 0x154445040df8c8a 0x446209857081fb) (w 0x1a6a089c3ed1409 0x303a094c32f0336 0x4ee19e8667093a 0x265a0a2c5530cd9)))) (q (q (q (w 0x1c1c06e876d065a 0xbc0bd872f0e56 0x65e18b85a08313 0x236c3508419140d) (w 0x87614589ca841f 0x92e281845b0d25 0xa96454800b1135 0xace0248d2f0015)) (q (w 0x1b5c4f186d70e61 0x25cc0218966856b 0x1952021c38b18ce 0xd74333833d0b62) (w 0x1c7421d815a860f 0xc5e3a386e90f72 0x117c3e181d71a5d 0x19fc6e985aa864b))) (q (q (w 0x140c3cf83250f6a 0x134414180070cbe 0xd7628a84c48657 0x107446d83bd19dd) (w 0x250c11c43718cbe 0xcd411885c5033e 0x67c57482388713 0x8e619a82310b8a)) (q (w 0x1eda1f4c2f5160d 0x341c34283eb87de 0x28c42ff80d908f6 0xfb614184d1173e) (w 0x284424080330f6d 0x148c48d43ff929a 0x10c40a744018c8e 0x444e440582a6)))))) (q (q (q (q (q (w 0x466d44239156 0x4449442d96e2 0x257c00844319142 0x10ee493889e8873) (w 0xc6e462831b0e05 0x892222c4d31b51 0x88e46f85570446 0x2862112c5e10045)) (q (w 0x17445a444988f2 0x13b426f801880bb 0xcee22a833a88bb 0x2a12241c0f71579) (w 0x17a41e1449585a6 0x29644bb805b093b 0x12d454244a58aa6 0x2c141829d05f2))) (q (q (w 0x144c00888ab0092 0x3441118046896b 0x154c27389ef0bc6 0x12d406a86410c5a) (w 0x125423b88ab0092 0x74c24e40478a26 0x139c4f789ad14fa 0x11e3208047074a)) (q (w 0x11c44e803f18e9 0x11e27e8376807f 0x28c2068cc93113d 0x74e26882f90892) (w 0xa7c111c0510e1d 0xa0c1978cc113ce 0xaf411182ba86ef 0x87416042238506)))) (q (q (q (w 0x217a10ec007057a 0x13cc01f832f10fe 0x1d2c00844498136 0x20c42248641149a) (w 0x112604d885f092a 0xbe424eca4d0021 0x26c42f86410892 0x1124173805c8893)) (q (w 0x112617c874a80bb 0x270a02ec87f00b9 0xa6c25ac00705fa 0x12e625d8ae6896f) (w 0x1392262c62d05d5 0x293402e84290bd2 0x154c3208923092a 0x134c195885a89a7))) (q (q (w 0x2934434803f0022 0x190442e82e709e6 0xfe24a882700ba 0x154c21485cf0971) (w 0xfe02e84c5007e 0xfa195c10d1609 0x36425a403f8136 0xcbc224409b81ae)) (q (w 0x112654b8aa88853 0x306c2a985e30aad 0x363c3168c8700ba 0x2934008828305f2) (w 0xf2a01fc03f0c82 0xa0c003874b08ce 0xd413787d48797 0x2394252842b05d6))))) (q (q (q (q (w 0x18b42a98c1b14fa 0xfc02e84950c82 0x10a01ac641149a 0xb9c152404388d6) (w 0xd42a98a4d0086 0x29f424a803f0c82 0xd140aa4035892a 0x213c4a9403f813a)) (q (w 0x39c095803f0346 0x4fc04781a28087 0x13c41bd405d807e 0x2a5c1e0409d88ba) (w 0x6433440e78752 0x216c024885c82ab 0x55600f815484df 0xafa112c2910449))) (q (q (w 0x3a2148c283096e 0x171c41e40e989d2 0xca41b042e79062 0x134434f882c86c3) (w 0x544cd43a9898e 0x18640648a4d0dee 0x28d41c5803517ba 0x10ae1898010802b)) (q (w 0x5e42608bd70339 0x246456f866e82f3 0x191c3f7894688bb 0x12960778948892b) (w 0x125641e852d0929 0x18ac0ce83850909 0x10d434184c70e0a 0x1cdc1cc8166886b)))) (q (q (q (w 0xcdc3ac875d0e86 0x8bc2ff83bd086a 0x23dc24b882d00aa 0x2374023849b19b2) (w 0x20bc1a488351052 0x20f422e883b092a 0x1f04095840482cf 0x25243478077033a)) (q (w 0x257221ac0ef0236 0x14e40188a4f081a 0x134411f82b31242 0x40c31a8435105a) (w 0xebc41a882901fe 0x23dc0b382bc881b 0xd0422e883b081a 0x59e41e8495105e))) (q (q (w 0xaf414085b91059 0xc4e24680110626 0x246e985671281 0xb041a380550626) (w 0x117441d883511e6 0x13f42808cc31072 0xade22f82b680ab 0xadc30083b3057d)) (q (w 0xacc05a8a270062 0x2d62688009047e 0xc4e1f2862b0339 0x8bc19b87590e86) (w 0xd243008663057e 0x2d4416870500aa 0x20ec0b3850109fa 0x20d4661883908ba))))))) (w 0x20f424a882f1052 0x16b 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123703179010133),(2,2150150837085292667578302660231172),(3,67),(4,66527433515093),(5,138546787311701),(6,14765711573),(7,9408979023550479835298),(8,1474612),(9,32038895677780574549164076),(10,9187442436136877965460),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,614088083253666111681765736610),(26,2040039),(27,77077212192565436492202119),(28,1040455223410622626),(30,13960265861),(31,1148539962515472529),(32,623988277988792418291376357520),(33,9408839376225822728337),(34,828761848513986600),(35,53332421566486),(36,16979255381),(42,5172492344564803634947182647640086),(43,136349576364152),(44,67103315660587294345666601),(46,631416522355323564435872841873),(47,1148544911525879970),(48,468412297619251205),(49,8523413695980551848104),(50,134702926627003),(54,16912916604),(57,114358941220999),(60,139104664338552),(62,112713230590085),(65,9445872500154436272214),(69,1035947774888738918),(73,1062970472298815621),(74,990906280989720749),(76,122610378350624),(77,309517049491786097645614063637),(78,8302030241950000758918),(80,837764099563708551),(82,15503483006),(84,47834259169287),(86,119688268305299409180672066),(87,999914026577346708),(88,1148557008301646014),(89,140200685879348),(90,58336869469935803612594198),(95,155035032051733),(96,124809201172684),(97,869298094323564692),(98,1148557008704020642),(99,12349235336),(100,116009349562505),(101,12349399175),(102,999917325649100945),(103,9445669784289161371740),(104,1121513967912222806),(111,140203236114600),(115,1108012517094359175),(116,134155519828115),(120,963869836059918422),(122,2576128488947132086508292533665836),(124,14765695109),(126,9408979005958091751510),(136,4058752127208774164559),(137,68727664648261),(139,140202699489376),(140,11611021448),(143,37480611406061045989883941),(146,85233956170207278378991634),(147,13429792686196140769324),(148,572017632728326185),(155,563000534983155748),(156,1747420847360221188),(157,7121303501147932475540),(158,122060489080982),(160,140200686108841),(162,15503630509),(164,77078282337941328869294242),(170,981900731069595794),(175,15089828512195668254741),(176,140752589652175),(177,68725584355413),(178,1148557005885292597),(179,7121199886465028046888),(180,882807241924337746),(183,1335399),(184,1573027),(188,9445746392766390534184),(189,1315075283132653572),(190,1315079681447600132),(193,9372085527155850346583),(196,262469585564422999014088417301),(200,810742502202318980),(203,3468379745207820918788),(204,1108012517094187174),(206,981897982156013608),(209,1148517422460141730),(213,12684009508),(214,95668787273862),(215,126455716831366),(217,1153061709118496958),(218,1108009218089869462),(220,103366643581021),(222,140203236540614),(232,4685941425714160476201),(233,563003285440045109),(235,14647097636781151133702),(236,468430991934496847),(237,2150098844208105591415719610859524),(245,175377205469188),(246,139101174374562),(247,1806001728584532012),(248,1144040762948034725),(249,50583239565331),(250,56630687973383),(252,1148556451766411303),(253,2039971),(254,1153060605781328048),(255,102266259734690),(258,1071986469190164661),(259,563017027993190445),(260,11207893011),(261,1153061708849963198),(263,21104030036376312666483325587518111788),(266,8781663611061588770958),(267,1117016417612955768),(268,140753461969069),(269,106114214830213),(270,3910988990995329368068),(272,1148544912532709552),(273,387356301359226901),(274,74357940935334443680751763),(276,1819512527936544812),(278,38388006918186353922916405),(280,3355828239),(282,38388006931717495716503634),(284,69825900986415),(286,9371945894126724235406),(287,563003285574426692),(292,1252047979570151442),(293,2576175536713881281387383289954380),(294,38085074315868360040349718),(295,9408695258289840373905),(298,16912310364),(299,1787976885251268612),(301,2089185),(302,141302344679488),(304,14429618321),(305,563000536124137532),(306,572025878663061551),(308,14899970195),(310,102266460979345),(311,1139528367697559616),(313,869298094524989503),(315,9445881518900643741918),(316,572024227247915055),(319,68726725238869),(322,32989308690452),(323,1013430322749137040),(328,309517048311104395588531273732),(329,1040401339421220926),(337,140203236532443),(338,138552828133500),(339,846777897163456660),(340,302088200514816231442559287346),(344,10939777126),(345,53332153114644),(346,136902151176354),(347,37783433282891796420665422),(353,1148554259388268664),(355,1384611),(357,9482747974450886811784),(365,3911115110478942609412),(366,1153061706232332450),(367,139100570427556),(368,141304223744096),(369,999912929481638033),(370,15503990999),(371,9187577519383868342312),(372,1139534415615606868),(373,16376455373),(384,17114652838),(385,1148524020670759074),(386,1040451924875853992),(387,77380624437259741620019362),(388,8295820002446354681567638094102581),(391,69820151979125755559075862),(392,262468981064588178354757353476),(393,9408821368424785092648),(394,17114833145),(395,2211045119405800363285492514783265),(396,140204712845519),(397,2072769),(399,1139510223473844372),(401,1062973771504853198),(402,982962173703546631930700644405),(405,14430101702),(408,572024229798092847),(413,140752589480072),(429,56629010014249),(430,137454054760658),(432,1751958533525987372),(434,544994385696464934),(437,1010196854899825853960200667180),(438,9445602261634255274146),(439,80273342496835),(440,2576175536713696800435846708215861),(441,9224371956932157210771),(442,2535541388632694783153534759567392),(443,4685860351023786663972),(444,887298196832829572),(445,896305396087570564),(446,950348591616016516),(447,124804368744580),(449,178125984538628),(452,572014334193319983),(454,114360820310158),(456,74357129228999522687541286),(461,77380587521267341367869501),(462,12886237286),(463,1468229558850871302),(468,756673463385301032),(469,1148544913740849359),(470,10067542151),(471,6308945939),(472,1035945575865442438),(475,140754602934447),(476,114360954527880),(477,141303150592196),(478,563017030140936269),(485,2150150839201171137847782577160196),(486,105563250786368),(487,15101288641),(488,15053020595190753755202),(490,923326993851793540),(491,101164800729109),(492,932334193106534532),(494,69827377619015),(495,986377388634980484),(496,1148557008704159797),(497,68725852823612),(499,378315014492176388),(500,68725651234869),(501,59928014585860),(502,563003285440004149),(506,828761848916770978),(507,2072801),(508,1076480171736342663),(511,37782326446714477592543252),(512,140202431144086),(513,123314344747336099095494722),(514,113812205420694),(515,140752589643984),(516,9150598488138068787264),(520,69827377635407),(523,135255434215631),(525,37782326469237425478156364),(526,69827377405997),(527,38387453479846891496267846),(529,9371959417022582866041),(530,1148555359436914881),(532,572025876515299369),(533,12953559092),(534,68010121097625910757654649),(535,136900540416145),(536,8486515701484524347494),(537,1148536116372553878),(538,8043739787322874576936),(540,77380587633839737316589620),(541,139103255052384),(542,69822545518633),(543,12396648917279309037584),(546,2576175538225075449395465035399212),(548,1108012517094457479),(549,139103656788055),(551,16980222097),(555,2072789),(557,572025877991931983),(558,1148557006153777192),(562,9372080965826292457557),(563,47832111587335),(566,9003002016997143920788),(570,17114833084),(572,4612068862333228064789),(577,954862636805177428),(578,14765695172),(579,71335109796399012845584558),(580,1098995421161300116),(582,4161183766),(584,3911169165218134999084),(585,74357461319927496484380722),(586,968380034032058408),(590,16712122420),(592,122060220711062),(594,1745101),(595,17114521735),(598,15503909030),(599,4095636594410358423596),(600,16711950505),(601,16980435108),(602,309517048606306346713332465668),(605,16711901399),(607,5213203264276220065956782671282351),(609,16711950558),(619,2576128491969815615467284274446402),(620,36876259347866505580003372),(621,8302030245798761267240),(622,1153060607929049303),(632,123709890871443),(647,866596112242166784197556568142),(651,139103657795686),(673,140752589668572),(676,139103657705574),(679,936845489248239751),(680,140204712976574),(684,15839297700),(686,1148544913673683120),(694,572024227046481959),(699,1139544861982810300),(700,563003285440143392),(701,1148544913472233662),(703,122060220711091),(708,17114800312),(709,1139532215585603648),(711,15101296847),(713,92367298920488),(715,69521130771161211678630024),(718,15503909071),(722,17114652711),(725,200118431744044),(730,1148557008704118946),(735,9445872489157440684194),(740,572010483352412177),(741,17114800343),(744,1382790499314140938769099379110151792411951110),(749,1071986467646333095),(750,140200551743650),(755,9445881522748867059900),(760,1017913033534840980),(781,38387453493360987906490416),(788,140202632241302),(789,17114456257),(792,98531513050719486512644174),(794,140202430939286),(806,140204713099426),(807,68725584339004),(808,135254360244371),(809,1679524),(812,17181909176),(813,262472306053458114634320543810),(816,17114800353),(818,13893157000),(822,15168086189),(823,1139528367697362984),(825,1148553160883421371),(827,16980222145),(830,15168086149),(835,14905541226988338266156),(837,1139547059529613432),(838,134155586420869),(839,1228933),(851,21103746035596512793178755023663218732),(852,69827377725500),(853,15101313229),(857,1153061708313116862),(858,131401304367238),(862,563009331411722260),(863,16980385968),(865,544992184458616854),(876,2535563671855448907461402672087084),(879,16577273989),(880,1751936540138848260),(881,1769950938648330244),(882,1787965337157812228),(883,9187496452391485522012),(884,1751958533056086060),(885,1823994134176776196),(886,3318039),(888,7748447747163028619411),(890,436900846203306001),(892,563001636575420442),(893,1745059),(894,13758922888),(897,139101174464674),(900,3350805),(902,3252503),(904,1335382),(907,1116998272784973972),(908,3318043),(909,14631444613),(913,15503843494),(914,981902929958592674),(916,3136216737647807332357),(917,3252517),(918,1144006668691431464),(921,8302034752147771941026),(922,14295867528),(924,1148541614467727558),(925,4686035998007666155573),(926,1769972931565568044),(928,1783483730447679532),(930,1819512527466643500),(931,1842030525603495980),(932,135254628819094),(933,292768064666509353),(934,68726725247027),(935,869295894963937341),(937,999903580948406407),(939,9445881514500583710918),(945,139100905914530),(947,3219781),(948,69825297096763),(950,5838979091),(952,436884902009708561),(954,140754468946125),(955,3285319),(956,262463237744544753136515039236),(958,68723839246356),(959,14942340130748496445506),(963,140754468438203),(964,32039854998555396720312336),(965,3318097),(966,4021867631414518071340),(967,1338799984786681399450123550998534),(968,16711491734),(970,8486331029157569429638),(972,38085074315869460290175015),(973,15101313217),(974,3318111),(975,562979093835259945),(976,32038674249289998237212693),(977,14905446628856040955950),(978,490930293742551044),(981,135802438254779),(991,80273342496875),(992,756685010740740136),(994,563009333223759925),(995,954843394345042004),(996,864771401797632064),(997,1134987379439861884),(998,1143994578694602878),(999,963850593599782998),(1000,1035908187637710950),(1001,1008886589873487968),(1005,15101255815),(1010,1013431426019229760),(1014,17114833077),(1016,572013781887393833),(1020,612541232543621205),(1021,140754468741335),(1022,2150192940647449737105190322315308),(1023,7859195749650737307698),(1025,15101255878),(1028,139103322169537),(1030,12148088979),(1032,67623992074276),(1034,9408947481311798935702),(1035,563003284902903825),(1036,1148544912331382946),(1038,14429913224),(1040,15503909011),(1045,15503990919),(1057,134155922341997),(1063,103915996954786),(1074,17114652807),(1079,1843333),(1081,140753462108365),(1084,4026966036),(1086,16980385973),(1088,7896071221203576725568),(1090,1116972980930379896),(1099,436884902143926289),(1106,16980394148),(1112,106115557081250),(1117,68726725025851),(1122,2072739),(1124,342311506039324676),(1126,69827176546369),(1130,463924093772251215),(1132,1139532215585407016),(1133,69827377741886),(1134,51682885672982),(1136,563009333223923780),(1137,69825297276990),(1139,113260906021007),(1144,1153061708313116883),(1145,8254898198),(1148,17181909161),(1149,140754468790465),(1151,17114521810),(1152,103366240919692),(1153,116558367064148),(1154,123709488226454),(1156,126456656355462),(1157,101712879157288),(1158,729663413110751364),(1159,562985691710398512),(1161,1148557007630278818),(1163,106114214707336),(1166,68723436593188),(1167,544992182982221832),(1172,9445881510652762488994),(1173,139104597328068),(1175,127008023134358),(1176,572017632124526614),(1177,968383332164452484),(1178,274854729019115366590001463342),(1179,101712879058984),(1180,15503482966),(1181,17114652870),(1183,69827176415297),(1185,57181517258799),(1186,3173137230899041058820),(1189,17181712604),(1190,3557064724),(1191,136905774579798),(1196,262470492037476332793191841836),(1197,1035945571167289477),(1201,1153061705292906672),(1202,15089914069593136472110),(1204,123709890871459),(1205,69825297104934),(1208,13758939272),(1212,140754468577468),(1214,127004532744296),(1215,67625804152854),(1216,14905446628855168466976),(1217,963850594338021462),(1218,69825498669118),(1219,139104194666704),(1220,963863238788849750),(1221,382843355748802580),(1225,9371513496330056687701),(1226,10134519894),(1228,1153060605781278896),(1230,10067542161),(1231,136905037201604),(1232,134155586904269),(1233,1121512867863625780),(1234,130855844028592),(1235,130855642464337),(1236,9933299847),(1237,69823350849574),(1238,16712122552),(1239,123709823836368),(1240,12349145221),(1241,4026966052),(1242,140754602959063),(1243,1148555359436914878),(1244,2398355985748044619813),(1245,16376414413),(1247,59927746158624),(1248,9445881522749001547998),(1250,17614360195767043513140630773060124676),(1252,1139514621721690274),(1254,572010484829143110),(1256,1148553159339679906),(1258,16980336855),(1259,9445881489759491457186),(1260,4161183782),(1261,77380661402821424854696098),(1266,69827377856604),(1267,69823350874150),(1268,1679397),(1269,9445881521099734106327),(1270,12818202662),(1271,17181909238),(1272,1153034211528351782),(1273,9445804942310728138925),(1274,106115355779234),(1275,562985691710398496),(1277,1148555905367113890),(1278,1148544911525945506),(1280,572010484829167686),(1283,32947139699609123953328172),(1284,81919790981188),(1285,28412966877263664001744917),(1287,495453140528119846),(1288,563009333223923732),(1291,68725651431484),(1292,563000536661000252),(1294,69825297104947),(1297,563003286044188704),(1298,1148553160883396798),(1299,47834460635158),(1300,1153061709319823535),(1301,3557081110),(1302,14899929286),(1304,563000534983155732),(1306,1745043),(1307,9371909852130196578344),(1308,314470321470415540720478142508),(1309,122604069830694),(1313,16711491732),(1314,140753461944496),(1317,16711868597),(1319,68725181653069),(1321,77380661294670157846200361),(1325,990895283725566097),(1326,3210030734989714432004),(1334,1153045214564843613),(1335,495453140528185385),(1336,91817744515134),(1341,69827377872990),(1343,140752589553869),(1345,1507461),(1347,16711950520),(1352,1148517422661386385),(1354,1035945576267300947),(1357,495453140528414761),(1368,7121289990348714901666),(1373,69827377872958),(1375,77380661402821425928437922),(1376,1130537662727880868),(1380,968371786755506323),(1381,14429888659),(1383,490942942623146004),(1385,572025876515299376),(1388,140204712845502),(1389,1153061709319692478),(1390,9445881522747390746814),(1393,468430992672604201),(1394,1117015317564457080),(1395,981897982156210240),(1401,468396903785209861),(1402,140200686092464),(1403,792728651904958600),(1404,14899929223),(1407,38085074315869460290191404),(1410,118211393142934),(1412,9408965508355497582782),(1413,1117010915222388856),(1417,1824013929413140486),(1422,1148557008100319422),(1427,68725651152941),(1428,68725651284027),(1429,1004420927289540672),(1431,1148556459484610662),(1432,1135029716073300092),(1436,8523702366),(1440,141295700901952),(1442,105561505751093),(1444,17114652887),(1446,108312969494662),(1447,468400752277233669),(1451,69826370846779),(1455,113811265822860),(1458,57181517570055),(1462,14905446628855839596585),(1463,140204712566957),(1464,981902380337037398),(1465,101167217688712),(1466,9408947493957323702462),(1469,9150553446643296927864),(1474,127008023117960),(1475,136354073288824),(1476,113809185407112),(1478,4094124070),(1480,1144032512986611838),(1481,77380661402830224773333190),(1482,1004420928631717972),(1485,1004420928095387712),(1486,1745106),(1487,563017030140862524),(1494,562985690770808864),(1495,9076838540037124849798),(1496,468430989316923428),(1499,114360954527884),(1501,17114800372),(1506,56629211316271),(1510,563017029805056045),(1512,563017030878896181),(1515,17181712591),(1516,8191282194922742087814),(1520,12349513861),(1522,92369111253032),(1525,756689958543065128),(1526,13154680941),(1528,7932856639454627004456),(1533,6198763614035793461288),(1535,14429511775),(1537,12349243527),(1538,140200686059696),(1540,936845491127328904),(1542,16577495204),(1546,15101116612),(1547,101165137272965),(1555,15101255873),(1556,5838782483),(1559,17114833116),(1562,67076786634805),(1571,140203236540623),(1573,1153061709118496990),(1574,118209647952019),(1576,1153061708313141438),(1578,15973802199),(1583,1153061707440578750),(1584,563017029335531597),(1585,140754602811582),(1595,136905708437673),(1600,69823350931504),(1604,9445804952206936891567),(1606,2089209),(1607,69827377741889),(1610,122060220784775),(1618,1747425245675167748),(1626,572025878663061569),(1627,16712122537),(1630,130857387614374),(1631,69823350849558),(1632,69823350874134),(1633,2040001),(1637,10133946418),(1638,112711754195080),(1640,123155436830816),(1642,134156258173124),(1644,51682885287958),(1645,981901280825409620),(1653,170161456337575601869779096912309474443270),(1655,314468809833471633322033012780),(1658,631423777755100336306609701014),(1660,563003285440069692),(1667,563000534513369133),(1668,563000534983090213),(1669,47834259144711),(1672,9408852905719624155286),(1673,140752589668557),(1674,563017029805154349),(1676,572025879535558743),(1686,16980582615),(1687,563003285574426644),(1688,572025878327337013),(1691,136349442162808),(1700,572017632325853246),(1702,1008926177124515936),(1703,140754468847821),(1706,56628405936150),(1708,495453140527947798),(1709,69825901010991),(1712,163426221028544491710826299398),(1715,234199826416320516),(1716,119687567288493311217205314),(1718,1022421581635739802),(1719,9076901588234025877654),(1721,572025878663061566),(1723,563003285440184340),(1725,9999654948),(1730,292763115857453076),(1732,117110337503365),(1733,68723436593172),(1734,9445881521099197178046),(1740,69827377856572),(1744,46732801286149),(1749,68723839246372),(1750,572010485164728400),(1752,136903493566660),(1754,572025878663045180),(1756,4161232934),(1757,572024229798355023),(1760,8523595835),(1766,262474118076930293647676858374),(1768,982955826473932651420346269719),(1769,563017029469773901),(1780,37480611406061045989883948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573448 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1e22e83a91075 0x440d1827515e9 0x89c11782bf0506 0x19fc177821115fe) (w 0x15405a83470d06 0x20ec1a487ef106a 0x20bc0b3883d08ba 0xc4c6b44055892a)) (q (w 0x8fc159803104ae 0x3fc31a8435105a 0x20d4414816700aa 0x20bc1a0845d1076) (w 0x2bd202ac83d092a 0x14bc17140b593ea 0x153428e84da82cf 0x26d4417422f8a96))) (q (q (w 0x1154117882d0002 0x20f402a88310d96 0x20b202accc31072 0x1b6c417800102f2) (w 0x5e66138cc31072 0x2f9424d83970079 0x158c49a422f81fe 0x10d2171c49b008e)) (q (w 0xef419382e301fe 0x197c68c826511b6 0x20d4414882d0b26 0x1a5451b840b07b6) (w 0x5e44188055105e 0x374c0b1841a85c7 0x20ec189c4d10cbe 0xb8c1a3c04908be)))) (q (q (q (w 0x1540bc8831105e 0xf45f842e38816 0xe8464a84a10753 0x14ac171c44305c6) (w 0x8bc19384348767 0x154416859311b6 0x13ec1d9882f068e 0x1540bc883105c6)) (q (w 0x8be221840b07b6 0x20bc171c3a10655 0x8bc66188390012 0x9943b48316845f) (w 0x27941088dad0a76 0x2f9421a43178d52 0xc9c18b84c701f2 0x20bc51b859311b6))) (q (q (w 0x20d4117882d05c6 0x5e441886950692 0x20ea117c3db00aa 0x27540ce43178636) (w 0x15446d83168637 0xc6e33b831a862f 0x118437c80bf1aed 0x8443a289590e32)) (q (w 0x27945cf83bd0ed2 0x1a6418d883b09a2 0x8bc41a8829062e 0x17142e181791062) (w 0xb6451c40bf80aa 0x281a16ccc610c12 0x170c18bc8351052 0x1a5c5cf821109fe))))) (q (q (q (q (w 0xcae02a84d113ca 0x6740978ccb02a5 0x1a7427d832b07ca 0x2bc243432b80aa) (w 0x674240812f01aa 0x16a411783e50226 0x5e441884d113ca 0xaf450380ff00aa)) (q (w 0xcac19c833d13ea 0x158411787ef106a 0x181c34e84fb0b86 0x13444f2821105b2) (w 0x13fc34b856b173e 0x1540bc8831017e 0xc6c41d40af9052 0x4a057c22f015e))) (q (q (w 0x2e7c10889d9171a 0xc6c41d84d113ca 0x2fc34e8697015e 0x8bc1a488350b8a) (w 0x2be02a81791062 0x2bc41985c118a9 0x2be45f58152815f 0x13ec193810d0d1e)) (q (w 0xc6c41d8a7b1576 0x2be02a822f015e 0x117c41d83dd0625 0x2bc417866f1402) (w 0x1540bc883108ee 0xef43b48958815f 0x20a44178a3704ca 0x1a0c1088695106a)))) (q (q (q (w 0x2fe02a865f0cfe 0xc5a16cccef11b5 0x138400643138422 0x2fc18983e5033a) (w 0x1a0c057882d045e 0x197c0bc88310cfe 0x12940ce400d80aa 0x2bc416822f0956)) (q (w 0x10442828538817f 0x5e441880bf001a 0x34c3e0400d80aa 0x18443098077025e) (w 0xe14236811b033a 0x3e424280ef17ca 0x8bc00684c70fde 0x2bc2c980af105a))) (q (q (w 0xbe44088bd0801b 0x293c46a8788817f 0x340b1882702b2 0x20ec22f88351052) (w 0x3ec00840f98092 0x175464486ae81f7 0xbe44f482a082f3 0x35466188271076)) (q (w 0x8be31784690912 0xbe41178db51059 0x172c41e8cc3104e 0x292c008422f9076) (w 0x2672117c22f0627 0x26a41d8807d17ca 0x5643eb83d3006a 0x1f61178cc3104e)))))) (q (q (q (q (q (w 0x4432589370089 0x35a40fa81d6808b 0xbe4518845f1446 0x209c41a8829008a) (w 0xd441983e51986 0x1294416883b09a2 0x11603e822f105e 0x4203ec2b3105d)) (q (w 0xbe451840ed81da 0x11406a807c862f 0x11611784a5105a 0x1f625d82e30339) (w 0x1d240ce87251609 0x11403e422f8fde 0x1f61478010808b 0x209c65a8c8d1079))) (q (q (w 0x20ec022882f1986 0xa3e3068ac0808b 0xc6e46384571129 0x42195cbd705d1) (w 0x15bc4e642c5858a 0x204219ccd4911c6 0x26fc1ac8bd10406 0xc74008433d85ee)) (q (w 0x5fe0bf8010863b 0x42166c2cd0021 0xaac00842ad855a 0xabe15780108557) (w 0x42153c2a70021 0x18ec00843479202 0x3de07b8010870b 0x42071c0e30021)))) (q (q (q (w 0xb2400843b18c6e 0xa3614680108593 0x42185c30b0021 0x614008430d861a) (w 0x62e0c58010830b 0xb520c7c18f0021 0xa540c842d5852a 0xc8619080108323)) (q (w 0x42165c2cb0021 0x272400843b3909e 0xf6e565801087a7 0x42206cb6f0021) (w 0x2f8400844359226 0x1186626801088bb 0x42234c7ed0021 0x2034008446d8de2))) (q (q (w 0x1216548801088ef 0x42243c87d0021 0xfd400841a38346 0xb7e16f801087eb) (w 0x42062c0c50021 0xa540c144898cfa 0x30e06180108307 0x4224ac2950e2d)) (q (w 0xa5402044a596e6 0x12ae2f880108083 0x4225bc66d0021 0x814008431f863e) (w 0x1b60368010840b 0x92078c0f10021 0x4ec0084025852a 0xa5624180108277))))) (q (q (q (q (w 0x420a2c1450021 0x17400840438086 0x48403b80f08023 0x584041405d823a) (w 0x106432d408389de 0x58632f86a111b6 0x14545b8845114fd 0x106636d879b0a3e)) (q (w 0x120e4a6809b0389 0x12e606c87290541 0x30215ac8070569 0x68a060c583148a) (w 0xf52260c3b314b6 0xc2c15744c58256 0x14b4516430b851a 0x127c3118c4689a7))) (q (q (w 0xeca24fc3a50c92 0x126a008c011007e 0x2b8a01fccd9061e 0x1ab2187c2bb0c0a) (w 0x136e32386710a46 0x92005c0490015 0xffa012c0350a36 0x197c26884810226)) (q (w 0x284456783fe8227 0x1c943328ae687ff 0x66c18744e18fee 0x1dc087811a861f) (w 0x3ac07083d4821f 0x12041f780f489cb 0x290c00a40f588fa 0x56447880701de)))) (q (q (q (w 0x1a0c5e883f30b55 0x106444f44e785f2 0x253c4f744e989a2 0x229c29980d089d7) (w 0xa0c4d584ea81a3 0x22840cd8659059a 0x1b5442e882f006a 0xb2a068c8a701a2)) (q (w 0x342165c4771312 0x1f7a068c8a70962 0x27dc0c98159085e 0xcbc068889f13ce) (w 0xb2e45382cb114e 0x18b416586170cad 0x23e442e88a705a6 0xd8409c42cb914e))) (q (q (w 0x4e606c82231366 0xb2c453894f196d 0x1b7c4ca87908597 0x22a403c88a718ee) (w 0x3844c440798596 0x1e41698917023a 0x86c3ca42cb914e 0x41c4ca810b1312)) (q (w 0x1e416980350596 0x27bc4534079914e 0x229c45586b9129e 0xd4450819b13ce) (w 0x1e603c882f114e 0x227c03c81d31151 0x56453801501a2 0x17602e845d1329))))))) (q (q (q (q (q (q (w 0x564538015059a 0x5442e82d10569 0x8dc4ec4015914e 0x1d7419b40798466) (w 0x169445040d183de 0x14c145810483df 0x163418789ab0582 0x1d04257870d0336)) (q (w 0x29145b8421b865e 0x15ec4fe85cd0a4e 0x18ac1a086c9100e 0x149c4f88b70856b) (w 0x2f44a2805314a6 0x21c4177887915e6 0x66c515862b0d92 0x2cc15a88a10b1a))) (q (q (w 0x5044178015100e 0x18d45b840538682 0x9440e181730ca6 0x28ac07f805315ea) (w 0xad4450819b0b1a 0x50441780150c56 0x14e40380b30682 0x2172059c2c500b9)) (q (w 0x149c5b8405380a6 0x1bec06483c48283 0x55215ac38b146a 0x15541e083fd0842) (w 0x11ac311838b0c72 0xad451a86fb0192 0x26ec6a64155973a 0x156215ac61d0ce2)))) (q (q (q (w 0x2dd2165c5b10316 0x197433f42d18c2e 0xff618186ae8717 0x317a210c5031261) (w 0x62c0d1442f8d8e 0x11ae0c582ae88bb 0x11de242808d16bd 0xa12258c76d0f1d)) (q (w 0x88c14e428585e2 0x197434882ef0642 0x20ec19786a3143a 0x16b40aa882d0016) (w 0x13ae647883b0c66 0x13ac057c0af104d 0x2ea275c155105a 0x1f02039c07317f6))) (q (q (w 0x1cc046808f006e 0x434134862904da 0x20ba01bc7ef0a5a 0x5643eb803701f2) (w 0x134429c853b086e 0x209c41e8c2f1076 0x55441684eb00aa 0x1ce08680cc806f)) (q (w 0x5643eb80bb8a5a 0x43411740cd8fde 0x20c428c86aa81f3 0x3e4275883d006e) (w 0x8be275883d0c8e 0x20bc00086611071 0x20f401b8831045e 0xde0aa882d09d6))))) (q (q (q (q (w 0x35da117c2031365 0x20c40e9823f1416 0x20bc005845f0002 0x55441680351072) (w 0x6c5d74269904e 0x1c6c01e401b8c92 0x39c1fc8448807b 0x154c00d803d0f82)) (q (w 0x6e1d28c550c92 0xdc419800d04d2 0x3413483a500c6 0xde01b88330aa6) (w 0x6e00d83a50609 0x151201ec40f06d5 0x134441884fb08aa 0x18e01b8155105a))) (q (q (w 0x56406a82610fad 0x1e5c28585790902 0x1cf41e383c907de 0x2ca424788350f1a) (w 0x554416800d104e 0x84400688270662 0x197c031868313ca 0x6e00d8833006e)) (q (w 0x185430e89bb01f1 0x20ec31985ad0d22 0x1dcc31840638036 0x2d5c350873d0bfa) (w 0x18e177806281cf 0xd5207cc6cf0a85 0x1cc3eb42618e5a 0x984039c7ef02b2)))) (q (q (q (w 0x3441380f91062 0x1a5401b84fb00c6 0x26ba006c01b1076 0x2d342ab401b88aa) (w 0xf144d0872480c7 0x18442ad803b0782 0x1fbc1c7846f0c46 0xec57c837c8077)) (q (w 0xdc27d87ef08e2 0x36006883d11fe 0x9b404384590b2d 0x68c0ac81f70fae) (w 0x158420d82cb0af2 0x74c268845f0fde 0x4418823f0702 0x20bc0aa882d0016))) (q (q (w 0x1d342498a268077 0x19142aa85a914ba 0xe1401d88330aa6 0xacc0e983810062) (w 0x134402a8827047e 0x140c51b850109fa 0xdc41480011062 0x20b4006882f0016)) (q (w 0x13ec261403b82aa 0x20e4022883100ab 0x340aa866f0076 0x63c157400d806e) (w 0x2764028848c806f 0xa0c68381388077 0x341a022c2f9062e 0x32d400540518c02)))))) (q (q (q (q (q (w 0xf6c08787c081f3 0x986086868f01da 0x98439d88d91075 0x3e4417800d05c6) (w 0x1f02134c155105a 0x19442bf8c95006e 0xc843238725033a 0x1fbc33784e309ee)) (q (w 0x3b41c2800d02aa 0x117c27e841a806f 0x20ec2bc8261105e 0x13ec2078537006e) (w 0x9a441e800d098e 0x20ba165c155105a 0x1f5c04382610ff2 0x131c165853b02b2))) (q (q (w 0x9860aa882d001a 0x13f427c83e50835 0x20ec25e845f0a02 0xdc0768011105e) (w 0x56427d87d700e6 0x1fbc130853f0a72 0x20f4299800d098e 0xde0aa882d04d2)) (q (w 0x20bc039c1d30015 0x98601b8155105a 0x100425084f70e49 0x20d4022810d1076) (w 0x20f400684c70fde 0xdc0aa882d04d2 0xde27d8261091e 0x98401b80cd0a75)))) (q (q (q (w 0x9a441e800d098e 0x11650482ae806f 0x5544168037015d 0x2be15b800a806f) (w 0x209c1738055191d 0x441c8cc30c5a 0x20c40aa882d0016 0x137c0ce4055806e)) (q (w 0xdc418800d09da 0x11041d48904819b 0x13b426f80cd0e4a 0x20c402a882f0fb6) (w 0x363f7800d006e 0x16cc4bc81790ec5 0x174c3ab4037889a 0x12420c40558e4a))) (q (q (w 0xcac369894a819b 0x33640480cd0da6 0x27620cec2cf0019 0x107a130c3350ada) (w 0x9a620885c30a12 0x2ca451887a1026d 0x134450842b785f2 0xb3e197822c8597)) (q (w 0xb9e19a841d0d0d 0x341c4ec832d056d 0x12445542b78506 0x239c0a74049913a) (w 0x614006414f880a 0x20e3678082830b 0x32059c0b310b9 0x63c06141e583ca))))) (q (q (q (q (w 0xe1415540f781ee 0xaaa182c0e300fa 0x203a155c60f0c4a 0x1f4156432182de) (w 0x24e448642ad81c6 0xcc601781c08657 0x68a11fc23f0015 0xd561dc84851812)) (q (w 0x2ac41b385ed0aa9 0xe140c5813b06f2 0x5ac16282ab1806 0x3dc16283050186) (w 0x29605283208187 0x30a07bc1551131 0x163400440c38856 0x1d603a800c8277))) (q (q (w 0x32061c0ed0185 0x2084195418b83c2 0x29146a641e1891e 0x187421242ab8b3a) (w 0xaaa162c5290756 0x27f436485cd09b6 0x17c06f42ab9016 0xad202fc80b067e)) (q (w 0x1abc30e860d188e 0x1b242e6864500be 0x14ac2928d4c80bf 0x19ac32389ea81bf) (w 0x1b241818368856b 0xc1601783e68607 0xcfe246832b8076 0x58626684d502c1)))) (q (q (q (w 0x24aa1b3c455130d 0x16b403183698c66 0xde2031c37f0c66 0xde21b5c48f0e22) (w 0x7ec40d43a98df6 0x1f3c1d487c70002 0x1b9a0fdc37906d6 0x1f4c3e384d10cbe)) (q (w 0x2d3445287cb03f6 0x8fc49c436b86fe 0x321d5c58d101e 0x22141d582c7858e) (w 0xe041d487c706d6 0x2940fd87d306f2 0x2eec41140a586f2 0xde431683a906d6))) (q (q (w 0x2944be832083f7 0x2961bc81fb110a 0x2052031c0630f95 0xc6a0fdc647021a) (w 0x3ec14a431b8016 0x37e28d80de81f7 0x27214ac8c50e05 0x14a424f409d92d2)) (q (w 0xde6511800a86d7 0x1e321d4cdd30015 0x58c00543ab8b32 0xf162cc8a0682c7) (w 0x9e2021c0210085 0x5c23b42798cbe 0x9a61cc82688793 0x2512002c1770009)))))))) (q (q (q (q (q (q (q (w 0xb4c0064399800e 0x321f3c65905a7 0x5fc006427184e2 0x9ee13d800c82ff) (w 0x3213ec27d0019 0x99c00641cb8396 0x73e0e7800c84cf 0x32042c0850019)) (q (w 0x1fc00640898112 0x6960d2800c80ff 0x320d3c1a70019 0x60400641a98352) (w 0x61e0c3800c8303 0x320eac1d50019 0xb2400641cd839a 0x7760ee800c8593))) (q (q (w 0x320f1c1e30019 0x6c40d6400d83be 0x6460d88190835b 0xb620d8c1b105a9) (w 0x166410741df9672 0x86e144821a841f 0x161c2c082470359 0xdec1bf82478c92)) (q (w 0x19fc10883aa85ab 0x13445cf823705b3 0x29ec46d83bd1b82 0x37e32f84fb01be) (w 0x13445cf83bd05b1 0x1f2411b8c271a9a 0x323c53d88db1b82 0x197c1ec83df07aa)))) (q (q (q (w 0x182c1c8423780c6 0x16a41e2855518c2 0x36ec27f867f0422 0x8dc32f84d1173e) (w 0xdfc1b7819b01be 0x353416a87d100c6 0xf7c052837b182a 0x5543e383d507b2)) (q (w 0x8de2d4874c81bf 0x66c1c282bf0aaa 0x14b425480ff1aaa 0x134406f87cd0c8e) (w 0x5543e38c151a9a 0x2941bf82d50fa2 0xf7c1ea837d06f6 0x156a06fc06307b2))) (q (q (w 0x1f3216ac385030a 0xb664f282ef0606 0x5cc0c085a9026e 0xb54031855b0aaa) (w 0xc0e13d837f014a 0x4dc177819d1561 0x9ec03181730302 0x16c416c8684826f)) (q (w 0x9ec09b85590b52 0xb5426881d30f92 0x4de031837f014a 0xc0c2638d7b0915) (w 0x18e42ad817306fa 0x4dc3e380a505aa 0x2fc3e442d986fe 0x156c2d4817305b2))))) (q (q (q (q (w 0x4dc3e386390646 0xb5403183d907be 0x1f4a09bc37f014a 0xdec06f81371006) (w 0x29460a87d281bf 0x5543e342d986f6 0x4de09b82d88607 0x4dc2c682470fa1)) (q (w 0x37e1bd837f01be 0x267c32183bb13dd 0x2941bf80df110a 0x87c0c840df86f6) (w 0x18b44cf855b043f 0x156c10f8554848f 0x190c1698656843f 0x2241e042d98c5a))) (q (q (w 0xeee0aa885a8647 0x5bc1ce819d03b9 0x1f221cec16b02da 0x36ac48482ef06c6) (w 0x1f4c0b9806307da 0x22460a81e503c6 0xdec1bf80a505aa 0xe763e38561073a)) (q (w 0xe721e0c0df0f9d 0x74c3e4819d04f6 0x37c3e780090b1a 0xf160aa87c700c6) (w 0x37c0c2813b0f9d 0x240fd87ce8277 0x1f1c1e2813a83f7 0xdec0de87d102aa)))) (q (q (q (w 0xdf40fd413b86fe 0x163416a41fb86f6 0x6f43e880a503f6 0xff20fdc37f06f6) (w 0x18342d885eb0bca 0x156460683bf0f92 0x163404481d30ab6 0x6f43e880a500c6)) (q (w 0x7ec09d837f06f6 0x4ec00483c08277 0x6744eb413b8606 0x6b20dec6c904f6) (w 0x29416a41fb8486 0x27943e642d586fe 0x15543e885a91276 0x1f4c00484d10b1a))) (q (q (w 0xe1406f842d0f9e 0xf541ef83d905aa 0x18c061817106f6 0x5543e3837f014a) (w 0x1f34158813a82e3 0x1d0412b87ce8277 0x36406b80df0522 0x44c0b58173087a)) (q (w 0xbf417a85a90ab2 0x163409d86a913ca 0x5c405287bf06de 0x18c0aa87c709a2) (w 0xac45f689e48277 0x1f3c06f816b02de 0x294268813b0012 0x4ee0aa87c700c6)))))) (q (q (q (q (q (w 0x37c0b684ad0641 0x4ec3e980010f9e 0x2ac209dc1550f8e 0x78c0c081a71162) (w 0x674163808903ca 0x9ec1ce87d104f6 0x18c0e987c9033a 0x4ec0b881550f8e)) (q (w 0x1f4c06f842c80c7 0xf541ef83d900c6 0x18e0aa813b058e 0x221401a8321026d) (w 0x91c16640df80c6 0x18c442837f014a 0xdfc123413781be 0x18c44280a501be))) (q (q (w 0xc4c07c87ce81bf 0x36c43e687c701be 0x196436a86c10fa6 0x330c3e480a5026e) (w 0x221401a832106fa 0xf8c1ba406380c6 0x78a052c53f081e 0x330c43040df8112)) (q (w 0x99c0ff4137806a 0xc0bd413b84e2 0x1bb437481050e4e 0xa7c3d182f105ee) (w 0x88c15e81a1053a 0x1f12082c2830576 0x2241e1416b89a2 0x5be03f8d8882db)))) (q (q (q (w 0x41e085810700c5 0x170430289ed1611 0x5c60cd8a6f15c6 0x5ee31f82d31359) (w 0x6420d0c0890241 0xe1c37e41f183e2 0x32c0c38062848f 0x9440f181e5018e)) (q (w 0x6bc0c540c795a6 0x33440c380cb83ca 0x28403141878216 0x54c0ab812b025a) (w 0x19c2f783c28143 0xd40c581e50196 0x19e1f3808905a6 0x22dc44880c70015))) (q (q (w 0x217c0bd818502aa 0x19c04482d31986 0x3344085895a80cf 0x31e01a848f0242) (w 0x334456980e30239 0x22dc32c86cd116a 0x1f84031825f0b12 0x31c03b80870102)) (q (w 0x31e0338cc310be 0xa0c66189ab10bd 0x19c063819b059a 0x2712085c035115a) (w 0x1df43cf81f501b2 0xc5444888b508be 0x217c457887502aa 0x66c16682831986))))) (q (q (q (q (w 0xd44568067018e 0x2242033c10b116e 0x42e00480c782aa 0x12920bdc0671166) (w 0xf4405783090592 0x21d40b183a904d2 0x1634044865f115e 0x2244247843b116a)) (q (w 0x19c459817b02aa 0x33441c78168835f 0x163404481af030e 0x5ec0aa889108be) (w 0x61e2b080671166 0xccc17a876d19d5 0x6be141865f1b82 0x19fc0ff82ef0371))) (q (q (w 0x12ac107822704f2 0xf4414082890e8e 0x81c07685070552 0x30c42f832f127e) (w 0x154c457880b10ea 0x197c1d48187115a 0x22d4063845f08b6 0x12420dcc48f0876)) (q (w 0x9840548c35035e 0x117c22d81b9083a 0x197c4578875018e 0x123c21d88b5030e) (w 0xa041c282ae830f 0xa9c16481950576 0x22dc405832d08ba 0x3b41d98227030e)))) (q (q (q (w 0x12c20d7c2271016 0xcb4141874b0076 0x311c5128d4c8373 0x22b42a985cd0ca6) (w 0x71c0e0858d02e6 0x6bc17c81b8838f 0x10ec45a887510be 0x9ec1b641af891e)) (q (w 0x242c686c9033a 0x202c45681551122 0x61c45b80671166 0x6bc02f81af044e) (w 0x22da0d7c187116e 0x5ea0dcc18700be 0x25320bdc8ad0b1a 0x12107c0330062))) (q (q (w 0x9864a6887905ea 0x9a624c8413092d 0x19c45981b902f5 0x1b2413d89d682f7) (w 0x6740c388b71016 0xc04456417b82f6 0x5cc044800c8373 0x22d406f82c91b56)) (q (w 0x5ec42f848f0876 0x5cc6d5818481bf 0x123c21d88b503ca 0x9e6044817b10be) (w 0x156420585af1a99 0x29c0208635015a 0x131c38f815d060a 0x1b8c12b8201067a))))))) (q (q (q (q (q (q (w 0x3fc0818d61056e 0x28ac06a802f064e 0xa0c6d5877d13b2 0x9e416481cd05f2) (w 0x21d406f81931852 0x217c0c388b7115e 0x123c21d88b502f6 0x28ac07f814e815b)) (q (w 0x202c1fa812d0bba 0x72c0c98187116e 0x334408e40df839e 0x5cc06a818b00fe) (w 0x22dc0d18dab0efa 0x22d40bd885f030e 0x99c06f848f0876 0x9c4405813b04fa))) (q (q (w 0x5a40a940df815a 0x131c3298041022e 0x75422f84791432 0xa7406a812d0bba) (w 0x5ec42f82f90506 0xb24247843b116a 0x202c09d827d01be 0x61c45b80ad04e2)) (q (w 0xa5c26c4041818e 0x2b633d8dab02ea 0x2b405f88bb0009 0x163423c8a1909aa) (w 0x31c004845f01ae 0x1040d788af05f2 0x10ec45a817b10be 0x2b603388b3091e)))) (q (q (q (w 0x105c6a682431449 0x154c43289bb035a 0xe1432285cd0602 0x61c45b858d115a) (w 0x42c03388b30082 0x2b4033c0671166 0x2db41148db8815b 0x66c0dc40bf84b2)) (q (w 0xfcc1d540c78326 0x361435e8a311b16 0x104056806705f2 0x22d40bd885f035e) (w 0x22b2020c48f0876 0x19e45b885f0556 0x2662056c55306d1 0x3a06fc27b033a))) (q (q (w 0x202c4e8400f8c8e 0x191c4e8410b8c8e 0x10ec4058434822f 0xfec0bc414f916a) (w 0x16cc2f3868907a6 0x22b20aec3b10cd6 0x2b74625832706b6 0x5a6335843b0a46)) (q (w 0x53c0b487751a99 0x22d421d83190cd6 0x191c405864c829f 0x30ba0b4c8b50876) (w 0x11d400783190b16 0x7fc0bf81e4801f 0x15ea02dc1a500b6 0x69c0cc41798682))))) (q (q (q (q (w 0x5fe0cd8a0e82f7 0x17ea0c3c0cd10b5 0x18a0ccc5b104e2 0x9da0d3c86f0fb6) (w 0x8640a441af8c16 0x6e62e681498aba 0x16f40c68393051d 0x8c00f8062831b)) (q (w 0x23c468840198032 0xb041cb85c101fe 0x14640cd8a5302fe 0x8e02d81dc803f) (w 0x88452284470031 0x16e2e682a304f6 0x8400b801d00c5 0x7603f8062802f))) (q (q (w 0x61416f402180ea 0x220442d40758592 0x736020889e8397 0x620e7cccd0031) (w 0x30bc19384e318c6 0x75645186bb020a 0x10cc0eec6350031 0x8c00e81e48487)) (q (w 0x3b41fa830b04ce 0x6141648385055a 0x8e28b88be803b 0x1b1c217820b0031) (w 0x99e04f80188417 0x9de3d9865d09cd 0x2c2213cc19d12c5 0xdc00c428f8b82)))) (q (q (q (w 0x19ac35d831913aa 0x139439240378c8e 0x43426984950802 0xa5e00b864b094e) (w 0xa7e1418d0707fd 0x1252153c2ef08e9 0x74c45f42a981aa 0x11d415242ab8a92)) (q (w 0x292156c2ef05f2 0x296005837909a2 0x26cc10188a30271 0x1c1ac80a510f2) (w 0x23541f782da814b 0x58c11f816b168a 0x75209cc00b08be 0x9f466682a5178a))) (q (q (w 0x4e43ef81d30506 0x22425c80a502b2 0xa5c0e682ab055a 0x22419d816c814b) (w 0x294363813988aa 0x276411580aa814b 0x56c0cf823100de 0x1b8439087410de6)) (q (w 0x198c68380a903ae 0x15e452783f10c02 0xc416d80d7015e 0x58c11f82b311aa) (w 0x134422f8863000e 0x9bc42e885f054a 0x192c05288610812 0x59c00c406f852e)))))) (q (q (q (q (q (w 0x14d468340a58c6a 0x59423a40ab867a 0x2ac0cb40af802e 0x36ac01782830312) (w 0x59644d80ab8efa 0x223c44a8891015e 0x174c174416790b6 0x620c4cc2f130e)) (q (w 0x5cc32982dd080e 0x1b1c22a80171b56 0x1b1c0cc81891136 0x1bc42d816708aa) (w 0x11641aa406f852e 0xe04312804482cf 0x16a41c285590aae 0x137c02a8018808b))) (q (q (w 0x1b1c2a1801709da 0x285c6bb40558a32 0x694065418989a2 0x22416483f50316) (w 0x1be0378185002e 0x6200ec0170039 0xbbc02240cb8a46 0x1b2413d8278808b)) (q (w 0x16fc00c406f80de 0xc8c1c781e08317 0x12b40d483a50112 0x35c06c87a48333) (w 0x54c0c684c4833f 0x26dc31a89fb0032 0x276407f83271662 0xad20c6c6951456)))) (q (q (q (w 0x2d2403741a58d76 0xf841d181408353 0xa9435d89c11a9e 0x1bc2e686450016) (w 0x5040e981cc8283 0x1ec42c841418352 0x21a4268829f02be 0x217c0e5826f10ba)) (q (w 0x15840d4814110ae 0x1774357414180de 0x191422a81b90432 0x1bc0a086c70b9a) (w 0xb1400c4141802e 0x57e2e686c909b6 0x14e432e84fb0849 0x57c15284d10cfe))) (q (q (w 0x29142da84370b52 0x173402f82210be6 0x1bc00b827b0d92 0x1b2c02d405f8282) (w 0x16e037814100be 0x68a02fc6451725 0x19142a9814502f6 0x57a0bdc0170283)) (q (w 0x9ec36485cd148a 0x16c0bd806e82bf 0xcfc1b0870080b7 0x333206ec02f01ba) (w 0x4ec2c188e7010a 0x19cc168824302ae 0xcfc1938b9506d6 0x36ac00b8695021a))))) (q (q (q (q (w 0x17340d2889b0efa 0x57c02d885b0c8a 0x64c060408580de 0x14bc29389d904e2) (w 0x15444e083270bba 0x5942e686450d76 0x224444a806f002e 0x21602d8085111e)) (q (w 0x5c04281bd10b5 0x4ec4f9405b80b6 0x1484339892900be 0x1b1c15185cd0c8a) (w 0x50400b806f00b6 0x5c202dc01700de 0x128c250861f072e 0x75c0ed405f8c8e))) (q (q (w 0x3063318b9e810b 0xfa43a0413b85ea 0x50600381f30dca 0xb046ac8327051d) (w 0x43402f415f8336 0x5c66b38d7682cb 0x1ce20bdcd6f055d 0x1b0c0af83970c3e)) (q (w 0x146402f80ff0a32 0xe1418e846a80bf 0x17e2c6805e82bf 0x696293812f0021) (w 0x18a0d4c2b91ba1 0xe0a0dcc9030ea6 0x118c0f9847f099e 0xa92001c00301ae)))) (q (q (q (w 0x2d2445640d781fa 0x26844d240fd8b1a 0x341c1f5816a837b 0x19fc2d4820483ab) (w 0x76e2e689b70cba 0xa0f0c11710c1 0x5d41b083990eca 0x66c02683650386)) (q (w 0xe6d0891f1aaa 0x176a101cad9117d 0x18344d0818d0b5e 0x167443283010032) (w 0x28944db82d103f2 0x80c2e685511662 0x16c00b86950006 0x636323848f064e))) (q (q (w 0x16c2c68b490405 0xc640ae80ca8433 0x32e32386bb163a 0x5c10c818d00da) (w 0xfbc1d5415d864e 0xa0c0b58cf90f3e 0xd84652416b85f2 0x63417d8d08831b)) (q (w 0x247c0cd81c30056 0x13440938cf88433 0x14ec01e853e824f 0x1ecc093834d0af2) (w 0xca400383610e8e 0x19e42688255065a 0x121466680a4807b 0xc04110c7e3021a))))))))) (q (q (q (q (q (q (q (q (w 0x70c0e4819300d2 0xbec3b88685041a 0xc9c00b8219007a 0x5ac33c84d104aa) (w 0x16c194832d02ba 0x2ee05d87e28393 0x64c05d85cd1979 0x1c2406d80bd057e)) (q (w 0xc41f783830ede 0x62467c86850c02 0xf417d8d150ee2 0x13440b581c90b1a) (w 0xca402d801702ba 0x1634001415d865a 0x2c06b82a508d2 0xe0ae805b064e))) (q (q (w 0x70c0d18193049d 0x1a143ef820d090a 0xf410082fb0ee2 0x57419380170012) (w 0xcb4001816b09a2 0x7ba0e4c05b0652 0x36c05e82bf04d2 0xb6c1c1876f0e12)) (q (w 0x18042ff803107de 0x62467c864f0d0a 0x163401e82fb1a2a 0x13440b582550392) (w 0xcb40ae80030cf2 0x21a2001c05b0652 0x1a545a0811715b6 0x2c0298327002e)))) (q (q (q (w 0xe6206dc003007b 0x7cc6d0815d809a 0xfb414c829e8393 0x1de451581c90382) (w 0xa0c09d81f30f3e 0x134412a80071b42 0x1d4417f41c98cf2 0x12020bec17d0e56)) (q (w 0xafa030c061169e 0xcda05ec28b017a 0x33e434283ef03d6 0xf1c527850e83d7) (w 0x1d7c3b3879d0706 0x9fc47083370eb2 0xc41f541ef8422 0x13440c48cf90d0a))) (q (q (w 0xb2c1f584808433 0xfac3a6423189a2 0x57418882bf08f6 0x5f40e08231017a) (w 0x19e426882550f32 0x2f610c82d70392 0xb6019802d0381 0xb424080290661)) (q (w 0xb5c05e8013032a 0x19e426882550432 0x1a540f540138392 0x134434a81ef09a2) (w 0xa60f381e9091e 0xb60c4803119f1 0x844165803111c1 0x123c0098029005a))))) (q (q (q (q (w 0x1344001805b0d2a 0x18a405a401381b6 0x14e427d89b710c2 0xafc46480ff149e) (w 0x19fc3a6865d08ce 0x1e641f582ef1852 0xc9c00b86950432 0x163433c84d104aa)) (q (w 0xacc11f80310012 0x1804233402980b6 0x9a424c83a9073e 0x1d9c3bb82570706) (w 0xcdc3ac875d0eb6 0xc401481e903ce 0x117c159823f0b1a 0x36c00980530012))) (q (q (w 0x16c00386950006 0x170454d88ac8007 0x19742fe86b7136e 0x1a0426a83aa8027) (w 0xac0c6402d8d06 0x139c06381c70386 0xd843d9805b064e 0x5a402d8013115e)) (q (w 0x227c2968647064e 0x16c44f80fd0006 0x2f600180410006 0x834063c0c70385) (w 0x191c29680130d02 0xbec02d8009113e 0x2d240e640db82d2 0x3f602d858d115a)))) (q (q (q (w 0x42c42f80db0179 0xc07e8009113e 0x18344dd4003864e 0x2f633880190c3a) (w 0x1b1c32385190d62 0x344c10540db885e 0x5a6109819082bb 0x1b1c2e681490365)) (q (w 0x14640ae414988aa 0x17c45f415d8c8e 0xeac536867e80bf 0x6402f845107ca) (w 0x1ac42e6865d0ce2 0x191c05885190d66 0x17e02d842f0d8e 0x20c0c6877d0549))) (q (q (w 0x13c302802b138a 0x66c52985730386 0x17042e68431123e 0x17c451852118a2) (w 0x1b1c1938329065a 0x14a015c05b000e 0x13e363800102ba 0xc9c00180010056)) (q (w 0x36c0a484308057 0x17e02d80170b1a 0x1b1c3238519157d 0x70c0ba81a28163) (w 0xedc49484310336 0xac10080b10a42 0xc9c00186c700be 0x2762001c05b002e)))))) (q (q (q (q (q (w 0xae02d806d03f2 0x1544065835b0405 0x16c00180170056 0x1341c881708163) (w 0x1344030891f0336 0x1ec03880628197 0x76c3f1822107b6 0x954030821d0196)) (q (w 0x191c00b889709a2 0xd4c05882f90cf2 0x33d206dc00300b6 0xb042e0839701fe) (w 0x191c0cd817f061e 0x5cc07682ae8293 0x183431080c702bb 0x36c0a488ad136e))) (q (q (w 0xd4c05882f905de 0x2c6296800300b6 0x2c740a48b2f0d65 0x16c34a8b410a5a) (w 0x4ec0f98778818f 0x134412a800713b2 0x174c05e40db8cf2 0x218436486b30d62)) (q (w 0x36c0ed80bd8c8e 0x52403384d100c2 0x2c4063805b0d2a 0x36c03340b18006) (w 0x217a033cda106b6 0x14b405841498216 0x52c1fd838c8163 0x51c09f81a509f2)))) (q (q (q (w 0x1f8c2ee808f01da 0x21940fd408f802e 0x32c04781478602 0xac17c88970c8e) (w 0x16c1a982ef08ea 0x18410e852d0006 0x11d401584d104aa 0x16c1a982ef0162)) (q (w 0x1aec45a402b8006 0x5cc0bd408f829e 0x70c1cb80ff0502 0x66c18782c10576) (w 0x51c456414f81da 0xbbc0588647029e 0x16c1a9808f05f2 0xae296802b0006))) (q (q (w 0x5c007834110d1 0x51c1a08860801f 0x3c32380cb029f 0xd0459540cb80b6) (w 0x954030821d0196 0x3c33c84d100ce 0x16c05880030d2a 0xae01581490056)) (q (w 0x14c00182a706a5 0xd1c4c140678012 0x1302058cccd0122 0x2c427c80a5068a) (w 0x3b410e81a501fe 0x134417c8061090a 0xbbc3ef8067054a 0x227c4518353112e))))) (q (q (q (q (w 0x16c00b802b00a6 0x1b2015c0090006 0xbbc17d82f708ea 0x186015800306a6) (w 0x24029800f018d 0x19e141879e801f 0x29634182110cfd 0x2c602989b70179)) (q (w 0x66c0a780530a5a 0x294300865d0576 0xac001800f09a2 0x52402d800900c2) (w 0xae004806100a6 0x5fc218405580aa 0x18602d85c10b9a 0xaec0e1828102b9))) (q (q (w 0x51c21840a58336 0x1b1c35981af014a 0xbbc04182a5121e 0x154030800906a6) (w 0x1484001802b00b6 0x53c02740558056 0x14c001805b003e 0xac363800900aa)) (q (w 0xab40438166803f 0x163400b80bb0fc6 0x31841d5402b80b6 0x1804303804f8e9a) (w 0x64c0d682bb044e 0x134417d830110ca 0x11d40c982a5171a 0xbbc0158b490602)))) (q (q (q (w 0x3f40018353112e 0x22fa015c05b003e 0x2534177809b052a 0x22e44ec81b71366) (w 0xc43080c30b1a 0xac02d801f0b1a 0xc2d289d880ab 0x8dc15d406180aa)) (q (w 0xc041c2819319aa 0x2c11f84d10702 0x1540308b4900a6 0x7c00180fd0056) (w 0x16344da84308007 0xc00f805b0d8e 0x7c001805f028e 0x264617400380b6))) (q (q (w 0x15e421f401f963a 0x1e2c3d9812706a2 0x134459487450dd2 0x12c09580628057) (w 0x1fa40428153182e 0x3fc00f87411662 0xca41a7834b06ca 0xd6c0cd8d55064e)) (q (w 0x94c12f80070d2a 0x6c46d0800304b2 0x7e325805b0692 0x5c00f8037117d) (w 0x7c21a806c803f 0xf5c43c401f802e 0xd2432581b11aaa 0x1f7c23a846905de))))))) (q (q (q (q (q (q (w 0x24001805b04be 0x23c00f88a1054a 0x3a00fc00900b6 0x342007c01f007a) (w 0x4ec06d822b02d6 0x2c9c33c82551b42 0x94c015401f89a2 0x19e412a802b84be)) (q (w 0xc01ec4d1164e 0xa24027405580b6 0x302027c6010c0e 0x13c15d80d115fe) (w 0x19e412a819b1286 0x78202fc4d1164e 0x14c02f8061802e 0x16c001869500aa))) (q (q (w 0x14b400940558012 0xc9c194834b005a 0x4e42f82590c8e 0x105414486d9009d) (w 0x4c0bf830f0576 0x250c0cd88af000e 0x227c085885f04b2 0x240078055115a)) (q (w 0x10d2007c05b0006 0x22fc45084750356 0x2c9c01540138016 0x4c030802b89a2) (w 0x163445c8017037e 0xaea016c05b0006 0xa401883eb0e9a 0xa602982b3047e)))) (q (q (q (w 0x1344593802b005a 0x6fc07e88b90026 0x5c007858d0376 0x2d24007c00300b6) (w 0x6430681bc8027 0x15445988a25136e 0x1a542a981470b3a 0x1914001825100b6)) (q (w 0x35a016c00f0b9a 0x1584016804f828e 0xb602d8009001e 0x148c29c89a70031) (w 0xe2c058405589f6 0x51c10280550b52 0x17342b082510b3a 0xf402984d1001e))) (q (q (w 0xc0168695003e 0x227a00fc00900b6 0x4e004801f0026 0x643388523136d) (w 0x16740a382050b5e 0x1584027401f8b9a 0x16c007800b1692 0x27641158afe805b)) (q (w 0xac5a48028807b 0x19e42688255164e 0x4c0dd800f005a 0x4c07e805b0006) (w 0x9645d6400384b6 0x2e540b2805a801f 0xc44980030d2a 0x179c09a80188027))))) (q (q (q (q (w 0x177416e828d05da 0x10341d8843907a6 0x19ac35d83b7015e 0x3743be4029802e) (w 0x247a015cdab00ce 0x6e43ee825f00d6 0x9c48181530256 0xb605f8980804f)) (q (w 0x94404384591811 0x177444b83570fba 0xb43758027064e 0x21b444a8017001e) (w 0x16c5b2819b1852 0x1ec0e740278006 0x1c457b404f8792 0x6e403185dd0296))) (q (q (w 0x3b400881a5009e 0x5643ee84850086 0xa444d802b004e 0x66c6148895002e) (w 0x223c02d88911126 0x11a2008c0030026 0x7643bf4027815e 0x14ec29e802d0996)) (q (w 0xd52014c19b001e 0xa40ac87dd010e 0x1134013889b0056 0x149c297801907ca) (w 0x66c614801109f6 0x5c4498013111e 0x224402d886d112a 0x2e544e040118006)))) (q (q (q (w 0x173432286950d76 0xd8413b89b68027 0xbe403389b9064e 0x4c44d852d1b56) (w 0x16c0088003112a 0x149c297818a8027 0x15444e08a290686 0x173432280170d76)) (q (w 0xf2c1048300804f 0x36ac17c806702ee 0x4c44780271136 0x16c0088003112a) (w 0xc00f888e8027 0x7e009805b0022 0x11c3bf85010de9 0xcb411487410352))) (q (q (w 0x1dc444b881705e6 0x18a007c00f04be 0x1214021804f1352 0x9e0768017034a) (w 0x4fa007c159001d 0x2dc1d980fb029a 0x114c0488bb70a9e 0x9c293852f0032)) (q (w 0x226c00787dd090a 0x5c009801f018a 0x224402d886d112a 0x3e12d80110006) (w 0x289400c844d1349 0x19140a381ad0476 0xe8c43283010b9a 0x3c2c688931276)))))) (q (q (q (q (q (w 0x642007c00300b6 0x18ac0ee40118126 0x355419380ff13e2 0x216c36480c306b6) (w 0x66c2c68003001e 0x4e001889300b6 0x5c31588190031 0x1b241a08d8d0ce2)) (q (w 0x4c2e6800f10b6 0x1fc4d840038006 0x4e0aa8002801f 0x1cd200fc017022d) (w 0x3ac3e640278112 0x275400c402981c2 0xb636880de8057 0x10e4a6811f10f1))) (q (q (w 0x13e66682670171 0x14e2cf859b1199 0x1a9202ac12b0041 0x54a02dc33500f2) (w 0x83c371405580aa 0x924111870b0902 0x7cc14180070076 0x1860c081e480bf)) (q (w 0x262c150803305b5 0x133c264840312ca 0x1ae06a877c8067 0x194c2d780950021) (w 0x4600c844d070e 0x18a01bc017006d 0xd72038c10f0d1e 0x1e623781b50c2a)))) (q (q (q (w 0x21a203dc1730965 0x216c03fc85f09a2 0x22fc2688892810b 0x246232889c811f) (w 0x7fa049c7490031 0x5c1d94095802e 0x29600b83d28133 0x2062057c01713b5)) (q (w 0x5c55840b1802e 0xe600b8038816f 0x177205cc0170345 0x5c06440bb802e) (w 0x2fe00b81ec817b 0x1cca060c01704d9 0x5c18340c5802e 0x2d600b80b4818f))) (q (q (w 0x92064c01709c9 0x5c4994025802e 0x5e00b80a08197 0x8200dc4ef0035) (w 0x2040f840a181ca 0x2e12068c2470ca6 0x1d244978b87017a 0x2f64108649021a)) (q (w 0x42458580211361 0x2dea06bc90b0342 0x1a3c07080cb01a2 0x2b9206bc0d7021a) (w 0x2f6430986251376 0x43c442812b1592 0xb8c34780d7133a 0x7e433801f021a))))) (q (q (q (q (w 0x384065897116f5 0x35e08684950d1e 0x36e22183a102d9 0x35e1a4808901ad) (w 0x7c06b87f111a1 0x34dc24a40d7917a 0x7c1a4810d094e 0x6200fc0bd01ae)) (q (w 0xb6417184bb01a2 0x7e00f8c8d006a 0x7c46781550d15 0x35e1d183be817b) (w 0x48409180f300ad 0x234428188dd1132 0x242c13d8089180a 0x376433801f114e))) (q (q (w 0x13ec281817911a1 0x10543cf84ae81bf 0xcd419984210936 0x22f2072c28311b6) (w 0x229c06f80eb9aaa 0xb0c2bd40df803e 0x39446883410162 0x7c45380eb0ac2)) (q (w 0x219c05e80dd01be 0x8fc13188c88163 0x22642688a3101b2 0x2c4081810102aa) (w 0x2c605e801f114e 0x4046e080050535 0x15c00b40dd8506 0x37e19280f6802f)))) (q (q (q (w 0x37a072c1d708f9 0x9943a085031106 0xbf400f88a711a2 0x2c405e82f51186) (w 0x2bc4dd82c2817b 0x1eac09680651ada 0x2d41a0827504d6 0x2f443386c915ea)) (q (w 0x2262032c0b105de 0x7c453815500e6 0x75450c406580ca 0x134418b80d905f2) (w 0x6840078056815f 0x15408d400f9216 0x125407f8cbe80ab 0x234436788cf00d6))) (q (q (w 0xd24141825b0676 0x22422a816d001e 0x4e2007c0651166 0x131c69840578db6) (w 0x11543cd854510ce 0x19445983f7119e 0x1b6c214886680d7 0x3c035821714fe)) (q (w 0xfdc467845511a2 0x22ca007c0651166 0x3e007806504b6 0x21aa032ccc310c5) (w 0x2a0c481406b9986 0x3c0aa82d30342 0xa0c4d5889c8163 0x3c01a88930336)))))))) (q (q (q (q (q (q (w 0x2c40aa885b191a 0xf3201ac00f1986 0x22416981211506 0xccc07287408163) (w 0x356c058879f0d46 0xa0c32f850303ea 0x19409b8c8d00d6 0x3c661845f000e)) (q (w 0x54005804109a2 0x52032c035003e 0x19401a801f00e6 0x5600f80150082) (w 0x101c2768bd70031 0x7e36a84551296 0x3732007c00f002a 0x152445f40158076))) (q (q (w 0x196066885c806b 0x22a2035c1871135 0x20c454406580ca 0x2c600988c080e7) (w 0x22b205ac01311a5 0x346445740238046 0x4c43540bd8b36 0x36600988b6819b)) (q (w 0x320206fc32f0445 0xaf2072c2f7045e 0xa0c199891d0656 0xec06f830481d7) (w 0xcbc660877d1366 0x170443940df85f2 0x196032889e81e7 0x56197801513cd)))) (q (q (q (w 0x12207bc31b1145 0x115c03540fb8006 0x19621d80650002 0x39c35285fd0221) (w 0x1ae1978053119a 0x2f32073c0031139 0x1e4062405180a2 0x31620c885c80f3)) (q (w 0x8d2035c0e500d5 0x2c07ec00908be 0x1ce03981cc8203 0x96012819d0071) (w 0xe630a809d06e5 0xf0a04ecc2710c1 0x62081c3a30882 0x22ac00182a3004e))) (q (q (w 0x15c081885d059e 0x2284003800f0112 0x2c406f8022804f 0x9c0394023801e) (w 0x272012c025004f 0x8e01280270046 0x8c0e681991159 0x46c07480208047)) (q (w 0x47405081208043 0x8b41524025820e 0x2274003832f0306 0x3c00081550006) (w 0x9e011848f0082 0x55401380570811 0x8c020848f0c96 0x41c0104027801e))))) (q (q (q (q (w 0x1df43ff80d5072a 0xd417c86390506 0x123c00780270862 0x92010c0230082) (w 0x84430819d02de 0x123c02080270862 0x2ac010c00f0046 0xa6c182829c804b)) (q (w 0xa6c0178196804f 0xd8a017c283053a 0xbc19382ef04f6 0xbe0ce850311b6) (w 0xc44e80af10d5 0x92a020c00f0506 0x217422f81630752 0x10432f82cf10b6))) (q (q (w 0x186a04ecb45000e 0x3400a82510466 0x88c02f8173050a 0xa4c0c9888f06ee) (w 0x12419780e51356 0x27415280f704de 0xc2b080210112 0x664007828302aa)) (q (w 0x26cc3a789d8801b 0x7940f181730326 0x86044819d04f6 0xb8c049400d801a) (w 0x22e40124093821a 0x9600688bf10c2 0x236c2cc83f309ad 0xbe40038d990d52)))) (q (q (q (w 0x1c64092409d865e 0xb9c6dd844503be 0x9420e83af1b82 0x197c3518d19000e) (w 0x18405b40258a06 0xfb413d819d05de 0x108c00581cd0082 0x340aa806f113a)) (q (w 0x2182020c089001e 0x92030c007059e 0x2d141de80610202 0x19e4007800d0a06) (w 0x1022012c0410cbe 0x940e68001013a 0x3c02081550c96 0x140c19c896a804b))) (q (q (w 0xfdc21d40a1865e 0xa9401a826f0142 0x1040aa800d004a 0x11ec0cf89e4804b) (w 0x2a540478d2f0152 0x1040aa800d1126 0x3f401740a18cf2 0x940508503001e)) (q (w 0x15c0e6402f8082 0xa92017c025005e 0x554012802f005a 0x1c0b08682804b) (w 0xcbc17c873b0cbe 0x3403788ab1146 0x940aa888f001e 0x17c13d8272805f)))))) (q (q (q (q (q (w 0x6742748b9f05de 0xbc062885d039a 0x94455865f111e 0x3c006815500de) (w 0x228c082888e805f 0xcbc45082830472 0x55403780251156 0x9ba012c00f001a)) (q (w 0x9401782a5005a 0x43424a402582aa 0x94007864b01de 0x1ac14286a6805b) (w 0x22fc111805f0472 0xa0c24780071136 0x94197898501ca 0xf9451c402f801a))) (q (q (w 0x275417882e319b6 0x17a020c007004e 0x170c02082230066 0x14c003823900d6) (w 0x3304072848f0506 0x9419789850076 0x3245ff805a8067 0xa1424a808b002a)) (q (w 0x224c11182e313aa 0x330407f802f0066 0xb4325832f01ca 0x94247800d00a6) (w 0xe9c4b84015801e 0x275424a80190052 0x5405a810d05c6 0x9404480130c96)))) (q (q (q (w 0xfb444e4015801e 0x123c00a82f901be 0x3c01680250026 0x2be427d8768802b) (w 0x35406488790086 0x192c4ea84950032 0x21ac141838910c6 0x21a4006801310c2)) (q (w 0x9400a82e3021a 0xaa407a4029801e 0x10744f28dbb021a 0x21ac01484d10cbe) (w 0x5442d886110c6 0x4c24780070c96 0xb4007800d004a 0x1b3c26e839a802b))) (q (q (w 0x9e1418891004e 0x9424781051135 0xa408280268053 0xcbc66083890076) (w 0x54011802d0506 0x8e012848f00a6 0x8c42f801b10d1 0x362011c025002a)) (q (w 0x3c01180b50036 0x37a011c025002a 0x1e2013c025091e 0xa6401810d0a36) (w 0x8c00a802710be 0xc9c02a4027804a 0x354111810d0a36 0x227406680d90efa))))) (w 0xb400a8023004e 0x3c0128013091e 0x2b 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123703179010133),(1,17114497145),(2,262469584605138265085242023954),(3,67),(4,66527433515093),(5,8322211925),(6,15502581800),(7,983093),(8,990911778613796905),(9,2089081),(10,105560096022568),(11,9150584964142362296440),(12,14631420108),(13,16980386007),(14,426024),(15,2040033),(16,12952444968),(18,14361731112),(20,1843415),(21,139102651007180),(26,126458199507046),(27,17114833111),(28,611610389675613401105065730182),(30,311992928795593607100148056102),(31,1040401339219894294),(34,6051022999119355945012),(35,53332421566486),(36,1144053407936053374),(39,981899079788404872),(40,68725651185709),(41,8523702337),(44,67103315660587294345666601),(46,117660092907572),(47,414378450422841397),(48,8486367034862226686005),(49,9798992004),(50,9335016339795132284992),(51,68723033874473),(54,16912449588),(56,118207567528082),(57,117656066457686),(58,16978968616),(61,16980434981),(62,12013690932),(63,9298167925025503092800),(65,139103322161238),(66,9298167936027263213632),(68,1122344),(69,1035947774888738918),(71,9298194957618987671645),(72,9372081013107238641757),(73,16510542028),(74,12483674284),(76,12685000756),(77,309517049491786097645614063637),(78,38388006891176302305878069),(82,139100905914420),(86,16980435140),(89,117653516058676),(90,138546921832569),(92,140199410892852),(93,17114325164),(94,1008876143908839511),(95,16980123825),(96,12483698833),(97,1581108),(98,123709420126272),(99,9445877006501433303225),(101,118210855846020),(102,105561572974656),(103,9445669784289161371740),(104,1144040762947051561),(107,1040445877025013896),(108,123153759019104),(109,14430101544),(110,2576128491365057409117308382945303),(111,572025877924683829),(113,10000425012),(114,69823350874157),(115,116556689252436),(117,4686035990859095646229),(118,1220660),(120,963852242866847796),(121,140752589529199),(123,14362312811),(124,572010484829167681),(125,1139528367697019001),(130,2150190459630211214250159932555304),(131,1237124),(137,38388006895678800341073940),(140,11611021448),(148,572017632728326185),(157,563003285439995957),(158,122060489080982),(160,2535563671553217339956758638018564),(162,15503564852),(170,213),(175,97868145918004),(180,797227852612673577),(182,13960265768),(193,9372085527150213128245),(194,11073388584),(199,11074052148),(200,774709854475821097),(211,15101255826),(214,95668719894569),(216,1116998273119723561),(229,7896161332229927927872),(230,15034138720),(232,4685941425714160476201),(233,563003285440045109),(249,50583239565331),(254,1153060605781328048),(259,563017027993190445),(266,8781663611061588770958),(267,1117016417612955768),(269,172883549220882921580418994885590857908265),(271,9003029029247045247017),(274,74357940935334443680751763),(276,1819512527936544812),(284,69825900986415),(286,9371945894126724235406),(287,53332153114692),(291,1679496),(294,38085074315868360040349718),(302,141302344679488),(304,309517049565537041295142453266),(306,572025878663061551),(308,47834259382294),(311,1139528367697559616),(323,1013430322749137040),(328,309517048311104395588531273732),(329,1040401339421220926),(335,563000536660877332),(338,138552828133500),(340,1116998270770913301),(345,53332153114644),(353,1148554259388268664),(358,16711622708),(360,1148548762098712766),(368,141304223744096),(369,1761487),(370,15503990999),(373,16376455373),(389,1098981124422664244),(390,139100906020916),(393,16711868468),(399,1139508573870653492),(419,103363959160884),(429,56629010014249),(434,544994385696464934),(435,16980492513),(440,2576175536713696800435846708215861),(443,4685860351023786663972),(450,2007092),(469,490934144717930540),(470,10067542151),(471,6308945939),(476,114360954527880),(477,12885590080),(478,563017030140936269),(487,15101288641),(493,14429610036),(494,69827377619015),(502,563003285440004149),(515,140752589643984),(516,9150598488138068787264),(523,135255434215631),(526,69827377405997),(529,9371959417022582866041),(532,572025876515299369),(534,68010121097625910757654649),(542,69822545518633),(549,139103656788055),(551,16980222097),(560,118207835955252),(563,47832111587335),(566,7748326147773932134452),(577,2535563675179994834833291270717448),(579,16980385844),(580,15167692852),(586,1116998270771691573),(590,16712122420),(592,122060220711062),(599,4095636594410358423596),(601,16980435108),(602,309517048606306346713332465668),(603,15168020532),(607,5213203264276220065956782671282351),(624,8043748802220321210432),(632,123709890871443),(676,139103657705574),(699,1139544861982810300),(700,563003285440143392),(711,15101296847),(740,572010483352412177),(744,1382790499314140938769099379110151792411951110),(809,1679524),(838,134155586420869),(839,1228933),(852,69827377725500),(858,131401304367238),(863,16980385968),(882,1787965337157812228),(913,15503843494),(926,1769972931565568044),(928,1783483730447679532),(934,68726725247027),(956,262463237744544753136515039236),(963,140754468438203),(973,15101313217),(1005,15101255815),(1010,1013431426019229760),(1016,572013781887393833),(1021,140754468741335),(1022,2150192940647449737105190322315308),(1038,14429913224),(1045,15503990919),(1057,134155922341997),(1079,1843333),(1106,16980394148),(1124,342311506039324676),(1133,69827377741886),(1137,69825297276990),(1145,8254898198),(1149,140754468790465),(1175,127008023134358),(1190,3557064724),(1208,13758939272),(1215,67625804152854),(1225,9371513496330056687701),(1226,10134519894),(1230,10067542161),(1233,1121512867863625780),(1237,69823350849574),(1241,4026966052),(1245,16376414413),(1254,572010484829143110),(1258,16980336855),(1260,4161183782),(1266,69827377856604),(1267,69823350874150),(1301,3557081110),(1309,122604069830694),(1319,68725181653069),(1326,3210030734989714432004),(1336,91817744515134),(1341,69827377872990),(1343,140752589553869),(1347,16711950520),(1373,69827377872958),(1401,468396903785209861),(1404,14899929223),(1417,1824013929413140486),(1464,981902380337037398),(1475,136354073288824),(1476,113809185407112),(1478,4094124070),(1480,1144032512986611838),(1485,1004420928095387712),(1487,563017030140862524),(1496,468430989316923428),(1515,17181712591),(1626,572025878663061569),(1642,134156258173124),(1645,981901280825409620),(1669,47834259144711),(1676,572025879535558743),(1686,16980582615),(1721,572025878663061566),(1733,68723436593172),(1744,46732801286149),(1760,8523595835),(1780,37480611406061045989883948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573448 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2754171824719b5 0x14c08240239136 0x2240aa80230472 0x94247832f0506) (w 0x38406589708047 0xb8c34784950116 0x22fc08689d50112 0x94006864b0046)) (q (w 0x91c0154023801e 0x21a401280db0112 0x159455d40238046 0x192c24a4027865e) (w 0x9c030402b801e 0x8c00a800d13ce 0x5b401c84a2801b 0xa7c08682a8802b))) (q (q (w 0x9e007864b09a2 0x115428887e50a89 0x91c270802710be 0x3404480db0776) (w 0x2d2006c0250046 0x3c01281d313aa 0x14445c880148047 0x21bc0d387db08aa)) (q (w 0x64237802301b2 0x22444e824701b6 0x4c00680cd02aa 0x36010800f004a) (w 0x3c32581b11039 0x3840154015801a 0x20403b80630212 0x18444dd4015802a)))) (q (q (q (w 0x19240868093125e 0xd7c06340218aa6 0x4cc1da8153103a 0x2be42508063043e) (w 0x182c30b85250d1a 0x3406880930032 0x54086800f0026 0x2532009c02105c6)) (q (w 0xebc00289b30ba2 0x3dc23385031b82 0x3421e82830026 0x560758d8a800b) (w 0x11c24d83dd06e1 0x9843728af30572 0x2f400a83af0e82 0x1c21e8d730a06))) (q (q (w 0xa0c233853300ce 0x1ec2a44015801a 0x12400687f106ee 0x4c447800f0006) (w 0xd6c19381fc8047 0x1b4405f88fb006a 0xa94006802304de 0x2732011c1550026)) (q (w 0x1a9447184af082a 0x3943f8832f1b82 0x8c00480050a06 0x341528049087a) (w 0x4c0aa81cd0006 0xa640894005801e 0x504515804d0906 0x10f435481f30ef2))))) (q (q (q (q (w 0x22ac268813b1b42 0xc00388a3111e 0x5540e6800500ce 0x96007800d0026) (w 0x9400480151139 0x55400181cd000a 0x1ca002c00f0026 0x1fc42a481830026)) (q (w 0x14cc00682a500ca 0x55400180050846 0x31200ac013001e 0xc002842301be) (w 0x54009800f02aa 0x10b40798a7a804b 0xf3c3cd8bd709f6 0x4c00780030846))) (q (q (w 0x2404e84090db6 0x540018423004a 0x55400980050a66 0x10b2002c00f0c96) (w 0xf3c22a8bd714fe 0x5636d8013001e 0x37a2012c5150859 0xe3c0c880dd0402)) (q (w 0x12cc6e0803f065e 0x8c2818293015a 0x163401a80f7087a 0xa9407d800d000a) (w 0x8e007801302aa 0x21bc25981690d7d 0xa9401a8023039a 0x3c002858d0026)))) (q (q (q (w 0x502011c155001a 0x10746d0826508ce 0x230445c808f0506 0x142c688931142) (w 0x554001800d0cf2 0x17d2013c013001e 0x94400c86b5084e 0x70409e8157014e)) (q (w 0x3fc02684fb02b6 0x1c7c1f283bd0af2 0x16a41d582910096 0x1cf4193809b0532) (w 0xa7c4f281f30282 0x197c20e843d00be 0xfb46d084d10276 0x228c44788ab03a6))) (q (q (w 0x3c0aa8003001a 0x4bc008402b8026 0xbbc4f284c70286 0x3741d5840b01aa) (w 0xfc1de84af04c2 0x140c68c83af1b82 0x2f432f841d087a 0x3429980050b1a)) (q (w 0x8c0158027001e 0x6421380d6800b 0x1a427d813d02ae 0x293c19381c10a72) (w 0x3fc4ec803d07ca 0x12d41c088c90532 0x7cc1418467049a 0x368411f82b300a2)))))) (q (q (q (q (q (w 0x24446581d307da 0x9c0158005113a 0x3c0aa8003001a 0x1022002c0230cf2) (w 0x7342118429002a 0x4c3258023000a 0x3c0aa8003001a 0x3627d8058800b)) (q (w 0x1e1a007c00500e9 0x72008c005061a 0x1144f24013800a 0xcbc00688da802b) (w 0x8e2c68bb0801b 0xcbc0cd8a3b00b1 0x194c30b8092804f 0xf6c038402b914a))) (q (q (w 0xb6002810d01da 0x1b7426880cf1575 0xbe002853300da 0xd427d8a710e45) (w 0x5cc4ca8023047a 0x27c1858251011a 0x2dc404a804f1712 0x3b422781190aee)) (q (w 0x55400188ab070a 0xee405285ad0cf2 0xbc002808708b2 0x17243ef832f08b2) (w 0xd2400980031156 0xb44538155111e 0x21400a8b9e8047 0x197c299815510b6)))) (q (q (q (w 0x30c0664015800a 0x2e343fe402f800a 0x5410881730386 0x2e7c2c6819b13ca) (w 0x216c4318861010a 0x55429980c30042 0xbc03680050cbe 0x4cc230402f800a)) (q (w 0x645cd8af900c6 0x63c0e28069048e 0x66c171802b02e6 0x30c01088610b1a) (w 0xae009802f000a 0x8c01580050165 0xbe06188668057 0x8e00280230056))) (q (q (w 0x744015c2930895 0x16340154033865e 0x32d4152832f0066 0x8a2015c155091e) (w 0x342c47982691626 0x1d3452e897f05f6 0x16a4018867f0d0a 0xe044608cd50566)) (q (w 0x117c004847b0b1a 0x2274465899300da 0xe14009802b01f6 0x554001848f000e) (w 0x57a003c0050046 0x2600284b70c4a 0x2ec1688489002d 0x56429d4017800a))))) (q (q (q (q (w 0x16bc2fa80c10fce 0x13ec29382c3170e 0x2e40fb85d5002e 0x2c26880ed0012) (w 0x234400281551132 0x8c0aa889901f2 0x61400a4007800e 0xc435848f04de)) (q (w 0x554061885b0016 0xe044214015800a 0x163423d89e510c2 0x21ac0e58385002a) (w 0x1fc005845f0006 0x30c137853310b6 0x8c0028155091e 0x14003802f000e))) (q (q (w 0x3b4083811c800f 0x185c2448005059a 0x1e0028007093a 0xc4a00ac0ff0581) (w 0x344474017800a 0x74036858d03a2 0x30c42d80e7090e 0x1c448800502aa)) (q (w 0x268c543400d82aa 0x9200ec00502aa 0x115417585450b1e 0x554448838505ca) (w 0x5540038893000a 0x8542a085f88047 0x1c8c0d682450476 0x173c223882b0746)))) (q (q (q (w 0x8c27684df0032 0x55444980071122 0x7444c800d0026 0x3600381551122) (w 0x38a00ec005068d 0x1403e4023800a 0xae0028384804b 0x11b2017c0050131)) (q (w 0x1418f4031800a 0xd6002806c8067 0x51201cc00501e1 0x14076403b800a) (w 0xfe002805c807b 0xd2002c0050185 0x9c459400f801e 0x8c0198094804f))) (q (q (w 0x9a011c241004a 0x2c0398d2d0036 0x3c01a8007001a 0xd9c01181a6801f) (w 0x9743fd40238d7e 0x14039800f10be 0x340058035000e 0xdc01188b6801f)) (q (w 0xb84008800b00e6 0x3c0068035000e 0x22cc01380d8801f 0x734002885f002e) (w 0x86a008c013000e 0x17142e189ab040e 0x102432f832f0252 0xc1b280010846))))))) (q (q (q (w 0xba00bc19b0c96 0x6400e81510146 0x188c4dd8097042e 0x94143812b01a6) (w 0x241d6899d00c6 0x41c00f802b007a 0x1400b800990de 0x4c008802902aa)) (q (w 0x732007c00d001e 0x3c00388ad0042 0x20c00d8034800f 0xc2005c0350016) (w 0x642398131132a 0x401c81930e46 0x46a008c82b00c6 0xc2009c32f002a))) (q (q (w 0x186400981150256 0x1420480030846 0x20ac03180390c96 0x101c25f85448007) (w 0x64278809508e6 0x5540018417044a 0xec2a9803f0cf2 0x9422a802b05d6)) (q (w 0x44415886f00c6 0x2c01582eb10de 0x34000802d1142 0x1a000c00f000e) (w 0x10012 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h64 h76 h78 h79 h91 h100 h108 h114 h116 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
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
  have u130 := (R Z3330 u207 207)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2573448 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3995,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1076,(R u101 Z1937 101),(R u57 Z2925 57)⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z4094,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1235,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u27 Z528 27),(R Z1524 u14 14),Z2387,Z3412⟩,⟨(R u114 Z922 114),Z1712,(R Z2641 u116 116),Z3665⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4015,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1110 85),(R u101 Z1985 101),(R u121 Z2941 121)⟩,⟨⟨(R u79 Z343 79),Z4126,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2218 u108 108),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R u76 Z616 76) u80 80) u108 108),(R u78 Z1545 78),(R u79 Z2418 79),Z3471⟩,⟨(R u27 Z956 27),(R u100 Z1796 100),(R u101 (R u85 Z2736 85) 101),Z3757⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4036,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1159 85),(R u100 Z2042 100),(R u121 Z3027 121)⟩,⟨⟨(R u1 Z414 1),Z4153,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u101 Z2317 101),(R u120 Z3295 120)⟩,⟨(R (R u78 Z719 78) u80 80),(R u79 Z1589 79),Z2464,Z3521⟩,⟨(R (R Z1010 u28 28) u148 148),(R (R (R u100 Z1868 100) u108 108) u116 116),Z2806,Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4072,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1205 u56 56),(R u57 Z2070 57),(R u57 Z3111 57)⟩,⟨(R u78 (R u76 Z486 76) 78),(R Z1470 u157 157),(R u78 Z2362 78),Z3318⟩,⟨Z830,Z1641,Z2594,Z3612⟩,⟨(R Z1039 u116 116),(R u101 Z1901 101),Z2858,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3999,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1081 21),Z1957,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4100,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u57 (R u27 Z1248 27) 57),(R Z2167 u108 108),Z3205⟩,⟨(R u76 Z542 76),Z1530,Z2399,Z3420⟩,⟨Z926,(R u100 Z1751 100),(R Z2645 u116 116),Z3689⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4020,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1130 21),(R u101 Z1995 101),(R u121 Z2945 121)⟩,⟨⟨(R Z375 u136 136),Z4131,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1336,Z2222,Z3240⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u27 Z1554 27),Z2425,Z3489⟩,⟨Z972,(R u100 Z1801 100),Z2753,Z3773⟩⟩,⟨⟨⟨Z87,Z4041,Z87,Z87⟩,(R u85 Z1169 85),(R u120 Z2047 120),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z437 65),Z4159,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u76 Z1434 76),Z2330,(R u120 Z3299 120)⟩,⟨(R u79 Z763 79),Z1606,(R Z2485 u80 80),Z3545⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1875 37),(R Z2829 u56 56),Z3866⟩⟩,⟨⟨⟨Z141,Z4077,Z141,Z141⟩,Z1216,(R u121 Z2093 121),Z3129⟩,⟨(R u78 Z492 78),(R u85 Z1490 85),(R u78 Z2368 78),Z3323⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1656 u80 80),Z2606,Z3635⟩,⟨(R u21 Z1046 21),(R u37 Z1907 37),(R u120 Z2893 120),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4005,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1085 21),(R u37 Z1961 37),(R u121 Z2933 121)⟩,⟨⟨(R u78 Z288 78),Z4115,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u121 Z1280 121),Z2183,Z3209⟩,⟨(R u79 Z551 79),Z1537,Z2409,Z3428⟩,⟨Z930,(R u114 Z1755 114),(R (R (R Z2670 u36 36) u50 50) u56 56),Z3745⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4025,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1141 21),(R u101 Z1999 101),(R u121 Z2976 121)⟩,⟨⟨Z395,Z4136,Z395,Z395⟩,Z1340,(R u37 Z2287 37),Z3260⟩,⟨(R u78 Z651 78),Z1562,Z2429,Z3496⟩,⟨Z989,Z1817,(R u120 (R u114 Z2792 114) 120),Z3800⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4047,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1182,(R u120 Z2051 120),(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R u65 Z450 65),Z4166,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u76 Z1439 76),Z2341,(R u120 Z3305 120)⟩,⟨(R (R u79 Z772 79) u80 80),Z1620,(R Z2511 u50 50),Z3601⟩,⟨Z1021,(R u37 (R Z1888 u5 5) 37),(R u120 Z2839 120),Z3871⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4083,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u120 Z1221 120),(R u121 Z2106 121),(R u121 Z3143 121)⟩,⟨(R u76 Z499 76),Z1501,Z2372,Z3328⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1666 1) 37),(R (R Z2615 u59 59) u179 179),Z3642⟩,⟨(R u85 Z1060 85),(R u37 Z1912 37),(R u120 (R Z2906 u116 116) 120),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4011,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1106 85),(R u37 Z1972 37),(R u121 Z2937 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4121,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1305,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3226⟩,⟨(R (R u76 Z612 76) u80 80),Z1541,Z2414,Z3447⟩,⟨(R u27 Z944 27),Z1782,(R u37 (R u21 Z2710 21) 37),Z3753⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4031,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1154 u151 151),Z2020,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R Z404 u80 80),Z4148,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u27 Z1358 27),(R u101 Z2307 101),Z3291⟩,⟨(R u78 Z703 78),(R u79 Z1582 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3505⟩,⟨Z995,(R u100 Z1857 100),(R u114 Z2796 114),Z3817⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4066,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1193,(R u120 (R u100 Z2056 100) 120),(R (R Z3103 u108 108) u116 116)⟩,⟨Z479,(R u21 Z1452 21),(R Z2353 u14 14),Z3309⟩,⟨Z797,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R u114 Z2590 114) u116 116),Z3608⟩,⟨Z1029,(R u101 Z1894 101),Z2849,Z3901⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4090,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1225,Z2135,Z3158⟩,⟨(R u78 Z503 78),Z1513,Z2376,Z3372⟩,⟨Z900,(R u101 (R u65 Z1692 65) 101),(R (R Z2620 u59 59) u179 179),Z3649⟩,⟨(R u85 Z1068 85),(R u101 Z1932 101),(R u120 (R Z2910 u116 116) 120),Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3996,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1077 21),(R u101 Z1938 101),(R u57 Z2926 57)⟩,⟨⟨(R u100 Z183 100),Z4097,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u57 (R u27 Z1239 27) 57),(R Z2164 u108 108),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u27 Z532 27),(R Z1525 u14 14),Z2388,Z3415⟩,⟨Z923,(R (R Z1735 u36 36) u50 50),(R Z2642 u116 116),Z3666⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4016,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1111 85),(R u101 Z1986 101),(R u121 Z2942 121)⟩,⟨⟨(R u79 Z346 79),Z4127,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1325,(R Z2219 u108 108),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R u78 Z1546 78),Z2420,Z3472⟩,⟨Z959,(R u100 Z1797 100),(R u101 (R u85 Z2742 85) 101),Z3765⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4037,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1166 85),(R u120 (R u100 Z2043 100) 120),(R u121 Z3028 121)⟩,⟨⟨(R u1 Z420 1),Z4156,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1431,(R u101 Z2320 101),Z3296⟩,⟨(R (R u78 Z720 78) u80 80),(R u79 Z1595 79),(R Z2482 u108 108),Z3522⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R (R u100 Z1869 100) u108 108) u116 116),Z2823,Z3824⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4073,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1206 u56 56),(R u57 Z2074 57),(R u57 Z3112 57)⟩,⟨(R u76 Z488 76),(R u85 Z1475 85),(R u78 Z2365 78),Z3319⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1653 u80 80),Z2600,Z3613⟩,⟨(R Z1040 u116 116),(R u101 (R Z1904 u69 69) 101),(R u120 Z2887 120),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4000,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1082 21),Z1958,(R u121 Z2930 121)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4101,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u57 (R u27 Z1251 27) 57),Z2168,Z3206⟩,⟨(R u79 (R u76 Z543 76) 79),(R u78 Z1532 78),(R Z2404 u15 15),Z3424⟩,⟨(R u114 Z927 114),(R u114 (R u100 Z1752 100) 114),Z2646,Z3694⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4021,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1131 21),(R u101 Z1996 101),(R u121 Z2973 121)⟩,⟨⟨(R Z376 u136 136),Z4132,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1337,Z2276,Z3247⟩,⟨(R u79 (R u78 Z645 78) 79),Z1557,(R u79 Z2426 79),Z3491⟩,⟨Z981,Z1808,(R (R Z2776 u50 50) u56 56),Z3774⟩⟩,⟨⟨⟨Z88,Z4043,Z88,Z88⟩,(R u85 Z1170 85),(R u100 Z2048 100),Z3052⟩,⟨⟨(R u65 Z443 65),Z4160,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1435,Z2332,Z3300⟩,⟨(R u79 Z764 79),Z1608,(R (R Z2486 u80 80) u108 108),Z3546⟩,⟨Z1016,(R u37 Z1876 37),(R Z2830 u56 56),Z3867⟩⟩,⟨⟨⟨Z153,Z4078,Z153,Z153⟩,(R u120 Z1217 120),(R u121 Z2096 121),(R u121 Z3132 121)⟩,⟨(R u78 (R u76 Z496 76) 78),(R u85 Z1493 85),Z2369,Z3325⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1657 u80 80),Z2607,Z3637⟩,⟨(R u21 Z1049 21),(R u37 Z1908 37),(R u120 Z2899 120),Z3917⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4006,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1103 85),(R u37 Z1969 37),(R u121 Z2934 121)⟩,⟨⟨(R u78 Z291 78),Z4117,(R u78 Z291 78),(R u78 Z291 78)⟩,(R Z1282 u91 91),Z2188,Z3210⟩,⟨(R u79 Z556 79),(R u78 Z1538 78),Z2411,Z3430⟩,⟨Z936,(R u114 Z1757 114),(R (R Z2672 u36 36) u56 56),Z3746⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4027,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1142 21),(R u101 Z2000 101),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R Z400 u80 80),Z4138,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u27 Z1352 27),(R u37 Z2290 37),Z3261⟩,⟨(R u79 Z657 79),(R u27 Z1566 27),Z2435,Z3500⟩,⟨Z990,(R u100 Z1845 100),(R u120 Z2793 120),Z3810⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4048,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1187,(R u120 Z2053 120),(R Z3100 u116 116)⟩,⟨⟨Z455,Z4167,Z455,Z455⟩,(R u76 Z1440 76),Z2343,Z3306⟩,⟨(R (R u79 Z773 79) u80 80),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 (R u114 Z2516 114) 121),Z3602⟩,⟨Z1023,(R u101 Z1889 101),(R u120 Z2840 120),Z3872⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4084,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1222,(R u121 Z2109 121),(R u121 Z3144 121)⟩,⟨(R u76 Z500 76),Z1504,(R u78 Z2373 78),Z3351⟩,⟨Z883,(R u37 (R u1 Z1672 1) 37),(R (R Z2616 u59 59) u179 179),Z3644⟩,⟨(R u85 Z1061 85),(R u37 Z1913 37),(R u120 (R Z2907 u116 116) 120),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4012,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1107 85),(R u37 Z1973 37),(R u121 Z2938 121)⟩,⟨⟨(R u79 Z331 79),Z4122,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3227⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R u78 Z1542 78),(R u79 Z2415 79),Z3449⟩,⟨(R u27 Z945 27),Z1785,(R u37 (R u21 Z2716 21) 37),Z3754⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4032,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1156 85),Z2026,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R Z405 u80 80),Z4149,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u101 Z2310 101),(R u120 Z3292 120)⟩,⟨(R u78 Z704 78),Z1583,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3506⟩,⟨Z996,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u114 Z2797 114),Z3820⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4068,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1194,(R u120 Z2057 120),(R (R Z3104 u108 108) u116 116)⟩,⟨(R (R Z480 u12 12) u14 14),(R u21 Z1456 21),Z2356,(R u120 Z3310 120)⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),Z1634,(R (R u114 Z2591 114) u116 116),Z3609⟩,⟨Z1036,(R u101 Z1895 101),Z2850,Z3904⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4091,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u120 Z1226 120),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3166⟩,⟨(R u78 Z504 78),Z1515,Z2382,Z3375⟩,⟨(R Z906 u50 50),(R u101 (R u65 Z1698 65) 101),Z2632,Z3651⟩,⟨(R u85 Z1069 85),(R u101 Z1933 101),(R u120 (R Z2911 u116 116) 120),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3997,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1078 21),(R u101 Z1939 101),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z184 76),Z4098,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u57 Z1242 57),(R Z2165 u108 108),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z534 u12 12) u15 15),Z1527,Z2390,Z3417⟩,⟨(R u114 Z924 114),(R u100 Z1749 100),(R Z2643 u116 116),Z3668⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4017,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1112 85),(R u101 Z1987 101),(R u121 Z2943 121)⟩,⟨⟨(R Z349 u69 69),Z4128,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1331,(R Z2220 u108 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1548,(R u79 Z2421 79),Z3473⟩,⟨Z968,(R u100 Z1799 100),(R u101 (R u85 Z2745 85) 101),Z3767⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4039,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1167 85),(R u100 Z2044 100),(R u121 Z3036 121)⟩,⟨⟨(R Z429 u137 137),Z4157,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u76 Z1432 76),Z2325,Z3297⟩,⟨(R (R u78 Z721 78) u80 80),(R u79 Z1599 79),(R (R Z2483 u80 80) u108 108),Z3524⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R (R u100 Z1870 100) u108 108) u116 116),Z2824,Z3825⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4074,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1213,(R u57 Z2076 57),(R u57 Z3117 57)⟩,⟨(R u76 Z489 76),(R u85 Z1481 85),Z2366,Z3321⟩,⟨(R u21 (R u1 Z842 1) 21),Z1654,Z2601,Z3632⟩,⟨(R Z1041 u116 116),Z1905,(R u120 Z2888 120),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4003,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1083 21),(R u37 Z1959 37),(R u121 Z2931 121)⟩,⟨⟨(R u78 Z284 78),Z4102,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u121 Z1268 121),(R Z2169 u108 108),Z3207⟩,⟨(R u79 (R u76 Z545 76) 79),Z1533,(R Z2406 u15 15),Z3425⟩,⟨(R u114 Z928 114),(R u100 Z1753 100),Z2656,Z3696⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4023,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1133 21),(R u101 Z1997 101),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R Z377 u136 136),Z4134,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1338,(R u37 Z2278 37),Z3258⟩,⟨(R u79 (R u78 Z647 78) 79),(R u27 Z1558 27),(R u79 Z2427 79),Z3493⟩,⟨(R Z983 u91 91),Z1809,(R u120 (R u114 Z2790 114) 120),Z3793⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4044,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1171 85),(R u120 (R u100 Z2049 100) 120),Z3085⟩,⟨⟨(R u65 Z446 65),Z4161,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u76 Z1436 76),Z2335,(R u120 Z3301 120)⟩,⟨(R u79 Z765 79),Z1609,(R (R Z2487 u80 80) u108 108),Z3547⟩,⟨Z1017,(R u37 Z1879 37),(R u120 Z2837 120),Z3868⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4081,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u120 Z1218 120),(R u121 Z2100 121),(R u121 Z3137 121)⟩,⟨(R u78 (R u76 Z497 76) 78),Z1496,(R u78 Z2370 78),Z3326⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1658 u80 80),Z2610,Z3639⟩,⟨(R u21 Z1053 21),(R u37 Z1910 37),(R u120 Z2900 120),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4007,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1104 85),(R u37 Z1970 37),(R u121 Z2935 121)⟩,⟨⟨(R u78 Z293 78),Z4118,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1288,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3211⟩,⟨(R u76 Z599 76),Z1539,(R u79 Z2412 79),Z3441⟩,⟨(R u27 Z941 27),(R u114 Z1758 114),(R (R (R Z2673 u36 36) u50 50) u56 56),Z3749⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4028,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1143 21),Z2009,(R u121 Z2978 121)⟩,⟨⟨(R Z401 u80 80),Z4139,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u27 Z1353 27),(R Z2299 u173 173),Z3262⟩,⟨(R u79 Z660 79),(R u27 Z1571 27),Z2439,Z3501⟩,⟨Z992,(R u100 Z1848 100),(R u120 Z2794 120),Z3813⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4049,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1188,(R u120 (R u100 Z2054 100) 120),(R Z3101 u108 108)⟩,⟨Z459,(R Z1442 u91 91),Z2346,(R u120 Z3307 120)⟩,⟨(R (R u79 Z774 79) u80 80),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R u114 Z2588 114) u116 116),Z3603⟩,⟨Z1026,(R u101 Z1890 101),(R u120 Z2841 120),Z3898⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4085,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u120 Z1223 120),Z2112,(R u121 Z3150 121)⟩,⟨(R u76 Z501 76),Z1507,(R u78 Z2374 78),Z3352⟩,⟨Z894,(R u37 (R u1 Z1677 1) 37),(R (R Z2618 u59 59) u179 179),Z3645⟩,⟨(R u85 Z1064 85),(R u37 Z1914 37),(R u120 (R Z2908 u116 116) 120),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4013,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1108 85),(R u37 Z1974 37),(R u121 Z2939 121)⟩,⟨⟨(R u79 Z334 79),Z4123,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2207,Z3231⟩,⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R u78 Z1543 78),Z2416,Z3469⟩,⟨Z946,(R Z1787 u36 36),(R u37 (R u21 Z2719 21) 37),Z3755⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4033,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1157 85),(R (R Z2032 u36 36) u56 56),(R u121 Z2982 121)⟩,⟨⟨(R u1 Z408 1),Z4151,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u101 Z2311 101),Z3293⟩,⟨(R u78 Z705 78),(R u79 Z1587 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3517⟩,⟨Z1001,(R (R u100 Z1866 100) u108 108),(R u114 Z2798 114),Z3821⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4069,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1196,Z2064,Z3105⟩,⟨(R (R Z481 u12 12) u14 14),(R u21 Z1461 21),Z2358,Z3313⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),Z1637,(R u114 Z2592 114),Z3610⟩,⟨(R Z1037 u116 116),(R u101 Z1896 101),Z2851,Z3907⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4092,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u120 Z1227 120),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3168⟩,⟨Z505,Z1518,Z2383,Z3384⟩,⟨(R Z908 u50 50),(R u101 (R u65 Z1703 65) 101),Z2636,Z3661⟩,⟨(R u85 Z1073 85),(R u101 Z1934 101),(R u57 Z2923 57),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3998,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1080 21),(R u101 Z1940 101),(R u57 Z2928 57)⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z4099,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u57 Z1245 57),(R Z2166 u108 108),Z3198⟩,⟨(R u79 (R u76 Z539 76) 79),(R u78 Z1529 78),Z2394,Z3418⟩,⟨(R u114 Z925 114),(R u114 (R u100 Z1750 100) 114),(R Z2644 u116 116),Z3670⟩⟩,⟨⟨⟨Z35,Z4019,Z35,Z35⟩,Z1129,(R u101 Z1988 101),(R u121 Z2944 121)⟩,⟨⟨Z353,Z4130,Z353,Z353⟩,Z1335,(R Z2221 u108 108),(R (R Z3237 u59 59) u191 191)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1553,(R u79 Z2424 79),Z3488⟩,⟨Z969,(R u100 Z1800 100),(R u101 (R u85 Z2746 85) 101),Z3769⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4040,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1168 85),(R u120 Z2045 120),(R u121 Z3037 121)⟩,⟨⟨(R u65 Z434 65),Z4158,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1433,Z2329,(R u120 Z3298 120)⟩,⟨(R (R u78 Z723 78) u80 80),(R Z1601 u91 91),(R (R Z2484 u80 80) u108 108),Z3525⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1873 37),(R Z2827 u56 56),Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4076,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1215 120),(R u57 Z2080 57),(R u57 Z3118 57)⟩,⟨(R u78 Z491 78),(R u85 Z1487 85),Z2367,Z3322⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1655 u80 80),Z2604,Z3633⟩,⟨(R u21 Z1044 21),(R u37 Z1906 37),(R u120 Z2889 120),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4004,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1084 21),(R u37 Z1960 37),(R u121 Z2932 121)⟩,⟨⟨(R u78 Z287 78),Z4114,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u121 Z1271 121),Z2170,Z3208⟩,⟨(R u76 Z547 76),(R u78 Z1536 78),(R Z2408 u15 15),Z3427⟩,⟨(R u114 Z929 114),(R u114 (R u100 Z1754 100) 114),(R (R (R Z2668 u36 36) u50 50) u56 56),Z3742⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4024,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1140 21),(R u101 Z1998 101),(R u121 Z2975 121)⟩,⟨⟨Z386,Z4135,Z386,Z386⟩,Z1339,(R u37 Z2284 37),Z3259⟩,⟨(R u79 (R u78 Z648 78) 79),(R u27 Z1560 27),(R u79 Z2428 79),Z3495⟩,⟨(R Z988 u91 91),Z1811,(R u120 (R u114 Z2791 114) 120),Z3794⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4045,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1180,(R u100 Z2050 100),Z3091⟩,⟨⟨(R u65 Z449 65),Z4165,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u76 Z1437 76),Z2340,(R u120 Z3304 120)⟩,⟨(R (R u79 Z771 79) u80 80),Z1614,Z2488,Z3598⟩,⟨Z1020,(R u37 Z1885 37),(R u120 Z2838 120),Z3870⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4082,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,Z1219,(R u121 Z2102 121),(R u121 Z3138 121)⟩,⟨(R u78 (R u76 Z498 76) 78),Z1500,(R u78 Z2371 78),Z3327⟩,⟨(R u85 (R u65 Z873 65) 85),Z1659,Z2613,Z3641⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),(R u120 Z2905 120),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4008,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1105 85),(R u37 Z1971 37),(R u121 Z2936 121)⟩,⟨⟨(R Z296 u69 69),Z4119,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1296,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3225⟩,⟨(R u76 Z605 76),(R u78 Z1540 78),Z2413,Z3446⟩,⟨Z943,Z1765,Z2700,Z3752⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4029,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1144 21),Z2011,(R u121 Z2979 121)⟩,⟨⟨(R Z403 u80 80),Z4140,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u27 Z1355 27),(R u101 Z2304 101),Z3263⟩,⟨(R u78 Z702 78),(R Z1577 u15 15),Z2444,Z3503⟩,⟨Z993,(R u100 Z1851 100),(R u120 Z2795 120),Z3816⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4065,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1190,(R u100 Z2055 100),(R (R Z3102 u108 108) u116 116)⟩,⟨Z469,(R u21 Z1449 21),(R Z2351 u14 14),(R u120 Z3308 120)⟩,⟨(R (R u79 Z775 79) u80 80),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R u114 Z2589 114) u116 116),Z3606⟩,⟨Z1027,(R u101 Z1892 101),(R u120 Z2842 120),Z3900⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4086,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u120 Z1224 120),Z2117,Z3155⟩,⟨(R u78 Z502 78),Z1511,(R u78 Z2375 78),Z3359⟩,⟨Z897,(R u37 (R u1 Z1678 1) 37),(R (R Z2619 u59 59) u179 179),Z3647⟩,⟨(R u85 Z1066 85),(R u37 Z1915 37),(R u120 Z2909 120),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4014,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1109 85),(R Z1983 u167 167),(R u121 Z2940 121)⟩,⟨⟨(R u79 Z335 79),Z4124,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2217 u108 108),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R u76 Z615 76) u108 108),Z1544,(R u79 Z2417 79),Z3470⟩,⟨(R u27 Z954 27),(R Z1788 u36 36),(R u37 (R u21 Z2720 21) 37),Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4035,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1158 85),(R (R Z2034 u36 36) u56 56),(R u121 Z3026 121)⟩,⟨⟨(R u1 Z411 1),Z4152,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u101 Z2316 101),Z3294⟩,⟨(R (R u78 Z718 78) u80 80),Z1588,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3519⟩,⟨Z1002,(R (R u100 Z1867 100) u116 116),Z2799,Z3822⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4070,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1199,(R u57 Z2067 57),(R u57 Z3106 57)⟩,⟨(R (R Z482 u12 12) u14 14),(R u21 Z1462 21),(R u78 Z2359 78),Z3317⟩,⟨(R (R (R Z800 u12 12) u14 14) u15 15),Z1639,(R (R u114 Z2593 114) u116 116),Z3611⟩,⟨(R Z1038 u116 116),(R u101 Z1898 101),Z2852,Z3908⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4093,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1229,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z512,(R Z1521 u14 14),Z2385,Z3385⟩,⟨Z920,(R u101 (R u65 Z1704 65) 101),Z2639,Z3663⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1936 101),(R u57 Z2924 57),Z3992⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
