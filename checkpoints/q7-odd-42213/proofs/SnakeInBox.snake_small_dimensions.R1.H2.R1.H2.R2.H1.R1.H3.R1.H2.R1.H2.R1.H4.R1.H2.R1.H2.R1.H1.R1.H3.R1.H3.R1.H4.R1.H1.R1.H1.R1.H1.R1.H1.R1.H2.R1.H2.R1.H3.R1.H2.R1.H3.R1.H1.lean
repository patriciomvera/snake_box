import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2737702 : Store4 := (node (node (node (node (node (lf 57349) (lf 8560118005452542083208) (lf 14430134419) (lf 1153060609606779068)) (node (lf 918828891648401540) (lf 1080961229026328744) (lf 16980386013) (lf 3277117)) (node (lf 118209782161559) (lf 12685107355) (lf 1062977070777794724) (lf 1245208)) (node (lf 10805780625) (lf 181425459019852) (lf 16175194287) (lf 10805780625))) (node (node (lf 10000343173) (lf 4094009357) (lf 51682885648454) (lf 17249050873)) (node (lf 3422740499) (lf 33538661720085) (lf 15101321423) (lf 3162443)) (node (lf 17593863929864) (lf 139100906021045) (lf 1071983720075411622) (lf 136350717116456)) (node (lf 99517413531813) (lf 14832738501) (lf 141303419314353) (lf 99517413531813))) (node (node (lf 10134560903) (lf 4228243495) (lf 123709622509721) (lf 3260675)) (node (lf 10268876947) (lf 34088551858214) (lf 53332622835744) (lf 3211615)) (node (lf 14832378011) (lf 1564855) (lf 68727060930661) (lf 131953610063926)) (node (lf 56627600613383) (lf 14966972615) (lf 2056371) (lf 56627600613383))) (node (node (lf 84122371432583) (lf 3288719377) (lf 1810525) (lf 3227941)) (node (lf 47830433718291) (lf 136901614297257) (lf 15504023779) (lf 3219847)) (node (lf 10403111055) (lf 125358017388676) (lf 139104127590605) (lf 126458870415456)) (node (lf 819750800968704134) (lf 132505178595473) (lf 2072827) (lf 819750800968704134)))) (node (node (node (lf 1106053) (lf 483373) (lf 14832836805) (lf 17249034463)) (node (lf 11745222791) (lf 3691421747) (lf 16980353229) (lf 3277119)) (node (lf 12282159239) (lf 16845856923) (lf 60480052543558) (lf 126454038577176)) (node (lf 15100813465) (lf 14631420108) (lf 131407143362735) (lf 15100813465))) (node (node (lf 13221601413) (lf 15906250925) (lf 122610110881991) (lf 17249018081)) (node (lf 10403094675) (lf 32988905898004) (lf 14967070935) (lf 3293515)) (node (lf 101715631349909) (lf 16980091061) (lf 136905372803303) (lf 117659824472116)) (node (lf 125906229469349) (lf 15906480269) (lf 9445818464107209818288) (lf 125906229469349))) (node (node (lf 13355835527) (lf 12819243183) (lf 16711884953) (lf 3350935)) (node (lf 10268876933) (lf 105015777091751) (lf 141302345490593) (lf 3178861)) (node (lf 12684796045) (lf 4161241136) (lf 68727060930605) (lf 1835104)) (node (lf 10847144907794660253702) (lf 16040714383) (lf 137454121795762) (lf 10847144907794660253702))) (node (node (lf 92918464454789) (lf 7583703085) (lf 1567320846287716428) (lf 3227943)) (node (lf 47832446984211) (lf 136901614280857) (lf 59930162274341) (lf 92368640737296)) (node (lf 999903581619568790) (lf 1468220762757849094) (lf 1135039063399366828) (lf 126459138850916)) (node (lf 26940786663461) (lf 1080987069898670284) (lf 2056379) (lf 26940786663461)))) (node (node (node (lf 1409359877) (lf 1532079) (lf 120960776290452) (lf 16846282943)) (node (lf 7674638247921714299016) (lf 3691405331) (lf 1576312652513886286) (lf 3195205)) (node (lf 7896026202252887867526) (lf 8389107771) (lf 131407277777095) (lf 98967321215016)) (node (lf 55528357437477) (lf 7315529805) (lf 62129856946225) (lf 55528357437477))) (node (node (lf 7231862348606289805445) (lf 12684992653) (lf 999917878962176150) (lf 141304224686305)) (node (lf 7748434236364146507923) (lf 101716973625493) (lf 1827031) (lf 3260753)) (node (lf 7969822190145161576584) (lf 4228341815) (lf 132506789388457) (lf 131953475846196)) (node (lf 125906229436549) (lf 6376005711) (lf 1007699) (lf 125906229436549))) (node (node (lf 7305658333200028598407) (lf 16040452263) (lf 6376104027) (lf 3178773)) (node (lf 10268876933) (lf 855785096552530070) (lf 8302034753247350751392) (lf 3309933)) (node (lf 990895282450497676) (lf 1613893) (lf 13429788193594314162220) (lf 2031736)) (node (lf 127005338443943) (lf 53331750412305) (lf 140754200363224) (lf 127005338443943))) (node (node (lf 756688309946753156) (lf 91882494582086001678942224) (lf 16980353243) (lf 3195179)) (node (lf 10268893331) (lf 1116994424628740248) (lf 59380406452260) (lf 117657408552976)) (node (lf 1318945) (lf 127007486173319) (lf 1957999) (lf 131956831289446)) (node (lf 26391030841380) (lf 1728595) (lf 68727664902236) (lf 26391030841380)))) (node (node (node (lf 4630683653) (lf 4094042157) (lf 1761367) (lf 140754267521214)) (node (lf 1204243) (lf 12550856883) (lf 15101321435) (lf 3162439)) (node (lf 18143619751945) (lf 8389107757) (lf 1071984270166999238) (lf 123156577386536)) (node (lf 55528894341157) (lf 14027432133) (lf 62129789599792) (lf 55528894341157))) (node (node (lf 4764803079) (lf 1433647) (lf 15101272279) (lf 3187075)) (node (lf 1243006692703223812) (lf 846776247694688404) (lf 53332689952801) (lf 3244381)) (node (lf 1794203) (lf 12819325111) (lf 1080992019110461608) (lf 117659958689846)) (node (lf 1368103) (lf 14027448519) (lf 679987) (lf 1368103))) (node (node (lf 22541666164741) (lf 8781505959783715618958) (lf 14967087323) (lf 3227927)) (node (lf 1482901) (lf 101717107974313) (lf 9445746396616225063072) (lf 3309935)) (node (lf 10805764239) (lf 15369609413) (lf 132507057823917) (lf 126458199326806)) (node (lf 100617059360903) (lf 12396644407632502292496) (lf 2056315) (lf 100617059360903))) (node (node (lf 13758505101) (lf 97318390276241) (lf 16980386013) (lf 3326251)) (node (lf 12282175639) (lf 4094124059) (lf 1062977070778040516) (lf 138548129792016)) (node (lf 6509830161) (lf 126458200121478) (lf 1648378493358686254) (lf 6509830161)) (node (lf 101716705222823) (lf 1761491) (lf 141304224768221) (lf 101716705222823))))) (node (node (node (node (lf 155653) (lf 8560118009301034123400) (lf 14698569875) (lf 1139548160517701820)) (node (lf 9731956871) (lf 1080961229026295952) (lf 16980353229) (lf 3309885)) (node (lf 12282159251) (lf 16845873339) (lf 1892455) (lf 117657945423896)) (node (lf 15100813465) (lf 1695949) (lf 132507191861423) (lf 15100813465))) (node (node (lf 11074084997) (lf 7315365933) (lf 51682885648406) (lf 17249050865)) (node (lf 5570224147) (lf 32988906012708) (lf 15101321423) (lf 3195211)) (node (lf 101715094462613) (lf 16980091067) (lf 132506789404901) (lf 138549740404776)) (node (lf 95119098552453) (lf 15906480325) (lf 9445818464107210014928) (lf 95119098552453))) (node (node (lf 11208302727) (lf 7449468967) (lf 136903762043033) (lf 3293443)) (node (lf 12147925139) (lf 34088551858198) (lf 53332488618016) (lf 3293535)) (node (lf 14832607387) (lf 1564847) (lf 62129722662989) (lf 136351656640566)) (node (lf 56628540203047) (lf 16040714439) (lf 1859795) (lf 56628540203047))) (node (node (lf 92918464454791) (lf 7583703087) (lf 68725987057755) (lf 3309861)) (node (lf 30238247673863) (lf 136901614297241) (lf 15436906723) (lf 3277179)) (node (lf 14966546583) (lf 1630279) (lf 139104127590573) (lf 131956428636256)) (node (lf 1035923583082487942) (lf 132506252353741) (lf 16980599003) (lf 1035923583082487942)))) (node (node (node (lf 1204357) (lf 163831125229612) (lf 14564237461) (lf 17249034431)) (node (lf 13892968591) (lf 3959857203) (lf 1826911) (lf 3326271)) (node (lf 14429642887) (lf 9224227824150620029082) (lf 60480052543526) (lf 131951596797976)) (node (lf 15100813457) (lf 1679437) (lf 16040714415) (lf 15100813457))) (node (node (lf 11074183301) (lf 12684992677) (lf 119311441649815) (lf 17248952545)) (node (lf 14161191059) (lf 101716973740181) (lf 1827035) (lf 3342667)) (node (lf 6789122479188201341064) (lf 16980091053) (lf 132506789404841) (lf 123157382692916)) (node (lf 125905424130181) (lf 8707854109071898083468) (lf 9445818464106941382832) (lf 125905424130181))) (node (node (lf 11208417415) (lf 16040468655) (lf 136904298930329) (lf 3178761)) (node (lf 12147957909) (lf 101717107859607) (lf 141302345474209) (lf 3195245)) (node (lf 846764701211852940) (lf 4161241120) (lf 68726792429645) (lf 1867876)) (node (lf 10847144912193109417990) (lf 8781650092566125265038) (lf 2039929) (lf 10847144912193109417990))) (node (node (lf 92919001325701) (lf 3288670225) (lf 15101305051) (lf 3309863)) (node (lf 47832446984199) (lf 136901614182553) (lf 59380406698052) (lf 98965710602256)) (node (lf 999903581619568782) (lf 1468229558850871302) (lf 1080994217999302828) (lf 131956697071716)) (node (lf 22542605918217) (lf 1080978823360118928) (lf 2072701) (lf 22542605918217)))) (node (node (node (lf 2483101701) (lf 12483674284) (lf 118761350267028) (lf 16846151871)) (node (lf 7674638256168252850316) (lf 12282405043) (lf 1576312102422495310) (lf 3227973)) (node (lf 1253401) (lf 68723570860085) (lf 128108608413863) (lf 100066832859176)) (node (lf 29139809902597) (lf 6241755205) (lf 62129856716849) (lf 29139809902597))) (node (node (lf 1105927) (lf 15906349229) (lf 972895731106496662) (lf 141303956250849)) (node (lf 1220629) (lf 846777897163571364) (lf 1827023) (lf 3293521)) (node (lf 7969822190145161560200) (lf 4228309039) (lf 136904835899561) (lf 136351522422836)) (node (lf 810742502202318980) (lf 7449747535) (lf 1007667) (lf 810742502202318980))) (node (node (lf 1122313) (lf 12819226767) (lf 6241869907) (lf 3277077)) (node (lf 12147957909) (lf 828762948696850582) (lf 9445746397716005191840) (lf 3342701)) (node (lf 990895282853150860) (lf 55530505150469) (lf 13429788191944442740780) (lf 2064508)) (node (lf 100616656707719) (lf 62128917192781) (lf 140754200363192) (lf 100616656707719))) (node (node (lf 9731940485) (lf 97318524493969) (lf 1810651) (lf 3244331)) (node (lf 100615582834835) (lf 1116994424628641944) (lf 130307766132933) (lf 123154966773776)) (node (lf 2214797329) (lf 127008023044231) (lf 62129856897103) (lf 138553901154406)) (node (lf 22542538801160) (lf 6107619411) (lf 68727664902204) (lf 22542538801160)))) (node (node (node (lf 4630814725) (lf 7315267629) (lf 52232641470535) (lf 140754267390142)) (node (lf 1543675923) (lf 12282388627) (lf 123710025162959) (lf 3227975)) (node (lf 17593863946260) (lf 68723570810925) (lf 1071984270166999206) (lf 125355600674856)) (node (lf 55528894275589) (lf 14832771277) (lf 62129655382064) (lf 55528894275589))) (node (node (lf 2617434119) (lf 3288719399) (lf 16711885015) (lf 3195139)) (node (lf 1243022085866012676) (lf 846777897163456660) (lf 53332555735073) (lf 3277149)) (node (lf 14698111123) (lf 1564859) (lf 1117024664621465768) (lf 123157516910646)) (node (lf 30239724216359) (lf 14966989007) (lf 67076786634802) (lf 30239724216359))) (node (node (lf 22541666230281) (lf 1450033) (lf 16846135515) (lf 3277079)) (node (lf 12147925125) (lf 101717107974297) (lf 1859683) (lf 3342703)) (node (lf 12819112087) (lf 13758931077) (lf 139104396091597) (lf 131955757547606)) (node (lf 127005875364007) (lf 12396716465226540220432) (lf 8389615707) (lf 127005875364007))) (node (node (lf 11610988677) (lf 132503030833321) (lf 1843421) (lf 3178801)) (node (lf 14429659287) (lf 4228341811) (lf 1062977070778040484) (lf 92369177608216)) (node (lf 1319065) (lf 647245) (lf 16175194343) (lf 1319065)) (node (lf 6789194545579406164104) (lf 1794259) (lf 141304224653501) (lf 6789194545579406164104))))) (node (node (node (node (lf 155655) (lf 8560118009301034107016) (lf 14832787653) (lf 1153060608667254972)) (node (lf 11745239183) (lf 1080961228892078224) (lf 1810637) (lf 3162431)) (node (lf 14429642899) (lf 16845889723) (lf 56631493189671) (lf 123155503644696)) (node (lf 15100813457) (lf 1794253) (lf 16040911055) (lf 15100813457))) (node (node (lf 13221568645) (lf 11879686309) (lf 47834259308566) (lf 17249050849)) (node (lf 3025491222364862709779) (lf 32988906012692) (lf 1843423) (lf 3244363)) (node (lf 101715094462601) (lf 12685058221) (lf 136904835916005) (lf 100067638165556)) (node (lf 125905692598437) (lf 13758931085) (lf 9445818464107210014896) (lf 125905692598437))) (node (node (lf 13355786375) (lf 7449600047) (lf 16711950553) (lf 3318163)) (node (lf 1220755) (lf 30239925518358) (lf 141302345490653) (lf 3318163)) (node (lf 12684894357) (lf 4228358177) (lf 62129722662957) (lf 138550679928886)) (node (lf 56628540137479) (lf 13893165199) (lf 1859763) (lf 56628540137479))) (node (node (lf 92919001325703) (lf 3288703017) (lf 68725987057741) (lf 3326245)) (node (lf 47830433718279) (lf 101716973658265) (lf 1876069) (lf 3309947)) (node (lf 12819030159) (lf 56630687948871) (lf 130307497500845) (lf 136354475212896)) (node (lf 1035927981531652230) (lf 123709085556881) (lf 16980598971) (lf 1035927981531652230)))) (node (node (node (lf 1204359) (lf 1433773) (lf 14832672917) (lf 17248936159)) (node (lf 6493974569610265067656) (lf 3557187603) (lf 53332690034775) (lf 3350935)) (node (lf 14429905047) (lf 1548349) (lf 56631426072614) (lf 136349643374616)) (node (lf 1351717) (lf 5436448837) (lf 1080995317645164718) (lf 1351717))) (node (node (lf 13221666949) (lf 11611185293) (lf 122609976533143) (lf 141304224751857)) (node (lf 10403111059) (lf 103916265447589) (lf 14967038159) (lf 3178833)) (node (lf 7969714099905612644488) (lf 1135011022429913260) (lf 136904835915945) (lf 125356405981236)) (node (lf 99517413499013) (lf 1695823) (lf 9445818463007429755056) (lf 99517413499013))) (node (node (lf 13355901063) (lf 12819226791) (lf 1117015867454570648) (lf 3227913)) (node (lf 1253525) (lf 100617327796375) (lf 141302345441489) (lf 3244397)) (node (lf 990879889287708812) (lf 4161142816) (lf 68726792429613) (lf 1884262)) (node (lf 100617059377319) (lf 1712209) (lf 141303956185273) (lf 100617059377319))) (node (node (lf 92919001391241) (lf 7583703081) (lf 139103322218715) (lf 3326247)) (node (lf 10256632912558071889926) (lf 833265998702641304) (lf 59380406698020) (lf 100065222246416)) (node (lf 999903581619536014) (lf 127008023109831) (lf 1135039063399170220) (lf 136354743648356)) (node (lf 26940786663433) (lf 1080987069898670224) (lf 68727732019293) (lf 26940786663433)))) (node (node (node (lf 4630585349) (lf 1417261) (lf 120960373522580) (lf 16040845503)) (node (lf 7674638256168252850312) (lf 12550840499) (lf 123710025195735) (lf 3260741)) (node (lf 18143619768341) (lf 4094074925) (lf 127008828350631) (lf 1376296)) (node (lf 55528894308389) (lf 7315497029) (lf 62129789829200) (lf 55528894308389))) (node (node (lf 1543577607) (lf 15906218125) (lf 999917878962077846) (lf 1157563659344281824)) (node (lf 29138736029715) (lf 846777897163571348) (lf 1843297) (lf 3162451)) (node (lf 1269907) (lf 1432179320012849198) (lf 136905372803241) (lf 138550545711156)) (node (lf 1026915284316102788) (lf 6375989319) (lf 811091) (lf 1026915284316102788))) (node (node (lf 13745036271623) (lf 16040583343) (lf 8255152219) (lf 3293461)) (node (lf 12147925125) (lf 855785096552431766) (lf 9445746397716005126304) (lf 3211631)) (node (lf 12819112091) (lf 178127595208773) (lf 139104396091621) (lf 123159664394326)) (node (lf 127005875314855) (lf 53331750395921) (lf 140754200232120) (lf 127005875314855))) (node (node (lf 95117487743109) (lf 132503030849705) (lf 16980353243) (lf 3260715)) (node (lf 118207768879251) (lf 1116994424494424216) (lf 128108474179749) (lf 125353990062096)) (node (lf 53328528744465) (lf 117661570228358) (lf 62129856897071) (lf 136355548954736)) (node (lf 26391030841352) (lf 5839151123) (lf 68727664771132) (lf 26391030841352)))) (node (node (node (lf 2508919334607006007301) (lf 4094009381) (lf 47834326425623) (lf 140753462083774)) (node (lf 3422724115) (lf 837769598330101906) (lf 15101321431) (lf 3293511)) (node (lf 13745371906056) (lf 11658900734477227950124) (lf 1044962122311188646) (lf 126455112319016)) (node (lf 10773348923201055662084) (lf 15906513101) (lf 141303419363565) (lf 10773348923201055662084))) (node (node (lf 4764917767) (lf 4228259887) (lf 14564384921) (lf 3227907)) (node (lf 10268876947) (lf 1499191) (lf 53332622934096) (lf 3293533)) (node (lf 14698373275) (lf 12819292335) (lf 1117024664621449384) (lf 125356540198966)) (node (lf 30239321546759) (lf 16040730831) (lf 2056419) (lf 30239321546759))) (node (node (lf 9739988966106397196292) (lf 3288719401) (lf 16846119067) (lf 3293463)) (node (lf 1237015) (lf 136901614297269) (lf 6913040483) (lf 3252619)) (node (lf 14966595735) (lf 125907840311429) (lf 139104396091565) (lf 138552827412566)) (node (lf 127005338427527) (lf 132506252353743) (lf 8389615675) (lf 127005338427527))) (node (node (lf 13758472325) (lf 132503030833297) (lf 139103322218701) (lf 3211569)) (node (lf 100615582834823) (lf 8254906427) (lf 1044961022799544484) (lf 98966247473176)) (node (lf 1319057) (lf 745549) (lf 132507192058031) (lf 1319057)) (node (lf 8560118009301034123428) (lf 1728659) (lf 1153060609606910172) (lf 8560118009301034123428))))) (node (node (node (node (lf 141838207991812) (lf 385069) (lf 14161584277) (lf 17249034479)) (node (lf 13892722831) (lf 1466419) (lf 2072797) (lf 3211583)) (node (lf 118209782145171) (lf 12550824091) (lf 61029808136231) (lf 125354526933016)) (node (lf 10805780625) (lf 1794255) (lf 16040911023) (lf 10805780625))) (node (node (lf 11074117765) (lf 12685025453) (lf 51682885550102) (lf 17249018097)) (node (lf 10134659219) (lf 29140413874196) (lf 14967070935) (lf 3260747)) (node (lf 119307280507017) (lf 139100905971885) (lf 128108608659625) (lf 1474612)) (node (lf 99517145063557) (lf 15906611405) (lf 8892402629997261095088) (lf 99517145063557))) (node (node (lf 11208351879) (lf 11879702695) (lf 15101272217) (lf 3326211)) (node (lf 12147925139) (lf 34088551759894) (lf 141302345490641) (lf 3342691)) (node (lf 14832607393) (lf 4094042145) (lf 68727060930637) (lf 1753174)) (node (lf 10846928735012546469894) (lf 16040845519) (lf 1728691) (lf 10846928735012546469894))) (node (node (lf 84122371432581) (lf 3288702993) (lf 1567305453124927564) (lf 3211559)) (node (lf 47832447000599) (lf 136901614280873) (lf 59930162520101) (lf 83572547584016)) (node (lf 999887088542466190) (lf 56630687883271) (lf 139104127393965) (lf 138553498501216)) (node (lf 1384489) (lf 132505178579089) (lf 2056411) (lf 1384489)))) (node (node (node (lf 9798992004) (lf 1532077) (lf 120960776290500) (lf 17248936127)) (node (lf 7674566190327676371080) (lf 3959873587) (lf 53332690001999) (lf 3178821)) (node (lf 118209782145159) (lf 4094124085) (lf 60480052314150) (lf 138548666662936)) (node (lf 29140078370853) (lf 6241787981) (lf 1974385) (lf 29140078370853))) (node (node (lf 13221798021) (lf 15906218149) (lf 999917878962176198) (lf 141304224751841)) (node (lf 12013723795) (lf 103916265447573) (lf 14967038159) (lf 3211601)) (node (lf 7969822190145161576596) (lf 1564735) (lf 136905372803301) (lf 126455917625396)) (node (lf 125906229502117) (lf 5436465223) (lf 1007715) (lf 125906229502117))) (node (node (lf 13356032135) (lf 11745419407) (lf 1794139) (lf 3326217)) (node (lf 99516071190661) (lf 855785096552530086) (lf 9445746397716005191888) (lf 3260781)) (node (lf 990895282853200020) (lf 4026925088) (lf 13429734148748914294828) (lf 1966192)) (node (lf 96218610196615) (lf 62128917192783) (lf 141303956054201) (lf 96218610196615))) (node (node (lf 756688309946753158) (lf 7583703057) (lf 15101305051) (lf 3162411)) (node (lf 10256777044238822162438) (lf 1116994424628740264) (lf 55531914428452) (lf 1179664)) (node (lf 999903581216882830) (lf 118211393151111) (lf 1135037413527748780) (lf 138553766936676)) (node (lf 26940786647049) (lf 1080987069898653840) (lf 68726792364093) (lf 26940786647049)))) (node (node (node (lf 2483200005) (lf 3288703013) (lf 120960776175764) (lf 140754267521246)) (node (lf 7674638256168252833928) (lf 12148170899) (lf 15101321435) (lf 3342661)) (node (lf 13745439023113) (lf 8389107765) (lf 131407143297191) (lf 117659019165736)) (node (lf 55528088969221) (lf 7315628109) (lf 62129789829168) (lf 55528088969221))) (node (node (lf 2617319431) (lf 8707709976289488437388) (lf 999917328870719638) (lf 3162371)) (node (lf 29138736029701) (lf 828761849185206420) (lf 53332690051105) (lf 3178845)) (node (lf 1532059) (lf 12819325111) (lf 1117024664621465828) (lf 1490998)) (node (lf 1026919682631049348) (lf 7449862223) (lf 811059) (lf 1026919682631049348))) (node (node (lf 22541666164743) (lf 16040452239) (lf 6376087579) (lf 3211543)) (node (lf 1220741) (lf 855784546461073558) (lf 9445746397715736690848) (lf 3285391)) (node (lf 14966595739) (lf 178125984538628) (lf 132507057823949) (lf 125358687682646)) (node (lf 127004935774343) (lf 62128917192721) (lf 136904768684216) (lf 127004935774343))) (node (node (lf 11611021453) (lf 132503030849681) (lf 15101305037) (lf 3309867)) (node (lf 10268893319) (lf 4228358203) (lf 130307497435301) (lf 131951059927056)) (node (lf 6509830169) (lf 126457663250566) (lf 1648379043718479918) (lf 138554572243056)) (node (lf 26391030824968) (lf 1522266157846519826) (lf 68726725247036) (lf 26391030824968)))) (node (node (node (lf 9463472261) (lf 7315234853) (lf 52232641372183) (lf 137454927200446)) (node (lf 5570207763) (lf 1482805) (lf 15101321431) (lf 3342663)) (node (lf 17593863946248) (lf 12685107381) (lf 1071984270166769830) (lf 131952670539816)) (node (lf 10773348927599370608644) (lf 14027432077) (lf 132507192074417) (lf 10773348927599370608644))) (node (node (lf 4765048839) (lf 7449485359) (lf 136904298930391) (lf 3252619)) (node (lf 99516071190675) (lf 34638307581975) (lf 53332622934048) (lf 3162463)) (node (lf 12684894363) (lf 12819292335) (lf 1941613) (lf 126456051843126)) (node (lf 56628540153895) (lf 14027448463) (lf 2056403) (lf 56628540153895))) (node (node (lf 9740061023700435124228) (lf 62125695688745) (lf 9224371956933029675162) (lf 3178789)) (node (lf 30238247673875) (lf 101717107875993) (lf 194620404039779) (lf 3187075)) (node (lf 14966595727) (lf 15369543813) (lf 132507057627309) (lf 125359358771296)) (node (lf 127005875298439) (lf 123709085573265) (lf 1702428837122097210) (lf 127005875298439))) (node (node (lf 13758734477) (lf 132503030800529) (lf 15101305037) (lf 3178813)) (node (lf 118207768879239) (lf 12819341499) (lf 1062975421309026468) (lf 100065759117336)) (node (lf 1843361) (lf 745551) (lf 16175194319) (lf 1843361)) (node (lf 8560081976655523119240) (lf 14698602707) (lf 1153060609606910140) (lf 8560081976655523119240))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xaea3bcc4870c05 0x1dee06a81ad064a 0xaea3bec29305a1 0x2023bfc0d5034e) (w 0x12b42174081874a 0x14342db82c48f03 0xe941d081508f07 0x1e1e2e2851a8f0b)) (q (w 0xae40d481a10ad5 0x1e262e384070746 0xd823c5c5bf0c2d 0x103c2088555005a) (w 0x1e361fd85e30bfa 0x128c24cc4990711 0x1e462dc84228f1f 0xb43c9c0c5001d))) (q (q (w 0x10423cac40f0822 0x1e662fe87978b7e 0x17f23cdc2890585 0x3ec218479d8bc2) (w 0x4d4061814a8f3f 0x1e8e07b800e8f43 0x18843ce47a581e2 0x1ea626e85088f4f)) (q (w 0x1eae38084490ea1 0x1a8a3d6c0d30821 0x1b5c36747af8dc2 0x18023d8c6bb0d9f) (w 0x60c09647b38bc2 0x1ede1a182128f6b 0x17423dcc4470e91 0xd0416a47bb8c42)))) (q (q (q (w 0x1efe1a082d08f7b 0x17fa3e0c49f0861 0x18943d947c38bc2 0x3b632b80ec8f8b) (w 0xa9a0b3c17b02cd 0x14fc30146578512 0x155430247c788c2 0x1916322865c8f93)) (q (w 0xe0433b86c50d51 0x1604109465d8416 0x31c14b82b48f97 0x1f3e063800e8f9b) (w 0x19e610586490cf1 0x13ba3e8c3f90821 0xca430047d38b6e 0x1f5e2f282128fab))) (q (q (w 0x19623cfc4b10f3d 0x121c20846598dba 0x1f6e24283888fb3 0x89410947dd88e6) (w 0x121c2f087d48fbf 0x36419482b48fab 0x1f8e19c82128fc3 0x1f9615c85c70829)) (q (w 0xb4a3f3c6210ba5 0x19dc10547e98b8e 0x1fae1d083888cef 0x4ec22f445988b2) (w 0x1f743ca413b8806 0x1e560ca82a88807 0x100a3f6c0db0f9d 0x1fbe1ba840387f2))))) (q (q (q (q (w 0xa923f8c5410bed 0x30400747f38512 0x9b41a647f581a2 0x1fe60b8834e8fef) (w 0x1bc404a812502d9 0x17d2092c17102f2 0xfe421847fb88c2 0x104c22c84108ffb)) (q (w 0x11661fc84310fea 0x104414e85f90b91 0xfe422c812301ea 0xa8a091c1e10422) (w 0x5e41a74459832a 0x17d23fac26f0bf3 0xcbc16047ff8b66 0x13c3f748018c3e))) (q (q (w 0x200e14482c08fdf 0x18f2402c5e10c2d 0x201e00386730dba 0x13e427e822f0ad9) (w 0x202e19382129013 0x166a406c19503e1 0xc84405480f8a7e 0x204623284bc9017)) (q (w 0xb42409c5c10c3d 0xc5c2f9460b8c16 0x205e0dc82c4902b 0x166a40cc35f1011) (w 0x40c007481b8a82 0x207e14482a2903b 0xada410c5af09d9 0x9b42cd48238526)))) (q (q (q (w 0x4e423a845e904b 0xc8c195821288eb 0x209e0ca84ee8647 0x2c2323c6490c8d) (w 0x8ac1094649852e 0x1df415b82b5066e 0xa642e443378526 0x20ae14c82129053)) (q (w 0x16941dc855f0711 0x39c163482d8b56 0x16ac11485a2905f 0x187421485d09063) (w 0x20ce21d85d08853 0x1ca441ac3170695 0xb240f082e702ee 0xf0430e832f049a))) (q (q (w 0x13c41985d306ea 0x20d441787248e53 0xb240f082e702ee 0xf0430e832f049a) (w 0x106402781b906ea 0x144c28b85d30e52 0x168c418856e8e4b 0x1ca60bb88348adf)) (q (w 0x7e612381f903c1 0x84a392c7250e01 0xc5c1a7482f8bd2 0x20e60738426906f) (w 0x17ca41dc2890589 0x9b441b483d8a92 0x210606e811e907f 0x18f631f863d000d)))))) (q (q (q (q (q (w 0x1d3a31fc13702d1 0x47a421c74b0a82 0xbc0d9484580b6 0x212606e811a908f) (w 0x212e0ed882b05a1 0x3a426c2930565 0x213e15a877f052e 0x82a428c1d10425)) (q (w 0x19cc1054807900e 0x214e2d784ea8ce7 0x84a352c6a50701 0x213c42ac325063e) (w 0x4e422f484f85ce 0x215e2f384ab08bf 0xad242cc26d1019 0x8ac15a485b8056))) (q (q (w 0x217e16e884c90bb 0x13ea430c2dd0ef9 0x18dc00348638ac6 0xac3e746378c72) (w 0xb7442a885f056a 0x39c21246398526 0x18e60ed86388f9f 0x47a427c84f03c1)) (q (w 0x178430c486581c6 0x21a605b812090cf 0x10ec1ba83c11009 0x144c2e88517009e) (w 0x744427486b8c42 0x213e02787ed03aa 0x21b621285b90589 0xd7c27e486f81ce)))) (q (q (q (w 0xd8c437874690e3 0x1cdc439c7010372 0x10ec201487583b6 0x13c43a887786da) (w 0x21de027887690eb 0x78243cc02f001d 0x13c42788750c72 0x213e1a0861e8c73)) (q (w 0x53a43ac04f06e9 0x9bc41b487b826a 0x1d140b6817d0dda 0xcbc1a5487d8e82) (w 0x2206137834e90ff 0x2b40b5817d0dda 0x5dc43f887d0222 0x2b63a08745062e))) (q (q (w 0xa92088c0770125 0xf04056487d8ffe 0x2b602783c506da 0x1fbe43a843b0fdd) (w 0x21ac3808627015a 0x1fbc1b68872815b 0x21ac3a940ad815a 0x220e14382d090e7)) (q (w 0x105a442c27d0125 0x9b41a7488786be 0x3c054816e9113 0x2a60278411005a) (w 0x103a3fdc3170ff5 0xb2c16487fb0152 0x170430540a98bae 0x2a42e788490c17))))) (q (q (q (q (w 0x18242ec85bf02ee 0x21cc43b8875078a 0x2a62898701015a 0x1054421835f1039) (w 0x17cc23086270b7e 0x1fee18b85d90bea 0x10440b7814102d9 0x1fec30585cf0592)) (q (w 0x21d41e280a90166 0x2b402785bf0c12 0x145c427887710e6 0x1722054c0ad0782) (w 0x2c2056c3fd0536 0x182e0628609826a 0x1c9a3fdc3fd0536 0x187a054c6390152))) (q (q (w 0x1c943a946398676 0x2a63f7886b0152 0x174417486210e69 0x2a428984490bae) (w 0x25403c83e88e4b 0x23a39ac187011a 0x11242eb47ef80ce 0x144c439c2e310d7)) (q (w 0xbac09148778152 0x110c1b685d70ba2 0x2a428a8513009e 0x48e43b8725053e) (w 0x1f6228ac2eb10d5 0x11242e8472587fa 0xf04310880490ef 0x145c027812306ea)))) (q (q (q (w 0x222e09c814e8247 0x5b2091c1230ea5 0xc1c2e4488d82f6 0xc6c2f943078612) (w 0x9ac1a743098a92 0xe043d786c0911f 0x1cc3f747af8926 0xc06180832c8fdf)) (q (w 0x21b2196c5e90c71 0x93c126888d01ba 0xd8c0dc82eb03c2 0x21ac15e80a9009e) (w 0x21aa31cc0a90a26 0x1cda448c0a90a26 0x2a431c889105c6 0xee4092834e8c73))) (q (q (w 0x9b4127824d06ea 0xbac0fc871703c2 0x18e43ad886b05c6 0x189c0548513009e) (w 0xdd2091c123062e 0x13c09181258782 0x110c02784028247 0x48e091836d0152)) (q (w 0x1c9a0fcc2e90bad 0x48c054840385d2 0x48e054851310d6 0x49621481250c39) (w 0x144c054812310ed 0xb8c17581e08153 0x13c092824d0ba6 0x1cec43787548247))))))) (q (q (q (q (q (q (w 0x17441b184450e0a 0x20cc28980a90372 0xb2409244298a26 0x145c289804f0852) (w 0x145c09185130ba6 0x11142e841238a26 0xb261d184fa824b 0x105a214c44b03f1)) (q (w 0x14fc2cb463986a2 0x7e622481f89123 0x2a409186290e91 0x224e1fc84128247) (w 0xa9c44ac5b709d9 0x226621d85d6912f 0x142244dc4450ba9 0x5aa44ec4250b6a))) (q (q (w 0x21404a489f8116 0x228e270851c9143 0x1dc0a948a58a4a 0x22a62c38212914f) (w 0x217a455c49b085d 0x3a42dc29310b6 0x16c377485f820e 0x22be252861a915b)) (q (w 0x1a42458c4dd0a15 0x22ce35786918dc2 0x22d6026804f05a5 0x143245bc22d02a5) (w 0x138428d48b98b6a 0x143e0df850e9177 0x17fa45ec0d3056d 0xf7426b48bf8a7e)))) (q (q (q (w 0xf7424d84d69183 0x23162a085f29187 0x105a463c0250825 0x14942eb48c9804a) (w 0x233606982b49197 0x21412c48cf861a 0x234e0ed82ce91a3 0xc2a45cc8b90849)) (q (w 0x11e430248d5826e 0x23662aa85fe91af 0x14723efc2490fbd 0x16f430c48db808a) (w 0xaca46fc52111bb 0x171415b48e18b8a 0x191e323800691c7 0x5b2472c1df05a5))) (q (q (w 0xcfc3f148e7810a 0x23a60d882b68fc7 0xb4a475c251059d 0x23b6149877d049a) (w 0x1bda42ec85d056d 0x4ca477c26d04d6 0x9c0a948f18996 0x23d626e850c91e7)) (q (w 0xcda47bc2250501 0x11e4208433791da 0x23e6270851891db 0x20ba47dc0f9025d) (w 0x23f630e861b0b02 0x23fe14980f90f7d 0x15ec19687b711f9 0x84c19d861a9203))))) (q (q (q (q (w 0x8b40da4903905e 0xa40404905804e 0x23fe16d88fe8103 0x1fba42dc2dd10b5) (w 0x190c00347ef830e 0x18ee31d80068c87 0x82a003c641000d 0x19c410546418cde)) (q (w 0x82e33a820a8cdf 0xe02338c6a10701 0x1a9c1c046758d46 0x1a8e35483808d43) (w 0xfda1c0c6ab0701 0x1b1c26f43f78d6a 0x1a9e37185de89bf 0x1a122efc6e50bbd))) (q (q (w 0x1b7c34c46858dbe 0x1aa636f86be8d33 0x19c2320c6df0c81 0x1b7c1fb46718dbe) (w 0x1aae37086ca87ef 0x19ba31dc6e10c75 0x1b8433a466f8dc2 0x193636e864c8ceb)) (q (w 0x19a2330c6dd0cc1 0x1b7434946698dba 0x1a6e36e869a8d27 0x1ac234ac6d70d29) (w 0x1b5c00346b18dae 0x82e36b820a800f 0x1952350c6d70d41 0x1b1434e46558d8a)))) (q (q (q (w 0x1ace36286b28d3b 0x1b0a35ac6c50d79 0x1b1432146bd8d8a 0x1a8e36286a28c87) (w 0x1992345c68d0d15 0x1a3433646658d1a 0x193e346864e8cdb 0x1e32346c84b05a9)) (q (w 0x16dc15346bf870a 0x1b160ca88968d87 0xa8a363c19509e1 0x201a365c1950fa6) (w 0x64c36bc28d0516 0x6d236ec2a9054a 0x1b7e15b885d0046 0x1b8607e80f3001d))) (q (q (w 0x168a371c1d50a39 0x18022d1c55707c6 0x1e362b586e58466 0x104420b83a30b7e) (w 0x212e23c87d38f32 0xd3244bc7e305a1 0x69c15b490784de 0x1e342fe49098526)) (q (w 0x242e1fe800e8f1b 0xe8c3c6490d8f5a 0x121c300490f881e 0x20fe0bb883e9223) (w 0x244e46285b308b1 0xd5a159c02b0565 0x13ac33881970d1e 0x16bc2f8491589da)))))) (q (q (q (q (q (w 0xf4c261491789da 0x246e117856a9233 0x1f5a48ec1771111 0x1f5e30286010452) (w 0x186a48fc43b0ba9 0x15c42cb49218bc2 0x7c2492c53f1247 0x37c31e49278372)) (q (w 0xf3c1e983809253 0x15ac2e086029257 0x241403b80790572 0x6fc458492d82a6) (w 0x130c3e3859a925f 0x24c614a88d48f8f 0x24ce08f82bf03e9 0x178c25483ff08e9))) (q (q (w 0x100408280b088eb 0x2c60618135052e 0x196e07780070cb5 0x154a49ac6d90af1) (w 0xb0a49bc6a30da2 0x24ee06f89398522 0xb0a49ec4a70711 0x82c340493f8b72)) (q (w 0x8d40404941863a 0x180c0a98415125a 0x79c2e0848701b2 0x2061fc81710b1e) (w 0x3640a989050571 0x5c40f38081090e 0x121c06c892c8103 0x5d404089438de2)))) (q (q (q (w 0x2062c781e702e2 0x13ac276819706ad 0x19c435b8468928b 0x25261118940928f) (w 0x165c4a5c53f0ef1 0xcbc30f8571129b 0x253e2f084b1069a 0x253a4a8c1bf0a19)) (q (w 0x5f4378494f8102 0x17843e383d71286 0x163c0f38081129e 0x250e06c84108103) (w 0xe9c300494f890e 0x2556238838892a7 0x24f24abc0db0821 0xca4040493d895e))) (q (q (w 0x25660de82c48103 0x256e04180770119 0x202494c0e31251 0x1504275408184da) (w 0x16bc2ed891492bb 0xe9401483608b5f 0x245606c8153082a 0x7dc278805906ad)) (q (w 0x15e4122834c92bf 0x1a3c36a894509ba 0x118c25d86710cea 0xf3c1e985af0be2) (w 0x16be2a0859b0b2e 0x1d2a4b0c5dd0be9 0x20413687530b5e 0x16be491861e8103))))) (q (q (q (q (w 0x248e082810b001d 0xbca42fc10f10bd 0x258e15d82b90526 0x15c08f803b03e5) (w 0x259e1a0892092cb 0x86c33886c90aa1 0x25a600c84f08d93 0x25ae1ed86710d59)) (q (w 0x13c42db81e90581 0x86c2a8496d89d6 0xd5c32386968aa3 0x2ea4b8c01912df) (w 0x23424b9c6370ca2 0x188c40248d1867a 0x47c0f682c492eb 0x25e600c812092ef))) (q (q (w 0x18ec0cb805909e2 0x16dc4bb80df01c6 0x1a443558551128a 0x138a4a2c3db0d5e) (w 0x201414985c90af6 0x1cdc1fc85e10c46 0x188c490497b8e9e 0x122c040897a92fb)) (q (w 0x186c197896c92ff 0x188c2f0838d0722 0x9ac4bf874f128a 0x12fc1d8848b0102) (w 0x25b63a981770986 0x25fe11e823b058d 0x17da4c0c4dd0b75 0x15362a689838432)))) (q (q (q (w 0x17c24c2c31112c1 0x261e2a5838d10a6 0xec433b86b307b5 0x26264c284c3130e) (w 0x2622459c8b307b5 0x15360bb854d04ba 0x15324c4c4e70b75 0x15364b6808104d6)) (q (w 0x12fa4b6c18d12c5 0x14322a6c54d02ee 0x8ec458498b807a 0x1374276423f847e) (w 0xed41db8508931b 0x25e602c8978931f 0xd5a4c5c03b1315 0x15ec2d54991871a))) (q (q (w 0x264e26e84ea8b57 0xf6a4b4c19712d1 0x13c21bec37f06fa 0x1b4a4cac393072e) (w 0x11443d749978cf2 0x1a4c35c84689333 0x25c427746b986ae 0x25dc08d85b70522)) (q (w 0x13c24bbc99512ca 0x18f4366855112de 0x15443d884689337 0x25ee4bd87528f63) (w 0x10524cec4dd1315 0x12c44bd499f87f2 0x26544cc497b8102 0xd5c2a884f09333)))))))) (q (q (q (q (q (q (q (w 0xf6c35786910d56 0x1644ca89990982 0x1ec427846ab823e 0x164355837f0d72) (w 0x1d3a355c995023e 0xcc433947b18c46 0xaec186834b1333 0x37c07180b30c7a)) (q (w 0x7bc0cb811f0242 0x2686132825d031a 0x13024cdc9951335 0x11a41bf8451128a) (w 0x13c42a886d10d6a 0x1aac06f899b12f2 0xbcc4d08965132a 0x79c089897b057a))) (q (q (w 0x9ac0bb854d0102 0x19ac32280ee86ff 0x154627784dd0396 0x17ca2f6c5ed1311) (w 0x76c42a464590a6 0xa4c16b89630e9a 0xbec2f646ab8e6e 0x1904188834b0c8a)) (q (w 0xfdc34a846506ae 0x26c05d86510ca6 0x5dc12e811f0242 0xa7c10b81ef032e) (w 0x26c4b940bb88c6 0xfde0ef874c83df 0xfdc3558879133d 0x36439b829305ae)))) (q (q (q (w 0xfde188834b065e 0xd5c1a585ef09e1 0x1904343868f066a 0x26041fb45ed8cde) (w 0x28c05085ed0bba 0x79c089865b0132 0x5dc4b2846108ca 0x15440f940a181ba)) (q (w 0x284001805912f2 0xfda001c17712ca 0x118423285ed021a 0x2842ee89808143) (w 0x27c04e87370bda 0x46c02c89730132 0xa7c0898003023e 0x5dc4b2846503ce))) (q (q (w 0x16dc19882c08007 0x484277867703da 0x9740f7896f0c86 0xd2a04ec0df04ca) (w 0x7cc27882bf0bde 0x25dc04e805912f2 0x97413289650006 0x2ec232829f02ee)) (q (w 0xe3a5854d06fe 0x7ca04ec05710c9 0x86c4c140a1802e 0x19bc34383348147) (w 0xd3c1a682f70177 0xdfe06c896283db 0x186c30f857b0c69 0x7c40c6837e87ef))))) (q (q (q (q (w 0x44c0f6837f8482 0xd341a7830d03ce 0x25020f6c34f0632 0x15361a6834f05ee) (w 0x257c0e5866d0d2d 0x7c44ca8965131a 0xd3c2a681910446 0x65c02c81f68397)) (q (w 0x11441be84c0832f 0xe3c24984c08a9b 0x1ad42a6846906f6 0x1a0434186a90d62) (w 0x16c2a8c31d0cfe 0xa7c103824103ea 0x72c1a7834d05ee 0xb120e5c29f03da))) (q (q (w 0x257c14880df03d6 0x190433b868f0c86 0x11942f78319032e 0x1abc2a686b883d7) (w 0x13c44ca895f0d22 0x15440cb81910446 0x24cc199805b03d6 0xbdc14f81cb013a)) (q (w 0xc040834f069a 0x7dc059896c813b 0x36420a41cb8242 0x5dc04e41eb87f2) (w 0x7b60be86ee813b 0x72e0f381130395 0xc3418c837f0cdd 0x44c1a7834d130a)))) (q (q (q (w 0xf6c357800303ce 0x130c25f83b1130e 0xdfe02d8081013a 0x904339865901dd) (w 0xec1a689851266 0x47c090809b03ea 0xc1bf81f70322 0xe3445940ef813a)) (q (w 0x9044a4437f9322 0x153617b81f109e2 0x1aa4358837d0925 0x64418e867f0d02) (w 0xdfc17b83b10a9a 0xd3418681cb00b6 0xec40cb829f069e 0xc04084c3097e))) (q (q (w 0x1f0a001c0ef013a 0x27619380818aba 0x24a001c1770005 0x1eca077c08707c2) (w 0xc3a541cb8c46 0x99433b40038e8e 0xca44b1437d84ba 0x12cc1c4437f81b2)) (q (w 0x15462a585f68a9b 0x17b618883310695 0x186a2f7c5bd0c3d 0x1784311809d0fc6) (w 0x194e1fc8436813b 0xda232cc48912a9 0xe841b0465b8d3e 0x31c341c4110826)))))) (q (q (q (q (q (w 0x5f4047400b8016 0xe22347c08707c2 0xe84014868f08e6 0x3c06d84110826) (w 0x10c4217804d0016 0x14c00183f90876 0x17fa347c4b1115a 0x1a56109880b0aba)) (q (w 0xfe421d88410861 0x1aae0c884f08d53 0x1a3e001868f0d51 0x104a357c461097d) (w 0x146a358c4110fd6 0x189c2bd86170b7a 0x16f428c46b58a52 0x15ec05486b98c2e))) (q (q (w 0x1ad631385290d6a 0x124a368c34311f9 0x10ec208449388a2 0x189c41947eb87f2) (w 0x12bc06c86b09067 0xc21d83f90952 0x4343df468f8d1e 0x214e31087c29083)) (q (w 0x5f40a58161011d 0x2474261830d079a 0x104c3f5802908c2 0x10c4026800f01b6) (w 0x2c4568053085e 0x1d3c258843b07f2 0x1a3c00184b10d52 0x2e1ea84c28007)))) (q (q (q (w 0x10da1eac5c1056d 0x10ca347c0dd06c6 0x5dc00146a986e6 0xae4482814a8007) (w 0x22ce06c82b890cb 0xd3a482c5db0be1 0x9440f0491d8632 0xad24a2c51d0a32)) (q (w 0x6fc0f842b38566 0x257e12a858c9293 0x214a4b2c921100a 0xc3445f485392a6) (w 0x254e200800e917f 0x54a2b7c57f0add 0x120c3ce496d80f2 0x214049455b8ab6))) (q (q (w 0xd0c30c496f84ee 0x1d1a4bcc58112ef 0xcf446940038006 0x36442a82b491a7) (w 0x260631385d092f7 0xd8211fc23f0699 0x263c26049838746 0x262602981fe930f)) (q (w 0x70e19981c30581 0x190c49481c50589 0x14224c7c6770ce6 0x261c4cdc3b3075e) (w 0x268614385ba930f 0x7e04a801f0125 0xb3a133c267069d 0x14fc2fb49a3839a))))) (q (q (q (q (w 0x269e253842e934b 0x1464091c1230a35 0x14441e183769353 0xf0421683749357) (w 0x18a42ea442d809a 0x26be2a08596935b 0x10824d8c4cb082d 0x11e420b49b38916)) (q (w 0x26de2aa85fc936b 0x185a4dcc4f30f19 0x3ec3e049ab9356 0x10c46d44418882) (w 0x1fc618b87f091b7 0x13c128851703c5 0x26f603381329377 0x3a4dfc3d70985))) (q (q (w 0x3dc09849c180ce 0x6d24e1c0610302 0x4ca4e2c02f09ea 0x237a020c12f0082) (w 0x21740da442d885a 0x1dc04b48df856e 0x27262b18602938f 0x272e2ac81af09f5)) (q (w 0x146a4e6c5290ba5 0x174a054c5190152 0x13e24e7c6270a5e 0x23aa4e8c52509c2) (w 0x42400748eb84aa 0x22924eac10313a7 0x12c0f149d783be 0x149427080a893b3)))) (q (q (q (w 0x257626e895c93b7 0x26b23e8c4390fa1 0x91c0f149ad888a 0x277e06a88e893bb) (w 0x5760ae81630299 0x58e231848d097d 0x28e18c80a3069d 0x244a4f0c4e10b91)) (q (w 0x10ec21849e3862e 0x103c016841093cb 0xad414b887893cf 0x5dc08d49e98576) (w 0x27a64f4841493d7 0x5b24f6c5810c39 0x1eb24f7c61d04ae 0x188c2fe47ad888e))) (q (q (w 0x27ce2bd861693e3 0x1e7e1fc843d0f3d 0x15fc4fac4a10c39 0x27e611781b293ef) (w 0x18724fdc4a50c39 0x10ca4fec57f0966 0x186a219c4310782 0x1b409549ff8966)) (q (w 0xe842094a018302 0xc5c15143a18822 0x28161b687809407 0x1102503c26b0699) (w 0x14a42e8444187f2 0x282e29285d09413 0x1742506c477082d 0x18a40924a0f8c52))))))) (q (q (q (q (q (q (w 0x284e1fc842e9423 0x2856217804d0861 0x1eea50bc3f90876 0x42c21b4a198876) (w 0x28762b281b29437 0x174250fc17f09a5 0x13ce3cc89b509e6 0x257e30b895f0c35)) (q (w 0x47a510c0e70585 0x2cc1524a2381ce 0xdbe1b78436944b 0x2852513c0cd0fb1) (w 0x10e43e04a298b7e 0x11ec20847c187f2 0x28b625284d49457 0x15b2517c3fd0821))) (q (q (w 0x138427e4a31846a 0x103c2df85fc9467 0x136251ac399073a 0xc6441e4a378306) (w 0x28e6119856c907b 0x175a51dc3ff1429 0xe6c51a4a3d8a5a 0x28fe1368598946b)) (q (w 0x29061f38079012d 0x10ba2c1c5830b49 0xb8c2eb45a586ee 0x29161ff84309487) (w 0x180a080c1010ff9 0xd0416b47fd901e 0x291e31887c8901f 0x27c62f0855513e1)))) (q (q (q (w 0x103a524c62d0ba5 0x18943ce4a4b88f2 0x7541694a4d88f2 0x29460c1812e949f) (w 0x2fe0d480bf056d 0x6ca529c57110cd 0xb6415a4a55845a 0xb640d4882294af)) (q (w 0x102e20584fc94b3 0x6e42b88813101d 0x15ba409c50d0a12 0x15be315838307ba) (w 0x20bc42a833b1261 0x9f413b89318426 0x10c41b9895294b7 0x11441c04953886a))) (q (q (w 0x8ac4234a5d872e 0x17f42de84fb09f2 0x1f2631685550f92 0x14242868243038d) (w 0x297e27086e2908f 0xa4c16e80d9056d 0xff4063864894c3 0x16fc31288ae94c7)) (q (w 0x299e3f1886694cb 0x29a607387910585 0x8cc535c2ff0425 0xa92536c6010bfa) (w 0xffc4d346d78dae 0x68c13c81fe87ff 0x159427f49a780d2 0x297e2938a5e94df))))) (q (q (q (q (w 0x198407589590339 0x29c633b86730c86 0x1632539c21f0bed 0xa8a12bc2570792) (w 0x1092539c31b14e6 0x29d607582c5007e 0x16ea53bc3af06d5 0xa4c3f04a798bb6)) (q (w 0xcf416a47e185b2 0x29f6245842294f7 0x76c45d4a7f8c3e 0x2a0602d81209177) (w 0x219a541c5c7056d 0xc343014a858af6 0x166c1a784610a7e 0x9bc1eb81790986))) (q (q (w 0x2a260048360950f 0x10da545c6270ba5 0x2a3e30f8a8d8b7e 0xdd2500c0cd1401) (w 0x2a4e28d8a918786 0x175a54ac57b1351 0x8d42b54a9785c2 0xc344884a998752)) (q (w 0x2a7620489d09537 0x18e254fc5bf0829 0x178448846398166 0x2282550c30d1223) (w 0x1362551c06d04e6 0xe3c2344aa58776 0x2aa6084816c954f 0x273246ac29911a9)))) (q (q (q (w 0x5dc1a749cd8c4e 0x2a562948a949557 0x2792518c3a91461 0x188c54249e587f2) (w 0x242616c8908950b 0x1afa05fc2e5017d 0x178442946bf88e2 0x1bc004807090a7)) (q (w 0xa0c106828480df 0xfbc1c183ec80e3 0x2fe14b80be8507 0x1f22142c62110a5) (w 0x137441343ed8a5e 0x1f26456870087df 0xbdc04d898b100d 0x7c415382a3047a))) (q (q (w 0x6fc1448803058a 0x7c410c82a2904f 0x209e0df8289104e 0xa244138011054d) (w 0x65426e81bf03e6 0x214e3498356904f 0x66c1534aad8d4a 0x2ac63128804955f)) (q (w 0x1752559c2e10ba5 0x2ade2248ab585d2 0x2ae61fa80e10849 0x13d601784f506c1) (w 0x172255dc0e70239 0x3842114abd8bc2 0x1940e98200957f 0x19d436084909583)))))) (q (q (q (q (q (w 0x3a414882c48ceb 0x2b0e12185788d83 0x147a4dec0cf1379 0x181c2e4451f8b0e) (w 0x2b1e2c3861e958b 0x2b262a088211189 0x1482565c0f1001d 0x2a942694acd9152)) (q (w 0xf8c23f84d4954b 0x8ec1218598959f 0x295e1498a568477 0x227a568c17304cd) (w 0x8c4535489f8686 0x59c0a6814f04a6 0x1a7c1b5416782d2 0xf941ef83888463))) (q (q (w 0x1a7e312896684a7 0x12fa535c5c30829 0x16b2569c4c1071e 0x2a5a2d6c25b079a) (w 0x11243814ad58a66 0x19ac0e44ad78876 0x1a8435d4ad98c86 0x19ac0e346a1954e)) (q (w 0x1e1c1694adb8c86 0x2b7e31b864a95bb 0x190c3314ae180be 0x19a40e34ae3833a) (w 0x191c1c04ae58ce6 0xd3c198837c95cf 0x55c0a94ae98696 0x654153415782a2)))) (q (q (q (w 0x80c01181fc95d7 0x8d4119815295db 0x19c435b8466846b 0xa9400b8ae288cf) (w 0x18ec0764ae38546 0x2bbe0cc82a281db 0x1a92578c2d91099 0x20aa579c48f091a)) (q (w 0x20ae16a82d1039a 0x33e06782db11d1 0x1052474c7e30c3d 0xa245104af581b6) (w 0x2bde291851a9443 0xb0250dc3731435 0x7d257cc289037e 0xfe42d24afb837e))) (q (q (w 0x152432e4afd942e 0x2c060df883a95ff 0x27641684b0381ce 0x16c0fa49d9859e) (w 0x8c63238230960b 0x2c1e16285b90f9d 0xc2584c09f0b75 0x13fa585c07306be)) (q (w 0x3a42114b0d86be 0xa4c16d88bc961f 0x39c49f87ce9623 0x2c4e197861e927f) (w 0x2c5623c83f913cd 0xb3a577c31515dd 0xc5c1a44b178526 0x2c6e0bb834c9633))))) (q (q (q (q (w 0x17258ec19303ed 0x3ac45c4adf95be 0x198433948b986ce 0x2c8614382ce963f) (w 0x15dc591c6790db5 0x2c9e0278376964b 0x2632594c2a1069d 0x9b44a44b2b832a)) (q (w 0x2cb618b88c49293 0x103a597c18d0551 0x1972598c9e706c2 0xdda599c5450a86) (w 0x9b41a44b358092 0x2ce61978a20966f 0x2dc59dc0b5131d 0x2cfe01581b2967b))) (q (q (w 0x13425a0c28b0545 0x190a24fc49f0872 0x11ec24f4b43933a 0x5c04d8806893f) (w 0xa6c081860a968b 0xd9c47a460b87fa 0xe3c23341c18382 0x19cc0de863c88cf)) (q (w 0x2d1e31a861891eb 0x12fc26084631255 0x38407286469693 0x177418985f29697) (w 0x1df616c877c969b 0xdd25a7c10d0f81 0x9a41a44b51809a 0xdc5834b538632)))) (q (q (q (w 0x1f62583c0e70072 0x19bc3334b55889a 0x4c31e46678392 0x1b040f881f501d6) (w 0x2d66012813296af 0x19725adc47b082d 0x11940054b5d891a 0x18dc32880b88017)) (q (w 0x22e60e288b896bf 0x2d8612082450a15 0xd2440181e90545 0x5e45034b638512) (w 0x15c072811c940f 0xe401f81f496cb 0xec42cc4b6786d6 0x5cc48343b7876e))) (q (q (w 0x1a7e252869e96d3 0x2d2c32383670849 0x11c12781e296d7 0x5fc407834102da) (w 0x2dbe22a85ba96db 0x18725b6c4a516d9 0x2a125b8c3410c56 0xfc0f94b738682)) (q (w 0x17ce2ee85f296eb 0x1f125bbc5050b75 0x6641544b798652 0x1a7c39b4b7b862a) (w 0x2dfe47f873a96fb 0x17ca0cfc19f03e1 0x77c28e45f38622 0x28600880a09703))))))))) (q (q (q (q (q (q (q (q (w 0x2e0e008801703ed 0x2e16041806100a1 0x2e1e0c783150551 0x1425c4c56309fd) (w 0x15ec47c40518106 0x1a7c3af48f98a46 0xe5c2a94b8b8e7a 0x2d061898b40971b)) (q (w 0x7ca5bac03916e9 0x2dd4212803b006a 0x29560138a5483e7 0x15ec57b4b7589fe) (w 0x2dfc3824af789c2 0x2e3e2de84f896ff 0x24e25c8c5871561 0x6fc1b540e981d2))) (q (q (w 0x3b604d80ec9273 0x1caa5c9caf70e11 0xccc33b4b7f96fe 0xea411a856a972b) (w 0x54c0e58b978c06 0x2e5e5cb81529733 0x2e6619485e11731 0x20aa5cdc28914e9)) (q (w 0x2e7607c882b8682 0x202c5cfc34313d9 0xa543e5861e9743 0x262c4234ba38b82) (w 0x262e18b85f6908f 0x28ca5d2c5b30545 0xc5433b4a338a4e 0xd0c4f74ba7861e)))) (q (q (q (w 0x1dc03c856a93df 0x2b1a5d4c1530c06 0xd0c1914ac78686 0x18725d5c5e10c3e) (w 0x27bc4814bad8ae2 0x188c5d081ca975f 0x2ec62a084f09743 0x268a5d9c1a91465)) (q (w 0x9cc04649a38fc6 0x5340a981610646 0x2140464bb580e6 0x189419187b2976f) (w 0x2eee0ea82569773 0x84a02ac055023d 0x84a5dec27504f6 0x53c03b8137826e))) (q (q (w 0x187a0a7c32302a6 0x188c3de816d1776 0x259c07c817b0682 0x6725ddc2df0bc2) (w 0x8ac302465f8cbe 0x2f062e088ae977f 0x15320b3c13502cd 0x12ac1c4454d8956)) (q (w 0x2b0c19988029787 0xa4c5274bc58af2 0xccc131834c978f 0x72612081c89793) (w 0x59a5e5c6c101d2 0x1940fd416781e2 0xf7426a4bcd839e 0x1f8c31f8212979f))))) (q (q (q (q (w 0x14c42aa8b8e97a3 0x3e45284b8f936e 0x2a4e549851c94a3 0x28c40184bd38a5a) (w 0x3943214bd58a02 0x2f6612b816a97af 0x19725edc6210f65 0x6944314bdd842a)) (q (w 0x15f62be851a97bf 0x46a5f0c46f0711 0xe7426a4be381ce 0x1894252878d0bfa) (w 0x18c4ad4be58bc2 0x2f9e31889b692b7 0x2fa629685871351 0x2fae27d83a30ad9))) (q (q (w 0x32e06588550575 0x1e342fe839d146d 0xa540d08212946f 0x21545f6c2b50576) (w 0x256e13c895a97df 0x2fc62478365084d 0xe2257fc54715fd 0x11be237847f88fe)) (q (w 0x2fce2cd83b30b2d 0x12cc5fac58b0c3d 0x2fde2e388570712 0x2ac2368c6d11205) (w 0x16141c44ab18b0a 0x5b412b861e97f3 0x2f4e0ea8bd284af 0x293c16a860f0f0d)))) (q (q (q (w 0x22d40074a4f83aa 0x293e2968a4e97f7 0x7925fec0370a19 0x14cc2eb41e5848e) (w 0x265e4cb854e97ff 0x220231fc33b0c7d 0xcf416b488182e6 0x300e1f184d89803)) (q (w 0x287a4d9c3631365 0x4e40a64a1f894a 0x301e4e6873e980b 0x2b9e1b3836515cd) (w 0x241a604c1c5100d 0x2c7c0ce490782f2 0x11b423e8388963f 0x2e561988b949817))) (q (q (w 0x30362c3834310cd 0x2ed2240c4811771 0x2ee603687a50192 0x180226bc44b09ad) (w 0x12cc4814c0f8646 0x18042ff86590aba 0x17fe2f089790646 0x178430c83c71241)) (q (w 0x2a4654889449823 0x2a02422c1751089 0x94416a4a8182ea 0x305611581b29827) (w 0x146a60bc0eb0845 0xa1c4694c198b0e 0x84c4288c189837 0x30762ae82129833)))))) (q (q (q (q (q (w 0x228260fc33b0425 0x2354109427784ee 0xcac2c08a6691ab 0x5e402e4c218646) (w 0x1ede19d87b69847 0x299a612c0f90259 0x1f8c3464c278b0e 0x30ae1e884c09853)) (q (w 0x23ea616c0f90261 0x15344b348fb85c6 0x158c3f188d4985f 0x12242fe48d58c06) (w 0x15c08f44898ac2 0x1804606832280af 0x1e361ce878c9863 0x17f224ccc110931))) (q (q (w 0x76c600478d8f1a 0x158c5df88629803 0x2efe2c388ba90c7 0xa8a619c0790755) (w 0x16143c54c35831e 0x30e6030800e986f 0x33a080c43d0201 0x10e458a40cf8526)) (q (w 0x2f1e16c8bc6962b 0x227a560c2df1581 0x5fc24f489f8966 0x2bf621d8afc893f) (w 0x293a5cec2df1739 0x188c6104a4f85c2 0x26fe0bc89be9843 0x17fa5e5c0051795)))) (q (q (q (w 0x17045fb45ff8c46 0x2ee60be8bb897ef 0x13dc4f480091305 0x170430185c7082a) (w 0x36415d8487056a 0x18bc44d49e98652 0x256e0be895a9137 0x2fda05ec0bd02cd)) (q (w 0xc8c46a41678686 0x2ed60be8bb491ab 0x2e464908b9114d9 0xd0c5fbc33b0d29) (w 0x179460e4c3b8bc2 0x181619186010c0a 0x20260ec5c105ad 0x18fc4f782130646))) (q (q (w 0x2e7c30240818c46 0x18fe1e18b508c0b 0x239e3f188e717a1 0x15e209ec13d0615) (w 0x4e40b4430b9646 0x16c0b9811e93df 0x24b6194892c9647 0x2d46259834317e9)) (q (w 0x4b25fac48b158d 0x16144d44c3d80ce 0x230261fc4e10a4a 0x11f623e8c0b0f1e) (w 0x136426983e30f1d 0x18b4504447d88fa 0x9a413186788f1f 0x2fb64058bec9817))))) (q (q (q (q (w 0x482415c2df1055 0xa341534c4182ee 0x18261fe86089887 0x2dec154819b0dad) (w 0x29dc22984208daf 0x1e5253bc69d0d46 0x1e562f0874b1536 0x1c543ca86210ea1)) (q (w 0x18bc09247958e4e 0x30bc191828496f7 0x30c2142c621181a 0x311624385e10c42) (w 0x1e3c2aa8a9d07d9 0x2a7654d834e87db 0x1d3c13685e10c42 0x1cea1f6c17707da))) (q (q (w 0x14941f68b7b050a 0xfec41442858f2a 0xf7e1ef84d087db 0xe22142c2850ea1) (w 0x218c2b0821307da 0x30fc31086590bfa 0x1c4c29285e1177e 0x1e5427082850e42)) (q (w 0x31439242858e02 0x1c86015841687db 0x1e72392c35f10e2 0x279a372c5e10dca) (w 0xa6c0ef800f089a 0xbd416882d50b8e 0x12d420c83410b96 0xa1408d80dd090e)))) (q (q (q (w 0xa9419788828f2b 0x5dc3ca873690c7 0x122c35786e48f2b 0x178454289f30fc6) (w 0x1c2c1368a9c8d5f 0x1abe2f086fb0d5e 0x14fc2b186c50e0d 0xc3419787790d1a)) (q (w 0x1c2c136834f069a 0x1bec2f086af0c46 0x1de446a89828d1b 0x1fa422685c1081e) (w 0x35c00781df05a6 0x121c19587fb02a6 0x30a4373820d00ee 0x1064346817102f2))) (q (q (w 0x1972195c4b50b96 0x15c41228a7f07e6 0xf4c1e7853f0b2e 0xc3c19787c70ef2) (w 0x9b41a7834d061a 0x178435786230e16 0x306c152468d8df6 0x35c0a9830d0646)) (q (w 0x1b9c007848700e6 0x5c40bc81090206 0x2e1c19580dd0d1a 0x172c37d86fd05ea) (w 0x1a360ed82128657 0xa143ca832b0dfd 0xa1434f8748850b 0x1cc06b8152850b))))))) (q (q (q (q (q (q (w 0x584129808e8657 0x64c32146af8272 0xa1614287368f2b 0x3a3f4c08702d9) (w 0x13fa441c7fb0656 0x166a54ec56106b2 0x1b8a5c3c21f042e 0x2f4e2968bd3009a)) (q (w 0x7f4576822f036d 0x6dc11487e2836f 0x17142708603059e 0xb845278bd30b7a) (w 0x6de0ea84190a5a 0x153430f885717f1 0x2a740b34aed8ace 0x2e9c321819b0eda))) (q (q (w 0x63457682130472 0xa6430182a7054a 0x307414385c50b8e 0x384072834105ae) (w 0x5dc08d81d501ba 0xa1424387b3036e 0x212443f82d682cf 0x7540bb82a5050e)) (q (w 0x9261248212836f 0x6da3b6c849101d 0x59e1428167061a 0x6de29682e10fcd) (w 0x59e14281670eca 0xa140b381b70e65 0x35c5da41678e6e 0x2dea399c069036f)))) (q (q (q (w 0x59c34f87430a5a 0x96c4c44167850a 0x27523a1c34f0242 0x9cc60081ff00d2) (w 0x5dc0b986f30646 0xaa4143818d0e86 0x754488830d054a 0x84c14c876c8f67)) (q (w 0x12ac1c484830dca 0x5dc4b38c0d0966 0x1db60ea87b30e56 0x1de23a1cb2f0e85) (w 0x30640c681ff0452 0xa1c2e28299054e 0x75440785e103aa 0x8a418687428453))) (q (q (w 0x46c09080dd00a6 0x8a23a1c1d502ee 0x46c09080dd00a6 0x220c2e288da8f67) (w 0x121c0ea880f0452 0x8a439989d48453 0x1ecc0b881730de6 0x16e44d94229890e)) (q (w 0xc8c1528ac70a3e 0x7543a18229061a 0x6ac43842298bc2 0x256c007473389c2) (w 0x306454386eb134e 0x203c2e282990536 0x1cac39881771092 0x75431185e10452))))) (q (q (q (q (w 0x309a114c2850eda 0x11e431284810dca 0x8a634f82288903 0x103c4f389830c05) (w 0x171c152830d090e 0x1bae2f0880f050e 0x3c3798487036d 0x4740bb817300a6)) (q (w 0x37408481030236 0x113439381d50dd6 0x1aba0dbc5cb0832 0x1b5a357c07302fe) (w 0xd1436b46eb974e 0x46c0708bd68e87 0x1db61528aaf068a 0xa14293869f036d))) (q (q (w 0xd820b3c1670452 0x5427741b78732 0x18942528b908453 0x1cda142c4790bc2) (w 0x18c028416782ce 0x1f8c14c82d68f67 0xc341a387fc8fcf 0x1ff614582a4868f)) (q (w 0x1fca0b3c1670e01 0xa24161811b068a 0xa14395487f81ce 0x59c43f80e713d6) (w 0x87417b866682cf 0x2aec3f98241160e 0xa2432b8a21058a 0x31443d488381ce)))) (q (q (q (w 0xaa410b834e90f7 0x121c618495b862a 0x96409b816a92cf 0x1c0209bc3bd0776) (w 0xfc213416782ce 0x303a4c4c0eb058a 0xf0c1c449a7890e 0x21441ac851d0a36)) (q (w 0x16fc2f285e3082a 0xe224d9c52709c2 0x5dc1a54aed86b2 0x2e461b08a9e965f) (w 0x15a5dac0390461 0xfec22f405781ca 0x29c222fc4870bc6 0x2aca0c7c195031e))) (q (q (w 0x212a527c52d149e 0x29c631784451416 0x29c2559cb2903ed 0x2e42538c4450f1e) (w 0x54c1958ba900f2 0xa240c74b29890e 0x12062408736831f 0x269a4b3c5e112cd)) (q (w 0x178424386e5184e 0x4ee09d83889723 0x962240c4810e91 0x161c042871904e6) (w 0x1bcc151814f031e 0xcbc0b88173068a 0x6e451083330662 0x63e14480e7058a)))))) (q (q (q (q (q (w 0x190c56c8ba715d1 0xccc0c7811f160e 0xa241428a21058a 0x2dc281848101ce) (w 0x59c0598487016a 0xa163118966831f 0x2884162833315b1 0x120614480e714ea)) (q (w 0x9cc042834304b1 0x5f40a7858703a2 0x178454386ee97af 0x1d3c059848717ae) (w 0x5f4469814e97af 0x1c543ec88ad0b8e 0x2ed25fcc487089a 0x2ed62118425091e))) (q (q (w 0x2cc20c8bf9023d 0x2fe60bb8bd7096a 0xd0416885c716a9 0x303406e8bf8981b) (w 0x2cc20c8bd705ea 0x2f5e0b3818f096a 0x1202559c26d1565 0x113439b87d907e2)) (q (w 0x79c25a85030832 0x120605a80b70166 0x47c5da83f116a9 0x1f660bb84b50832) (w 0x45c3a08ab30e25 0x2cc0bb87d901ce 0x140c24080b5016e 0xa145eb8167031e)))) (q (q (q (w 0x15c44274117988a 0x45e08b872682cf 0xa60148025011d 0xa8a0c7c3f30845) (w 0x2c3a240cb5f002e 0x5f40a747d987ea 0x3b41fa84229567 0x26c5af40ed96be)) (q (w 0x1094247836a961f 0xfd404d86990846 0xdc02e8adf0c96 0x9b45c181f103ee) (w 0x45c380405d950e 0x14fc1e68824822f 0x3092325c5fd09b2 0x9bc3744699804a))) (q (q (w 0x20c047426f84da 0x2ed61de838896ab 0x3ac4ac4bd78732 0xf8e1f1838892b3) (w 0x60c318844708f9 0x2fe644a845888fb 0x65436586390551 0x303624087f28c73)) (q (w 0x16fc607c3611495 0x149426c8a37146a 0x11e431780d10252 0x1e3c538889b16f6) (w 0xa2422c41298892 0xaa41468970946f 0x29c61fd840e92e3 0x1082105c20b0d4d))))) (q (q (q (q (w 0x39c42246a78b6a 0xcee19d89fc96f7 0x16a260dc3fb0b91 0x15761dd855d044e) (w 0x16a62f0834314d9 0xa2459588bf08b1 0x2e3c2f18aec917f 0x2cfc20a45e3936e)) (q (w 0x157440249b789fe 0x27ca2aec57f14ce 0x122c5344a67892e 0x12cc5cf4a6d865e) (w 0x2ef42c182129657 0x15542de85e517be 0x2c1c32145838a62 0x18722f2c0b5016e))) (q (q (w 0x179433b4b3f8b52 0x46c08f83330662 0xa240738a2115de 0x11e44f38c0e8bcb) (w 0x160e2c185e2971f 0x178e22383fb144d 0x289e22381891549 0x16240ee83710a41)) (q (w 0xfc453e89208b13 0x1fcc19780b3082a 0x306253ec0e71442 0x16fc5c74bbd8a4e) (w 0x260c2df8a4a971f 0xabc06d88d70c02 0x23bc3e481f691af 0x1e3451a8b8e9307)))) (q (q (q (w 0x11e42794a3588f2 0x5143e244f3888a 0x1284558414588f2 0x27f45958c1e9497) (w 0x178445f87149563 0x25c422c4b2b8e96 0xe5429f87c3061a 0x6540e083ef131a)) (q (w 0x30bc39e43958e2a 0xe562ad8b2b072a 0x2a6e38e8a9b08b1 0x27ca595c5e112ce) (w 0xa2459587690a9a 0x1f0a595c55b0bc2 0xfec29f83890aba 0xa1c2db8abd09da))) (q (q (w 0x1c7454d873f032a 0x15762ad85e109c6 0x641be81f30c85 0xaa42dc828b051a) (w 0xaa60ca84590d96 0xd241548b730e25 0x1574542832f1542 0x1cf22aec3951656)) (q (w 0x2cac2ae87691722 0x1f543884395872a 0x18745cf8bf68abb 0x1c9c2a685710e23) (w 0x156c2f0855d125e 0x1a5419d83888abb 0x15345d08b9f08e2 0xa142ad85e10e5e)))))))) (q (q (q (q (q (q (q (w 0x12ac5d042858aba 0x30ec4fe838908e2 0xa162ad82850e5a 0xcee2f0854d0e21) (w 0x1cdc14c83390279 0x15fc34a880b0712 0x1c9c2f0833b0b02 0x4f61ca82850ab6)) (q (w 0x2fe2142c7d50e59 0x18043ce830d0a7e 0x3b219dc5e1032a 0x121c4f843959706) (w 0xaa4398413d827a 0x1cc2154c26d0ed6 0x165a19dc76b0676 0xcec238c53f14a6))) (q (q (w 0xaa41a4832f0f3a 0x4f438a87d5061a 0x9142cb42a9890e 0x244219dc9370cba) (w 0x1b045af42a98552 0xa244ac8b03037e 0x2860df87f30142 0xa022aec7d916bd)) (q (w 0x1e541514281844e 0x2e543ec82891312 0x30bc05087408d2b 0x259c24487310ee2) (w 0xc342f0871f0faa 0x30d2050c13d0552 0x1e7209ec6950512 0xcbc243826d08e2)))) (q (q (q (w 0x1c54186826d0692 0x2ea050c9110142 0x34c20a4471848a 0xd2c1348b948d2b) (w 0x188c0504711869e 0x121c06c8b988e5b 0x1e564ca89468e5f 0x1b2a3cec94b1319)) (q (w 0x1b2e0ca845912e2 0x4aa145c28b08b1 0x121c5cb47c380c2 0x24be02c8b4a9223) (w 0x1ea249bc05910d1 0x24b21b2c57306ca 0x5d44b5492d81b2 0x5d64a384bf097a))) (q (q (w 0x45a496c4871259 0x20c554494b8e5e 0x3345cc872692cf 0x1d3c1a386cb12d7) (w 0xfcc2108423007a 0x5c42f085eb128e 0x25c625e84610982 0x1b1e363872f0e61)) (q (w 0x5c41cb8393104a 0x25c626084bd12e2 0x654362850700b9 0x176136859710b2) (w 0x6444c68a771269 0x165c122805d1282 0x108c301803d0a7e 0xfcc18682f70842))))) (q (q (q (q (w 0x12ec3508889069a 0x17613685eb08c2 0x244429f80b30d89 0xdc365830d0c06) (w 0x9b442c819503ee 0x121c0fbc5e112d6 0x1c54396874f02f6 0xe340b886c68977)) (q (w 0x12ec1e98ad30722 0x12ee396871512e2 0x5c423081f70e9d 0x7de1bd84c1097a) (w 0x12ec0fb83cf0e9d 0xa2a0fbc7150e5a 0x216411d8b33174e 0x2c4c1a4423b904a))) (q (q (w 0x121c2b885e1068e 0x130c3a7826d147e 0x123c24585eb128e 0x2840fb8623091a) (w 0x150c412428b8e2a 0x188c145874f06f7 0x2e9a145c0a10e2a 0x244225dc8590482)) (q (w 0x22240bd830d019a 0x1c5431185e10e9e 0x7dc14584b90142 0x130c42283da83ef) (w 0xe044a386ad1696 0x1b244b4428b8ce2 0xa2c02c81970242 0xe441c684f08517)))) (q (q (q (w 0x1e743b843db8986 0x6543658117061a 0x23bc4934507853e 0x258c0be82d7031a) (w 0x364194872f0526 0x1d041a085070e62 0x108c06e803d01ce 0x1c2c0ba83f30842)) (q (w 0x178438a81f70bd6 0x264a0bac5cb0e5a 0x38434b82311322 0x108c5a5853f007a) (w 0xfcc0cb86030842 0x11844a3805d061a 0x17ac25f84c11112 0x2c84575405d84da))) (q (q (w 0x6e437f83950682 0x1c2442c88270382 0x1cbc08b86fd05ea 0x9b402e817102ee) (w 0x178438a81f702ea 0x24b408b405d8b96 0x1ea437b877102fa 0x13041d783b307a2)) (q (w 0x1c220bac70b02ee 0x13040b881771296 0x5d60ba83cf06ca 0x1c2c0e0c3d306f5) (w 0x5d402e8ad302ee 0x17639681f70e2a 0x5d638581770515 0x5f449684bb0df9)))))) (q (q (q (q (q (w 0x1aaa118c6e70d46 0x12ec4c8831d0a8a 0x19c435186930cfe 0xbdc246848f15e6) (w 0xd342618231032e 0x2a1c4a3826d1112 0x123c2f081f702ea 0x17424687150e5a)) (q (w 0x1cbc37e41978bd6 0x5c40bb84b90476 0x17ac0ba86a3032e 0x123c396871503ee) (w 0x1cc202ec05d091a 0x5d60c6819506fe 0x5dc0ba899507b5 0x1cb402e81c10e16))) (q (q (w 0x1d2c38a85cb03ee 0x5d617d85ba80bb 0x22320cbc7b10141 0x3741c4854d010e) (w 0xcbc3bc84230ac2 0xd34186844f07e6 0x1bbc13688890d42 0x130456983cf0e2a)) (q (w 0x2a1c02e85eb097e 0x5b20e0c1970bc2 0x21419581f78f46 0x2f4559830d0686) (w 0x1bbc4448487019a 0x704245817b0e2a 0x7060cb85e1150e 0x87402c8b830039)))) (q (q (q (w 0x19bc31d83550442 0x39c19a86870d22 0x165c122870101c2 0x108c210853f007a) (w 0xc3417b83f30c06 0x9b4444834d0d42 0x65c1e785e10e2a 0x12fc2608ad308c2)) (q (w 0x70402e84e50bd6 0x165c0df8ac2803b 0x1a2c36c833503e2 0x1a8c103821d0446) (w 0xf4c17b833b1256 0xd3418685e10f8e 0x1c543d8826d1112 0x17ac00e848f091a))) (q (q (w 0x7602e84e50142 0x4f45c682090669 0x1aec39386850d9e 0x180c23483290d6e) (w 0xd1c29f83970692 0x9b42f584bd104a 0x21ec2a681f6807b 0xe520e0c5fb0ac2)) (q (w 0xbec152800f0066 0x1cdc3d283350ff6 0xca41a48727027a 0x1a2c0e08603061a) (w 0xf41e6892b0fde 0x2acc11c80850686 0x5dc0bc81710dde 0x33427285e104da))))) (q (q (q (q (w 0x6344938acc8067 0x29ac27c84ff0a76 0x12cc2a68aed0ac2 0x108406e836302da) (w 0x84404283430846 0x2acc22783f3041a 0x5c406686ef0066 0x172c2c7826d02f2)) (q (w 0x7438a81970142 0x5dc380848700ba 0x2eac3bc4033803a 0x28fc41285710a7e) (w 0x188c2f087150e9e 0xcc25c848b0142 0xc34606401d803a 0x15345d040338c02))) (q (q (w 0xa24019403d8e4e 0x1f6408984870bc2 0xf2019c2891312 0x188c019855b090e) (w 0x334551814e8067 0x15345dc8080807b 0x121c3728b9d0dda 0x5c40bc86230ab6)) (q (w 0x1cdc61081ca80bb 0x17401984bf08c2 0x1bba019c033003a 0x1cdc16f80f91402) (w 0xf4377405d82f2 0x1d3c1eb817b007b 0xf34019801d0103 0x28625f84610982)))) (q (q (q (w 0xa243f989890901 0x2ca418683290e4e 0x33408987d90dde 0x2840b8803302f2) (w 0x17600e80a100ba 0xf3423089f10101 0x20600e84c1097e 0x3c07b81cf0f65)) (q (w 0xeec1dc8073017a 0x2141398735011a 0xf4377806d1566 0xcc2438179019a) (w 0x7425a808102e2 0x117c1c4403380ba 0xc341a5832f13fa 0x176311855b0396))) (q (q (w 0xb1419983310ccd 0xb944f440818f36 0x130c2d6834e8143 0x188c46c8461061a) (w 0x14c42aa85e113e2 0x188c5cf89a6817b 0x37440b413d8bc2 0x14820e0c259032f)) (q (w 0x19b45e541f78b7a 0x2f1436a86db0c76 0x66c2da84dd1736 0xe4c1cb879509d6) (w 0xe5c2ca874b128e 0x17ac02e874f128e 0x123c245801d03ce 0x130c2308033091a))))))) (q (q (q (q (q (q (w 0xd0c0e0816c840f 0x1bbc1c4814f010e 0x33422f857104b6 0xe5c0bd85950b36) (w 0x1d3c4a38a870716 0x130c2308207017a 0x123c245801d0bd6 0xa242f08033091a)) (q (w 0x122c243805c817b 0x2e9c388405d8066 0x1d3c1e98bc90d46 0x123424780bd00ba) (w 0x122c09e405d8066 0x4da0e0c033017b 0x9cc39a816d032e 0x1b41068343010a))) (q (q (w 0x334377803d029e 0x5c40bc81c1090e 0x7425a828900ba 0x1c9a01ec0330916) (w 0xf601e801d0142 0x122c01e8bbb0e6d 0x251a019c01d0066 0x191a01ec595072e)) (q (w 0x105a02ec0b7016a 0x364243894f0f12 0x188c30240a1889a 0x53e0198700826f) (w 0x12fc21183f3154d 0x106c5bb41978982 0x2b845438577113a 0x65c247848d0bbe)))) (q (q (q (w 0x18dc32186d50d6e 0xcc45838ad90c76 0xb1405b80b50666 0x39c4f58a21023e) (w 0x740f385eb029e 0x1c020cbc2890bc2 0x65e019819702ee 0xca4050c0a10ef1)) (q (w 0x443ec89728383 0x4f40e08730840f 0x178425a85cb0832 0x47c58382070916) (w 0x65c0a780e713d6 0x130a09ec01d0066 0x704393403d807a 0x172c20c813d0b1e))) (q (q (w 0xcc2f0801d096a 0x27c4050413d832e 0x1bf439784870652 0x65c09e817102ee) (w 0x12d42e584190bc2 0x19aa050c033003a 0x268416b413d8d3a 0x2b8a0cbc1b90a0a)) (q (w 0x9a416b88b1050e 0xc8c1a781cd0b26 0x202a0e0c1e7061a 0xa4c16c83271346) (w 0x16d420d8508840f 0xfd405b8ae0843b 0xd9c211811b023e 0x28439b4221884e))))) (q (q (q (q (w 0x24846088bc28463 0x72c1868b2f065e 0x1d3c0a786230ab6 0x1a820e5c4bf08c2) (w 0x1eca11dc42107e6 0x704195800f03a6 0x113437783ed02fa 0x65c1a084b50b96)) (q (w 0x10741a086a108aa 0x7420c85eb06c6 0x178454384610066 0x38407280dd079e) (w 0xf3c569823b029e 0x12fc54382210462 0x740f3814f0982 0x1c9c0e585e10bd6))) (q (q (w 0x21a40cd8228832f 0x45c0cb874c8383 0x1b0c42341978066 0x48420f8b4b0026) (w 0x123c01e41cb8236 0x19b40e5403d891a 0x2dc05a8b6a8397 0x24ac01e41cb8396)) (q (w 0xf610e81cb091a 0x2f63a780bd032d 0x1784245884f0e6d 0x65c05e803d0ae2) (w 0x740f380a1029e 0x734468403d8bd6 0x1d3401e87268143 0x1f92019c033022e)))) (q (q (q (w 0x2634275818d06a2 0xf626e86030a7e 0x2cc0d08849112d 0xa4c1038a57109a) (w 0x74019823105b2 0x54278401d829e 0x5dc00e40158026 0xe6427c401d829e)) (q (w 0x1f52019c3e9073a 0x743a440bd8c62 0x192c18687f8829f 0x111c13685e10f8a) (w 0x11e438a874f0e02 0x1c9c5818b7c832f 0x53c39681970e2a 0x65e0a786250faa))) (q (q (w 0xd3c1e681711459 0x1f1429f830d104a 0x9b423c8a4d0c4a 0x53c0cb871d0ee2) (w 0x51426c41978e5a 0x178431287d30f1a 0x16a4532414588f2 0x16dc5b041cb8c4a)) (q (w 0x8761fd8856840f 0xb5a110c10905ad 0x11f40a242298086 0x8c60a78145888e) (w 0x8ee23c817f17c9 0x190a118c2310e01 0xa945ca80b5016e 0x1794144834515de)))))) (q (q (q (q (q (w 0x38453f428b9172 0xd9c56d42fb87ea 0x5d2193c8b10f52 0x1a9419a83f305fa) (w 0x1e003863d0d12 0x5d60728367084d 0xbec1c4838b000d 0xcbc30684b30956)) (q (w 0xbee1fa8abe800f 0x1c17ec167064d 0x1e39d84dd16c2 0xcd60e080b70e85) (w 0xd940ba82fb000e 0x1e14584dd16c2 0xcee14680b50ed9 0x19ac19d8335064d))) (q (q (w 0x22c43d48367038e 0x1a0e3c4dd16c2 0x15c4433861f0916 0xcbc2f0828b038e) (w 0xca406c803c800f 0x1c01ec72b090e 0x1e00e85e103ce 0xf600e8a210079)) (q (w 0x5c45d480a10645 0xd241a580b304b6 0x190c2b88ba70dd6 0x1bcc0f382fb064e) (w 0x28639d876316d2 0x82a0e3c2fd0e75 0x16ec15282f908ae 0xa3405a80a515de)))) (q (q (q (w 0x122c0e383f501c2 0x13740f385eb0142 0xf641a340a18bc2 0x1bac36b83530d66) (w 0x66c0e080b709de 0x17841b284dd0142 0x59a050c76316d2 0x40ba83270916)) (q (w 0x17840f380a1000a 0xc8c4a640018e76 0x411c82630aea 0x1d8c2f0803d090e) (w 0x1f843954001803a 0x1c01e873b0002 0x8ec00e87630bc2 0x60cb82310bfe))) (q (q (w 0xc343128a7d1715 0x743af84790f8a 0x8cc2b583a3050a 0x11e452686250f8a) (w 0x17fc00e80010ebe 0x160c5f340018462 0x2bb44da400788f2 0x18942238a270bc6)) (q (w 0x1fcc059870108f2 0xf623c87c5061a 0x189451385e30711 0x286526856108f2) (w 0x18942b084990c35 0x1bfa052c5e1149a 0x158c01e80a50fc6 0x40a78a4d0142))))) (q (q (q (q (w 0x1e3188006807b 0x187c007824b1799 0xe2420a84ab06be 0x171c1a18b510cb2) (w 0x2a7415b8bed0b82 0x6a406982e511c6 0xf4382872b017e 0x28400e81970002)) (q (w 0x249201ec7010002 0x18942528b3f04d2 0x18f43a78673149a 0x70c19880b5016e) (w 0xa24510887f1172 0x53c0038b7d08f2 0x60008197007a 0x53c23c8b790e4d))) (q (q (w 0x129409b40018002 0x43b084790476 0x16fc48a4007803a 0x135201ec17f1222) (w 0x5fc42b861d176a 0x18940e584a50b52 0x11e40038a4d0ac2 0x600e80010ec2)) (q (w 0x1e28c88750a35 0x172c15e82f313d1 0x40a28116803b 0x246c15c40a5829e) (w 0x2f405240bf8c06 0xe8c30140bd829e 0x77c11040bf817e 0xca423c803c81c3)))) (q (q (q (w 0xf605e80a5029e 0x2f60ea82d9162d 0xf605280d90079 0x29630184f70571) (w 0xf400080a1022d 0x76050801c828b 0xb5a0b3c1b11619 0x7c43f181b913aa)) (q (w 0xa4c0c681af0362 0x291c3a7826d06fe 0x1c5400e87370652 0xf42e581450142) (w 0x53a00ec14f08f2 0x92c0ff40a1828a 0x214410988db0f0e 0x29619480a4828b))) (q (q (w 0xa5c14a8145001d 0x11e44d980a4828b 0x6a45d98145029e 0x149c3998bdf0142) (w 0x401e84e1003a 0x1d44000c0a101b2 0xf6320867a803b 0xaa2050c1771445)) (q (w 0x2fa00ec01d0c42 0x253c20b85bf0b8e 0x3644f483290b9e 0x5ec09940a5890e) (w 0x5161e1858c817f 0x307421b82510a2e 0x53e30d861d0b7e 0x1e1c16a860f0ba5)))))))))) (q (q (q (q (q (w 0x65e294898082eb 0x7061fc8439085d 0xf7a0ddc1bb11e9 0xec435341c78946) (w 0x9f410941cb9336 0x6ec49482c48417 0x8c614480b5016e 0xe141c386bf07d5)) (q (w 0x11b42698185099e 0x138434685208477 0xa161dc838884fb 0xde210ec4730439) (w 0xdb428c428b8856 0x4408d42a98b0a 0xd9c4374011823e 0x99448e41c5838a))) (q (q (w 0x123c005838084cb 0xc44130867914d2 0x58c1a5834d0632 0x28c4c2867284c3) (w 0xbf65ca834885f3 0x1462193c5e10c05 0x2bda19ac4e10a4a 0x30d219dc8f9009e)) (q (w 0x157407643458636 0xd1e231838081db 0x47c01b80390a19 0x3643e84353933a) (w 0xd9e4bf834c86ab 0x47c1478037100d 0xd9c16182c70022 0x149427e43799276)))) (q (q (q (w 0xdfe001871686f7 0x11621cac6331411 0x26ba1d8c289062e 0x11842fb43b384da) (w 0x11ec0a943bb882e 0xd4427483ba879f 0xf141e48a8e8777 0xddc21b43c982da)) (q (w 0x186c30e85bf0afe 0xf661dc837687a3 0x187431a85e10c3d 0xf7e231890487b7) (w 0x2aba1f5c32f0e51 0x283a0cdc19b112a 0xe6c269441b8a4a 0x10762ec88c48737))) (q (q (w 0x111420fc47b143d 0x43440744218c52 0xd5623d8354889f 0x104a22ac10d11cd) (w 0x1dc0a544578876 0x11a62a086c488bf 0xc2418d81991749 0x13fc11588b688db)) (q (w 0x111c5ad4481846a 0x172422e83888933 0x28e222ec4e106da 0x59c4b184fd0a46) (w 0x138452c835f0362 0x298c1fe83068947 0x12ee2f38c1a8973 0x30e211dc6250475))))) (q (q (w 0x111c20f44bd80ce 0x28844b9441f8c56 0x2d8411f44e981d2 0x13d4209423f89ba) (w 0x13be15d84eb8742 0x223a22cc7ff08b1 0x65462144f182f2 0x13cc42544f5816a)) (q (w 0x26e42e844f3888a 0x105c3cc85bf0746 0x119426144f78822 0x150e01787208a0f) (w 0xefe04b83bf0119 0x1516297855709f1 0x29122aac317103d 0x55d8952)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979533911),(1,8412530502476195242009),(3,8781695141208057888974),(5,563003284902903825),(8,17593863946245),(10,59380405968901),(14,139103523110999),(15,7674638256168252850309),(20,7674732831760427630725),(25,72544109497576526230200526),(30,167679415926828),(32,7969822190145161560199),(40,7305658333200229924999),(42,144128933447737351),(43,391835709717291015),(46,1842001386330562566),(55,92369178460297),(56,131953274978448),(64,252556392699817353217094893574),(78,1139543211775549621),(80,436896996301938696),(81,68725651120160),(82,9482766001497739919541),(84,9187550532977523703905),(86,137454121574547),(88,14429888659),(93,283758665985802284),(94,1040435979809628329),(95,972878684850651272),(101,828761848916770969),(103,1031424932129742981),(112,1040435979809603719),(116,47832917008403),(118,3468379712220525805572),(119,8892262985418631422092),(128,122060220588185),(136,7674638263316085088398),(139,1139537711398584407),(145,9187550532977523704007),(146,140754200363233),(148,1139547610426384537),(155,139104395968732),(157,9224371956932157210771),(158,2679079),(162,1080995317645107374),(167,77380107892408975294390422),(171,1004423675800354956),(174,1004423673317326988),(177,563003285842878496),(179,1062975421308903557),(186,616564265784881550394473627798),(199,51683154124822),(203,136905372786904),(205,486444288650149893),(207,722987208006830026910370938884),(219,125358352932996),(221,17531453724441157293981700),(224,123709958054086),(225,56628540227631),(226,463918594066161671),(227,8302025743848468381841),(228,10847144917140509089798),(229,463918595811434566),(242,1035927981732978822),(245,120960709066933),(246,1318928),(247,234199826416320516),(249,391858250309730311),(251,1130534363857469606),(252,136904768397465),(259,56629077106735),(261,1085469776657367185),(270,219),(272,855784546461073543),(276,7010587004608040738951),(280,982941922646356913473246666773),(282,1067474069577007252),(285,1139534415682822360),(287,56631627210784),(292,105015844151468),(297,123709689569425),(299,75566719199019676841803926),(304,309514329482483445723344085009),(306,68722496970784),(307,32988368994321),(311,92368641335345),(315,8892267488468502978696),(318,71939609694265668510605484),(320,1080967826297438376),(321,131956429430928),(322,119860794851527),(325,1035947224662728838),(340,1044962122311327951),(345,846777897163571333),(356,8560320698774472663204),(380,1783494178089844768),(381,51682885181459),(382,1819487238497894444),(384,1135011022027194523),(387,124258908332187),(388,563017031214342189),(389,4095636594410358423596),(401,16980091054),(403,139104060407996),(405,990895282853126277),(406,15973728443),(410,1121527164602982598),(411,828762948898046100),(413,132506655170695),(418,562979093835259945),(419,15053106167432971141196),(425,3800484196624749502471),(426,15101255861),(434,508963389520404559),(435,279253416621113366),(439,8191322758109539254407),(444,2287643987310893277206),(445,9187519006130528878756),(446,222105241526313),(447,68916667739741308687400985),(448,224306412503116),(458,1121528813870391512),(461,77379554490087315038904480),(464,118761350340756),(472,563005482449936425),(473,563012083211083817),(475,62128782958640),(477,65287455058441276850929701),(479,7637744768020833730696),(484,8191322756459131043990),(487,1013413280990003340),(488,633898146381248673390049542278),(490,1130504673687797908),(492,126457864577158),(493,9150666055327424430270),(495,68726725288027),(497,1085491219885859022),(501,860256254814494745),(502,16980312211),(503,463926291520200745),(507,76171551124778208997392574),(511,120411020517574),(513,136901614051380),(517,8560320698775277699221),(525,1121523316178034904),(526,1130472233530859580),(527,16175079577),(528,2040033),(532,1121523865665052825),(534,77380034145969475148890263),(537,972895731106570390),(544,15101255833),(551,118209782366374),(554,8191322743263783551121),(555,1121514518809706644),(556,4612140932571314167849),(558,571997517086064444304044474523),(559,6936754982421592703121),(563,432396697558720590),(564,4612194980714175078420),(566,563012082606710829),(567,15101305038),(568,499934197147156524),(570,16980336855),(574,139104395993241),(575,123709890969806),(576,69219342092158518741434516),(580,1153060609606852813),(585,1576312102623821902),(588,123708212715668),(591,15101255888),(593,41875712476804072290849526162107039877),(604,1017916332270862483),(605,15168397490),(606,84122438606985),(619,77380439947316950446899353),(623,224307217989731),(628,26296424220595049344319492),(629,1049457474527338644),(631,70427898931851280143261844),(632,53330340814865),(633,9445872513350320791700),(634,454892702174224403),(635,77380587629365827590619284),(643,563003285104599072),(647,495452588557656105),(650,136904768299161),(655,1044962120431952038),(673,120960775921797),(674,9187564042126802657476),(678,1827020),(680,563005484933161020),(682,68723168157732),(685,140754468872397),(686,120411020517526),(695,9298244508218461790415),(702,8892375605650314879142),(708,1040455772629491847),(721,77380144857964065217847501),(722,69521425955105635693084806),(725,9445818460808339390640),(727,9224371940433240883248),(758,68723436609568),(759,130857119236286),(761,8389492795),(764,53330340872209),(767,2072817),(772,97866602414227),(773,1499283),(796,8117540225481078906921),(798,218254266122244),(799,131406002446487),(800,213858904293420),(801,222652312633348),(802,563009333827764284),(803,224851335888900),(804,7748447747163028619411),(806,3252489),(807,3350793),(809,122060220711062),(810,3318037),(811,30240126828564),(812,16980353230),(813,1837515932202229766),(814,3320765255823988736044),(815,14315123785353289572356),(816,3252517),(818,3350821),(819,30829748429675369062522886),(820,3252519),(823,216057927548972),(825,217707194990636),(826,432397797070323788),(827,222105241501740),(828,224854020571180),(833,1026939476390346884),(839,999917328869679127),(842,990907379897245849),(844,65289263100601720005361797),(845,3252551),(846,3318087),(847,16980385975),(849,222657145061452),(852,8523368657784918950023),(855,8301732974134400450693),(856,981903480117117076),(858,1121528813870366817),(860,9445804950009457393862),(862,3318111),(864,47832447107091),(869,3726584609449915523078),(871,3285357),(872,140753663410348),(878,18135842856281025699545094),(879,68915560935102388437680265),(880,100615582834820),(881,8560329705973257527465),(904,1819516375891632160),(914,8560320698775479451781),(916,563003283896442905),(921,1044962122512277637),(922,594278926303732227210487120008),(956,139105000063164),(957,101167217877125),(958,855784546662424726),(959,846777897163497605),(960,972895731106570438),(961,463909248217432086),(962,923346238124015764),(963,1071984270166614182),(965,140753462083795),(966,77380587633869427754893521),(967,1139547611097522392),(968,51682885394454),(969,10000318596),(971,138003475005588),(973,34088551882774),(975,1761433),(976,846776246486589580),(978,10268893316),(979,139104932954332),(980,60480052568134),(981,14563606552),(982,1013430876531761305),(983,427891448395448396),(986,8302007694811517321352),(987,1564844),(988,14563876960),(989,139104932921560),(990,101167352037526),(991,101167352135830),(992,15101255830),(993,55616491349509745386070151),(996,83572547723273),(997,132507191689388),(998,103366442524819),(999,391858252256043033),(1002,17181941941),(1003,9445872497403912134830),(1004,51682885427219),(1005,14832845006),(1006,1810638),(1007,105015844151461),(1009,12819292332),(1011,842273747176308886),(1012,8191286718314249896081),(1013,136903963369620),(1014,12147925126),(1016,563012082607030325),(1017,32989040254996),(1018,62128917020689),(1019,62126568054816),(1022,32989308690452),(1024,9224444015615572066342),(1025,34088551882790),(1026,140754468847838),(1028,76171182117838041390874820),(1029,139100905971886),(1030,454892702644117542),(1031,100617260679318),(1032,563003286044147789),(1033,67102393575601130919706694),(1034,68727664902197),(1035,91812912316438),(1036,76171182117838041390874757),(1037,563012082606932016),(1038,100615448477828),(1039,32989040255012),(1040,67627213692964),(1041,828762948898160788),(1042,62129655382057),(1044,1126024165750956215),(1045,824253301151441046),(1046,633898146676441616215547707565),(1047,16845750444),(1048,9445818464106941382829),(1049,136905372795095),(1050,68723637919776),(1051,68723033899040),(1052,423386198426705945),(1053,30240126844950),(1054,68727664943149),(1055,4612194978515151822873),(1056,118209849516210),(1057,131956697178221),(1058,436871705521209361),(1063,137454927200439),(1065,218258158952452),(1066,12685058222),(1069,1121499673590669445),(1070,828761849185280148),(1071,118209782145156),(1072,1121500773102297238),(1073,55617339886178502481190932),(1074,564557484106178380711456882836),(1076,238708374114467845),(1077,136904768422041),(1078,391851654179504150),(1080,1044961022799282309),(1081,136904768413849),(1083,140754200363161),(1084,108312969494662),(1085,120958896832659),(1086,563000534983155732),(1088,62126433706001),(1089,30830818381368988665061396),(1090,72845455256526777146785932),(1091,1031445275443626117),(1092,62126433837088),(1093,990912327162527892),(1096,130299712094256),(1097,118761685811348),(1099,828762948696899734),(1100,136904768676024),(1101,139104932864184),(1103,113811198836890),(1104,7674638264415596716168),(1105,1044962122512515238),(1106,1121523316177813670),(1107,8117414164280642797713),(1108,131407143190700),(1109,8302007728900404797638),(1110,79167588868105),(1111,140754267414718),(1113,103366241173668),(1114,896317493198864519),(1116,56630687752199),(1117,8781695141208258961583),(1118,828761849185206425),(1119,633901773896041289189075361833),(1120,77380144799411771631329440),(1121,77380144799408473029337248),(1122,563017031214735420),(1123,972892978166177925),(1124,990910675210543237),(1125,1121523316177961144),(1126,846777897163571353),(1127,828761849185116221),(1128,8781474434586324025489),(1129,1040432681274720431),(1130,9335178527112722571438),(1131,5192923325111779774727305236488341),(1133,1044962122310688903),(1134,140753462124734),(1135,68915560935102388437680260),(1136,1022420481855627428),(1137,1022418282630906004),(1138,8523224525002509566087),(1139,8191178622027588354193),(1140,1126030763625996460),(1141,1076461478293684399),(1142,1139534415280095380),(1144,636369190424472543453699539080),(1145,8117414159882596286597),(1147,1080961229026295973),(1148,132506655170758),(1149,9187451426842921345172),(1150,1153054010657718444),(1151,12282405017),(1152,1153054011261960364),(1153,140752387948716),(1155,62128917037073),(1156,824258248953725061),(1157,14161068164),(1158,8117540269467785805956),(1159,5192923331761425261497770068082898),(1161,4612194980714644938793),(1162,8412706204990915911840),(1163,563009333827960868),(1164,508960090381459488),(1167,140754200223928),(1169,14429642884),(1172,1787959290313760772),(1173,1837530776884428881),(1175,15089828488003660734473),(1176,12148129964),(1177,19042611016973841802141704),(1179,238713322386694149),(1180,98530332310453589293457414),(1182,14967038156),(1183,391851654649405465),(1184,4575067281746565644332),(1185,120960776290485),(1186,70126220951332925597876358),(1188,508963386433019940),(1192,463924642386993193),(1193,8523395679932774531204),(1194,139103053660364),(1195,990910679371653253),(1196,391843407506776071),(1197,29140078297108),(1198,563012082741321796),(1199,9445858997602965242062),(1200,68725651243067),(1201,74960337607122626161082516),(1202,9445872508401847353550),(1203,8191210153272293859463),(1206,8117490733720645304465),(1207,8892267488468502978700),(1209,234198726703366148),(1210,139104396099806),(1211,140754267521199),(1212,140754267545775),(1213,101167217918126),(1214,139104395968702),(1216,136905372795096),(1217,1080947483116642340),(1218,8389361723),(1219,463924644199129120),(1220,423386197420032007),(1221,68726725247029),(1222,59380540940324),(1223,2089231806845254059076751080964100),(1225,59380540940356),(1227,33853944789819433645621292),(1228,1783460090746355756),(1231,120960709066900),(1234,130300517253180),(1235,140754468946094),(1236,1121527164670107874),(1237,9445858993754137485446),(1238,16711950520),(1239,563012083211083824),(1240,9482639882563278348436),(1243,4787215711312213245700121644335272),(1245,131404995559591),(1246,65288783476248604302254213),(1247,62128917282833),(1248,689131017068421254),(1249,972878684850626695),(1250,1049447026616762533),(1251,7674638263316085088392),(1252,9335178527112722612397),(1253,8892375604550803300525),(1254,136905372786872),(1255,136905372770488),(1256,1121526065091354820),(1257,100615448576132),(1258,12282159236),(1259,9187519006128649724039),(1260,69520245219352135872135336),(1261,1121527164602982497),(1262,1035925232349929606),(1263,1031425481885761669),(1264,1126026915805282482),(1265,563012082606710825),(1266,136904097587350),(1267,120960776290437),(1268,16980050101),(1269,53327991848980),(1270,1153054010657718447),(1271,999919526551486614),(1273,1153058959735447774),(1274,1153052361591742654),(1275,1153054010859184318),(1276,1067452079008948356),(1277,140753462108350),(1278,140753663287486),(1279,140754267267262),(1281,68723033915428),(1282,1040450275608510671),(1283,53330475032593),(1285,1153058409308528856),(1286,1013428677173084308),(1288,16712007905),(1289,122060287959238),(1290,999917878962176135),(1291,136904097587335),(1292,139104932921559),(1293,1040453574143393927),(1294,71637304344289428509073540),(1296,391847256133115929),(1298,81917643235378),(1300,1130525566757953671),(1301,123709555359892),(1303,120960775782547),(1304,138554573168781),(1305,1040457421158686884),(1306,77380587588826834210062545),(1307,454896551404675113),(1308,1135039063399170237),(1309,999919528296767623),(1310,1121523315305283753),(1312,8892253978219376681096),(1313,1121523865061089433),(1314,999919528296767638),(1316,1139547611097530552),(1317,139103724904655),(1318,16980476129),(1319,1121523313090568342),(1320,8302007711856162185364),(1322,98967322140813),(1325,132503299301521),(1326,1837528577726980174),(1327,1040457421293019305),(1328,136901480063140),(1329,99516138307731),(1331,9445858998152788189403),(1333,124809335308436),(1334,1004407726102994969),(1335,8449626711987856973988),(1336,120960977666244),(1337,563000534513369133),(1338,391858251249369095),(1340,563003835598651442),(1341,828762948495523990),(1344,436871705521192977),(1345,950360688592978068),(1347,1139548152262303761),(1348,125358017388679),(1349,136905372795064),(1350,1130525566690705558),(1352,591805464999363113123472277638),(1353,8560329705974331129990),(1354,136905372786914),(1355,1121523865061089449),(1356,131957302001805),(1358,1139536614974398628),(1359,138003474841748),(1362,9445746396616225054880),(1365,53330340872217),(1366,405366852517666820),(1368,140753663287468),(1369,1139531663681945745),(1370,1153058408301502617),(1371,140754199945369),(1372,47833453633555),(1373,391843405828882440),(1376,8560113501852780404871),(1377,1648378493358686247),(1378,1157556511042060466),(1379,137454457438383),(1380,563012082606768164),(1381,84122774061188),(1382,8523413684433733386406),(1383,9445818456959444689056),(1384,32988368936977),(1386,1121522215793647785),(1387,136903760986136),(1388,30829305680793252013326340),(1390,71939646596753318401589398),(1391,885524789128048197636),(1392,1475820599486753849348),(1393,247606143699950350403966746630),(1394,17531416839961858464342022),(1395,31133160660864922755940356),(1396,1819487238497837088),(1397,454892702778335252),(1398,125908712800453),(1399,55528894382125),(1400,846777347407683748),(1401,1783478785128718412),(1402,990907379897245829),(1404,463904850171043881),(1405,463901001410486280),(1406,1121522765952377038),(1407,37783101318059662709833774),(1408,463901001746030614),(1409,3800421122591875735577),(1410,216195324652494865),(1411,391843405828792327),(1412,549493033964576787),(1413,8449347457471455756421),(1415,108099036849946628),(1416,100617461989529),(1418,139103322169477),(1420,68723637919792),(1421,53330475089945),(1422,238717171281231877),(1423,30225285519868054475153412),(1425,22541666271249),(1426,4132570614954423861292),(1427,126457663250599),(1430,563017031214735413),(1431,53330475188249),(1432,1026941675816763596),(1434,126457663250575),(1435,62126568210473),(1436,860235361274994713),(1437,17114986961677228093904426061900455940),(1438,2089231806845364757556692634509333),(1440,68723436593188),(1441,14942326625993236824068),(1442,17531121683045630425079814),(1443,76171551124783157739258046),(1444,15053106176229332729888),(1445,1842020078028251140),(1446,68726724976693),(1447,15101255863),(1448,16778911919),(1449,68727060545581),(1450,7674566190327542120583),(1451,119989097577945141587787799),(1452,65289263105105319632732293),(1454,240189082819664412155060797484),(1455,108097937136992260),(1457,279256165937225769),(1458,391835709247488007),(1459,12027736546106338050089),(1460,62126567923729),(1461,123616465476733266517180420),(1462,8486515684439812800662),(1463,441403896880578610),(1464,1085498367181308087),(1466,71335072983970160288530573),(1469,3579060193706555678737),(1471,1008859096713429016),(1472,8560329705973257527431),(1473,26391030702085),(1474,7305658334849832984711),(1475,62127776047141),(1476,9335083949869669654692),(1481,8892362059112338210840),(1482,222105577119788),(1485,391858251249393671),(1489,8892330547111032938668),(1490,67623992074276),(1494,140752388079727),(1495,1153043561941565590),(1496,563012082606833700),(1499,6494042131851214160008),(1502,8523427210625778286761),(1503,1044962122512392367),(1504,140752589406387),(1507,1040432131384615062),(1508,62126098341920),(1509,10847144930335655264275),(1511,77380144799411771899764896),(1512,8191178623127905370262),(1513,75264155684703895750516887),(1514,5111761501465224958596606862622853),(1515,131406270963909),(1516,72544367756494956485935258),(1517,139104932823228),(1518,6382978816356022435886),(1519,9335097462319832473769),(1520,123709890871500),(1521,391843406298685460),(1524,1121523315976298665),(1525,623994323909329235073576566948),(1527,828761848916811924),(1528,463924093772226582),(1529,62129655373872),(1530,137454457053279),(1533,7342632904285098229892),(1534,463924642386616327),(1535,1121522215793655977),(1536,1040432131183337622),(1537,77380144799410672119685280),(1538,990912325283381388),(1539,9187564017384837398582),(1540,255033179546521786635035754500),(1541,224857711657009),(1544,140754468593854),(1545,8818399452329718177942),(1546,851279296895164548),(1547,423386199232012295),(1548,8560329705972452130985),(1550,1130507972356915350),(1553,79792682911547807630409732),(1557,436900846203306001),(1558,7969822202790015082632),(1561,8707854109071898083473),(1563,1153048513099751631),(1564,689131017068421252),(1566,65287897906426778783719557),(1567,136904701681871),(1568,53327991832584),(1570,16980582631)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2737702,get4 s2737702 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2737702 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34401188f10a85 0x15d61368b188ad7 0xfe4017802b08ad 0xf0c1e384348057) (w 0x10d61b688aa878f 0x14343d482431649 0x11dc601445789ba 0x88c10d834e8a1b)) (q (w 0x160e18981ba8aef 0xf613883310079 0x19f4072805504e1 0x8f433b866f0c86) (w 0x2ea02ac34f0696 0xc040a940e58482 0x18cc2674271829a 0x13841bd430187ba))) (q (q (w 0x1636239841086f7 0x4ba24cc0cd0931 0x10422cdc2e30892 0xcd22d4c3fd018e) (w 0x2d62091c4e10246 0x16b64f384130996 0x4cc20880251215 0x62423d84990082)) (q (w 0x2bc27588bc8b77 0x132c0978041001e 0x27144d840af8822 0x3c42e88bd0082) (w 0x2be05785c707fa 0x2bc2b58a830b59 0x132e31585aa815f 0x30da2b5c3591419)))) (q (q (q (w 0xc3444445ab8c52 0x177e49189528b5b 0x7d22f1c3dd07c5 0x12542f145e584d6) (w 0x11fa2fdc4d309b2 0x17ec23585fb1186 0x2374054447f8872 0xa3e14781ba8bf7)) (q (w 0xdda300c485081d 0x10da1bbc3ff1476 0xcec1ba43ff821a 0x3ec522433b91f2) (w 0x18365ec861e8c0b 0xef41dc878b0f01 0x9860bb8260877b 0x284a302c4430c09))) (q (q (w 0x125457e46318876 0xb3421b4637870e 0x12b44ba42cd8b8e 0x188c2ad463b8afe) (w 0x11560be84548ab7 0x2322311c0d1118d 0x3343da464b81a2 0x2794053800e8cd7)) (q (w 0x42c354466d942e 0x11cc602466f87f2 0x7c4b7820a8ce3 0x8641a6401f80e6) (w 0x19de2f3895e8417 0xeaa33dc35f133d 0x8641bc467d8506 0x2bb42ab83aa8433))))) (q (q (q (q (w 0x279c33687ea8cff 0x23a2342c3f90876 0x42c1b746878f96 0x13842938bde86df) (w 0x1c8c175870e8d13 0x72e1d781ca8d17 0x7ec17f82270491 0x20f42d98344844f)) (q (w 0x2dc00986568493 0x2dd41d542ff90d2 0xad41658648875f 0x95416b46498526) (w 0x195e0ed88bb04ab 0xf0c346c10706e9 0x3428e851b05ae 0xa4c1fe85c9060a))) (q (q (w 0x31c324430589c2 0x17241838303060a 0xc0e14984e107fa 0x13ec11980c70571) (w 0x13840ed8213035e 0x1722182c3030526 0x29c05582d70c22 0x1384182851b0526)) (q (w 0x13ec11982b88157 0x1a3432b4233835e 0xf0c05582330426 0xc0c182851d0a36) (w 0x2ae14984e1001a 0xc0e0ef81b1001d 0xc0c182c871001d 0x6c4182430383be)))) (q (q (q (w 0xc0c28d4305801e 0x13f2181c0ab09c2 0x17240d78233080e 0x13416b86110fc6) (w 0x138418281df0a3a 0x2ae18180ab0526 0x1f8a119c3731701 0x28e427f43038aca)) (q (w 0x2072183c2ad0652 0x6bc3f182d7009a 0xc1a203c2930362 0xe0c081800f06be) (w 0xb3c16b804d06ea 0x144c14984e1067a 0xc1e42a80ab0a46 0x144c14984071165))) (q (q (w 0x13fa183c3070156 0xe9c1c4433d880e 0x101e33d816708b6 0x11741ac83030679) (w 0x3c0838a6305ae 0xfe43f685c9080e 0x144c183837306da 0xc0e055829309c2)) (q (w 0x84c13e81db04a9 0xae212ac3030526 0x12e412a81af064a 0x40c27080c70526) (w 0xc0c454827c818f 0x9f6241860284ab 0x29ba183c31f0571 0x1f8c070433d835e)))))) (q (q (q (q (q (w 0xd6419e84078526 0x6c4183445b89c2 0xa4c12a845b001e 0x13841ac833d018e) (w 0x36c203800e860f 0xd6419e80c7060e 0x12ec1c4430789c2 0x77c29084078b0a)) (q (w 0x138414983070606 0x158c19082548607 0x6c40b384a30572 0xc0c00780db019e) (w 0x149414984e1060e 0x2e22055c0c70156 0x305413e40c7835e 0x1f8c3448167953a))) (q (q (w 0x77c05584e105ae 0x2a7212ac5610bc2 0x178413e430389c2 0x30541158bbc84fb) (w 0x2ac270830304fa 0xe2412a82990ac2 0x2294526844c8457 0x8ac02680fd021e)) (q (w 0x3f61c481df0ac2 0x133440783411781 0xb52115c4770756 0xfe421b861505ea) (w 0x1484452822b089a 0x138427f8a5503be 0xa0a115ca5f0156 0x111c3ed83ab170a)))) (q (q (q (w 0x2bb427f8a550456 0x138452f83890156 0x8ae007810903be 0x84c3f1829901c1) (w 0x14842c3822b0aca 0x3c1c481df09c2 0x95657684f88457 0x1f9c109427d8aca)) (q (w 0x28cc5df81a50607 0xbd43de43078a4e 0x1340558aed060e 0x3c115844503be) (w 0xdec4fc89d08643 0x1134527845b95da 0x1341b980ab0642 0x19f2190c00f0456))) (q (q (w 0x8942b284850e6a 0xe240558a550366 0x3c1158049008a 0x1176190844715da) (w 0x14443f18c1d168d 0x117427f84fd0aca 0x13845768449088e 0x13407e838903be)) (q (w 0x3f6190800f0456 0xb8c29281751169 0x2b020bac04d03be 0x1176293882b034a) (w 0x8ac026832101fa 0x9f41c440fd801e 0x77c5df830309c2 0x26da115c00f009a))))) (q (q (q (q (w 0x131404783a9074a 0x18d2047c4c9098e 0x964038808f153a 0x18642e382990426) (w 0x1f8c60e82d70c3e 0xe2405584e10366 0x11740ba8049008a 0x144400781df009a)) (q (w 0x13840b340498456 0x1242b2845d0156 0x1340ef8c1d0712 0xd641d7408f801e) (w 0x23c31a84c7098a 0x138460e861f0c32 0x1340ba845d0156 0x1594115851103be))) (q (q (w 0xd0400783890092 0x23e2e386008093 0x1f8c17a856513a1 0x2bb404782d717f6) (w 0x3f41c481df0156 0x126024800f009a 0x1340248aed060d 0xdea024c00f03be)) (q (w 0x13845768255143a 0xe944e8408f8a4a 0xa643ef40fd8752 0xe401b886c82cf) (w 0xdac09e81c88073 0x16f42f48c18827b 0x48e292812282eb 0x13a20e4c0f70f85)))) (q (q (q (w 0x2f8c1638011007e 0x1cca115c0e7127e 0x13414542558a4e 0x8ee24b823a8517) (w 0x13ca181c4a90c09 0x12842d543078c5e 0xebe25683bc8753 0xf221dec4470cd5)) (q (w 0x35c58543c98966 0x4f601f813c88bb 0xd9a241c17d11cd 0xb434c43678666) (w 0x28c411a82708947 0x18ac2f38a66846b 0x12e63f188fc8953 0x146a25dc31915a1))) (q (q (w 0x13162de882f048e 0x131e2ed84510be9 0x16ea264c21709d9 0x1c9c174844b01a6) (w 0x13a624e8a14899b 0x28f2062c0c5145d 0x28a42d244ed85ce 0x13f2279c5bf0706)) (q (w 0xc8c3bc44f994d6 0x144e0bb8c228a23 0x146e255817b13dd 0x1e0a2b1c10911c9) (w 0xdd44a245ab837e 0x179c09c860c8c03 0x189c2bd85fa8c07 0x179c255861a8bf7))))))) (q (q (q (q (q (q (w 0xd601a80388c0b 0xe61fd846b0f59 0xb4a0e4c1810391 0x121c0f5460d8526) (w 0x46c49781208c23 0xe0449585068c2b 0x141e5a4848f091a 0x19262a083df1255)) (q (w 0x14a4319c6330249 0x19ae1318b1a8caf 0x276233dc35b082d 0x17344d5467d91d6) (w 0x1a3629789808d13 0x293a348c5b712a1 0x10ac52f469397a6 0x29b42fd4699949e))) (q (q (w 0x1dc44246a18d6a 0x84c41788288d4b 0x10dc28b861e8d4f 0x3260648c3c8a2f) (w 0x19021a8c3510931 0xe1c33b46418666 0xf161e28b348cef 0x2f3a354c4a11181)) (q (w 0x37c4c746ab8942 0x6600c8aac8d5b 0xaea359c5e70c35 0x2dc2205c8e10816) (w 0xccc4cc46b78af6 0x198432a80b901d2 0x3a600b819d0cc6 0x1872076c98901d9)))) (q (q (q (w 0xe22125c6350496 0x11cc445466386b6 0x1afe10e83888d77 0x19ea361c0010e8d) (w 0xa44147447788ee 0xda634e8368851f 0x1e4a362c4a70ced 0x15ec09146c781ae)) (q (w 0x1b5618989608d93 0x187a36bc46108b1 0x90460441f783ee 0x1b6e144879b058a) (w 0x1d62372c0010eed 0x43aa46eb8002 0x13845f5837a8dfb 0x1ce2384c1b30a4a))) (q (q (w 0xe9c4e847178876 0x1384392881906be 0x1c7636483a78a4a 0x3c4eb821d0091) (w 0x2a4303871d015a 0x282c61f852509c2 0x172c3d540498d92 0x1c3a390c0490e3b)) (q (w 0x30fc22d472390e6 0x2ac27080ad0bce 0x12ac2e786b2815b 0xc8422dc3410f7a) (w 0x77c4eb8371009a 0x1c8408980ad001e 0x12436484e10d26 0x186a0efc0490876))))) (q (q (q (q (w 0x10ec02443218b9e 0x5dc41b87528e43 0x1b9c18b85f88e4b 0x6ac13787250e46) (w 0x1124055872706f6 0x1240ef852506ba 0x1bdc18b84f084df 0x6ac13787770e3e)) (q (w 0xd74055872706f6 0x1efa137c1df0d92 0x2440ac815f0642 0x23dc2e3826f012e) (w 0x76c353882f0fc6 0x8c39083750a3a 0x27441bd85650356 0xe0c07e835d0066))) (q (q (w 0x1b2425a852509c2 0x20640ef80090092 0x77c364852509c2 0x2b5434c86928067) (w 0x45c3a3404989c2 0x21cc50c80ab0066 0xce39b80330a4a 0x21e414d840113c1)) (q (w 0x3f629284e10466 0x6ca0acc4ab13dd 0x27441bd822f0056 0xd7c42f402b8156) (w 0x181c07e415f8056 0x282c29284e109f6 0xe8c2ae838881fb 0x48c21d83c701fa)))) (q (q (q (w 0xae39b802b02be 0x56207ec5b31029 0xc5c576834f02e2 0x1d9c38c876304da) (w 0x1eec61f86290c1e 0x282c05587270a4a 0xb2c31f88a48247 0x6ca091c8cb0246)) (q (w 0x2ac4e8822f074e 0x18bc3aa415f86f6 0x48c4d441df822e 0x290c50581df02be) (w 0x48e055852509c2 0x3a0afc4210ecd 0x13841ac8819015a 0x22444e840ad8a4a))) (q (q (w 0x9b42b889d7015a 0xdd20efc7630e32 0xdec11781b30012 0x8be61f80ab13a2) (w 0x2b4026845b15d9 0x48c0ef89bb045e 0x149427089a9187e 0x77e24b86b2815b)) (q (w 0xac09184450159 0x1d52056c7370066 0x2b44398117088a 0x2ac292802b0246) (w 0x9c2015c7370066 0x2a54015403382fe 0xae39b804909c2 0x1714371842b0d25)))))) (q (q (q (q (q (w 0x75417082cf05aa 0x1261a0852d152e 0x3a056c1d10a3d 0x1cda091c32b10f6) (w 0x145437f40498092 0x2be06980ae845f 0xa92119c3190cf1 0x1b5c31c40fd81fa)) (q (w 0x1f342b1800e84df 0xb74469885510b6 0x280c3bb43218526 0xc5c137432b832a) (w 0xd7630a850684df 0xe9e3a589e30ea5 0x1c9a1e3c4b113c9 0x4341e340038006))) (q (q (w 0x741d343c78e6e 0xac02483c70e8e 0x3cc4e043a78e9e 0x61c2cd81330082) (w 0x1c521e3c0cd0892 0x1c9a024c049074e 0x12639b80490642 0x2372190c4210e91)) (q (w 0x54a1d3ca950af6 0x18cc3a4440190aa 0xbb2215c0490a52 0x140c60381970892) (w 0x116e14f81e70092 0xf344bc88311261 0x184c2bd81770982 0x1bfc35a85fb0916)))) (q (q (q (w 0x14a422d8727156e 0x124313842b0092 0x124294822e88b7 0x301a117c45b0e26) (w 0x17ea255c0490a06 0x8bc024852907d6 0x12ac17387270856 0x45a117c45b0e26)) (q (w 0xac00e844905ce 0x1243c785291492 0x1e3c38b822f0e8a 0x76024822f0e8a) (w 0x12429483410bf5 0x279a00ec01d0856 0x294393402b8fba 0x29618b87f28093))) (q (q (w 0x32609680c91871 0x18c208bc48d031d 0x103a0c7c36d095e 0x2fa2117c3f90876) (w 0xfae06c8bef11c6 0x19ea215c02b0d05 0x47a22dc3890fba 0x2d40738ad9006e)) (q (w 0x288419981e7016e 0xa2407382c502ee 0x54201bc01d0a06 0x121403f815302aa) (w 0x39c01b89ea80ff 0xccc3354037803a 0x5460bb85070cf2 0x5d41b18bf5084d))))) (q (q (q (q (w 0x3645f781a1015a 0xb9c00e80e707d6 0xde01b87270a5a 0x17da056cacb025d) (w 0x1c020bac4650a8e 0x226438183eb806e 0x28f422287050a5a 0x12ae25885de884f)) (q (w 0x2b5c1fc8a050056 0xbac1f582eb0e06 0xfac508870487d7 0x190a1f5c52d05d6) (w 0x2bbc5ca80eb002e 0xb1436082a3054a 0x109a075c2891006 0xfae1f5852d0a2a))) (q (q (w 0xbb207fc0ff001d 0xc1c44d8a0b11ae 0x7415e862f08f2 0x2222183c445072a) (w 0x1c9a213c70b02e2 0x1c1c4f184af81b2 0x1bec22283950e16 0xe641c4451587d6)) (q (w 0x260a28fcaa509b2 0xc3415c818d0316 0x171c1fd851f084e 0x1c9c28a8411082e) (w 0xe54385870713c6 0x11ec1f586fb088a 0xc1c387841b0c52 0xb1a183c3eb088a)))) (q (q (q (w 0x1c12147c2c3051e 0xe6c26b42c7860e 0x16144fa43078896 0x60c18383888737) (w 0x18a40ef839b094a 0x77e1638749065e 0xc1e23c8a3509b1 0x57c1cdc31716c5)) (q (w 0x1d2400e81df0252 0x195c38f4427858e 0x109e1f58749084e 0x2ad207fc0ff12a5) (w 0x1c9c1748429015e 0xb1c3a4844b084e 0xec5a240af87d6 0xb0c15182a504c6))) (q (q (w 0xa241a48b531006 0x1c6c59685dd062e 0x18a455a87271416 0x1c9c2ba801d0896) (w 0x57c0578629156a 0x112c1f581df0252 0x160a057c2c70e92 0xa72094c2a30636)) (q (w 0x3d44a941df841e 0xe1404740f581fe 0x83c14e808f880e 0xb0e1fd858c81ff) (w 0x2b22163cb5110a9 0xeee2a086450776 0x171c4d485850855 0x77c20344278b8a)))))))) (q (q (q (q (q (q (q (w 0x7e443b859d0e12 0xfac00e82bd09f6 0x2bc4ed852509c2 0x155439341df801a) (w 0x10a60c6801d035e 0x10a40d9c1f90365 0x14942f583eb03be 0x14941f581b283bf)) (q (w 0xe0c29284e104fa 0xb241bd41b3870a 0xaf454881df0366 0x138438083eb003a) (w 0x6ce05789db0a4a 0x276c0d980091521 0x7415e84e10a4a 0x6ce3a580af07d6))) (q (q (w 0x3c42e38623001d 0x4cc09780410dbe 0x77e272872702f6 0x77c14489e30655) (w 0x1c042f583eb003a 0x26f405641df8366 0x77a056c1811386 0x26fa0efc7010892)) (q (w 0x19c32586e908c2 0x4bc02080f1001e 0x1c7c0bd84490266 0x1c0405783eb03be) (w 0x2be06987268083 0x10638080cd0081 0x11241dd83171449 0xc5c00e82890366)))) (q (q (q (w 0x1c0402082e90e4e 0x77e410881481a7 0x1c7c00e8a370365 0xba4393831707d6) (w 0x10638080d30082 0x1e7c020871d032d 0x170c34140418e02 0x6ce020875281a7)) (q (w 0x13da0fcc1dd1599 0x334310878f090e 0x1c3a0d9c4490366 0x1060d98041188a) (w 0x6ce042834302d5 0x9f6498885508bd 0x30e06181350366 0x179c09c8ac704f9))) (q (q (w 0x52c03b89308273 0xc64444414b8366 0x5460bb85ed02a2 0x170c1fd8bd70a31) (w 0x2a213ec411082e 0xf041e187490d12 0x170c1fc8a8306ea 0x255c06d85430b7e)) (q (w 0x782054c5a9001e 0x161430c8521049a 0x25141ad85cd0712 0x170c1fd84171506) (w 0x255c06d85430b7e 0x2a4276801d057a 0x1a0a054c5a9001e 0x2a400481e181b2))))) (q (q (q (q (w 0xc7c0fc424d8a4a 0x186a0fcc855064a 0xae44e2807f02ae 0x105c1b083a503f2) (w 0x16fc2e3800901b2 0x149405484ed049a 0x1a0c2e388de82af 0x1734126c0d903f3)) (q (w 0x2a400484ed02ae 0x170c0f041578a4a 0x2a4004852502ae 0xe9446d8b5482af) (w 0x105c13e85c306c2 0x2406c817d0d06 0x1d540738b230de6 0x13b4020801d0e32))) (q (q (w 0x47a0f0c1570152 0x8940488715115a 0x54c15c8171036a 0x236c0ee804710aa) (w 0x170c1b083a50a3a 0x1a0c20b827d0b8e 0x7841bf80e701b2 0x242768041003a)) (q (w 0x2a433781570152 0x10441558ac4808f 0x24627085d70ba2 0x77620b82b106f5) (w 0x171c0ee8359080d 0x11c27083350122 0x772023c1570bae 0xdfa048c8cb15da)))) (q (q (q (w 0x10400e87490f9e 0xfc41b9836309da 0x11c1b883fb0122 0x106c023c9430152) (w 0xe0c1d48b308123 0x240a054c091008e 0xe7c1ce8071046e 0xac4157858707ca)) (q (w 0x29c420b878b0712 0x13b426781b7081e 0xe5405486290122 0x55e02384a5008e) (w 0x36c1fd84770711 0x11c054815712ae 0x150c54140478e4e 0x11c126895701b6))) (q (q (w 0x11e39384ed0122 0x246202840d09dd 0x14944048c3f15d9 0xb1c15c40a989c2) (w 0x170c3418413005e 0x109c2c289a90b7a 0xf5416340db81b2 0x17340fc802f0122)) (q (w 0x13b4054838901b6 0x3642398485032e 0x2d444bd402f890e 0xbc20985bf0b8e) (w 0x2a41c480db0b9a 0x3642398485032e 0x51c44f402f890e 0x170427582b90286)))))) (q (q (q (q (q (w 0xe2406d8b510b7e 0x121406c81970152 0xae2048c48708e6 0x185c3c585c109d6) (w 0x36c04888550966 0x2a41c4802f0b0a 0x11cc24280d9032e 0xbe3938047090e)) (q (w 0x11e01784450e91 0x1f52048c8550e4d 0x27a401787270b9e 0x161c4bb40a98e4e) (w 0x10ec350874681b7 0x14a40208047003a 0x1c520a3c02f0e9e 0x104023814702a2))) (q (q (w 0x11c0208037003a 0x11c21d8746808f 0x2a43a9402f805e 0x954300402f805e) (w 0x2baa023c4e10012 0x4a416240a9816e 0x63c01541298512 0x10ec25583f90876)) (q (w 0x14b4508402b8e8e 0x51c01b8748828f 0x5460158041028f 0xa2405484f50251) (w 0x54438a819501ce 0xac020801d005e 0x111417688ca82a3 0x104089801d057a)))) (q (q (q (w 0x23a0abc02f053e 0x83c14e88a50786 0xa7c62280090e12 0x1494548800d005e) (w 0xaf4270802b0832 0x1d244ed8817003a 0xbc14481e702ae 0x74020802b01ce)) (q (w 0x260a8874b0b1e 0xac00481470e29 0x2d409440098082 0x23e57580a9032a) (w 0x1804384800d01fd 0x1d4a006cc3f008e 0x72004cc450012 0x1040af802b0d42))) (q (q (w 0x311400487770a52 0x14a4296871e808f 0x8c433940a98012 0x3fe14483450fe6) (w 0x1494054808f0ed5 0x39c01782890a52 0xac0238009003a 0xec438f408f8082)) (q (w 0x10400e802f006e 0x11e00480470056 0x1dac270800d13b5 0x311414f82bd008e) (w 0xbc04780090832 0xac0208037003a 0x3417689cc801b 0xa7c08982bd006e))))) (q (q (q (q (w 0x104015801d005e 0x189c59c83a6801b 0x104015801d005e 0x745088762803b) (w 0x26004808f001a 0x312006c2e70e4d 0xcc4320401d88f6 0xa0423781528057)) (q (w 0xa404b8085010e 0x1cc0be802d004a 0xa6576840e804b 0xb600484970ced) (w 0xbe32c8aed045d 0x12b43c083c31009 0x1061598726806f 0x1fa2023c44d0741))) (q (q (w 0x1141ec408f8966 0xf1403b8111011a 0xd6c33883888153 0x5f43ee8073133e) (w 0x4461aa8726818b 0xe82094c4b10da1 0x21843934147819a 0x55e302838882a3)) (q (w 0x129c1bb415f93fa 0xa5c393418f870e 0x6de23184be832f 0x10020eec62713f9) (w 0x34423b40d981b2 0xd0430241e1888e 0x205410b8ba483f3 0x83e18a8577069e)))) (q (q (q (w 0x1c9a112c3250e4d 0x68439341ad835a 0x8be15b87268343 0x1c9a118c77b0e4d) (w 0xb74393424d856a 0x9f615c872684ab 0x1c9a140c2bb0e4d 0x1dfc39342978f42)) (q (w 0x35606a8726853b 0x1c9a155c2e50e4d 0xb6439341a7834e 0xac616d8726855f) (w 0x1c9a149c2930e4d 0xc7c3934295852a 0x6a60d487268567 0x1c9a0d7c1af0e4d))) (q (q (w 0xa7c17a41b18362 0xade14f82ec856b 0xbba15cc29f05e1 0xab439342bb853e) (w 0xb1e1948726855b 0x1c9a164c3370e4d 0x217439342d991fe 0xb76405872685b7)) (q (w 0x1c9a172c8e30e4d 0x242439340b18162 0xba6486872685cf 0x1c9a176c6df0e4d) (w 0x7ac393409d813a 0xbbe4b1872683d7 0x1c9a178c9150e4d 0x219439342f592f6))))))) (q (q (q (q (q (q (w 0xc963d68726863f 0x1c9a194c9df0e4d 0x2984393432b9046 0xcde52d8726866b) (w 0x1c9a1aac7d50e4d 0x2bd439343618fda 0xdd6578872686e3 0x1c9a067c0cf0e4d)) (q (w 0x2e8c39343778efa 0xdfe5e3872686f7 0x1c9a1c1c9310e4d 0x32c39343858f9a) (w 0xe1e4f487268197 0x1c9a05ec0bd0e4d 0x23343934395919e 0x9c614f8270873b))) (q (q (w 0x1c9a1cfc4ef0e4d 0x2ac39343a78d2a 0xc1618287268157 0x1c9a19ec33d0e4d) (w 0x31c39343a99396 0x8d614f8234818f 0x1c9a01cc0390e4d 0xf5439343c18c1a)) (q (w 0xf66308872687ab 0x1c9a1f5ca830e4d 0x102c39343f19622 0xce14f803287f7) (w 0x1c9a14fcab50e4d 0x30c39340ad815a 0x4e609c87268187 0x1c9a0a5c14b0e4d)))) (q (q (q (w 0xa542e440d981b2 0x229c1c144018bd2 0xacc13e44058122 0xfe401442b3852a) (w 0xb9427e40298872 0x102e22385ba880f 0x23b40538a15001d 0x1f0424e83f9162a)) (q (w 0xc4411940a78872 0x52c0d980908467 0x34606888868297 0xb020d9c17f159d) (w 0x86c26442c18d22 0x103605580028437 0x143a160c1bf0581 0xb06160832f175a))) (q (q (w 0x2054207c3970a9d 0x1a0a209c3170bea 0xac32f43fd87fa 0x109e313829e8837) (w 0x17dc2ee8541163d 0x1822214c5f514e6 0x6542074197832e 0x8261048b41169a)) (q (w 0x103e2ac81af0a01 0x2bca215c9a50a01 0x111631e84c10016 0x9f2225c31701f9) (w 0x15c02e445f895e 0x2b3c0af44738c2a 0x57e0bf84a50c56 0xbbe04881ad05dd))))) (q (q (q (q (w 0x11c3df82b5095d 0x28aa023c5bf0b82 0x27da23bc3f90872 0x6bc1c144798c56) (w 0x9f2253c09104fa 0x132611284ad835a 0x3ba26bc1af04f9 0x99a077c33700e6)) (q (w 0x12144b642678466 0xbe01b802e89b3 0x165a276c62106a9 0xc5413482a3043e) (w 0xfe01f8ae4843f 0x16ba277c30f0ff9 0x152413487b70bb2 0xd2a27ac215107a))) (q (q (w 0x13cc142420b8416 0xa162df842f099e 0x1e6a217c0090c6d 0xe2201dc8030076) (w 0x26c04044f38ac2 0xc1a002c289000a 0x3a040c1830c4a 0xc1e38a806900c6)) (q (w 0xb3a062c0d70189 0x12241c44227844e 0x18842f08c110c0a 0x81610287148913) (w 0xe0a0d4c1a90e29 0x9de13b8337138e 0x1c5228ac5c10499 0x19438a451997fe)))) (q (q (q (w 0x147648785fc80cb 0x1c52205c0cd0815 0x6841ba42018402 0x77e0ca81de86eb) (w 0x48406f80e315c1 0x5c58740df8236 0x4863cd803b01c7 0x8416e81cd044d)) (q (w 0xabc14982e70082 0x7340484041834e 0x89e1578293059e 0x78a16ec2ed0119) (w 0x11540b6820d0106 0x18d2041c3410962 0x91c049861907ce 0x11c06c808504a2))) (q (q (w 0x113422d4047890a 0x874468858b048f 0x12cc3ee815c84a3 0xb9e16c870082bb) (w 0x1efa176c29316d9 0xbb614982ed055e 0xe2437e8079008d 0x23c1bb80830eca)) (q (w 0xd04407815902a2 0x5c414982ed0de6 0xb9c0bb81730226 0xca404282dc808f) (w 0xa4c16589dd03c6 0x275403980d50212 0x94419b824a8107 0xa4c167825501aa)))))) (q (q (q (q (q (w 0x24425641518682 0x5740a8824b8706 0xb3c12a87650dfa 0x3541a082930106) (w 0x20e08689d500e6 0x20c15782270539 0x20e37989d50682 0xb3c0e683750705)) (q (w 0xd0414982af044e 0x11e40d9815682a3 0x13541cc837082af 0x92a113c38908de) (w 0x27ec2df82270b16 0x89e06a84a5115e 0x22c12c86af00e1 0x8c0d88383063e))) (q (q (w 0x6b606a827d035a 0x94c0e3828b0795 0x96444f80710286 0x181c0d680910116) (w 0x1ec1e74071894a 0x1c45a883830122 0x57c301822701aa 0x15a2038c171094a)) (q (w 0xd6c53583ab060a 0xc203dc07d01aa 0x1ec1f2839900de 0xab403e80d50a76) (w 0x11bc03e8153044a 0x95416580710712 0x3540a8869f0526 0x40c007815f0c06)))) (q (q (q (w 0x11c04184a50212 0xb9c089817302ee 0xdc2037c34102e2 0x14540b588790286) (w 0x213c12785bf07aa 0x1bc167867d13b2 0x40c0a8800f01aa 0xa4c25283410212)) (q (w 0x5cc0bb80470106 0x11e0b882e70226 0x17cc037c4710765 0x8e4177821280e3) (w 0x2fcc2b8830b065a 0x9b42a083b30be6 0x2a4a03dc4f50e2a 0x364535853d03b6))) (q (q (w 0x1cc129802508f6 0x140c03d86f50272 0xd8405e80090156 0xd0407084a50d6e) (w 0x2a7c563407d8526 0x94c012847b01b2 0x1bdc012c13900e6 0x3841b0807d094a)) (q (w 0x1adc1a080bd0526 0x9437c407d894a 0x3841b0807d094a 0x1adc1a080bd0526) (w 0x1c040b9869f094a 0x3840868103001e 0x5c414980f90682 0xf9c1c44025808e))))) (q (q (q (q (w 0x17a40b080ef003e 0x1ec1fb814b0ec6 0x3543b3821d02ba 0x1d7c4ea80730dfa) (w 0x5cc0bb86f30eca 0x2ac281800902e2 0x941a080bd021a 0x3bc123401f808e)) (q (w 0x5743a9807b0e16 0x1b9c0398001043a 0x3c1b08b7f02f2 0x7c38687070e06) (w 0xd040708103017a 0x240b88293057a 0x43402380ab0a06 0x234c17a401f804a))) (q (q (w 0x11c149801f0562 0x4d4256800e803f 0x5a45e8809106c2 0xd040708c01094a) (w 0x11c00f81710526 0x23c3ed8404804b 0x1c141b081790dce 0x136203dc17102b2)) (q (w 0xe2414b800f01aa 0x5dc379808f00ee 0xe0c048807b02e6 0xd040708c0102b2) (w 0x7c0b88293004a 0x1bca00fc2d9008e 0x1c12012c6e702ee 0xdfa023c17302f2)))) (q (q (q (w 0x103438a804110be 0x439c40418832 0x1f626381b680f7 0x92016c6290059) (w 0x18ac3554025808e 0x20e06b845a808f 0xd52045c00912bd 0xb8c1e340498092)) (q (w 0x2f600483f68157 0x48a06cc3170729 0x241ed40e182fa 0x48e06b815c8207) (w 0x1012064c1870191 0x13741a9413982fa 0x52e17587148287 0x1c520a8c5350e29))) (q (q (w 0x9ec38a415984f2 0x57e0d1871482bb 0x1c520b0c1a10e29 0x14c438a41698a66) (w 0x686293871482d7 0x1c520d1c52b0e29 0x9fc38a41ad85c2 0x6de13a87148363)) (q (w 0x1c520e3c2730e29 0x1ac38a406d80da 0x1a6034871480d7 0x1c52031c0630e29) (w 0xb7c38a41a7834e 0x89e157871483b7 0x1c520e6c1cd0e29 0x74438a41cf839e))))))))) (q (q (q (q (q (q (q (q (w 0x75e0eb871483a3 0x1c520eac1d50e29 0x6ac38a41a5834a 0x74e0e987148357) (w 0x1c52123c2ab0e29 0x7f438a400d801a 0x7ee0fd871483fb 0x1c52101c2030e29)) (q (w 0x79c0f141ff83fe 0x6d60f381b483c7 0x14ea125c1e705e5 0x79c29c424f83ce) (w 0x9ce0f382b484a3 0xaea13ac1e7056d 0x8641a541e783ce 0x6a427e4219869a))) (q (q (w 0x27e04f8b5e84f3 0x9ee14982b10739 0xa8c36585b903e5 0x9fe0a88a8a83e7) (w 0x18f41be820905f1 0x1b4c36e80b50c86 0xc5c2398057126e 0x5440068a8a8413)) (q (w 0x47400982a68517 0x1a404b411d816e 0x132214bc07502b2 0x40a14ec5c101aa) (w 0xe0a153c3430b0e 0x35411883d516a2 0x5740db82128463 0x8c01084f88557)))) (q (q (q (w 0x1f3c282883a8043 0x672011c5b501ce 0x1a8c17e42ad802e 0x17dc2ed8547055f) (w 0xe7a15ac3170bea 0xade18680d90b8e 0xaee2428359082d 0x2002017c3f9005d)) (q (w 0x143c4a885710b6e 0x2cc1dd42cb837e 0x6ac43842dd8fe6 0xb860d084e105bf) (w 0x802173c35f1125 0x80a0f2c20503ca 0x59e16a82d302ce 0x3a0aec15d0409))) (q (q (w 0x1efc3de829b03a6 0xb4e1c78674840b 0x80a175c1a90655 0x2032176c1d50346) (w 0x90e12f89af0486 0x108a12fc3130ff9 0x1862177c425076a 0x2222179c59f0b42)) (q (w 0x7c158829301b2 0x59e0b3820081b3 0x1c12100c0591639 0x7442be42fd8f3e) (w 0x6a428043058346 0x13a42d2431f82d6 0x155c18f432b893a 0x148c2d1435395da))))) (q (q (q (q (w 0x132c41884c486ab 0xf0c19543718af6 0xfe421c81c10c3a 0xe845f04375893a) (w 0x13521bbc3610822 0x13ea1bec46b092e 0x1ac00741a5834a 0x69c117437f80ca)) (q (w 0x74c08783c0871f 0x4340a7410f844e 0xe020a7c4b10682 0x58406541d39816) (w 0xe0605487b68197 0x6760ce86610d99 0x1ab21caca410711 0x167430f439d92b6))) (q (q (w 0x103c2de81290f6e 0x5ac2588279063e 0x9e62298b6e8253 0x2e5420d8b430db5) (w 0xc5c107834b0662 0x674209431f8aaa 0xe7e0438388833b 0x32e12380cb0705)) (q (w 0x2354193858b09e5 0x213c23a8141027e 0x7ea09fc5e10962 0x9a459d41418372) (w 0x2cbc55587f30662 0x5dc17f8bc90512 0x146c047838883f7 0x12dc53941818302)))) (q (q (q (w 0x152c4c543a1841e 0xa9410380ba8757 0xe84076420784be 0x155400b828901d2) (w 0x5840ae43a1814a 0x2e541b4845682bb 0xda65978ad10662 0xf61b4821b0079)) (q (w 0x6dc0e7808904b1 0xe0c3db800f0b02 0xd2a044c161034e 0x50c11f8aab007a) (w 0xf60bb84dd130e 0xc44119865b08ad 0x2b8a0e7c03d0632 0xbb201dc41b0076))) (q (q (w 0x3cc19c837f0556 0x1e1c0ed8add059e 0x3ce2bd81a303aa 0x16f41b882a907c5) (w 0x12a4315849d13e6 0x4cc078837e8437 0x1dc0ac80968267 0x16f4563407782fa)) (q (w 0x7441014097860a 0x1420dbc1a3036e 0xdcc0eb80630216 0x484015865080a3) (w 0xab2015c0170172 0x17cc5a0825f0a82 0x83c13186650cf2 0xc5c0bb8aab0a0e)))))) (q (q (q (q (q (w 0x80e002802a83af 0x2f2c31e41998332 0x1340b342ad8cd2 0x6844518a93008a) (w 0x199a022c1d509c2 0x3ac5a685b11736 0xc5c2a0846d118a 0x1361448a030836)) (q (w 0x240435c82ab1059 0x68c2bd84a5065a 0x962075c62b0952 0x7441a18085038e) (w 0xd415641678b0e 0x17b408f80110ce6 0x39c0b984bb1792 0xcfc60988e8855b))) (q (q (w 0x514166420d841a 0x83416a82d10c3e 0xd8c546861a828b 0x2c04160832f01ba) (w 0x17040a242c195f2 0x165c29f8326828b 0x1962166c1030ae2 0xd0408182cd0b0a)) (q (w 0x171c28b42cd8e6e 0x18d40a742d58f7a 0x4342e082d4829f 0x100410942d59082) (w 0x1a04367855285db 0x88c4a0831d047e 0x15c42cc85970722 0xd3419782f70c3e)))) (q (q (q (w 0x9f2111c26d1112 0x135a182c0d511e6 0x119448c4225844a 0x176426f8b08863b) (w 0x195430d86790172 0xcbc19883331706 0x15d405282c1172a 0x9b44f182890492)) (q (w 0xce62e082248173 0x2bec360801315bd 0x9b40df88b91292 0x5e41eb844486d3) (w 0x2bec1b486c10026 0x9b40df88b91292 0x9041d9819e8027 0x19941198b83048a))) (q (q (w 0x2aac283835d0632 0x67e1368b1b02ee 0x2fcc2fb82d30845 0x15242d885db104a) (w 0x9061368319107a 0x24ca15fc2bf16ad 0x2aea02dc17300b6 0xdaa02cc0591706)) (q (w 0x6ec3ec8ab9076e 0xcc413681bf037a 0x39c1208b950d3a 0x7d401a86428377) (w 0x9045ca81bb0d82 0xa3c136805901ce 0x39c136824100b2 0xc6400f888880b3))))) (q (q (q (q (w 0x7c1a641bb8492 0x26c16241bd8aea 0xa241a2409b8522 0xcc418b80fe8483) (w 0x97410440ff8666 0x92607c81808413 0x19e07780670729 0x30aa0f9c19503e5)) (q (w 0xafc08b86a3091e 0xc441998b950ce6 0x9ac2788a070016 0x82212ec17904ca) (w 0x8260bb8aab041e 0x18ac25483550711 0x4842aa428f8af6 0xa460598ab28243))) (q (q (w 0xa240e1839d13d5 0xbfc59d82bf82ee 0x70c0bb8315061e 0x1d243a6870103f6) (w 0x1cdc0fdc2890e9e 0x162c1c442d38f3e 0x4e410e87790746 0x17841ec84af058e)) (q (w 0xcbc30f82c7890e 0x1d3c2f08a870dde 0x27244c9874a868b 0x187c3d787b70726) (w 0x14fc2ca85710ae6 0x130c2308451064e 0x1d3c2f084190982 0x272420480c6864f)))) (q (q (q (w 0x136c163861f0f6e 0x164c3d485090e96 0x10c421b8363064e 0x82c186837901ba) (w 0x1bbc1a28b2f1636 0x1d343808a8702ee 0xb4c2f083f90e9e 0x1e7c2e586350e6e)) (q (w 0x292063c7490962 0x3741bc41218242 0xd141e1820b0ca6 0x12c40bb8965100a) (w 0x2bb40f5420b8e6e 0x11842498843075a 0x106426184c10b2a 0xc3422f42c78e9e))) (q (q (w 0x24ac3a5807d0352 0x19e435e82c70c92 0x17642b8883d172a 0xcc430d861d0b82) (w 0x1d4c5e484b1065e 0x2a45d7407d8e9e 0x1bbc06e817d086e 0x2c6c483821904b6)) (q (w 0x5dc258820b00fa 0x1d3c39b870103f6 0x1e7c06386c507f2 0x7b412b407d8e92) (w 0x17845438341021a 0x1ea409f876a818f 0xd8c1e2857102de 0x4341ff884f04ae))))))) (q (q (q (q (q (q (w 0x178406387710682 0x172c0a7807d07f2 0x1f63a484b100fa 0x156c31d8955026d) (w 0x53409a800e818f 0x121403c806300d2 0x1c02031c1b11482 0xc3c15f41358f3e)) (q (w 0x4fe0bb82ff0fe6 0xbfc05a831f0e99 0x5dc3a98737014a 0x187c352882e829b) (w 0x15fc1f0808704b2 0x20ec1c4832f0372 0x4540d880630f36 0x87418f8171004a))) (q (q (w 0x29405980b5016e 0x5343b0873b0ece 0x4d4089807d018e 0x18e1af8128804b) (w 0x1f4043c0c70ea5 0x2c9c02584368253 0x6a40b581fe8097 0x9f40aa837a829b)) (q (w 0xc341788785046e 0x2241d283a30556 0x1d2c0f58401007a 0xe241a9848509c6) (w 0x12bc2c783f90832 0x73a01ec0b1043a 0x18c3a5823f0286 0xf41d6836f001e)))) (q (q (q (w 0x163c1fc84190162 0x4a43a681770e6e 0x1d24012813500fa 0x7041dc849e804b) (w 0x1f421c83f90656 0x18e0a282d0807b 0x18a03ec1ab08b9 0x19644f34063821a)) (q (w 0xfe421e80f5140a 0x1fcc18680e08113 0x1440b384870522 0x1c2c37f8a870dce) (w 0x286a028c5e10e0a 0xc8c070412987f2 0x17845438ac70dda 0x1bbc56382908287))) (q (q (w 0x5dc54382ff01be 0xf43a785e10e6e 0x4a40a140df8cb2 0xcbc06e879b0e82) (w 0x16141b68103086e 0x1441fc848701be 0x1463a4803d0112 0xa9c48182150405)) (q (w 0x1bfc2aa83170fe6 0x172c31a85030e1e 0x2f420e841a8113 0xcbc05b820f01bf) (w 0x1ca418b80a502ee 0x1cdc3a787530aaa 0x1443cf803d0112 0x20d408a879a8253))))) (q (q (q (q (w 0x45419780de822b 0x2dc1538903042a 0x1d9c2aa8317014a 0x22409487630e76) (w 0x14431a803d0f3e 0x6e40fb40518b96 0x3743cd883b065e 0xfe42c2836d086e)) (q (w 0x37e21e80f48113 0x10d4255821d0105 0x14401e83f90872 0xdcc14d800e80a3) (w 0x75442f843705ae 0x172c2f5814e81eb 0x267c1ad86be8253 0x159c09d414381ae))) (q (q (w 0x1f8c1b98511001e 0x217c07a8437067e 0x50c32c85e107f2 0x53c028803d0cb2) (w 0xffa07ac0510b96 0xf41fc80f506da 0x1460288b4f00a2 0x1f740f58663001d)) (q (w 0xfe450d80b1043a 0x23207ac051007a 0xa0c034807502b2 0x1edc08283cb001e) (w 0x16141b7815b02ca 0x1614081836d086e 0x1a601e83f901ea 0x10e4274843506ed)))) (q (q (q (w 0xf4028806907f2 0x155410180a4807b 0xcbc54f80bc80a3 0x1ca424283990166) (w 0xe242af85a7014a 0x1cdc0448051043a 0x68c28180c7010e 0xcb410982150556)) (q (w 0x9401e80970af6 0x19cc494883a80a3 0x7f419983310372 0x1fcc0c68017022a) (w 0x1d9c38283170aaa 0x84c10a80510e76 0x25c19682b90556 0x942bd81a30f3e))) (q (q (w 0x14601e80c70b96 0x2f4154807f0711 0x3c13e829d0b8a 0x286c058821d0122) (w 0x84c0b084af07f2 0x15ec0d18097065a 0xf40638051004a 0x307416f885e804b)) (q (w 0x16040e686870bde 0x1422028c16b0422 0xa642b88ac509b6 0x14441782130c3e) (w 0xf41fc87e30972 0x1442ac81a480a3 0x136c26e876f02d6 0xf406387731026)))))) (q (q (q (q (q (w 0x4341ff83630682 0x204c3a6405187f2 0x2d3400b819d09ce 0x2ec5a0825f0bba) (w 0xd3c1a5823d041e 0x5c41a082bd062e 0x5b41b1803d0b1e 0xd041fc83ff078a)) (q (w 0x1460128051021a 0x68c0ea8787089d 0x9401e80510af6 0x1a61b082c880a3) (w 0x41c00780d5071d 0xa4c113810f00d2 0xdd2012c02500a2 0x68c10d405182b6))) (q (q (w 0x18ac3e0847f00a2 0xb2a012c03d004a 0x1cdc3a68b010d1e 0x1d4c01283f90bc2) (w 0x1c2c05c86fe807b 0x1a641f874080a3 0x14403482c10e99 0xb043b0407f804a)) (q (w 0x172c31a807f0e76 0xf42f580250f3e 0xc3450d80e0807b 0x9b45438aab0dde) (w 0x1d4c2f086590e02 0x1e7c39b808907f2 0x1d243a7803d004a 0xf403486fe807b)))) (q (q (q (w 0x142034c0250f3e 0x17ac2e58635107e 0x146012879f007a 0x1c2c03fc0ff0735) (w 0x1e7c012806900a2 0x1fc3824051807a 0x1e7c01e80510e76 0x404380403d804a)) (q (w 0x2c6c197806280a3 0x172c139805104da 0x18e012803d0202 0x9b4555830d0599) (w 0x9415e80510ea6 0x1d2401e874f00c6 0x21c01ec03d0252 0x6e40df8b9280a3))) (q (q (w 0x28dc01587070136 0x90418b8555014a 0xf4012879f0dfe 0x1fc39b406380a2) (w 0x18e0288063004a 0x11540be80a907fd 0x2aac12d826b0dde 0x1a6080870107f2)) (q (w 0x1a4597832f05a9 0x172c1398701062e 0x14401280630202 0x18e03f82fc80a3) (w 0x13c10682d503c5 0xffc42087bd0b82 0x4041398341021a 0xfe42e580630e76))))) (q (q (q (q (w 0x31c0288767004a 0x92c1c3403d807a 0x172c3a9879f009f 0x1d32028c03d004a) (w 0x10400f874f0446 0x1d4c38085e1013a 0xf401280510202 0x12bc28a861a8083)) (q (w 0x2c6c555832f061a 0x44c125874f04da 0xf42e58635026a 0x10601280410bd6) (w 0xe24270833d05d9 0xf241e2808515da 0x1461fc843702da 0x18e0be80ef0189))) (q (q (w 0x16e135805b140d 0x42c21b838100a1 0x5f4031800f1436 0x87405883f9066e) (w 0x14402d86ee80a3 0x106438080030082 0x9439b803d0f3e 0x1f242f286ee8083)) (q (w 0x89422784550372 0x10640018293095e 0x10408080250e02 0x172c027403d807a) (w 0xf601e87488083 0x11bc21a85ab0e99 0x1d4c03f83610822 0x9439b879f0e02)))) (q (q (q (w 0x37421c83f909d2 0x29c0e083630f82 0x12c401e8b4f007a 0xf60c38a40804b) (w 0x5f4520839f0129 0x1461f08388809f 0x24f2027ca41009e 0xd3a02dc1370ab6)) (q (w 0x68427d406383a6 0x1184258868480d3 0x9a400b8b3a810f 0x70c40f80a50662) (w 0xa2418b8729069e 0x21e04387508113 0x3072046c3ef0e95 0x186c1e885bf0096))) (q (q (w 0x241a0810d03ba 0xf8a025c4b10c4e 0xa140454095885e 0xb424e84cf075e) (w 0xb621f80090c52 0xb426783010129 0xb621f8629093a 0x11c31581b30711)) (q (w 0x71c5db404782fe 0x155c1f38c328117 0x125424d8028812b 0x25e1e9865c8053) (w 0x26e189831b0ce5 0x16e31d865900b5 0xde28e80370cb1 0x4bc04ec0c106fd)))))))) (q (q (q (q (q (q (q (w 0x10ec3a840a78262 0x2e60b485d08153 0x2e42f083f9006d 0x35c17340378c42) (w 0x63c310802e8173 0x9443dd402f8012 0x1cda017c009005e 0x1d3428c81ad0112)) (q (w 0x30638081770012 0x1d3c06087f10e95 0x2a404380370ea6 0xbc3a840378ea2) (w 0x1c02017c0370152 0xbc3a9874f107e 0x11ec016402f806e 0x1e7c3a8802f0e92))) (q (q (w 0x5440258274805b 0xb43138833123e 0x51c1c4402d8ea2 0x3ec22183f90866) (w 0xb63a8802d0606 0x13fc240802704e1 0x1b1c007823506be 0x640cd8aac805f)) (q (w 0x1a200cc54112ba 0x874023403789c2 0xd040ab404788f6 0x11942a8404b8c56) (w 0x21e1bf812a80d3 0x76c07c817b0c16 0xd6c1f440a9819a 0x1d40af83bf0062)))) (q (q (q (w 0x2ba2018c159052e 0x2746164075862e 0x111c0ed818314a2 0x1b8400e80c8813b) (w 0x126422381890946 0x129402540c1819a 0x316004874c8097 0x1f5a05fc37f017d)) (q (w 0x24a063c1c70646 0x31c0428a990f1a 0x1bbc197848902fa 0x269c18687f50696) (w 0x17843108bdb0f4e 0x1d240bb8751090e 0x1cc0188270810b 0x2143a9409381ae))) (q (q (w 0x52c06680be810b 0x1d443d5870107da 0x4cc05340bf810a 0x1124063c17b014f) (w 0x1c3c34580c9819a 0x2163a88085017e 0x121c0bb85ad17b5 0x1d243a980850ea2)) (q (w 0x2fe0bd88fa810b 0x2fa07ac62109ed 0x2fe3808737019a 0x121c38080cd01e9) (w 0x1d4c3a880850f56 0x52c06340858e9e 0x108404240c7819a 0x845ea40858ea2))))) (q (q (q (q (w 0x8606b81ab06be 0x812044c1770111 0x11843f840f593aa 0x1f4018875704e2) (w 0xc1c07a80d700e6 0x182c44086f102fa 0x1ce40d683170bd6 0x21400487590112)) (q (w 0x1c42018c751005a 0x274c102407d862e 0x3d6062875081af 0x6ac1af84610855) (w 0x643a581690042 0x6b430580d70bd6 0x1d44351807d0e6e 0x12340bb8085062e))) (q (q (w 0x5d401880f5091e 0x24a00cc085062e 0x5f430580d7060e 0x1d440d680850bd6) (w 0x22439b84bf08c2 0x643fa80f50dde 0x1d240bb8085062e 0x20fc04240198e9e)) (q (w 0xc658187368043 0x1d3c3a480210031 0x1c02010c7ab0033 0x643a8807d818e) (w 0x1a8c03a40898042 0xad203ac31702ea 0x2fc1208075096e 0x108a03ac26d091a)))) (q (q (q (w 0x2042049cc1701c6 0x24c1f982af07a6 0x1cdc12080a5103e 0x1d43fa86ef0156) (w 0x1d2c15d8389075a 0xb0c4f1826d062e 0x2143a38701019a 0x8400c802d0e92)) (q (w 0x663a787510112 0x64010c4210ea1 0x245c15085f68033 0xb6016874680eb) (w 0xe245768a6b0a89 0x189c0fc834103ba 0x2260d685d2810b 0x2884197854d12f9))) (q (q (w 0x243b980938ab6 0x2ae01680190ea2 0xb400c80930ea5 0x123c5ee88fc8127) (w 0xe2c57388390916 0xccc0ee821d0712 0x20d42f68163065e 0x2d43a4874d02ee)) (q (w 0x2400c80a5016e 0x1cdc049802d0ea2 0x1d440a881248127 0x54404480930032) (w 0x1d4431387510032 0x2bb42a240898032 0xec43b440938712 0x6439f80ab139e)))))) (q (q (q (q (q (w 0x22413a87510012 0xc401640ab8226 0xe22018c0ab0112 0x15c36540ab8cfe) (w 0xe2c05980850e96 0x1d4c18b80890fba 0xd040ee83890ab6 0x1d44018862703f2)) (q (w 0x21601681770032 0x1e41ab80ab0119 0x1854456869707ce 0x24dc3ee80851882) (w 0x7e40ee83890716 0x314044802d0682 0x1d44018862702ee 0x843a4402d8032))) (q (q (w 0xff40074021805a 0x1d443d5807c805b 0x178445f40318042 0xec43a9407d8e6e) (w 0x1d2c171873700fa 0x1a342ea80c50e02 0x1eac3a880190c4e 0x1dca00cc0310042)) (q (w 0x2d5436340218dd6 0x142401f850a8063 0xa623d8028807f 0x2c641318591007d) (w 0xa942a485b7040e 0xd044b380e0807f 0x1f60c5847b094a 0x274a042c0250031)))) (q (q (q (w 0x9c45e8808980e6 0x59c183825300ee 0x1c0a046c4a502fe 0x218c59b40ab804a) (w 0x31e0128758817f 0x1d5206bc0250e71 0x129402340e1804a 0x3d61448b3c808f)) (q (w 0x1d1207dc0010ecd 0xc3c07a407b80f6 0x3fe14481c3062a 0x207c10b833101e9) (w 0x4fc07f834f0696 0x3fe14481c302ee 0x1b0a080c1c71141 0x1d4c00c8105804a))) (q (q (w 0x42e0128746820f 0x75c02a410d8032 0x220c17f8331016a 0x5dc1078729062e) (w 0x169c1cc854c80ab 0x210c05e857b0346 0x113401b84170f2e 0x63429f85eb0e9a)) (q (w 0x2d045a680b308c2 0x15405d825f0daa 0x83c197823d04b6 0xc5c0bb87291556) (w 0x12d42e5810d0832 0xd1a02ac019020e 0x72c26040bd88ca 0x2ff408f410f891e))))) (q (q (q (q (w 0x1745b58b4b0b6a 0x119423180bd15ce 0x5dc08780b5016e 0x8f405d825f0daa) (w 0x1ca4555820f01fe 0x154086831702ee 0x5240184055820e 0x1f41838253011a)) (q (w 0x8740bf860b08f6 0x17ac3a687370dde 0xc63a483171102 0xc5c22584ef007d) (w 0xcc0448482807f 0x11ec183825300ee 0x1bbc252821d0c16 0x1d2405985eb0e6e))) (q (q (w 0xc5c4408031007e 0xc242d88a748063 0xccc144804d15b2 0x9e42b984668067) (w 0x8c07a821f170e 0x47421480b50066 0x29419883331076 0xa242aa8a2101ce)) (q (w 0x1d3a011c3170062 0x1d3a018c74d01d6 0x8c3a48033808e 0x1d1a011c10700aa) (w 0x1d2401180b308ee 0x1fcc39b403f80aa 0x8c18b8747169e 0x1543a48107007e)))) (q (q (q (w 0x2dc1c988528047 0x11a45d8809b00ea 0x244c0ca82430a82 0x11641cb81f2807f) (w 0xbbc52e404d83be 0xa3406e86470f22 0xa9405f82010b72 0xc5c5b280fd10fa)) (q (w 0x1714017405584da 0x6e43de82cf0212 0x182c02a811903ea 0x2cdc1398737065e) (w 0xc5c136807f1112 0x1d2c2c785eb0b96 0xcc0bf847b007e 0x41c0118019021a))) (q (q (w 0xfe18b804c805f 0x41c3a483170411 0x136086802f0046 0xbc026883f0e91) (w 0x8e38081070046 0x15041dd80b30895 0x11f43ae402f862e 0xdc44f9404d8e92)) (q (w 0xb8401480de80ab 0x3cc01140298046 0x34a02ec75b0eb2 0x111c1c4800703c2) (w 0x2cc254857b0ade 0xc5c02e87390fe6 0x17ac3ac81a30046 0x1d243ad804d0eb6))))))) (q (q (q (q (w 0x110401140078046 0x62003c007009b 0x38400c405d818e 0x2740114007800e) (w 0x8c223802e80eb 0x1dc040875c80ef 0x1d2422387570b1e 0x38402680070046)) (q (w 0x128402a40078032 0xcec315805587ba 0x1c3ac875b0342 0x1dc014805c80ef) (w 0x76c0224029800e 0x854002803a808b 0x63400b80370ada 0x1fcc059856b103e))) (q (q (w 0x111c27285eb062e 0x13ca002c2890046 0x1d745268a4b0476 0x111c0228739000a) (w 0x163c00380230eb2 0x64070804d0052 0x1d3c0758748800f 0x1ec017873c8053)) (q (w 0x1d2a017c0190832 0x1d24223831705ba 0x1d401787530046 0x1d2400084470052) (w 0xa600c80070046 0x6843158055051d 0xa40228736805f 0xde01180070832)))) (q (q (q (w 0xa401b802f0009 0x6400087530e92 0x8a002c74d000e 0xe82003c7370152) (w 0x3a2014c0230226 0x664014402f970e 0x8c0898555014a 0x44c0764005800a)) (q (w 0xa9415180170046 0x2f41d540178512 0x123c24686790d46 0x48400b8331172a) (w 0x70c1d08aef062e 0x1414480230226 0x1600c80010ea6 0x18ac3a782dd005d))) (q (q (w 0x44c26884d3079a 0x60c0528317088e 0x155423d84a50046 0x1d2400c80010ea6) (w 0x1c00c810b000a 0x12f422e800e800b 0x6340e4802b0132 0x28dc40f86f10eae)) (w 0x33418b80a509e2 0x90404280230226 0x7800a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979533911),(1,8412152194057900466201),(2,434216),(3,6788964822410622066741),(4,2040039),(5,563003284902903825),(6,136901613223976),(8,17593863946245),(9,309519165776215358179436208152),(10,59380405968901),(11,423386197755617333),(12,983093),(14,15101264019),(15,12281348129),(16,1035945570361876582),(17,1245237),(18,1761401),(22,1026939472229482628),(24,123702575153192),(25,1843312),(26,47832446869511),(28,123709756219444),(30,8892253978218906919048),(31,563005484597420073),(32,9334872240000218857513),(35,1974497),(36,1139547611030388788),(37,16175079607),(39,8892312525014532497544),(40,1085487370991141009),(43,391835709717291015),(44,37783101259511216742932505),(45,16980517079),(49,34155475169369098308501536),(50,84121834545192),(51,596752991886696863799912210484),(52,563005485268705340),(53,84121834528808),(54,84122371432488),(55,309519165702275243554281717801),(56,309519165960700800120834588713),(61,963870384137904182),(65,119861264629893),(67,55616491349509745386078248),(69,6457081081462711713832),(71,932349587208978577),(72,12685000756),(73,9187564042126802763982),(74,8892362088802709700753),(75,279803768650400364607071174700),(79,373811964620619780),(80,436896996301938696),(81,68725651120160),(82,68723168157716),(83,7969822190145161560104),(85,83571004588056),(86,7969822186296535294004),(87,10268876852),(88,14429610036),(92,125908578656389),(94,1837537373954220110),(96,123707340300433),(97,999887088072663092),(98,2039910),(100,136901546942504),(101,95667779698728),(103,1031424930250530868),(104,1031445275443667077),(106,10000310324),(107,100063679004726),(108,6752197450447744041001),(109,140754267463855),(112,123153423269974),(113,166646381895917574),(114,283758665985785895),(119,8892262976621531668532),(125,1008874494372872279),(128,7674633752568625430568),(129,8855509139100526166206),(130,2072697),(131,1015861),(133,991318),(134,704565),(136,15101255732),(139,53332421566486),(145,122605681082501),(146,140754200363233),(156,990887585466425396),(158,3763487110844574400551),(160,6789194542828612812839),(166,72846230033291969760231464),(174,72846340749789057327202344),(176,95118829191208),(177,563003285842878496),(180,136904835899432),(186,563012082338471996),(192,918838787857105041),(199,126458535805143),(203,82473305399348),(207,37783101264014816168976409),(209,132506789404712),(211,90718635196456),(212,125905154768936),(215,125905692565556),(218,1026915284114505769),(219,8892371076208741384232),(221,824227458869207081),(222,6752071343057685315625),(226,463918594066161671),(230,100617059360808),(232,127005338427432),(242,574473698252265853157117050920),(243,1116994424627699753),(247,234199826416320516),(270,219),(272,855784546461073543),(274,1031422182813761588),(275,101717106917416),(276,7010587004608040738951),(277,391847256132943897),(279,828760198978109492),(280,932346288942391348),(281,224858516987950),(287,56631627210784),(288,562980193548214313),(291,101715093651496),(292,918838789870395537),(293,1116994424628510761),(294,846777896961998900),(295,1117024664621465641),(296,1080992019110461481),(297,123709689569425),(298,136901614297140),(302,4612122915423689973777),(304,37782510923154717495468049),(306,68722496970784),(307,15089999627539622133777),(311,972846245767192617),(312,76170443977821176980406325),(315,8892267480221159063604),(317,103366375186484),(318,846774597487591476),(319,136905372401704),(320,846777896022474804),(325,136905371320360),(329,12282388532),(330,12550823988),(335,1153058408301273140),(339,1080990919196131503),(341,132503634845736),(342,309519165739276816442550591505),(344,101717107744820),(345,102815344263220),(347,576945347090337349318778265652),(349,125908578574484),(353,14698610836),(356,828762946817654836),(364,12282175540),(365,828760199582089268),(370,1022418281489924148),(372,8117540254073347932212),(373,8449437548705657290792),(375,47834259382294),(376,8412706204990915739700),(377,1126032413631692977),(378,101167016558644),(380,1783494178089844768),(381,51682885181459),(386,8117414167029421744180),(387,80274080735272),(389,4095636594410358423596),(398,563012082338471968),(400,2039904),(401,16980091054),(402,1013430876531531828),(404,1031425481684066356),(410,136901479923764),(411,132503030603828),(412,1130529412162420788),(424,15100747845),(434,508963389520404559),(435,30239724142614),(446,1153045214363517088),(449,11678351412),(450,103366442246196),(451,16980049972),(461,562984041973194793),(467,990907379897016372),(468,8892375604550803234868),(473,563012083211083817),(478,123705327009928),(490,1130504672546816052),(495,68726725288027),(501,950360687451996212),(504,100616321048628),(509,70126147123818736689381428),(513,136901614051380),(515,70126147029240944149037108),(517,15101001881),(527,16175079577),(528,2040033),(531,1121528812863168564),(534,77380034145969475148890263),(576,69219342092158518741434516),(588,15101100185),(595,1031422182880870452),(599,1220660),(605,68722496839697),(614,136904298405940),(620,923341288442593425),(629,1049457474527338644),(630,16980582452),(632,53330340814865),(643,15053106176229332672544),(646,9445818456959042035872),(649,9740317738225044078596),(650,1130506872912248884),(652,1121522215793655848),(693,1031448024223162516),(698,563012079989465129),(708,1040455772629491847),(753,132506252427473),(758,68723436609568),(767,2072817),(770,17181663422),(773,1499283),(798,218254266122244),(804,15053106176229601189969),(806,3252489),(807,3350793),(814,3320765255823988736044),(822,1121518367435563140),(825,217707194990636),(833,1026939476390346884),(845,3252551),(846,3318087),(849,222657145061452),(852,9445818456959042052256),(856,981903480117117076),(861,120409141018772),(862,3318111),(864,47832447107091),(865,16980295801),(880,100615582834820),(882,1080932088410931287),(904,1819516375891632160),(971,138003475005588),(978,10268893316),(981,14563606552),(987,1564844),(988,14563876960),(991,101167352135830),(1006,1810638),(1019,62126568054816),(1037,563012082606932016),(1053,30240126844950),(1057,131956697178221),(1058,436871705521209361),(1077,136904768422041),(1088,62126433706001),(1092,62126433837088),(1099,828762948696899734),(1100,136904768676024),(1129,1040432681274720431),(1173,1837530776884428881),(1180,98530332310453589293457414),(1182,14967038156),(1188,508963386433019940),(1196,391843407506776071),(1198,563012082741321796),(1209,234198726703366148),(1212,140754267545775),(1218,8389361723),(1219,463924644199129120),(1222,59380540940324),(1225,59380540940356),(1227,33853944789819433645621292),(1238,16711950520),(1257,100615448576132),(1258,12282159236),(1269,53327991848980),(1270,1153054010657718447),(1279,140754267267262),(1281,68723033915428),(1291,136904097587335),(1308,1135039063399170237),(1333,124809335308436),(1340,563003835598651442),(1341,828762948495523990),(1344,436871705521192977),(1348,125358017388679),(1359,138003474841748),(1365,53330340872217),(1366,405366852517666820),(1368,140753663287468),(1372,47833453633555),(1377,1648378493358686247),(1379,137454457438383),(1398,125908712800453),(1405,463901001410486280),(1407,37783101318059662709833774),(1408,463901001746030614),(1410,216195324652494865),(1411,391843405828792327),(1421,53330475089945),(1448,16778911919),(1454,240189082819664412155060797484),(1459,12027736546106338050089),(1460,62126567923729),(1469,3579060193706555678737),(1473,26391030702085),(1482,222105577119788),(1508,62126098341920),(1514,5111761501465224958596606862622853),(1521,391843406298685460),(1528,463924093772226582),(1529,62129655373872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2737702 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x27c0f48b670849 0x1a742478b011076 0x2e5400b80e30326 0xe6c18b80a51406) (w 0x256412080230226 0x79c00380050512 0x642e58107000a 0x102c3a440078e6e)) (q (w 0x172c01181e7000e 0x252003c019000a 0x87412487dd15da 0x3e40c38341011e) (w 0x1aec26c8388802f 0xae53584808053 0xc5c017c4f10ddd 0xde0028749020e))) (q (q (w 0x8c00380170e9d 0xfc3a54017806e 0x5c01dc10d000a 0xac1384017820e) (w 0x6043ee8aed00f2 0x33430280f9011e 0x18d401b80070046 0xcbc00085cb0b1e)) (q (w 0x5c44481710aea 0xc5c0028019021a 0x5e083803b020e 0xcbc1a4826b0ddd) (w 0x171c1de804305ae 0x1044370800f0182 0x126423d801d06be 0xc5c0028007019a)))) (q (q (q (w 0x8c00b8447020e 0x14341be83888033 0x1daa015c62b0d52 0x111c1378019083e) (w 0x5c08380050046 0x171c11483bc8033 0x7420886e1001e 0x1264066844706be)) (q (w 0x1d2a00ec47b0046 0x74011844704de 0x41c00c8575065e 0x160038017000a) (w 0x143168449053d 0x1efc19489d4800f 0x4143a940178526 0x1415e80408033))) (q (q (w 0x8e058800e803b 0xde002800d0a31 0x13b400cc0190ea1 0x65a01dc0050ea6) (w 0x1f741d3403f800a 0x32c10e8b5115da 0x91c0d483d507d6 0x142020c005015e)) (q (w 0x3c0308277007a 0xcdc03387a5007e 0x1410e817b015e 0xf412e86ee807b) (w 0x2a7c06d40438076 0xa457687dd0122 0x1eda022c005043a 0x161408186170672))))) (q (q (q (q (w 0x1bbc3a680450966 0x18d43a7825d0026 0x2bc2f5817b0086 0xec020810b096a) (w 0xd7c5ea4043800a 0x14c0c1812d0f4a 0x252457d824f031a 0x111c05785eb0a06)) (q (w 0x1401d874f04da 0x171c2c484a6808b 0x11ec19280d105d2 0x2bc223856b0712) (w 0x1d3400284e10072 0x10c3a4841f008a 0x10638087510082 0x30c09c83070201))) (q (q (w 0x61425284af08f6 0xacc1554043800a 0x1d3c00281a9029a 0x2c1c4b986c10372) (w 0x47c00880b300a6 0x42c073817713d6 0x1163a480050082 0x141c35182330e21)) (q (w 0x2c1c4b983f505de 0x2f2418e811f0022 0x39c08b817713d6 0x104085803b000a) (w 0x1d1a022c749008a 0xea2026c0050222 0xcc02240518b8a 0x874129804280ab)))) (q (q (q (w 0x141453c84908087 0x1b0417d8ab905de 0x2e5435e897307ea 0x2f8c25d81c516d2) (w 0x1407381730022 0xc3413e8287055a 0x12bc02186ef1102 0x6a402ec005096a)) (q (w 0x154002804d0076 0x1163a88041008a 0x1b0455c82ef1271 0x39c34d863d07ea) (w 0x4402b82650ce6 0x39c026c3670bda 0x11c3a440558076 0x1d3a030c05502ee))) (q (q (w 0x5dc01d806100b2 0x114020810b00aa 0x11639b80418ea2 0x1b8415881af112d) (w 0x1414983f1019e 0xbaa02ac0450e02 0x1860028227095e 0x130c2f88391132d)) (q (w 0x17643cb8461130a 0xe241c1823916a2 0x163c22682bb0586 0x89420c811309ca) (w 0x7c13284af0526 0x114030810b0076 0x19e00284b500aa 0x1414981d90441)))))) (q (q (q (q (q (w 0x19c0cf874e80eb 0x114030810b0076 0x1d2202ac00500aa 0x3940f8404b8096) (w 0xc34188827d031a 0x1d3c1368889037a 0x7c13280550096 0x10402280610526)) (q (w 0x1d4400284af0076 0x1425782248083 0x24f450b8022808b 0x10405c84af0576) (w 0x8e020843b000a 0x1d1a01bc0370081 0xa2c02040238046 0x28e427d404b800a))) (q (q (w 0x17ac20382e506b2 0x12c25780050076 0x144022404b87f6 0x11600280410a5e) (w 0x2ac44bc85bd0125 0x189c10e80450706 0xda022c0050082 0x6a400681690096)) (q (w 0xba01bc0050082 0x100c43582b7015a 0xec0028701015e 0x102017c041006e) (w 0x1eac01787490842 0xd3a017c0410b96 0x24aa025c0bd0466 0x12c2fb84c30466)))) (q (q (q (w 0x2fc43fb833315fe 0x58c2f6874f04da 0x114073803b02ee 0xc840118037005e) (w 0x104004874d0082 0x95400b40238e6e 0x5e00280230082 0x792011c4bb0cb9)) (q (w 0x8ba017c00f00d6 0x141264037800a 0x116002827c8083 0x12ba028c0050501) (w 0x1406a4055800a 0x19e002829280c3 0xb2203bc0050529 0x140484079800a))) (q (q (w 0x1fe00282d880fb 0xbc2040c00505b5 0x144b94085800a 0x23600281ee8113) (w 0xbd2001c0050005 0x1419a4091800a 0x25600283368127 0x12204cc0050709)) (q (w 0x142664049800a 0x27600283d48137 0xe204fc005070d 0x140574039800a) (w 0x2a600282b0814b 0x100a056c00504a9 0x1407740af800a 0x2d600281388163))))) (q (q (q (q (w 0x91a006c0050019 0x1428a40b7800a 0x2ee00281a68173 0x89a00fc005003d) (w 0x140b040bf800a 0x30e00284268183 0x32a063c00504f5 0x1406c40cb800a)) (q (w 0x346002815c819f 0xc12069c0050461 0x140cf40d5800a 0x36603b8212800b) (w 0x26e380809b0ea1 0x36e03080bb006d 0x3c03080bb00a1 0x36404840998132))) (q (q (w 0x3460d181b701a2 0xb40078127007d 0x3e068806b00ca 0x19605f81cd14f5) (w 0x1c02040c0810369 0x1dd2003c74f000e 0x33c39e40d18dca 0x192067c0170e0e)) (q (w 0x36c048860b13a6 0x29a032c0bf00ce 0x29e0c18447014a 0x354022822d0369) (w 0x171c00b805502a6 0x20401b4045810a 0x5c3a54037802e 0x1d1c02d87748103)))) (q (q (q (w 0x2161c68aac80b7 0x197205fc10b0ea1 0x35623180bd04ce 0x35425f80a316b9) (w 0x17b411f89870016 0x1e92051c17909ba 0x1b4045812b00e6 0x5ec06580a30dde)) (q (w 0x1c0405b840b0e92 0x2fc04080550032 0x29c3a4406d8e6e 0x193405e82f880e7) (w 0x44051805f0c9e 0x5dc4c3823f023e 0x17e0e280e709ba 0x210c4c6818d00b9))) (q (q (w 0x17c3a480470e9e 0x640368737002e 0x21a00cc0bf0102 0xfe0bd80cd007e) (w 0x5dc18c800b0cb9 0x1a4011400b8666 0x9845f883330016 0x19400c400b81ce)) (q (w 0xbcc0a082c48033 0xbc04e82870a6e 0x37403580bb01b6 0x1e9407b80f10686) (w 0x29405b80cb007e 0x2dc0074023802e 0xa9a007c017014a 0xd0c2c381d1085a))))))) (q (q (q (q (q (q (w 0x3c31a80cb007e 0x425a80b70046 0x1c0405b80730216 0xbbc09e400f8e6e) (w 0x2241fa8ab90d82 0x47c008822b006a 0x46073817713d6 0xc402182ad0ddd)) (q (w 0x443a480010ea6 0x1cdc007810b0032 0x322007c0650ea2 0x1ac2008c00f001a) (w 0x63c275868301a6 0x1f7200cc3f91132 0x1dc109841516a2 0x14402080c10b8e))) (q (q (w 0x1c02011c00d0172 0x27c3a940118022 0x62017c00f001a 0x6600b80090876) (w 0x6403084b10cd9 0x136454480228033 0x5f402a800d0132 0x5d40314023802e)) (q (w 0x2c3778023061a 0x39c0b18bf10bda 0x1d2c0bb80190e8e 0x4439b80090e9a) (w 0x3c006827f0e9e 0x1d22005c017005e 0x3c006800b135a 0x9402d400b80ca)))) (q (q (q (w 0x17fc3ad400d8832 0x3c2ff80d0801f 0x1d4a006c753001a 0x2a003c00d000e) (w 0xf4377400d84ba 0x1d3c38080bf001a 0x1e39b8749000e 0x1eac38080c30e9d)) (q (w 0x1c0403f80070b96 0x1d3c2f1802a800f 0x12d43dc80390312 0x132003c701000e) (w 0x2c00180e702ee 0x9ac582400d802e 0x2e0c046400f8016 0x2c540884504d6))) (q (q (w 0x2d403a802c8023 0xb0c1a087dd0106 0xb200cc01700aa 0x64058808f0212) (w 0x15c00886ef02fa 0x1cdc1a0801f00aa 0x42c2268753001a 0x44c2e580250d86)) (q (w 0x5c3a4874f000e 0x254027400d8016 0x284001401182fa 0x4200cc0170016) (w 0x1bbc00c8053043a 0x1c39b81bf001e 0x343a880c50e92 0x48a003c00b0e9e))))) (q (q (q (q (w 0x1e419f89ed004e 0x24c02a8091006e 0x2c05680670c4e 0x1d3c0068751000e) (w 0x5c02240078066 0x944435400d8016 0x1f2007c009015e 0x11ec0068797158e)) (q (w 0x944092400d894a 0x2c00b80090c52 0xd400a85128023 0x15e45618bc903ea) (w 0x1924351864f0db2 0xecc1ef8bf307a6 0x4c3a588431036 0x43a9826d0b1e))) (q (q (w 0x5c00587490216 0x1d42009c0070e6e 0x2c00b8701001e 0x1c2c78013001f) (w 0xa405c89fe8027 0xcbc37c80b302fa 0x2dec08d8635061a 0x145558b1b01ce)) (q (w 0x163c0018177003a 0x44c2e5824b04da 0x3ea00ac00b002e 0x2c00a80e100b2) (w 0x1ec00280d6802b 0x2c01280150e76 0x6604b84c2802b 0x5c2c780490ea5)))) (q (q (q (w 0x12c0c88018803b 0x744218163131a 0x2fc41a683330662 0x1d2c3a880090e9a) (w 0x1c00a826d0b1e 0x4c00180e702ee 0x212004c0170016 0x263440d83df0036)) (q (w 0x2ac1b2854112ba 0xd3c18680c70e0e 0x1c13681050ea6 0x660058017003e) (w 0x2a406388d30645 0x1d4c01080010156 0xc2a00dc02500ce 0xc442cb8bf3048a))) (q (q (w 0x2224132834d0a82 0x1d2400c801b019e 0x7c15e800704da 0x163c007800b0026) (w 0xd444c9400f800e 0x1c0436187531086 0x94003858f0e96 0x32009c017001e)) (q (w 0x1d34052844702f6 0x26c00780130e02 0xc070400d801e 0x1d7a001c00b002e) (w 0xaf400281bb00de 0x2224136834d05ee 0x5c0058003003e 0x5400180010ea6)))))) (q (q (w 0x1cda000c00d000e 0x102001c7490012 0xc340018067015a 0x1d440bb80551112) (w 0x3400380010e92 0x1c41a640018016 0x16439b81bb003e 0x4442187510216)) (q (w 0x425a803b0e96 0x34003826d0b1e 0x170016 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h32 h36 h44 h52 h58 h59 h64 h78 h79 h96 h100 h106 h122 h123 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2737702 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1039,(R u121 Z2106 121),(R Z3207 u122 122)⟩,⟨(R Z296 u69 69),(R Z1230 u96 96),(R u78 Z2371 78),Z3602⟩,⟨Z548,(R u85 Z1481 85),(R Z2593 u122 122),(R (R Z3928 u36 36) u100 100)⟩,⟨(R u79 Z808 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u127 Z2841 127),(R u79 Z808 79)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1084 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u127 Z3291 127)⟩,⟨(R u1 Z420 1),Z1305,(R u127 Z2416 127),Z3661⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1533,(R Z2646 u123 123),Z4031⟩,⟨Z920,(R u101 Z1936 101),Z2903,Z920⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1140 21),Z2256,Z3323⟩,⟨(R u106 Z489 106),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3752⟩,⟨(R u78 Z701 78),(R u127 (R u79 Z1598 79) 127),Z2764,Z4061⟩,⟨Z946,(R u101 Z1995 101),(R u121 Z2941 121),Z946⟩⟩,⟨⟨Z172,(R u32 Z1190 32),Z2329,Z3491⟩,⟨Z516,Z1429,(R u121 Z2516 121),Z3868⟩,⟨(R u79 Z761 79),(R (R Z1761 u97 97) u100 100),Z2796,Z4134⟩,⟨(R Z983 u81 81),Z2047,(R u127 (R u121 Z3132 121) 127),(R Z983 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1046 21),(R u106 Z2154 106),(R u127 Z3240 127)⟩,⟨(R u79 Z343 79),(R u57 Z1239 57),(R u78 Z2375 78),Z3610⟩,⟨(R u79 Z555 79),(R u85 Z1493 85),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3933⟩,⟨(R u78 Z816 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2851,(R u78 Z816 78)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1106 85),Z2201,(R u127 Z3296 127)⟩,⟨(R u65 Z437 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2421 79),Z3668⟩,⟨Z603,(R u78 Z1545 78),Z2678,Z4040⟩,⟨Z924,(R u101 Z1941 101),Z2909,Z924⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1157 85),(R u106 Z2265 106),Z3328⟩,⟨(R u78 Z496 78),Z1372,Z2471,Z3810⟩,⟨(R u78 Z714 78),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2768,(R (R Z4105 u36 36) u100 100)⟩,⟨(R Z959 u17 17),(R u101 Z2000 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z959 u17 17)⟩⟩,⟨⟨Z179,(R u32 Z1197 32),(R (R Z2354 u14 14) u42 42),Z3501⟩,⟨Z528,Z1436,Z2560,Z3900⟩,⟨(R u79 Z773 79),(R (R Z1787 u33 33) u36 36),(R Z2801 u117 117),Z4141⟩,⟨Z990,(R Z2058 u100 100),(R u127 (R u121 Z3144 121) 127),Z990⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1066 85),(R (R u106 Z2166 106) u122 122),(R u127 Z3252 127)⟩,⟨Z402,(R u57 Z1251 57),(R (R Z2406 u15 15) u63 63),Z3633⟩,⟨Z562,(R u32 Z1504 32),Z2626,Z4017⟩,⟨Z896,(R u37 Z1908 37),Z2863,Z896⟩⟩,⟨⟨Z87,(R u85 Z1110 85),(R Z2219 u123 123),Z3304⟩,⟨Z455,Z1328,(R u127 (R u79 Z2427 79) 127),Z3692⟩,⟨Z616,(R u32 Z1554 32),Z2686,Z4046⟩,⟨Z929,(R u37 Z1960 37),(R u57 Z2924 57),Z929⟩⟩,⟨⟨Z139,(R u85 Z1168 85),(R u37 Z2278 37),Z3412⟩,⟨(R u106 Z500 106),(R Z1390 u123 123),Z2483,Z3816⟩,⟨(R u78 Z722 78),Z1712,(R Z2777 u53 53),(R (R Z4111 u36 36) u100 100)⟩,⟨Z969,Z2020,(R (R Z3099 u122 122) u123 123),Z969⟩⟩,⟨⟨(R Z193 u100 100),Z1205,(R u106 Z2361 106),Z3519⟩,⟨(R u79 Z539 79),(R Z1443 u96 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3908⟩,⟨Z777,Z1810,Z2806,Z4150⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2064,(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1078 21),Z2170,(R u127 (R Z3259 u123 123) 127)⟩,⟨Z406,(R u121 Z1274 121),(R u79 Z2412 79),Z3642⟩,⟨Z576,(R u32 Z1515 32),(R Z2641 u123 123),Z4025⟩,⟨Z901,(R u101 Z1932 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z901⟩⟩,⟨⟨(R u1 Z92 1),Z1129,(R u106 Z2250 106),Z3318⟩,⟨(R (R Z481 u14 14) u42 42),(R Z1339 u122 122),Z2444,Z3745⟩,⟨(R u79 (R u78 Z648 78) 79),(R u127 Z1592 127),(R Z2696 u100 100),Z4055⟩,⟨Z936,(R u101 Z1985 101),(R u57 Z2928 57),Z936⟩⟩,⟨⟨Z155,Z1180,(R u101 Z2304 101),Z3425⟩,⟨(R u106 (R u78 Z504 78) 106),Z1422,Z2487,Z3824⟩,⟨(R u79 Z755 79),(R u106 Z1755 106),Z2792,Z4126⟩,⟨Z979,(R Z2033 u36 36),Z3105,Z979⟩⟩,⟨⟨(R u78 Z288 78),Z1220,(R u106 Z2367 106),Z3525⟩,⟨(R u79 Z544 79),(R u21 Z1455 21),(R Z2588 u122 122),Z3916⟩,⟨(R u32 Z797 32),(R (R Z1815 u97 97) u100 100),(R (R Z2832 u53 53) u63 63),(R u32 Z797 32)⟩,⟨Z1020,(R u121 (R u106 Z2093 106) 121),Z3187,Z1020⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1040,(R u121 Z2109 121),(R Z3209 u122 122)⟩,⟨(R u79 Z331 79),(R Z1233 u96 96),(R u106 Z2372 106),Z3603⟩,⟨(R u79 Z550 79),(R u85 Z1482 85),Z2594,Z3930⟩,⟨(R u79 Z810 79),(R u101 Z1889 101),Z2842,(R u79 Z810 79)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1085 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u127 Z3292 127)⟩,⟨(R u1 Z421 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2417 79),Z3663⟩,⟨Z594,(R u78 Z1536 78),Z2674,Z4032⟩,⟨Z921,(R u101 Z1937 101),Z2906,Z921⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1142 21),Z2259,Z3325⟩,⟨(R u78 Z491 78),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3755⟩,⟨(R u78 Z707 78),(R u127 (R u79 Z1599 79) 127),Z2765,Z4062⟩,⟨Z954,(R u101 Z1996 101),(R u121 Z2942 121),Z954⟩⟩,⟨⟨Z173,(R u32 Z1191 32),Z2332,Z3495⟩,⟨Z520,Z1430,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3870⟩,⟨(R u79 Z763 79),Z1765,Z2797,Z4137⟩,⟨(R Z985 u81 81),Z2051,(R u121 Z3137 121),(R Z985 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u106 Z2158 106),(R u127 Z3241 127)⟩,⟨(R u79 Z346 79),(R u57 Z1242 57),Z2382,Z3612⟩,⟨(R u79 Z556 79),Z1496,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3936⟩,⟨(R u78 Z818 78),Z1905,(R u127 Z2852 127),(R u78 Z818 78)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1107 85),Z2205,(R u127 Z3298 127)⟩,⟨(R u65 Z441 65),Z1317,(R u127 (R u79 Z2424 79) 127),Z3670⟩,⟨Z612,(R u78 Z1546 78),Z2680,Z4041⟩,⟨Z925,Z1957,Z2910,Z925⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1159 85),Z2268,Z3351⟩,⟨(R u78 Z497 78),Z1375,Z2477,Z3811⟩,⟨(R u78 Z718 78),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2770,(R (R Z4106 u36 36) u100 100)⟩,⟨(R Z962 u17 17),Z2009,Z3052,(R Z962 u17 17)⟩⟩,⟨⟨Z181,(R u32 Z1199 32),(R u106 Z2356 106),Z3505⟩,⟨Z532,Z1440,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3901⟩,⟨(R u79 Z774 79),(R (R Z1788 u33 33) u36 36),(R Z2802 u117 117),Z4144⟩,⟨Z992,(R Z2060 u100 100),Z3158,Z992⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u106 Z2167 106) u122 122),(R u127 Z3253 127)⟩,⟨Z403,(R u121 Z1265 121),(R (R Z2408 u15 15) u63 63),Z3635⟩,⟨Z565,Z1507,Z2630,Z4018⟩,⟨Z897,(R u37 Z1910 37),Z2869,Z897⟩⟩,⟨⟨Z88,(R u85 Z1111 85),(R Z2220 u123 123),Z3307⟩,⟨Z459,(R Z1336 u122 122),(R u127 (R u79 Z2428 79) 127),Z3694⟩,⟨Z617,(R u32 Z1558 32),Z2688,Z4047⟩,⟨(R Z930 u81 81),(R u37 Z1961 37),(R u57 Z2925 57),(R Z930 u81 81)⟩⟩,⟨⟨Z141,(R u85 Z1169 85),(R u37 Z2281 37),Z3417⟩,⟨(R u106 Z501 106),(R Z1391 u123 123),Z2484,Z3817⟩,⟨(R u78 Z723 78),Z1731,(R Z2778 u53 53),(R (R Z4112 u36 36) u100 100)⟩,⟨Z970,Z2025,(R (R Z3100 u122 122) u123 123),Z970⟩⟩,⟨⟨(R u78 Z284 78),Z1214,(R u106 (R u78 Z2362 78) 106),Z3521⟩,⟨Z541,(R Z1445 u96 96),Z2579,Z3909⟩,⟨(R u32 Z794 32),Z1811,Z2812,Z4152⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u57 Z2076 57),(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1080 21),Z2181,(R u127 (R Z3260 u123 123) 127)⟩,⟨(R u1 Z408 1),(R u121 Z1277 121),Z2413,Z3645⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1518,(R Z2642 u123 123),Z4026⟩,⟨Z903,(R u101 Z1933 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z903⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1130 21),(R u106 Z2252 106),Z3319⟩,⟨(R (R Z484 u14 14) u42 42),(R Z1340 u122 122),Z2450,Z3746⟩,⟨(R u78 Z651 78),(R u127 (R u79 Z1595 79) 127),(R Z2698 u100 100),Z4056⟩,⟨Z941,(R u101 Z1986 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z941⟩⟩,⟨⟨Z158,Z1182,(R u101 Z2310 101),Z3427⟩,⟨(R u106 Z505 106),Z1423,Z2488,Z3825⟩,⟨(R u79 Z756 79),(R u106 Z1756 106),Z2793,Z4129⟩,⟨Z980,(R Z2034 u36 36),(R u57 Z3111 57),Z980⟩⟩,⟨⟨(R u78 Z290 78),Z1221,(R u106 (R u78 Z2368 78) 106),Z3545⟩,⟨(R u79 Z545 79),(R u21 Z1458 21),(R Z2589 u122 122),Z3922⟩,⟨(R u79 (R u78 Z804 78) 79),(R u37 Z1873 37),(R u127 Z2837 127),(R u79 (R u78 Z804 78) 79)⟩,⟨Z1036,(R u121 (R u106 Z2096 106) 121),Z3199,Z1036⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1041,(R u106 Z2148 106),(R Z3210 u122 122)⟩,⟨(R u79 Z334 79),(R Z1234 u96 96),(R u106 (R u78 Z2373 78) 106),Z3606⟩,⟨(R u79 Z551 79),(R u85 Z1488 85),Z2610,Z3931⟩,⟨(R u79 Z812 79),(R u101 Z1891 101),(R u127 Z2849 127),(R u79 Z812 79)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1103 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u127 Z3293 127)⟩,⟨(R Z429 u137 137),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u127 (R u79 Z2418 79) 127),Z3665⟩,⟨Z599,(R u78 Z1543 78),Z2675,Z4034⟩,⟨Z922,(R u101 Z1938 101),Z2907,Z922⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1144 21),(R u106 Z2261 106),Z3326⟩,⟨(R u106 (R u78 Z492 78) 106),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2464,Z3756⟩,⟨(R u78 Z709 78),(R u32 Z1609 32),Z2766,Z4063⟩,⟨Z956,(R u101 Z1997 101),(R u121 Z2943 121),Z956⟩⟩,⟨⟨Z175,(R u32 Z1193 32),Z2343,Z3496⟩,⟨Z521,Z1434,Z2541,Z3871⟩,⟨(R u79 Z767 79),Z1782,Z2798,Z4138⟩,⟨(R Z988 u81 81),Z2052,(R u121 Z3138 121),(R Z988 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1060 85),(R u106 Z2161 106),(R u127 Z3245 127)⟩,⟨Z400,(R u57 Z1245 57),Z2383,Z3613⟩,⟨(R u79 Z557 79),Z1500,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3937⟩,⟨Z883,(R u37 Z1906 37),(R Z2855 u117 117),Z883⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1108 85),Z2214,Z3301⟩,⟨(R u65 Z443 65),Z1325,(R u127 Z2425 127),Z3689⟩,⟨Z613,(R Z1548 u96 96),Z2682,Z4042⟩,⟨Z926,Z1958,Z2911,Z926⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1166 85),(R Z2274 u100 100),Z3353⟩,⟨(R u106 (R u78 Z498 78) 106),Z1381,Z2478,Z3813⟩,⟨(R u78 Z719 78),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2771,(R (R Z4107 u36 36) u100 100)⟩,⟨Z967,Z2011,Z3096,Z967⟩⟩,⟨⟨Z184,(R u32 Z1200 32),Z2358,Z3506⟩,⟨(R Z533 u15 15),(R Z1441 u96 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3902⟩,⟨(R u79 Z775 79),Z1808,(R Z2803 u117 117),Z4145⟩,⟨Z995,(R Z2062 u100 100),Z3166,Z995⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1076,(R (R u106 Z2168 106) u122 122),(R u127 Z3257 127)⟩,⟨Z404,(R u121 Z1268 121),Z2409,Z3637⟩,⟨Z566,(R u32 Z1511 32),Z2636,(R (R Z4022 u36 36) u100 100)⟩,⟨Z898,(R u37 Z1911 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z898⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1112 85),(R Z2221 u123 123),(R Z3316 u96 96)⟩,⟨Z462,(R Z1337 u122 122),Z2435,Z3697⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R Z1579 u15 15) u63 63),Z2691,Z4048⟩,⟨(R Z932 u81 81),(R u37 Z1969 37),(R u57 Z2926 57),(R Z932 u81 81)⟩⟩,⟨⟨Z146,(R u85 Z1170 85),(R u37 Z2284 37),Z3418⟩,⟨(R u78 Z502 78),(R Z1392 u123 123),Z2485,Z3820⟩,⟨(R u79 Z753 79),(R (R (R Z1733 u33 33) u36 36) u42 42),Z2790,Z4124⟩,⟨Z971,Z2026,(R (R Z3101 u122 122) u123 123),Z971⟩⟩,⟨⟨Z285,Z1215,(R u78 Z2365 78),Z3522⟩,⟨Z542,(R Z1446 u96 96),Z2583,Z3910⟩,⟨Z795,(R (R Z1813 u97 97) u100 100),Z2813,Z4162⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u57 Z2080 57),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u21 Z1081 21),Z2185,(R u127 (R Z3262 u123 123) 127)⟩,⟨(R u1 Z414 1),(R Z1282 u81 81),(R u127 Z2414 127),Z3649⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1525 u14 14),(R Z2644 u123 123),Z4027⟩,⟨(R Z906 u17 17),(R u101 Z1934 101),Z2887,(R Z906 u17 17)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1131 21),(R u106 Z2253 106),Z3321⟩,⟨(R u78 Z486 78),Z1341,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3747⟩,⟨(R u79 Z660 79),(R u79 Z1596 79),(R Z2699 u100 100),Z4057⟩,⟨Z944,(R u101 Z1987 101),(R u121 Z2939 121),Z944⟩⟩,⟨⟨(R Z163 u36 36),(R u32 Z1187 32),(R u101 Z2322 101),Z3428⟩,⟨Z512,Z1424,(R u57 Z2490 57),Z3854⟩,⟨(R u79 Z757 79),Z1757,Z2794,Z4131⟩,⟨Z981,Z2045,(R u57 Z3112 57),Z981⟩⟩,⟨⟨(R u78 Z291 78),Z1224,Z2369,Z3546⟩,⟨Z546,(R u21 Z1462 21),(R Z2591 u122 122),Z3923⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 Z1875 37),Z2839,(R u79 (R u78 Z805 78) 79)⟩,⟨Z1037,(R u121 (R u106 Z2100 106) 121),(R Z3205 u122 122),Z1037⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1044 21),(R u106 Z2152 106),(R u127 Z3239 127)⟩,⟨(R u79 Z335 79),Z1235,(R u106 (R u78 Z2374 78) 106),Z3608⟩,⟨Z554,(R u85 Z1490 85),Z2613,Z3932⟩,⟨(R u78 Z814 78),(R u101 Z1895 101),(R u127 Z2850 127),(R u78 Z814 78)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1104 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u127 Z3295 127)⟩,⟨(R u65 Z434 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u127 Z2420 127),Z3666⟩,⟨Z600,Z1544,Z2677,(R (R Z4038 u36 36) u100 100)⟩,⟨Z923,(R u101 Z1939 101),Z2908,Z923⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1156 85),(R u106 Z2262 106),Z3327⟩,⟨(R u106 Z495 106),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2469,Z3774⟩,⟨(R u78 Z713 78),(R u32 Z1620 32),Z2767,(R (R Z4104 u36 36) u100 100)⟩,⟨(R Z957 u17 17),(R u101 Z1998 101),(R u121 Z2944 121),(R Z957 u17 17)⟩⟩,⟨⟨Z178,(R u32 Z1196 32),(R (R Z2351 u14 14) u42 42),Z3500⟩,⟨Z522,Z1435,Z2548,Z3895⟩,⟨(R u79 Z772 79),Z1785,Z2799,Z4139⟩,⟨Z989,Z2053,(R u127 (R u121 Z3143 121) 127),Z989⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1062 85),(R (R u106 Z2164 106) u122 122),(R u127 Z3246 127)⟩,⟨Z401,(R u57 Z1248 57),Z2387,Z3632⟩,⟨Z558,(R u32 Z1501 32),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3938⟩,⟨Z894,(R u37 Z1907 37),Z2859,Z894⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1109 85),(R Z2217 u123 123),Z3302⟩,⟨(R u65 Z446 65),Z1326,(R u79 Z2426 79),Z3690⟩,⟨Z614,Z1553,Z2684,Z4043⟩,⟨Z927,(R u37 Z1959 37),(R u57 Z2923 57),Z927⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1167 85),Z2276,Z3359⟩,⟨Z499,(R Z1389 u123 123),Z2482,Z3814⟩,⟨(R u78 Z720 78),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R Z2776 u53 53),(R (R Z4110 u36 36) u100 100)⟩,⟨Z968,Z2019,Z3097,Z968⟩⟩,⟨⟨(R Z192 u100 100),(R u32 Z1202 32),(R u78 Z2359 78),Z3517⟩,⟨(R Z538 u15 15),(R Z1442 u96 96),(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R Z3906 u36 36) u100 100)⟩,⟨(R u79 Z776 79),Z1809,(R Z2804 u117 117),Z4146⟩,⟨Z1001,(R Z2063 u100 100),Z3178,Z1001⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1077 21),(R (R u106 Z2169 106) u122 122),(R u127 (R Z3258 u123 123) 127)⟩,⟨Z405,(R u121 Z1271 121),(R u127 Z2411 127),Z3641⟩,⟨Z567,(R u32 Z1513 32),Z2639,Z4024⟩,⟨Z899,(R u37 Z1913 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z899⟩⟩,⟨⟨(R u1 Z91 1),Z1128,(R Z2222 u123 123),Z3317⟩,⟨Z473,(R Z1338 u122 122),Z2439,Z3742⟩,⟨(R u79 (R u78 Z647 78) 79),(R u79 Z1591 79),(R Z2694 u100 100),(R (R Z4053 u36 36) u100 100)⟩,⟨(R Z934 u81 81),(R u37 Z1972 37),(R u57 Z2927 57),(R Z934 u81 81)⟩⟩,⟨⟨Z149,(R u85 Z1171 85),(R u37 Z2291 37),Z3424⟩,⟨(R u106 (R u78 Z503 78) 106),(R Z1393 u123 123),Z2486,Z3823⟩,⟨(R u79 Z754 79),(R (R (R Z1734 u33 33) u36 36) u42 42),Z2791,Z4125⟩,⟨Z972,Z2031,(R (R Z3102 u122 122) u123 123),Z972⟩⟩,⟨⟨(R u78 Z287 78),Z1218,(R u106 Z2366 106),Z3524⟩,⟨(R u79 Z543 79),(R u21 Z1449 21),Z2586,Z3914⟩,⟨(R u32 Z796 32),(R (R Z1814 u97 97) u100 100),(R (R Z2830 u53 53) u63 63),Z4163⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R Z2086 u33 33) u42 42),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1083 21),Z2188,(R u127 (R Z3263 u123 123) 127)⟩,⟨(R u1 Z415 1),Z1288,(R u79 Z2415 79),Z3651⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u78 Z1532 78),(R Z2645 u123 123),Z4030⟩,⟨(R Z908 u17 17),(R u101 Z1935 101),Z2892,(R Z908 u17 17)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1133 21),Z2255,Z3322⟩,⟨Z488,Z1358,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3750⟩,⟨(R u78 Z700 78),(R u127 Z1597 127),Z2753,Z4058⟩,⟨Z945,(R u101 Z1988 101),(R u121 Z2940 121),Z945⟩⟩,⟨⟨(R Z164 u36 36),Z1189,Z2325,Z3488⟩,⟨Z515,Z1428,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3866⟩,⟨(R u79 Z759 79),(R u106 Z1758 106),Z2795,Z4133⟩,⟨Z982,Z2046,(R (R Z3129 u53 53) u63 63),Z982⟩⟩,⟨⟨(R u78 Z293 78),Z1227,(R u78 Z2370 78),Z3598⟩,⟨Z547,(R u85 Z1475 85),(R Z2592 u122 122),Z3924⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1879 37),(R u127 Z2840 127),(R u79 (R u78 Z807 78) 79)⟩,⟨Z1038,(R u121 Z2102 121),(R Z3206 u122 122),Z1038⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
