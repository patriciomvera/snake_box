import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2677677 : Store4 := (node (node (node (node (node (lf 57349) (lf 32988905898004) (lf 1974385) (lf 57349)) (node (lf 44533509529617) (lf 1613893) (lf 17249018097) (lf 44533509529617)) (node (lf 104463940632718) (lf 132505178595473) (lf 3162451) (lf 104463940632718)) (node (lf 7315267629) (lf 130307497435301) (lf 7315267629) (lf 7315267629))) (node (node (lf 11074084997) (lf 1107986125593821334) (lf 2023651) (lf 11074084997)) (node (lf 10268876947) (lf 5369282568) (lf 3162391) (lf 10268876947)) (node (lf 99517413531813) (lf 136904298930329) (lf 3285391) (lf 99517413531813)) (node (lf 7449468967) (lf 9076870068535266394310) (lf 7449468967) (lf 7449468967))) (node (node (lf 13355901063) (lf 1423205656064114732) (lf 140754200477928) (lf 13355901063)) (node (lf 1252013892092182534) (lf 13758931085) (lf 3211559) (lf 1252013892092182534)) (node (lf 56628540203047) (lf 1843421) (lf 1474612) (lf 56628540203047)) (node (lf 62125695639569) (lf 1117024664621449384) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 92919001325703) (lf 4228309039) (lf 68727664902236) (lf 92919001325703)) (node (lf 17593863946248) (lf 16040714383) (lf 3211583) (lf 17593863946248)) (node (lf 22542538801160) (lf 53332622835744) (lf 22542538801160) (lf 22542538801160)) (node (lf 3959857203) (lf 1135039063399170220) (lf 3959857203) (lf 3959857203)))) (node (node (node (lf 1106053) (lf 846776247694688404) (lf 62129789599792) (lf 1106053)) (node (lf 936845489248256136) (lf 15369609413) (lf 3162371) (lf 936845489248256136)) (node (lf 158331889188880) (lf 1728659) (lf 3293533) (lf 158331889188880)) (node (lf 11879686309) (lf 1062975421309026468) (lf 11879686309) (lf 11879686309))) (node (node (lf 11074183301) (lf 4094124083) (lf 2056371) (lf 11074183301)) (node (lf 12147957909) (lf 181425459019852) (lf 3293463) (lf 12147957909)) (node (lf 125906229502117) (lf 8255152219) (lf 3219847) (lf 125906229502117)) (node (lf 11879702695) (lf 9076870068535266164902) (lf 11879702695) (lf 11879702695))) (node (node (lf 22541666164743) (lf 16980091067) (lf 2056315) (lf 22541666164743)) (node (lf 10268893319) (lf 7449747535) (lf 3195179) (lf 10268893319)) (node (lf 127005338443943) (lf 1826911) (lf 1867876) (lf 127005338443943)) (node (lf 97318524493969) (lf 62129722662957) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 92919001391241) (lf 12819292335) (lf 1153060609606910140) (lf 92919001391241)) (node (lf 118757524684948) (lf 7583965263) (lf 3293509) (lf 118757524684948)) (node (lf 1044928033423917192) (lf 194620404039779) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12282405043) (lf 62129856897071) (lf 12282405043) (lf 12282405043)))) (node (node (node (lf 1089541) (lf 34638307581975) (lf 9445818464107209818288) (lf 1089541)) (node (lf 5570224147) (lf 6912860231) (lf 3252619) (lf 5570224147)) (node (lf 55528357437477) (lf 120960776290500) (lf 3162467) (lf 55528357437477)) (node (lf 15906218149) (lf 61029808365607) (lf 15906218149) (lf 15906218149))) (node (node (lf 4764803079) (lf 16845873339) (lf 1126035161941164210) (lf 4764803079)) (node (lf 12147957909) (lf 5436448837) (lf 3244321) (lf 12147957909)) (node (lf 1026919682631049348) (lf 1810525) (lf 123155503644696) (lf 1026919682631049348)) (node (lf 11745419407) (lf 128108608659625) (lf 11745419407) (lf 11745419407))) (node (node (lf 22541666164741) (lf 1548461) (lf 1007707) (lf 22541666164741)) (node (lf 12282159239) (lf 14027448519) (lf 3326251) (lf 12282159239)) (node (lf 127005875364007) (lf 15101321423) (lf 2064508) (lf 127005875364007)) (node (lf 132503030833321) (lf 68726792429613) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 13758505101) (lf 12819292335) (lf 7449862207) (lf 13758505101)) (node (lf 1269907) (lf 5436448785) (lf 3227975) (lf 1269907)) (node (lf 483375) (lf 59930162520101) (lf 483375) (lf 483375)) (node (lf 12282388627) (lf 7449927727) (lf 12282388627) (lf 12282388627)))) (node (node (node (lf 2483200005) (lf 34088551759894) (lf 1007667) (lf 2483200005)) (node (lf 29138736029715) (lf 13826056326) (lf 3326211) (lf 29138736029715)) (node (lf 55528894341157) (lf 120960776175764) (lf 3309933) (lf 55528894341157)) (node (lf 4228259887) (lf 60480052543526) (lf 4228259887) (lf 4228259887))) (node (node (lf 10134560903) (lf 1548349) (lf 2039929) (lf 10134560903)) (node (lf 12147925125) (lf 7315497029) (lf 3195173) (lf 12147925125)) (node (lf 30239321546759) (lf 1567320846287716428) (lf 138548666662936) (lf 30239321546759)) (node (lf 8781505959783715618958) (lf 136905372803301) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 2751602697) (lf 16980091061) (lf 138555311210682) (lf 2751602697)) (node (lf 18143619768329) (lf 14966972615) (lf 3309873) (lf 18143619768329)) (node (lf 1035927981531652230) (lf 53332689952801) (lf 131956697071716) (lf 1035927981531652230)) (node (lf 16174686377) (lf 132507057823917) (lf 16174686377) (lf 16174686377))) (node (node (lf 11745239183) (lf 17181425852) (lf 7382745150) (lf 11745239183)) (node (lf 120956615032972) (lf 6510223377) (lf 3244363) (lf 120956615032972)) (node (lf 1532079) (lf 59380406698020) (lf 1532079) (lf 1532079)) (node (lf 33538661720085) (lf 132507192058031) (lf 33538661720085) (lf 33538661720085))))) (node (node (node (node (lf 155653) (lf 103366241173668) (lf 62129856946257) (lf 155653)) (node (lf 97316510998665) (lf 6778626117) (lf 17249018081) (lf 97316510998665)) (node (lf 122058542629006) (lf 132505178579089) (lf 3227987) (lf 122058542629006)) (node (lf 4094009381) (lf 1062977070778040516) (lf 4094009381) (lf 4094009381))) (node (node (lf 13221568645) (lf 1107989974220062870) (lf 2023635) (lf 13221568645)) (node (lf 1220755) (lf 5369266184) (lf 3211543) (lf 1220755)) (node (lf 99517145063557) (lf 136354476007576) (lf 3342703) (lf 99517145063557)) (node (lf 4228243471) (lf 9076870068535266394278) (lf 4228243471) (lf 4228243471))) (node (node (lf 13356032135) (lf 12685107381) (lf 140754200477912) (lf 13356032135)) (node (lf 1252030384766599174) (lf 15906480269) (lf 3227943) (lf 1252030384766599174)) (node (lf 56628540137479) (lf 1810637) (lf 131953475846196) (lf 56628540137479)) (node (lf 11215841098488869093392) (lf 1941613) (lf 11215841098488869093392) (lf 11215841098488869093392))) (node (node (lf 84122371432581) (lf 1432179320012849198) (lf 68727664902204) (lf 84122371432581)) (node (lf 17593863929864) (lf 8781650092566125265038) (lf 3350935) (lf 17593863929864)) (node (lf 26391030841352) (lf 53332488618016) (lf 26391030841352) (lf 26391030841352)) (node (lf 3557187603) (lf 1957999) (lf 3557187603) (lf 3557187603)))) (node (node (node (lf 1204357) (lf 103366241058964) (lf 62129655382064) (lf 1204357)) (node (lf 936845489248239752) (lf 15369543813) (lf 3187075) (lf 936845489248239752)) (node (lf 158336117121040) (lf 14832836805) (lf 3211615) (lf 158336117121040)) (node (lf 15906250925) (lf 1062977070777794724) (lf 15906250925) (lf 15906250925))) (node (node (lf 13221798021) (lf 4094124059) (lf 1859795) (lf 13221798021)) (node (lf 1253525) (lf 1695949) (lf 3244315) (lf 1253525)) (node (lf 125906229436549) (lf 6241869851) (lf 1179664) (lf 125906229436549)) (node (lf 12819243183) (lf 9076870067985174806694) (lf 12819243183) (lf 12819243183))) (node (node (lf 1677795335) (lf 12685058221) (lf 1024123) (lf 1677795335)) (node (lf 12282175639) (lf 6375989319) (lf 3244331) (lf 12282175639)) (node (lf 100616656707719) (lf 6510338139) (lf 1884262) (lf 100616656707719)) (node (lf 11879702673) (lf 68727060930637) (lf 11879702673) (lf 11879702673))) (node (node (lf 756688309476966532) (lf 1564855) (lf 1153060609606779068) (lf 756688309476966532)) (node (lf 118757524684936) (lf 62128917192783) (lf 3342661) (lf 118757524684936)) (node (lf 1044931881915957384) (lf 15504023779) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12550840499) (lf 7584211023) (lf 12550840499) (lf 12550840499)))) (node (node (node (lf 1409359877) (lf 34088551858214) (lf 9445818464106941382832) (lf 1409359877)) (node (lf 3025491222364862709779) (lf 6912794631) (lf 3260675) (lf 3025491222364862709779)) (node (lf 29139809902597) (lf 120960776290452) (lf 3195235) (lf 29139809902597)) (node (lf 15906349229) (lf 56631493189671) (lf 15906349229) (lf 15906349229))) (node (node (lf 2617434119) (lf 12550824091) (lf 16712130791) (lf 2617434119)) (node (lf 12147925125) (lf 6241787981) (lf 3293473) (lf 12147925125)) (node (lf 1368103) (lf 68725987057755) (lf 125354526933016) (lf 1368103)) (node (lf 16040452263) (lf 136905372803303) (lf 16040452263) (lf 16040452263))) (node (node (lf 1677795333) (lf 16980091053) (lf 1007675) (lf 1677795333)) (node (lf 1253401) (lf 14966989007) (lf 3178801) (lf 1253401)) (node (lf 127005338427527) (lf 123160269373646) (lf 125359358771296) (lf 127005338427527)) (node (lf 11879686289) (lf 13429734148748914294828) (lf 11879686289) (lf 11879686289))) (node (node (lf 11610988677) (lf 17248542897) (lf 8188182622) (lf 11610988677)) (node (lf 1532059) (lf 62128917192781) (lf 3342663) (lf 1532059)) (node (lf 163831125229612) (lf 55531981545509) (lf 163831125229612) (lf 163831125229612)) (node (lf 1482805) (lf 7449731119) (lf 1482805) (lf 1482805)))) (node (node (node (lf 4630683653) (lf 855784546461073558) (lf 811091) (lf 4630683653)) (node (lf 29138736029701) (lf 5436399625) (lf 3350935) (lf 29138736029701)) (node (lf 55528894275589) (lf 16711950553) (lf 3211631) (lf 55528894275589)) (node (lf 7449485359) (lf 56631426072614) (lf 7449485359) (lf 7449485359))) (node (node (lf 11208302727) (lf 68723570860085) (lf 141303956300009) (lf 11208302727)) (node (lf 1237015) (lf 7315628109) (lf 3227941) (lf 1237015)) (node (lf 56628540153895) (lf 1810651) (lf 98967321215016) (lf 56628540153895)) (node (lf 1450033) (lf 136904835899561) (lf 1450033) (lf 1450033))) (node (node (lf 2751668233) (lf 16980091053) (lf 2072701) (lf 2751668233)) (node (lf 18143619751945) (lf 16040714439) (lf 3326257) (lf 18143619751945)) (node (lf 1384489) (lf 53332555735073) (lf 1384489) (lf 1384489)) (node (lf 16174686353) (lf 139104396091597) (lf 16174686353) (lf 16174686353))) (node (node (lf 13892722831) (lf 140750240579760) (lf 17249050873) (lf 13892722831)) (node (lf 120958896783508) (lf 7583965201) (lf 3260747) (lf 120958896783508)) (node (lf 12483674284) (lf 55531914428452) (lf 12483674284) (lf 12483674284)) (node (lf 32988906012708) (lf 132507191861423) (lf 32988906012708) (lf 32988906012708))))) (node (node (node (node (lf 155655) (lf 103366241173652) (lf 62129789829200) (lf 155655)) (node (lf 792713258540826760) (lf 6778560517) (lf 17248952545) (lf 792713258540826760)) (node (lf 122058542596238) (lf 6107586579) (lf 3277139) (lf 122058542596238)) (node (lf 7315234853) (lf 1062977070778040484) (lf 7315234853) (lf 7315234853))) (node (node (lf 11074117765) (lf 9076653868811560468630) (lf 2023603) (lf 11074117765)) (node (lf 12147925139) (lf 745549) (lf 3227927) (lf 12147925139)) (node (lf 125906229469349) (lf 6376104027) (lf 3252619) (lf 125906229469349)) (node (lf 7449600047) (lf 8781695141208057757862) (lf 7449600047) (lf 7449600047))) (node (node (lf 1122313) (lf 1548475) (lf 136905708339416) (lf 1122313)) (node (lf 10268893331) (lf 5436465223) (lf 3309863) (lf 10268893331)) (node (lf 10847144907794660253702) (lf 2072797) (lf 1490998) (lf 10847144907794660253702)) (node (lf 11216124826914795126800) (lf 68727060930661) (lf 11216124826914795126800) (lf 11216124826914795126800))) (node (node (lf 92918464454789) (lf 12819325111) (lf 68727664771132) (lf 92918464454789)) (node (lf 119307280507017) (lf 1712209) (lf 3178821) (lf 119307280507017)) (node (lf 26391030824968) (lf 1859683) (lf 26391030824968) (lf 26391030824968)) (node (lf 3959873587) (lf 7584211047) (lf 3959873587) (lf 3959873587)))) (node (node (node (lf 1204359) (lf 1499191) (lf 141303419363565) (lf 1204359)) (node (lf 1543675923) (lf 125358017388676) (lf 3195139) (lf 1543675923)) (node (lf 1351717) (lf 14832836757) (lf 3293535) (lf 1351717)) (node (lf 12684992677) (lf 1892455) (lf 12684992677) (lf 12684992677))) (node (node (lf 7231862348606289805445) (lf 8254890043) (lf 1859763) (lf 7231862348606289805445)) (node (lf 99516071190661) (lf 1794255) (lf 3178785) (lf 99516071190661)) (node (lf 810742502202318980) (lf 6376087635) (lf 138548129792016) (lf 810742502202318980)) (node (lf 16040468655) (lf 132506789404901) (lf 16040468655) (lf 16040468655))) (node (node (lf 2751537159) (lf 1548469) (lf 8389615707) (lf 2751537159)) (node (lf 100615582834823) (lf 7449731143) (lf 3260715) (lf 100615582834823)) (node (lf 127005875314855) (lf 6510338127) (lf 1966192) (lf 127005875314855)) (node (lf 16174686383) (lf 68727060930605) (lf 16174686383) (lf 16174686383))) (node (node (lf 9731940485) (lf 1564847) (lf 1139548160517701820) (lf 9731940485)) (node (lf 118757524668552) (lf 6510223437) (lf 3162439) (lf 118757524668552)) (node (lf 1044931881915941000) (lf 1876069) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 12148170899) (lf 7584210991) (lf 12148170899) (lf 12148170899)))) (node (node (node (lf 2483101701) (lf 34088551858198) (lf 1007715) (lf 2483101701)) (node (lf 7748434236364146507923) (lf 1468229558850871302) (lf 3293443) (lf 7748434236364146507923)) (node (lf 55528894308389) (lf 118761350267028) (lf 3228003) (lf 55528894308389)) (node (lf 15906218125) (lf 61029808136231) (lf 15906218125) (lf 15906218125))) (node (node (lf 4764917767) (lf 16845856923) (lf 16712130743) (lf 4764917767)) (node (lf 1220741) (lf 7315529805) (lf 3326241) (lf 1220741)) (node (lf 30239724216359) (lf 68725987057741) (lf 126454038577176) (lf 30239724216359)) (node (lf 16040583343) (lf 132506789404841) (lf 16040583343) (lf 16040583343))) (node (node (lf 22541666230281) (lf 2072765) (lf 16980599003) (lf 22541666230281)) (node (lf 18143619768341) (lf 16040730831) (lf 3211569) (lf 18143619768341)) (node (lf 127005875298439) (lf 1843297) (lf 126458870415456) (lf 127005875298439)) (node (lf 16174686381) (lf 13429788191944442740780) (lf 16174686381) (lf 16174686381))) (node (node (lf 918828891648401540) (lf 12752224432) (lf 8188182590) (lf 918828891648401540)) (node (lf 1794203) (lf 62127843418129) (lf 3162443) (lf 1794203)) (node (lf 1433773) (lf 59930162274341) (lf 1433773) (lf 1433773)) (node (lf 33538661834773) (lf 13503521126143398363182) (lf 33538661834773) (lf 33538661834773)))) (node (node (node (lf 4630814725) (lf 1107989974220161190) (lf 811059) (lf 4630814725)) (node (lf 1243006692703223812) (lf 5369282628) (lf 3178773) (lf 1243006692703223812)) (node (lf 10773348923201055662084) (lf 15101272217) (lf 3244399) (lf 10773348923201055662084)) (node (lf 4228243495) (lf 60480052314150) (lf 4228243495) (lf 4228243495))) (node (node (lf 13355786375) (lf 68723570810925) (lf 141303956299993) (lf 13355786375)) (node (lf 30238247673875) (lf 14832738501) (lf 3309861) (lf 30238247673875)) (node (lf 56627600613383) (lf 16980353243) (lf 1376296) (lf 56627600613383)) (node (lf 62125695688745) (lf 136905372803241) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 84122371432583) (lf 1564735) (lf 68727732019293) (lf 84122371432583)) (node (lf 17593863946260) (lf 13893165199) (lf 3178813) (lf 17593863946260)) (node (lf 26391030841380) (lf 53332622934096) (lf 26391030841380) (lf 26391030841380)) (node (lf 1466419) (lf 139104396091565) (lf 1466419) (lf 1466419))) (node (node (lf 11745222791) (lf 17181425840) (lf 17249050865) (lf 11745222791)) (node (lf 120958896783500) (lf 62128917192721) (lf 3293515) (lf 120958896783500)) (node (lf 3288703013) (lf 59380406452260) (lf 3288703013) (lf 3288703013)) (node (lf 32988906012692) (lf 131407143362735) (lf 32988906012692) (lf 32988906012692))))) (node (node (node (node (lf 141838207991812) (lf 99517749035156) (lf 62129789829168) (lf 141838207991812)) (node (lf 936845489248256140) (lf 1459221259950268420) (lf 1157563659344281824) (lf 936845489248256140)) (node (lf 53328528744465) (lf 185823505571858) (lf 3178845) (lf 53328528744465)) (node (lf 7315365933) (lf 1044961022799544484) (lf 7315365933) (lf 7315365933))) (node (node (lf 13221601413) (lf 4228358203) (lf 2056403) (lf 13221601413)) (node (lf 10268876933) (lf 745551) (lf 3277079) (lf 10268876933)) (node (lf 125905424130181) (lf 6241869907) (lf 3187075) (lf 125905424130181)) (node (lf 4058562945784431820814) (lf 9076843046387410583718) (lf 4058562945784431820814) (lf 4058562945784431820814))) (node (node (lf 1140924423) (lf 16980091067) (lf 140754200363224) (lf 1140924423)) (node (lf 100615582834835) (lf 6376005711) (lf 3162411) (lf 100615582834835)) (node (lf 10847144912193109417990) (lf 16980353229) (lf 1835104) (lf 10847144912193109417990)) (node (lf 11879702697) (lf 62129722662989) (lf 11879702697) (lf 11879702697))) (node (node (lf 92919001325701) (lf 1564859) (lf 68726725247036) (lf 92919001325701)) (node (lf 84122707067016) (lf 6510223439) (lf 3227973) (lf 84122707067016)) (node (lf 1044931881915957412) (lf 6913040483) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 3691405331) (lf 62129856897103) (lf 3691405331) (lf 3691405331)))) (node (node (node (lf 9798992004) (lf 30239992635415) (lf 8892402629997261095088) (lf 9798992004)) (node (lf 5570207763) (lf 1630279) (lf 3227907) (lf 5570207763)) (node (lf 29140078370853) (lf 14564237461) (lf 3318163) (lf 29140078370853)) (node (lf 11611185293) (lf 61029808365639) (lf 11611185293) (lf 11611185293))) (node (node (lf 1105927) (lf 4501284810151336230938) (lf 1728691) (lf 1105927)) (node (lf 10268876933) (lf 14631420108) (lf 3211553) (lf 10268876933)) (node (lf 1026915284316102788) (lf 14967070875) (lf 1245208) (lf 1026915284316102788)) (node (lf 12819226791) (lf 136904835916005) (lf 12819226791) (lf 12819226791))) (node (node (lf 1140924421) (lf 16980091061) (lf 8389615675) (lf 1140924421)) (node (lf 12282159251) (lf 7449862223) (lf 3309867) (lf 12282159251)) (node (lf 127004935774343) (lf 1576312652513886286) (lf 2031736) (lf 127004935774343)) (node (lf 11879686313) (lf 68726792429645) (lf 11879686313) (lf 11879686313))) (node (node (lf 11611021453) (lf 12819325111) (lf 1153060608667254972) (lf 11611021453)) (node (lf 155037179535378) (lf 7583965261) (lf 3211591) (lf 155037179535378)) (node (lf 483373) (lf 59930162520133) (lf 483373) (lf 483373)) (node (lf 12550856883) (lf 7449927759) (lf 12550856883) (lf 12550856883)))) (node (node (node (lf 4630585349) (lf 30239925518358) (lf 1007699) (lf 4630585349)) (node (lf 1220629) (lf 127007486173319) (lf 3318163) (lf 1220629)) (node (lf 55528088969221) (lf 120960373522580) (lf 3178861) (lf 55528088969221)) (node (lf 3288719399) (lf 60480052543558) (lf 3288719399) (lf 3288719399))) (node (node (lf 4765048839) (lf 9224227824150620029082) (lf 16577781943) (lf 4765048839)) (node (lf 1482901) (lf 6241755205) (lf 3178789) (lf 1482901)) (node (lf 56628003282983) (lf 1567305453124927564) (lf 131951596797976) (lf 56628003282983)) (node (lf 16040452239) (lf 136904835915945) (lf 16040452239) (lf 16040452239))) (node (node (lf 1677860873) (lf 12685058221) (lf 16980598971) (lf 1677860873)) (node (lf 13745439023113) (lf 14027448463) (lf 3244337) (lf 13745439023113)) (node (lf 819750800968704134) (lf 53332690051105) (lf 131956428636256) (lf 819750800968704134)) (node (lf 11879653521) (lf 132507057823949) (lf 11879653521) (lf 11879653521))) (node (node (lf 9731956871) (lf 140750240579760) (lf 8188051518) (lf 9731956871)) (node (lf 103364428988556) (lf 7584096337) (lf 3195211) (lf 103364428988556)) (node (lf 1532077) (lf 59380406698052) (lf 1532077) (lf 1532077)) (node (lf 29140480991253) (lf 132507192058063) (lf 29140480991253) (lf 29140480991253)))) (node (node (node (lf 10000343173) (lf 1107989974220161174) (lf 67076786634802) (lf 10000343173)) (node (lf 1243022085866012676) (lf 4698177544) (lf 3277077) (lf 1243022085866012676)) (node (lf 10773348927599370608644) (lf 16711884953) (lf 3260783) (lf 10773348927599370608644)) (node (lf 3154436111) (lf 128108608413863) (lf 3154436111) (lf 3154436111))) (node (node (lf 11208351879) (lf 1423171021246464044) (lf 1153058410315186392) (lf 11208351879)) (node (lf 30238247673863) (lf 15906480325) (lf 3326245) (lf 30238247673863)) (node (lf 30239724199943) (lf 16980386013) (lf 131952670539816) (lf 30239724199943)) (node (lf 62125695672361) (lf 1117024664621465768) (lf 62125695672361) (lf 62125695672361))) (node (node (lf 92918464454791) (lf 4228341815) (lf 68726792364093) (lf 92918464454791)) (node (lf 13745371906056) (lf 16040845519) (lf 3309885) (lf 13745371906056)) (node (lf 216195324652584968) (lf 53332622934048) (lf 216195324652584968) (lf 216195324652584968)) (node (lf 3691421747) (lf 1080994217999302828) (lf 3691421747) (lf 3691421747))) (node (node (lf 13892968591) (lf 17181409456) (lf 17249050849) (lf 13892968591)) (node (lf 120958896734348) (lf 123709085573265) (lf 3342667) (lf 120958896734348)) (node (lf 4094042157) (lf 128108474179749) (lf 4094042157) (lf 4094042157)) (node (lf 29140413874196) (lf 131957436039342) (lf 29140413874196) (lf 29140413874196))))))
set_option maxRecDepth 65536 in
private def p2677677 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88a2adc34508d9 0x87a10dc21b084a 0x48c105422383d2 0x112c23b455d8166) (w 0x6340c780f68abf 0x158620b847681ef 0x84a03ac2c100e9 0x4740b98261026a)) (q (w 0x122c24884b70996 0x158e0038489091e 0x1596212842d0745 0x3822b3c3e508e9) (w 0x77c10a456980ae 0x314064800e8ad7 0x99c136817a8adb 0x15be1b3839684cf))) (q (q (w 0x5ea2b8c52909ed 0x67c1094573839e 0x77c0ff419f8346 0x125e24b84a88347) (w 0xaa4267850f09f9 0x7b410244a982e6 0x2940074575814a 0x5cc24d84d08aef)) (q (w 0x15e620e837a89a3 0x12922bdc45702f5 0xd1418944a58a4a 0x6260c4817a8afb) (w 0x15fe0a684370751 0x5ca2c0c45108ed 0x53c0b544cf899e 0x73c090816c8b07)))) (q (q (q (w 0x161e12a827e8b0b 0x7f22c4c0b90aed 0x112c232458b83be 0x163e08a81fa8b1b) (w 0xb64197c32f06a5 0xd821a9c1050202 0x15c428d459185ee 0x84a2c9c3f50552)) (q (w 0x1494247459583be 0xf822cbc0070996 0x16661c183870322 0xf840c5819102d9) (w 0x167608a815c8b37 0x102a2cfc28b0b31 0x77c0fd45a1878a 0x169620a83788b47))) (q (q (w 0x5ea2d3c23908c5 0xdea124c24904b6 0x126c24c425b822a 0x126e0f680948933) (w 0x814137818d02f5 0x9be0f48223040e 0xd8a2d4c1ef02f5 0xbdc15045ab85ee)) (q (w 0xa822d7c05b0b5b 0x77c10b45b180b6 0x9f412882668b67 0x10cc22045b584fe) (w 0x1a2dcc39f0b6f 0xa7a247c491091e 0xf0c207449180b6 0x16ee15c8460881f))))) (q (q (q (q (w 0x16a60a885a9043d 0x3a2dec1e90405 0x1576102855d03da 0x11d22dfc14902f5) (w 0x3cc07e45c184ba 0x165e2cb817281fb 0x84a265c4cb02e5 0x10541bb45c3883a)) (q (w 0x13e627c82a88b8b 0x90e12b824302f5 0xa4102455d8aba 0x6360c682048b8f) (w 0x12262458489000d 0x15da245c26b04e9 0x90c2de82050052 0x8e413a457783d2))) (q (q (w 0x15da2e5c1bb0b93 0x15740ab457782a2 0x173605f80e08abb 0x15722e7c09b01c5) (w 0x10c2c4814d0292 0x162614583868abb 0x6bc0d4824d04e9 0x174e02d80e08ba3)) (q (w 0x15742e8857702ad 0x4540b0455d8086 0x174602182988aef 0x85c12e80bb06a5) (w 0x3c407d45d58426 0x174416e85d48baf 0x1514099835503be 0x175603780868ba3)))) (q (q (q (w 0x5ec03981d3010d 0x40c06780f3001e 0x10c295826b06a6 0x94403980fe810f) (w 0x3c07980b502f6 0xd4a039c0cf0206 0x41c04345d984d6 0xa6416e82d105b2)) (q (w 0x14fa043c3550086 0xcc41b1453f8ba6 0x1764135804300e6 0xb640a882f706aa) (w 0x14fc021829905ba 0x5341aa85d90176 0x21c021829905ba 0x17440a8852f0902))) (q (q (w 0x1ce02d80e28087 0x10c2043c05b0aed 0x25216cc30903e2 0x150a16ec0a301e2) (w 0x10c29d84810b5e 0x10e2ae852f051e 0x10c0a685d10a81 0x1112021c5b90aba)) (q (w 0xe7c219853b863e 0xc242be40438086 0x3d607a80fa8a7f 0x8ce11a82330861) (w 0x8d61e6823d08c5 0x142e15485710a15 0xe122a1c05b02c5 0x10741bc455d8786)))))) (q (q (q (q (q (w 0x110a2dcc1ff0ae3 0x72c12145d18636 0x11ca2ecc27d04f2 0x120c2e845db87ca) (w 0xebc1b583a68bbb 0x171c2de45df8866 0x10d42e845c783d2 0x914128817a8ba3)) (q (w 0x7ac09782028bc3 0xb6c1ff45e382ee 0xfbc1f884a88bcb 0x17a61b583a28bcf) (w 0x2b40768021040d 0x9fc13485e0815b 0x2c410345eb84fa 0x17be22584728bdb))) (q (q (w 0x9e413f81d504cd 0x17ce1e284628be3 0x17d607680230629 0x11122fbc3310631) (w 0x111a2fcc433075e 0x2c410245fb8766 0x17fe17d82a28bfb 0x90c13381a904f9)) (q (w 0x74c13346018496 0x6e2301c27904fe 0x180413381cb00f2 0x92e301824b0486) (w 0x99413481d502f5 0x872300c27904fe 0x9940bd460582a2 0x8de079823684cb)))) (q (q (q (w 0x622303c0f301f5 0xf41d341898356 0x82c0f581888c13 0xc520c4c27f040a) (w 0xf942f7460b8162 0x183e21682028c1b 0x118224cc499000d 0x16415146118896)) (q (w 0x18560aa82208c27 0x88230bc12b040d 0x6be0f48223035e 0x101a0c6c18d040d) (w 0xbec205422387ca 0x186e1b3839a8c33 0x9f20d7c1af04dd 0xdac1d0426f84ce))) (q (q (w 0x187e135821a8c3b 0x11d2310c0cb01d1 0x62413c46238896 0x63c0974189849e) (w 0x9c03a4025804a 0x63e21a844080eb 0x1a2d4c4370b51 0x12340034495892a)) (q (w 0x1e2498006891b 0x5ca249c4c702e5 0x13340b944c78992 0x132627a82a882e7) (w 0xaa2266c4f70551 0x13f415444f589f6 0xaa627f82a889ef 0xc1a27dc503060d))))) (q (q (q (q (w 0x140418344fd8a0a 0x13fe28a8368860f 0xda2280c51306d1 0x149c25043698a22) (w 0x13b629384ec8943 0x1322249c5270925 0x149c18344c98a4e 0xda62938368860f)) (q (w 0x123225cc5290971 0x14a4263448d8a52 0x133629484cc898f 0x12ea280c5290a01) (w 0x149426144bb8a4a 0x139e29284e68987 0x13ea278c52509e1 0x149427f44fb8a4a))) (q (q (w 0x140e290851e89ff 0x5ca003c521000d 0x148427a41738a42 0x12ce28784b289eb) (w 0x1422274c50f09d1 0x143c28645058a1e 0x125628784948a13 0x12fa27bc50f09ed)) (q (w 0x138c25a44bf89c6 0x136e27184da896b 0x16e2271c5a90435 0xf0c1c4450d822a) (w 0xc54198842b08ce 0x4541be450f8632 0x78c0f085968a23 0x144e10081fd0226)))) (q (q (q (w 0x31e06680c7001d 0x534066c437074d 0x147e15c84a88a2b 0xdee1bc837b0302) (w 0x992290c309001d 0x9fc13c81cb03a6 0x9f6134827c8a4b 0x149e2f984190b1d)) (q (w 0x178c0f580290405 0x82c01280fe8407 0xde420a84608a53 0x16e617b82a28b53) (w 0x11bc235818b0af5 0x4dc09e85968317 0x7ac10182048af7 0x74c0e5817a8407))) (q (q (w 0x189605e848e8bc7 0x1602313c25d04e9 0xbcc15445818696 0x10a423642eb85d6) (w 0x1bc038820907be 0x1012012c0ff004a 0x7ac11b4629878e 0x8de13d85e308ae)) (q (w 0x18ae204847106c1 0x129e0618007094d 0xf5627b851907a9 0x18b602880490931) (w 0x12640f280bd0429 0x44409c813509a2 0x4460b28163022e 0x18be05e81e70429))))))) (q (q (q (q (q (q (w 0x446317862d0221 0x92316c373083d 0x962958345016e 0x18c6200815b020e) (w 0x27c05f8007093d 0x13242838338800f 0x92319c3250673 0xbf6200815b05fa)) (q (w 0xb3c19281110551 0x102c204862b0576 0x18c417e836306c2 0x16c0b242fd8a92) (w 0x15142de810d0c57 0x2e418942fd85fa 0x18d61ba840a8c63 0x16c17b82a302ca))) (q (q (w 0xbf612c82fc8c6f 0x189231cc4190425 0x56c0124625817e 0x9617e81c10802) (w 0x9217ec3e50809 0x112c2f9402584b2 0x124c26e823e8be7 0x119c230822d0c77)) (q (w 0xb04013828c88cf 0x2dc07f82c1862e 0x18fe22784648c7b 0x2dc320c24d0a51) (w 0x6fc23386438662 0xf140ad81f3037a 0x15242a886370a92 0x66c23a4025804a)))) (q (q (q (w 0x66c23c44678332 0xf8c20846378332 0x65c31c84668823 0xdc14a46398332) (w 0x5f41bd816106ce 0x13bc31c81c502de 0xb2c1a584cd09aa 0x18e624984d286f7)) (q (w 0x6c1be4645838a 0x79412f821286fb 0x19260f482048c8f 0x27e244849d013d) (w 0xdec24c82850921 0x38404680bf0552 0xd2c163805b01c6 0xaa21bdc2f905da))) (q (q (w 0xf3c0e2864b89b6 0xd34230846702fe 0x716225858d0696 0x712326c1990425) (w 0x193e1b1802505f2 0xf3c15885c508c1 0xdc61b8841e8b8b 0xde21cdc0350735)) (q (w 0xcc1cd465186ce 0xdf608b837c8737 0x1a329c26308e9 0x1e07080e3017a) (w 0xd341b082c908e5 0xf440bf84628cab 0xdc622e83708caf 0x3a04fc08d013d))))) (q (q (q (q (w 0x169432b445d8056 0x640b045a587a2 0x45c02881648caf 0x38c019809e822f) (w 0x11d204fc16301c2 0x14641e9465988a6 0x148c1fa465b89ee 0xc941a683388cbb)) (q (w 0xfe40a883a28cbf 0x14a605b85288cc3 0x1922321c15b0c85 0x199611c8663816e) (w 0x446088825f047d 0x137c08886650a89 0x17141e884f70552 0x1634230834b0c9e))) (q (q (w 0x1954321835f06c6 0x8fe2a481f30896 0x1a134c26904ed 0x151402d80e306fa) (w 0x115c0bd81cd04d2 0x11bc23583c307ba 0x93c2a481f30662 0x9ac13b400788fa)) (q (w 0x9a41bd854484d3 0xd8c23e824f0376 0x15342a8800706be 0x186c2a542698a92) (w 0xb8c099828f073e 0xfec03f81b90826 0x1154157817b04ce 0x11ac1ed83dd08ae)))) (q (q (q (w 0x93c1a2847d08de 0xb941af83490a9a 0x15404f41b986c6 0x7cc0dc81db0a56) (w 0x1c13481170a9a 0x942a6823f0aa2 0xcc429440078a92 0xaa426f8110813f)) (q (w 0xd341a581c509ee 0x11841e883cf0b1a 0x98431d41118896 0xf44088855f04be) (w 0x112c04f858d08c2 0x122c2a2815b03e6 0x41c29581db049a 0x104204fc5490a9a))) (q (q (w 0x112415784750602 0x11bc2348347067a 0x8dc12e826707ba 0x76c04f855108fa) (w 0x1c083852b049a 0xa8a003c0250a9a 0x934331402580b6 0xd341a584f6813f)) (q (w 0xd341a584f88223 0x17640da8242822f 0x5ea0dcc6030496 0xa520e2c1d5039a) (w 0x93410541d589de 0x8fe1588376846f 0x55a125c0b70411 0x55e1d383a10366)))))) (q (q (q (q (q (w 0x1812127c07101fd 0x90c102426984e2 0xb541ff4277816e 0xa0c1e7837685cb) (w 0xd1e15f828c867b 0x18941a4c143042d 0xdee26784cb092a 0x9f21bec3c5080d)) (q (w 0x18041238249038a 0xf6e21b861484fb 0x8c1fdc42f0c15 0xec30440ad815a) (w 0x9f623e827c8823 0xe5a209c47b0885 0x3b21cbc3e70522 0x4ba1f3c0e90072))) (q (q (w 0x636103812f831a 0xf661ec81290709 0x110222ac3c50c21 0xe8a1d9c4330766) (w 0xe12021c3a10086 0xee4220446986d6 0x29c03180e68917 0xebc1b58382814f)) (q (w 0x1716068800e8a53 0x5542ef45d9819e 0x9142f185b48c03 0xebc1b58042848b) (w 0xebc22040438866 0x91430146058866 0x180e02b85fe848b 0x16aa059c0b30c2d)))) (q (q (q (w 0x7b422e4609866a 0xc5c0f6c20b040a 0x110e18f844288bb 0x4b230ac25508d5) (w 0x954237461b8322 0xc4c15e83148c87 0x54c16f83fe857b 0x9d2327c3a70742)) (q (w 0x93407d466384ce 0x199e0ca83e08ccb 0x22a334c3b70889 0xe0a038c30300e2) (w 0x3a2181c3870c36 0x534110461b8156 0x130e26181468cd7 0x15ca0d6c1ad07fd))) (q (q (w 0x10dc10e4573838e 0xaec19282a88cdb 0x97c13084a88cdf 0x19ce015812c8ce3) (w 0x126e18480a50935 0x118c00c84990cdd 0x19be0fd846503fa 0x11920c4c47b0311)) (q (w 0xc7c3054675847a 0x9a621b82688c17 0x81a2f4c1510bd1 0xc7c2234207885e) (w 0x19e615c829c8cef 0x9d227ac4f509f9 0xb6c14c467b8376 0x87233fc3a30cfb))))) (q (q (q (q (w 0x6541ef468183de 0x109c18b46838586 0x17a621b85e88d0b 0x199a343c06701d9) (w 0x5f42d246678586 0xe9421083a88b4b 0xea608a81a2874b 0x3fa12dc36704b5)) (q (w 0x1a2623786838d06 0x89c046839b0b2d 0x5740ff81fb0332 0x4ec0ef8595042e) (w 0x5740bf81fa8d17 0x1a2e09d81df0d16 0x77c345801303fd 0x4541b3813b02c2))) (q (q (w 0x1a3608d81fe8d17 0x12609e804902c1 0x1a3e11382290425 0x66c0cc85c30731) (w 0xac1bf828c8333 0xa0c1e383768b87 0x5f408f43778836 0x2c409785ec823f)) (q (w 0x106e18e80ec825f 0x82c09081c70cc5 0x7ac0bd80b1049a 0x9341058121040a) (w 0xf1417e45ed8162 0xc9c196835c8d23 0x65c0d084088d27 0x13f619684fc8d2b)))) (q (q (q (w 0xd7a34bc42b062d 0x12a234cc3610566 0xc7c297469b85ce 0x125426281448d3b) (w 0x1a7e2b28220898b 0x1a8608e84950979 0xaa2351c2f70811 0x9842ca46a58932)) (q (w 0x4540ff46a78282 0x5ac01081668d53 0x6540c980fe8d57 0x13242838336832b) (w 0x64350432b8656 0x1012283c1fb03fa 0x1a861f58473058e 0x159a335c4370cd5))) (q (q (w 0xa641d546ad8896 0x1ac608a81648d5f 0xfea01ec03d0531 0x2c41f3820503da) (w 0xfee1f2837c83db 0x592359c13b02c5 0xf3425446b580b2 0x1ae609d85b28d6f)) (q (w 0x58a35dc13b0b39 0x2bc20d405580aa 0x1af605580e68837 0x19ce1c286730705) (w 0x15ea2eec4330bb9 0x132a35fc1e103c6 0x45432846c18976 0x118a362c3c50d87)))))))) (q (q (q (q (q (q (q (w 0xccc2f346c78896 0x97408884768d93 0x8e411d8275099e 0x1b361f286a28d97) (w 0x1b3e1e483c70951 0xdea368c33108c1 0x132a369c09b0132 0x17240fe46d58c4a)) (q (w 0x1a9604c86a48b93 0xa5236bc1e103f5 0x191c32246d989e2 0xd341f784728c8f) (w 0x1b7627582868db7 0x145a2d2c5a50b2d 0x33c16e46df8926 0xd8a0f8c30903e2))) (q (q (w 0xb7617682a3056e 0x42a370c62501b9 0x1b9626786e38966 0x1b9e09d805b02c1) (w 0x123a374c19d02c5 0x1182375c4cb0272 0x118a376c44d064a 0x12a4227c44f0476)) (q (w 0x1bc60bf84a88ddf 0x1bce20481810809 0x130237ac2830539 0xacc20246f7898e) (w 0x51237cc3cb08c2 0xd0418c46f78dee 0x105620a83988df7 0x1bf624984dd0481)))) (q (q (q (w 0x1276244849d0139 0x1bfe0ce81a50731 0xd72380c1870815 0xca420f470385ee) (w 0x1c1616685ee8653 0x5840b28197028d 0x11b42248472828f 0x58408f81628893)) (q (w 0x2a60548640823f 0x107a261c4c30995 0x4c32b4641845a 0x51e26081468caf) (w 0xb1616282cd0809 0x158a383c18102c9 0x158e08a81df021e 0x1c26229822708ed))) (q (q (w 0x102a36bc23b0dad 0x1c2e17582a90572 0x12f2386c2b907a9 0x34410d44bd89d2) (w 0x6840ce86228e1f 0x1a2612a86888e23 0x11b4161819507bd 0x11c150419581fe)) (q (w 0xb0e03c8084808f 0x3ec03780f302f5 0x9921efc24901fe 0xfa4204426584e2) (w 0x9fc0e7826687d3 0x15cc137471384f2 0x91e3898253048e 0xa72129c3ed08e9))))) (q (q (q (q (w 0x19fc1d3426f8566 0x17941d142b3876e 0xe2c333802c8e27 0x1c560c3863a805b) (w 0xf40b54717834a 0xb6c0bd81d1007b 0x159428a81b50bca 0x7bc216821b076e)) (q (w 0x16da0e8c4350442 0xafc1f041ef876e 0x7240b34221870a 0x10cc33441c98292) (w 0x7ac090817a8acb 0x19a612182050416 0x131235bc3cb0d6d 0x12c06f47198d2a))) (q (q (w 0x1c761f183a48e37 0x562159c14d0565 0x5660b681690352 0x189a0b4c3bb0889) (w 0x1b7c1e9416d8472 0x15cc13986808353 0xace21a82b284e7 0x4c22b9c3bb0881)) (q (w 0x50c2cb46278d56 0xa3e147871c8b2f 0x3fa340c6c10239 0x60c37e46c18472) (w 0x1c7617c82a08dbf 0x62a2b1c1130ac5 0xbe4309418b8356 0x16b602c85ac8357)))) (q (q (q (w 0x3da0abc67d02ad 0xf7413340f781e2 0x6ec099815e8cfb 0xe9a0afc2750436) (w 0xf740bd47138e26 0x1a7e21b869e87bb 0x11a2147c133051d 0x9942714469875a)) (q (w 0x1c8608781fa8e3f 0x1aba026c04d02c5 0x1f603f807d036e 0x1f203fc4370cc1) (w 0x5040cc407d8362 0x117400483468333 0x11b421783170702 0x82c1a282050852))) (q (q (w 0xe820d8c259016e 0x115c1ee41b785a2 0x926124846b08de 0x101a12cc05701c5) (w 0x44c0ff4187830e 0x1084216821e85a3 0xd1e0f181fe843f 0x16da1c0c0a30a7d)) (q (w 0xd1432143dd88f6 0x10a601483188843 0x95412481cd04f5 0x115e02d80de8493) (w 0x3fa22ec15102f5 0x222235c06d016a 0xb4e03d810505a6 0x11b60c2817d0815)))))) (q (q (q (q (q (w 0x62e13c818b04fd 0xcfe19f847f04aa 0x14520e8c14d03a1 0xace1db82b30082) (w 0x15e20f7c47b03dd 0xa1608d868d050a 0xd14210867d0491 0x7840fe424988fa)) (q (w 0x28e05185d68843 0x3a237c289055d 0x10410d447f819e 0x9541a2818a8a7f) (w 0x51e24681468317 0xa1a2bcc0db0545 0xbec02344e589ca 0x1276046849c808f))) (q (q (w 0x16de13081350b29 0x19722ebc0970631 0x77c2c7464389a2 0x198617686f48cbb) (w 0xb4c080832f0209 0xc7c209407980f2 0xb4e1a286148203 0x133a197c2810a21)) (q (w 0x32c30f451184be 0x187e0aa866c8c2b 0x3fc2ad84270581 0x17407342c18d06) (w 0x6561a281948ab7 0xfd2028c0510b9d 0x1584336c473034a 0xdac1df4417882e)))) (q (q (q (w 0xf0c08683890716 0x184c20581650502 0x12c22b0c1c100b2 0x5c14344b1891e) (w 0x126200bc2a1053a 0x1012309c09b0132 0x5f411142f585ea 0x19f61a286888447)) (q (w 0x97c23b4683812e 0xfdc30e468988a6 0x1abe04d848e8c3b 0xf4a375c1350dd5) (w 0x189410b46f58572 0x77c04c809b0dd6 0x15dc0cb81648e47 0xeaa2bbc11500b6))) (q (q (w 0x11e222ec36b08ba 0x1c82392c34d07d6 0xccc1544721847a 0x1ca617d85608e4f) (w 0xe1a179c2f30c51 0x8c2cd4629875e 0xc0e1dc83028b37 0xd3a137c2b704dd)) (q (w 0xaf4146450b8a16 0x1cae16584a8851b 0x50e0a182930739 0x70a396c6b70809) (w 0x97c32c46398c72 0x46c2b8868c8e5f 0x1b04231411b8136 0xffa2b8c3c30cce))))) (q (q (q (q (w 0x199e1d383a10366 0x1bea360c3bb0b31 0x7a430b46fb863a 0x126c18482328c2f) (w 0x18c02e800e8467 0x184033800e80bb 0x126e04c848c80c7 0x82c15e85c30629)) (q (w 0xc7c146860a857b 0x160e02f8582851b 0x170e176833506c5 0x174215ec42f0579) (w 0xac21445d18906 0x22c16b80848057 0x10d4240848a810b 0xee41eb83828117))) (q (q (w 0xe0e0e585e085af 0x2be057802101d9 0xaba1ebc0990d5d 0x2161a1833b010a) (w 0x10a61a1833b055d 0x1baa245c04b0b99 0x26404d85cd8476 0x85c0d185a30e42)) (q (w 0xa4343460b83be 0x1abe15882868053 0x1bea314c36b0c51 0x5f410046eb8156) (w 0x8c29046fb82fe 0x1bac1f380ed0626 0xc8405583e78682 0x2bc10385f48643)))) (q (q (q (w 0x6ec2d3827e815f 0x9fe22583c507f6 0xe141c382bf0b35 0x70402a42bf824e) (w 0x12041dc843e80ab 0xfee24085fa8773 0x102a1d9c4810765 0xbdc20241bf837e)) (q (w 0x12041de8446887f 0x17c40e685e0888f 0xe0c29245218b6a 0x12c24743838bd6) (w 0xe6c1a4452580a6 0x166e33684768693 0xb9c23982cd0539 0xc414a42cd869a))) (q (q (w 0xd7214ec29d0546 0x17ba173c34d05ce 0x163411384610e2e 0x13d21aec44b0abe) (w 0x11d2230c32d011e 0x41c2b445a78dfe 0x178c2f080fc8ad3 0x26c24d40fd8396)) (q (w 0x26c00a81a28397 0x6d4112449b8b9e 0x10dc0a885e90b9f 0x8c405286488bd3) (w 0xdac21b83090862 0x294104423183d2 0x5ec09483850326 0x8c40f4836b02a2))))))) (q (q (q (q (q (q (w 0x64c33f80cc8327 0x361b58437001a 0x9da0c9c589001d 0x1fe1b5807f03d2) (w 0x64e007812b0325 0x341b583a302aa 0x17a42f24231886e 0x64c0aa80cd0082)) (q (w 0x8c400681e906d6 0x10423f400d80fe 0x4ac0948265044a 0x9c410e407f83d2) (w 0x341cf843703d2 0x1fc12540cd8486 0x10dc006839f03d2 0x5442e7400d819a))) (q (q (w 0x7a421b817b08ba 0x95c104407f801a 0x7a4119807f0252 0x33c1b58437014a) (w 0x116415683fe80ff 0x90c09485bc819b 0x5541d581b504ca 0x187c006836b086e)) (q (w 0x2e430b400d83d2 0x3603f800d001e 0x156a03fc2270e29 0xccc34d40cf8192) (w 0x64e34c835f06c2 0x9bc30882b50cf1 0x40e07981028413 0xa32112c3ad0c39)))) (q (q (q (w 0x2641a342318162 0x92e0ad87288467 0x8f436381850b45 0x1134192846484af) (w 0x576326815c84e3 0x9de11482270429 0xb5c15782970449 0x1c12112c43306d6)) (q (w 0xb1c2f7428d8596 0x1a5c1c342c78592 0x6740d2839c8593 0xa84357829e8597) (w 0x34606883da85af 0x14b21a3c2990ccd 0x16142df435f820e 0x1041a9438782d6))) (q (q (w 0xb6c03e81b50532 0x10bc097407d8bca 0x1192097c5f90462 0x1fe225861100fe) (w 0x6fa118c1110bdd 0x2fc38d41bf879a 0x10240c0863885b7 0x4d40ae439d880a)) (q (w 0xade15b85ba82bb 0x8ba1cfc05d01cd 0x79622981e504be 0xeae1b583ad07b1) (w 0x3f62f080fd0585 0x12a207ac33b01e9 0x99c08142c3856e 0x2b2081c5e303a6))))) (q (q (q (q (w 0xf3c36540ad81ca 0x197435381bb0302 0x39622586bb0d86 0x158c0d180d702c1) (w 0x1ae412f80bd017e 0x69a0c0c13b0b2a 0x67c1f881410332 0x126c312414184c2)) (q (w 0x69e11d863e833f 0x1b7a0e9c1150c15 0x85c10a8277033a 0x117c19783188677) (w 0x6742cb432f8662 0x6760ef856b042e 0x98a04fc09f0a81 0x614100426389c2))) (q (q (w 0x181a1e6c23d0d8e 0xf660e681c50bc2 0x5b62af816d0b19 0x98a1edc3350d91) (w 0x10c62af8263898e 0x18a2226c48107fd 0x4b41d7836b0442 0xffc17085d48443)) (q (w 0xf72170c17505ca 0x26c35242e5875e 0x55429f860087bb 0x7f404c850688bb) (w 0x74615981d088bf 0xdac21980cd05b1 0x34110817702ea 0xace1f08672819b)))) (q (q (q (w 0x3a1f0c36b03a1 0xaac300859f019a 0xebc1b5844d0bca 0xa62066c60508f6) (w 0xff40da85df08ba 0xd1a066c0cd02a2 0x64409682ab0012 0x10cc29486290b32)) (q (w 0xb62096c3af06d6 0x3c156817708b2 0xa2c0aa82990566 0x4b41d183a10512) (w 0xebc1b58433019a 0x181423d808b001a 0x362a283e10a8a 0x10cc10e842d03a1))) (q (q (w 0x10cc139408b829a 0x3361db818f029a 0x1aac0b5803908fd 0x10b4335814d019a) (w 0x22c0da85e50a2a 0x1aac23f408b876e 0x1041db814d019a 0x534045857f0d3e)) (q (w 0x28c007408b876e 0x189c0e440cd88d6 0x33412885e10292 0x4b61db81d70b06) (w 0xcba045c08b0a89 0x4542d4850d012e 0x5561e281518a4e 0x171c2ba80d1001d)))))) (q (q (q (q (q (w 0x3460f482690486 0x130a0bbc0070a81 0x21c0b28197006e 0x45417b805b0542) (w 0x63e006854882cb 0x149c11d823d02c9 0x115a0b2c54d071a 0x5942a8847b0d06)) (q (w 0x19f20b2c00d031e 0x64604b855108f6 0x1c7c135825102bd 0x15140b280bb00b6) (w 0x15420afc18f022a 0x14bc34e810102aa 0x9ac38741018866 0x15340af810082ab))) (q (q (w 0x22c29e800d0a92 0x340688540801b 0x17742a3400d8a8a 0x1502006c3b3001a) (w 0x71c0b3408b8362 0x2dc11b40d18292 0x5442a041018a82 0x10cc29d852e8293)) (q (w 0x8d43774151876e 0x59624681d482bf 0x2be09780b1015d 0x1732097c0b70a81) (w 0x6c60fd818f847a 0x10cc18f84130aa1 0x14f40578148836b 0x6d418f8151078a)))) (q (q (q (w 0x153418f85f90a92 0x812057c31f07f6 0x52612680b7057a 0x1502057c0af0a5d) (w 0x18cc1b040b18162 0xfdc237822482a3 0x2e40158206836b 0x524222402b8c62)) (q (w 0xe8a0a4c5410866 0x3a0e4c3a700fa 0x1c4c05c80a5029e 0x344121860f0cd2) (w 0x52418d8546814b 0xd341a5872c8173 0x11d439785ef04c2 0x15442a6844b05ee))) (q (q (w 0x1814021847b07c6 0x2e4057800d000e 0x1e29e85410766 0x71c2168411070d) (w 0x19a4102800f02f2 0x48c12680b70aea 0x10cc1d983b7014a 0x1aa2003c541000e)) (q (w 0x152422d81df0322 0x1c0f7853d001a 0x6cc01e40a58492 0xf61ff81ad0cce) (w 0x11e2052c2e50149 0x45c27c84cb07e6 0x77c0d88216816f 0x34624085208173))))) (q (q (q (q (w 0x49c1c2840d057d 0x63c04c86a88247 0x2bc2e9853c8293 0x3c18580a282f3) (w 0xff40a786c10bc2 0x48c01e81c90556 0x10cc2b985650902 0x10c1d7836b014a)) (q (w 0x41201ec5dd0a8e 0x112c1f182df0b82 0x5e405d80a50aa2 0xebc01e8157007e) (w 0xdac2ee85470086 0xfe219800d041a 0x41618780f50369 0xfc1ff83b90606))) (q (q (w 0x1c0f981530bc2 0xebc01e81570012 0xdac2ee85470086 0xfe219800d041a) (w 0xfe418185e10209 0xfc0e481058772 0x10cc01e81570012 0x1c0f9800d041a)) (q (w 0x151c02183af06d6 0x7cc082403f8bba 0xf40ab8009000e 0x17742a38043075e) (w 0x10cc006820d06d6 0x88408182e0820b 0x1dc082807d0c9e 0x14ac01e81570012)))) (q (q (q (w 0x341068433020e 0x29400381f3015e 0x151c02183af06d6 0x4b2004c03f0bba) (w 0x7cc043853d0da2 0x1544003844b078a 0x1524068854d014a 0x151c083852b0012)) (q (w 0x4c201ec0af0bba 0x59c186800f01ee 0x75c09685830d56 0x1c0f983b70aca) (w 0x151c083852b0012 0xf409980af0bba 0x14f40a48526807f 0x46c0ef803d007e))) (q (q (w 0x15240528551078a 0x3442a6800d0012 0x2da01ec0af000e 0x16ac1308333066a) (w 0x118c11e823b099e 0x46c04c8495091e 0x94a01fc44b078a 0x1b84265404384c2)) (q (w 0xfc231823d0476 0xf1422580430236 0x34003803d0916 0x151c05780a50aa2) (w 0x1524068854d0bba 0x132427240078012 0x162c39184ca8013 0x29a006c1df0e42))))))))) (q (q (q (q (q (q (q (q (w 0x9342a0403d8196 0xf141e58016807f 0x14c04d80de8087 0xfb431b840880ef) (w 0x11141bf818c80fb 0x108c18c802b040e 0x1022015c313085e 0x117a052c3ed08ce)) (q (w 0x8d411d81e10be6 0xbbc15140a78896 0x15b407440af856e 0x3de0f68540816f) (w 0x1502081c1210a81 0x82c2a04105840a 0x4860f485408237 0x1502091c1eb0a81))) (q (q (w 0x4a42a04125824a 0x4ae09585408253 0x1502096c1af0a81 0x18f42a041318406) (w 0x54e32485408293 0x15020abc1b90a81 0x2cc2a041798cca 0x6260c485408167)) (q (w 0x15020c6c5ed0a81 0x15d42a040a98152 0x6462fe8540831f 0x1502056c0ad0a81) (w 0xac2a041ad8756 0xb1c14682a08057 0x6c631280de835f 0x6ce20084390495)))) (q (q (q (w 0x18a0dac10f0401 0x121429041b98142 0x75634b838883a3 0x77c10b85b70da9) (w 0x7ae12f856283d3 0x7a20f6c09b05a1 0x44c087859504be 0x7a6003854b0276)) (q (w 0x152a0f7c0d10a99 0x7a60f480070dce 0x1bb411384670de1 0x188c36386a1080e) (w 0x7ce22586f90bde 0x188a101c31d07cd 0x43c38342058ce2 0x1ac42e5865c840f))) (q (q (w 0x10e4125854c8417 0xadc26886dc843b 0x1c8422585b704be 0x8740ef82490aa2) (w 0x6ac12e820b0a92 0x8861e184688417 0x64a112c2bb07a5 0x70435a41938222)) (q (w 0x15340e68662846f 0x2c408d810d046e 0x734067852a839b 0x4a4091800f02f6) (w 0x46c082818f0256 0xfc0c6853d0162 0x15ac105852a819f 0x14f405d804500ba))))) (q (q (q (q (w 0x151434380e901da 0x2e008800b0c42 0x33c00586eb0a8d 0xe22005c0b70516) (w 0x101407683c30042 0x15341f2854705ee 0x110c1dc854b0906 0x10ac005854f000e)) (q (w 0x2dc14583150846 0x46190854e8017 0x442a382f705f9 0x1534003854b078a) (w 0x1524221854f0902 0x34c34e854f02d2 0x1a7420940458a9e 0x153c06980450aa2))) (q (q (w 0x153c23d8246808b 0x34c34e8446816f 0xeec33b41238a9e 0x2dc2a8827f0a92) (w 0x1c2a581230a9a 0x6e407440b78a9e 0x153c05b843d01d6 0xa40ac4123808a)) (q (w 0x3142b680c900c6 0x10f421a80070246 0x1142a780b70876 0x1a7405586208053) (w 0xaa022c54f01a6 0x34c19880ab0d3a 0x622015c54f0052 0x3da031c54f0162)))) (q (q (q (w 0x2de2a780d30d3a 0x1544225802b08c9 0xae05b823900c6 0x151a031c1ef0a9d) (w 0x152c03180110d9a 0x16d40dd854f000e 0x1a74055800a80c7 0x3942a4854f01a6)) (q (w 0x151c031847b0aa2 0x152c014853d0022 0x1514015854f000e 0x6942ca400b808a) (w 0x45411240118342 0xa60b786d7089e 0x14e2015c1bd07d1 0xf0c0ea404586be))) (q (q (w 0x2de008847480c7 0x11aa062c343049d 0x197a064c34504aa 0x13bc14e40e585ba) (w 0x29434a841481ef 0x65c20a412387ca 0x4fc31d412988ce 0x4fe05f82770432)) (q (w 0x5662ca80330ad5 0x13e207bc4cd01ed 0xb540db4189859a 0x65e213857c831f) (w 0x158205bc261016d 0x12220d2c15b0872 0x144205fc0bd017e 0x62a0dbc26104ae)))))) (q (q (q (q (q (w 0x2b42b6418b88f6 0x2b605880e901da 0x188c109813b0b25 0x5b4173825d0696) (w 0x714086815d04ea 0x4c408d854503ba 0x15341e781530322 0x163422a86110472)) (q (w 0x14f405880cf0a92 0xcc405440b1831a 0x2a6058818d019e 0x2a4058c08b0aa1) (w 0x151c18e80ac8153 0x49429e40a98152 0x33e0b4853c815b 0x80a030c0610a79))) (q (q (w 0x89c32c411b8156 0x4c61678642824b 0xbf20a9c2f70d21 0x6424e415d8796) (w 0x1c2a5416982b2 0x216036808482db 0x15c2094c19b0251 0xef429e418d88b6)) (q (w 0x66e0e7853c8323 0x14f2081c1030a79 0x75c29e41b9838e 0x71e0ec853c838b) (w 0x14f20e6c3bb0a79 0xed429e41cf8762 0x1a6034853c83ab 0x14f2033c0670a79)))) (q (q (q (w 0x17c29e406580ca 0x53e0a7853c80bf 0x14f20a6c14d0a79 0x52c29e4127824e) (w 0x59e0b3853c8297 0xf020b5c16b0a79 0x56c1df41d782b6 0x1ae0ad806a83b3)) (q (w 0x6920adc4010495 0x81c36341a58802 0x71c0b541dd847a 0x80e0a683a683df) (w 0x166a105c3f10b4d 0x10dc10142138222 0x1b5c01985a48407 0x45404385770d62))) (q (q (w 0x3540e9421980b6 0x64422041d38752 0x10427141918902 0x10610182650532) (w 0x7e010801f0591 0x13e427582e9002d 0x14c02585250932 0x80e033841a802f)) (q (w 0x186c0768023018d 0x8e18e86eb0156 0x404d8513014d 0x6408e40ed8476) (w 0x78436b81fd044b 0x8de25c84c70476 0x78c35f8033028d 0x454354828501be))))) (q (q (q (q (w 0x37a019c08700b6 0x1622018c031006a 0x51e0e7836b024e 0x1672121c14d0c29) (w 0x91e0de837d0342 0x6e00e801b0345 0x108205dc0bb0d79 0x139c143424b8476)) (q (w 0x17bc37f872a849b 0xd9c2f384750ade 0x71c2c3424f8896 0x184033800e84d3) (w 0x9ce0bf870080c3 0xaba13fc3270651 0x13c2ff428580f6 0x5400981a2809f))) (q (q (w 0x372144c01b0b72 0xd942ae419f833e 0x92c11e86808533 0x1c62155c58b0346) (w 0x16ca156c28905ee 0x13205dc1330176 0x75c147404d827a 0x6cc2a185b10812)) (q (w 0x4ce21c81c105f6 0x2fc06b84b7023d 0xb140af40d78cae 0x85a09ec247078a) (w 0x1c820d9c1e7011a 0x6c426541d783be 0x17c032800e8363 0x79e083825880bf)))) (q (q (q (w 0x18bc2ca81590559 0xab6292829e851f 0x16ca0a8c15106c5 0x196c22742b38c4a) (w 0x11f413442bd82de 0x68c36f858a84d3 0x1c41428088857f 0x11c433d840880e3)) (q (w 0xf94147408984ba 0x1bf2142c72f04be 0x6f435142c5824a 0xa1c16642c987da) (w 0x1464089865b09d2 0x8ec01486d70b1e 0x112c0b781e1089e 0x30a166c333066a))) (q (q (w 0x72c27742cf8736 0x73c1c242d1852a 0x6d611e81b485ab 0xb66148829307b9) (w 0x3f216fc01d050d 0x196235806d00ca 0xa1c16f809b03fd 0x8ec11e84ca80db)) (q (w 0xb8601b82a081fb 0x9e2050c0a100c1 0x284074427984ce 0x8ec35b40a181d6) (w 0x16d40cd827881d3 0x4dc094816281d7 0x444175815c826f 0xff4020419b8696))))))) (q (q (q (q (q (q (w 0x53438983a302ea 0x1061b581cf086e 0x5d622582630acd 0x9e61e1836b05a9) (w 0x16d407581b90bc1 0x1d216ac4870373 0x28c18b80f904a2 0x39a03ac0f10612)) (q (w 0x1e41ef40f980c2 0x94613986fc80f3 0x51c01386850329 0x99413a402781fe) (w 0x7c407c419580de 0xf7a132c0ab0196 0x52c10d42e5868a 0xb9e2e885448437))) (q (q (w 0x33a175c00b0a5d 0x62c2a840cf886a 0x162a177c54f0317 0xd2c1a6815f01d2) (w 0x112c35382f702ba 0x139c02140e98c1a 0xd2c08b82d905fa 0x3a430682f702ba)) (q (w 0x1c2a582ef0087 0x49c2ec40e98a9e 0x16641e1821f0716 0x116c1a1830b05fa) (w 0xa2c00f802c843f 0x3a00fc0b5024e 0x87c00f85d90436 0x33c0e6826b03e2)))) (q (q (q (w 0xbbc22d81530a92 0xbdc2a780070a96 0x7e2a380e90a8a 0x7c4007814b02a9) (w 0x19402f8084805b 0x17e0f8802d038a 0x144a00fc01f0a99 0x112c1a5823505b2)) (q (w 0x19614982f70056 0xbbc003854b0c12 0x66c26740858a9e 0xac11d823d09a2) (w 0xbbc003854b05ee 0x21415040b58a9e 0xd8402d82f7016a 0x69c254408585ee))) (q (q (w 0xac1ab834b069a 0xbdc225823502ba 0x152c17780850c1a 0x151c00f854f000e) (w 0x6e200fc2eb0a9a 0x2162a7801f0906 0x21604281e90a9d 0x2142a782e7003d)) (q (w 0x7e2a780d105d6 0x21600f84390645 0x25c2a8819705a5 0x2d60ef81fd010a) (w 0x3c211814f0391 0x51c1b583810afa 0xc8c2a58549039e 0x7f404b8439090e))))) (q (q (q (q (w 0x1b1a067c01f03be 0x98434040e984f2 0xa141478257024f 0x14ca0a3c5590aa6) (w 0x117a074c53501d2 0x15342dc82570096 0x168c086850f0502 0x151c0ef81fd012e)) (q (w 0x168c08680e9010a 0x3a40a380cf016a 0x43400c80cf016a 0x2160ef85a303fa) (w 0x149424782e1042d 0xa3c13084cb0c4a 0x2d60ef828505ee 0x13ec0c440cf8a9a))) (q (q (w 0xcd4199837106ea 0x77c2c686c70896 0x6406740e98b46 0x4640ef81fd0132) (w 0x14bc2a380850b46 0xa241428126810b 0x7fc0c1854d051e 0x9cc05a40cf83be)) (q (w 0x153404c809b05ee 0xb5a067c0cf016b 0x33c2a34119806e 0x5c40a2868e819f) (w 0x137424682410982 0x60c19d80bf017a 0x49e37b82b2817f 0x112c11d80b701fa)))) (q (q (q (w 0x7fc3468183017e 0x2d405fc1df05b6 0x49c26540b5819e 0x2d605a8546819f) (w 0xcd419986a109ed 0x8ec22a83c5099e 0x2d429741278896 0x1bcc1bd4085810a)) (q (w 0x50417b828507ca 0x7f404c85a30032 0x189425540b583be 0x8bc1a5856b01de) (w 0x64229868904be 0x77c0fe80990b46 0x2d605a854c81df 0x10c17b828504a1))) (q (q (w 0x442021c1df0282 0xb7408b41458412 0x10c2a641478c4a 0x6643514043816a) (w 0x61411140118022 0x7f400c809906f6 0xafa05ac1df0b46 0xf9439781df0282)) (q (w 0xf1403686028297 0x112c0f9810b0df2 0x132c273819f0296 0xf9439784cf0966) (w 0x132c1eb81df0282 0x1cbc0a181df0282 0x5fc0c3406d87ca 0x50439780b500da)))))) (q (q (q (q (q (w 0x77c021855707ca 0x9542244043810a 0xf1c29c8111068a 0xf0c2d1811d0be6) (w 0x50e0cd860c816b 0x101414486fd0169 0x1bcc26584bb099e 0x13440a1872f05ee)) (q (w 0x44379872f099e 0x14dc29882f707ca 0x30a008c0850086 0x149406f82a10062) (w 0x129417b81fd03c6 0x2160e1870a8087 0x149416e85b9020e 0x1c9427b80430132))) (q (q (w 0x124c13184d30b02 0x10e26584cf09a2 0xdd42b481c30815 0x135417b829d094e) (w 0x117c05ac48d09de 0x7f404c81fb0032 0x107c34983068297 0x53e08e84b706d2)) (q (w 0x107c0e186930c95 0xa0c1ba83730816 0x16e415080350ad2 0x2640a7814b0096) (w 0x7840fd81fd0032 0x52e17b804308a6 0x5561f5834d08e5 0x52e02184530296)))) (q (q (q (w 0x126422f82f30551 0x7f404c81fb0032 0x16e41ba870c8033 0x112c0fd80190096) (w 0x10fc1a5834d0832 0x52c1f6807d014a 0x1042a4414b85ee 0xde2020c54b0a8a)) (q (w 0x7ec20e80410792 0x52e17b814b08da 0x47414a84ed096d 0x16ac0a8805304de) (w 0x16e20b8c2f701c6 0xa72029c053003a 0x13b426b8107010a 0x12dc25f84bb02e2))) (q (q (w 0xbdc0a7811d000a 0x7fc02983eb07da 0x70c26d84f2800b 0xf1c330840b052a) (w 0xfb417b825902a2 0x244316408587d6 0xa720b8c0df0b72 0x136427881c30c6a)) (q (w 0x24c1bb84f709f2 0x214083817101b2 0xfac1f682f7016a 0xa82042c1ff00a6) (w 0x12018c04b0062 0x8a41158581010a 0x9cc37e8453044e 0xfb417b80310296))))) (q (q (q (q (w 0x1604161829c800b 0x8ec07e826309e2 0xfb41f580050896 0x1617b814b04e6) (w 0xae425b84ed0539 0x3da018c3d5023a 0x14c01882f306ea 0xd2c1a6841903fe)) (q (w 0x9cc37e807d014a 0xc6092843f05ee 0x112c31180a504c5 0x14092803100a7) (w 0x1617b814b04e6 0x149420584d70385 0x54416e82bb00ae 0x102a018c2f70b56))) (q (q (w 0x136420f81c306de 0x16e414184f708c2 0xc406d81070082 0x114c11387090b02) (w 0x26417b82730dfa 0xfb40a5800503ea 0x2bc254403187d6 0x3f413185250b02)) (q (w 0xfac018844b0476 0xbdc0a5827307da 0xa72002c0050132 0xd3408884ed0572) (w 0x90403e84dd09be 0x14c17b82730dfa 0x9cc002843f024a 0x442a682f70296)))) (q (q (q (w 0xa4c02582a0800b 0x1b6c1a580188063 0x10c22981e10bb6 0xc41f286f30246) (w 0x5d437e401985ee 0x48c3798019024a 0x142a682f707ca 0x1629785470022)) (q (w 0x16c2e981470b21 0x56431781648023 0xafa00cc34d0112 0x1c0c34483310bae) (w 0x10e419182550032 0x16c2dc82810b5e 0x7c14482c905ee 0x121c12280448033))) (q (q (w 0xa2400884390032 0x3200cc01f000a 0x93407e400d81de 0x112c05781d3001a) (w 0x16e414480110032 0x151400282c900b6 0x164407285aa801b 0x10bc30f401180b6)) (q (w 0xd14064800f0622 0x152c295826b03e2 0x16e414084390646 0x7c008810700b6) (w 0x4600680050aa2 0x4f400cc0ed0011 0x1c0c2af833304c6 0xbdc0df82c90b72)))))))) (q (q (q (q (q (q (q (w 0xa34225805b015e 0x6425440438b5e 0xa34021834b027a 0x4422581bf015e) (w 0xbdc2d7800d041a 0x14164805b0b72 0x4601a82d0801b 0xce2006c00d0a99)) (q (w 0xa442ed870308a2 0xf9421f82b90b5e 0x163a00cc05b0b72 0x12a41ea81e1024a) (w 0x1bcc15c80190696 0xac2dc83e5087e 0x16bc148805b05ee 0x98c11380648033))) (q (q (w 0x604356860d02ba 0xbdc0df802b0b5e 0x1534002800d0032 0x4640b040058a8e) (w 0x133c0fc84e9092a 0x94a006c1a708ca 0x14ba00cc1bd0dd2 0xf1416f4005800a)) (q (w 0x133c0af829d0dae 0x4441a584e709e2 0xbdc2e18591022e 0x30c03b402b8896) (w 0x12c408540358006 0x26402581648087 0x11603b80dd01c2 0xa6c022801101c5)))) (q (q (q (w 0xcfc2a8401185d2 0x33a025c005008b 0x122c24d80b7014e 0x42a029c44b046a) (w 0x33c259801b009e 0x95c12582db099e 0x1b8a027c44b016e 0x13140db8037008e)) (q (w 0x26406a85b3042a 0x112c05b804f0136 0x8f4067404783be 0x1862027c58b05b6) (w 0xf1429582390cf6 0x10402f826b0be6 0x14e02980418a8a 0xd5402980470081))) (q (q (w 0x6c2020c04b000a 0x4e40f540478496 0x3542d982150172 0x77c0f680470132) (w 0x5840fb827e808f 0x141416b8037066e 0x133c27384ff091e 0x3404c805b0996)) (q (w 0x26402d80af046a 0x1244008802480a7 0x4341e183890502 0x14c1b586d7089e) (w 0x38404c82190a92 0x152c02d805100e6 0x14612586e48023 0x17ba029c2350dc9))))) (q (q (q (q (w 0xa34201802f0cde 0xa2c2488025001e 0x15241b583890502 0x1b5c2278527021a) (w 0x634029823b03c2 0x7c402880970132 0x4402385450266 0x16c22582350032)) (q (w 0x1041a0801f0a96 0x3e025800506aa 0x98c091829b0595 0x1ab412580e300da) (w 0xa82008c44b046a 0x142c16c82c7002e 0xf1422586f90c1a 0x5e04c83e503e6))) (q (q (w 0xa4c14d84a701c1 0x8ec13181230596 0x264036801704e2 0x183435680110136) (w 0x472008c44b046a 0x12e4250802f806a 0x42c0ff84af095a 0xb2c17d841d0526)) (q (w 0x1b413181230dfe 0xf1422582350d5a 0x92c00883e503e6 0xbec1498042806b) (w 0x8ec13181230596 0x26c04c801704e2 0x8d4008806d006a 0x12c356860d0896)))) (q (q (q (w 0x46007800506aa 0x3201ac24b04c5 0x26c04c8017064a 0x112c11a8019006a) (w 0x16c356860d0302 0xd54008804b0d8a 0x11a002c00f000a 0x4c4311400d8b6e)) (q (w 0x1532007c2630abe 0x1542002c52f000a 0x5e00280118492 0x166c1fa834b0409) (w 0xd622585c30caa 0x26c04c835b029d 0x112c2c585a30b1a 0x105a020c25703be))) (q (q (w 0x10e27d84fd054e 0x10c0018099009d 0x3f40b984ff083e 0x146c01a80410476) (w 0x2dc12b81df046e 0x72c0cf40418896 0xd4245851b0a3a 0x10e22580b704ae)) (q (w 0x2f406a80bf01d1 0x444163859a808f 0x36c01b82090542 0x134402780cf0a46) (w 0x15ac2d9825f036e 0x104021804700ee 0x151c22580b704ae 0x10600280170802)))))) (q (q (q (q (q (w 0x1b1a023c4f506e1 0x1512025c23d07a2 0x8401640418082 0x7540e381ef02ce) (w 0x14020854b029a 0x77400680428043 0x1b5c007400d80b6 0x16c0ee81150aee)) (q (w 0x10040068544805b 0x151c0108017000a 0x119c3888162801b 0xb340d340418896) (w 0x1040ee800f0087 0x434110404f80b6 0x3c2a986d7089e 0x16c02081dd005a))) (q (q (w 0x834200804f0aaa 0x840068005002e 0x860e88004801b 0x8ec077400d801a) (w 0x13e0ef86d2805b 0x107c028c305049d 0x6741558367067a 0x95c225804f00ee)) (q (w 0x1842029c1df0282 0xa8c176835b0352 0x189406c801b0d1a 0x132c027819f00a6) (w 0xb412b81df0282 0x17bc1c7827e805b 0x13dc0d486ed0c22 0xa7c151829105e2)))) (q (q (q (w 0x364085801b0d1a 0x14c259819f0c4a 0x50412584cf0996 0xcaa029c25703be) (w 0x1cbc0f282bb07de 0x13c11d844f034e 0x50412b802d00a6 0xc4017402d83be)) (q (w 0x44430882ed079e 0x12ec311855f07b6 0x133c2658263092e 0x37a017c3cd0496) (w 0x132c24b8525059e 0x7fc20e820b099e 0x9742e440318466 0xfc41058623083a))) (q (q (w 0x71c2258031005e 0x92c0028401005a 0xbe00b800d079a 0x12542af82930289) (w 0x15e2018c4cf04c6 0x13e17685c3056e 0x17bc165834b05b1 0x112c02783f10c46)) (q (w 0xccc02382bc80a7 0x78436b844f034e 0x13e400482ac808f 0x12c33a833305b2) (w 0x13c04c809b0db6 0x14c02380310896 0x13c04c809b0db6 0x5c016802f0896))))) (q (q (q (q (w 0x151c0028401001a 0xa4c16b40098042 0x862748495002f 0x78409486fb0df9) (w 0x44c0f6862b0402 0x1bf41c78640805b 0x2440fe810f058a 0xb425381e30466)) (q (w 0x16c09b818101be 0xe54311402d8526 0x6d4322826302c6 0x4dc0c0802d0496) (w 0x7f2017c1e700b6 0xe6c322841d0e12 0x1c2437e4031809a 0x18aa018c0310a26))) (q (q (w 0x10c2023c10f0df6 0x16c41ac80310496 0x37c03981e7005e 0x16c09b8181008e) (w 0x7f420e839a805f 0x2040b140318a26 0x107c25a83910216 0x142c357832d09d6)) (q (w 0x784116870903da 0x1cc16286fd07de 0x4dc018802f0066 0x16c06f80470302) (w 0xb424885b10562 0xa940d486ec805b 0x11d428483ef069e 0x112c267826308ee)))) (q (q (q (w 0xbc018802d0476 0x37c0c081370066 0x14200804700b6 0x107a016c009001a) (w 0x21c010402f89fa 0x26c02d857b099e 0x13a400b40218132 0xa428b85190912)) (q (w 0x4411d81a70b1e 0x26c200802103c2 0x4602d81370132 0x106416b83950ca5) (w 0x72c0fd84eb09c2 0x584328817f0c26 0x43c103862b0092 0x60404d801102de))) (q (q (w 0x14016805b026e 0x84a002c009001a 0x1c74151828d0506 0x14ba004c2f90896) (w 0xbb41184005800a 0xa7c15185b3072a 0x6c00a800d8182 0x1252008c0030002)) (q (w 0xd2419e841f00a2 0x128c00882ab06ce 0x68c12584c7099e 0x4622586a703be) (w 0xc00d80130019 0xe4c0a285ee8007 0x6cc047841f0722 0xa006c1df0896))))))) (q (q (q (q (q (q (w 0x127c006809d0002 0x63538173099e 0x97c36b81690429 0x128c000400383be) (w 0x60088003098e 0xd408480590011 0x131c26784af0a36 0x2608a86d70b6e)) (q (w 0x112c23387110b39 0x168c112858a801b 0x4e280802e8023 0x5625486cf05e9) (w 0x11442398461083d 0x1142a34015802a 0xf1c11f8404802f 0x8619a87268037))) (q (q (w 0x8d42938247024d 0x43403140298896 0x69c36b844f0662 0x19442c0851e805b) (w 0x3c13186db04b6 0x454006804b0dae 0x106411a400d8896 0x12dc008400f8e42)) (q (w 0x4639782c50926 0xbe2a3811b0009 0x1512018c0a10009 0x2ac172403384ca) (w 0x103a01ac0050a56 0x10a430883f7031e 0x109421680750662 0x15b418480f1012a)))) (q (q (q (w 0x754033806100d2 0x11600280ab038e 0x1402280bb02d5 0x10e416a81c703aa) (w 0x116c0178355003e 0x1141348550808b 0x15b407880f8808f 0x95401380fb000a)) (q (w 0x2ac0228551068a 0x1512013c047000a 0x9e00280270486 0x2ac073803d018d) (w 0x140698000807b 0x9c2a582570d4e 0x80c2b680308003 0x140008547063a))) (q (q (w 0x52000c0050066 0xafc1b3801b072e 0x1cbc0ef81410022 0x1cbc379839d07ca) (w 0x77c0a083e505ee 0x44134854c8023 0x1544013854b002e 0x600280330002)) (q (w 0x97c13b81590939 0x34c32e83a904a2 0x4600085b7000a 0xd1429580a300b9) (w 0x9242a64015800a 0x15b403c401b8aa2 0x542f1826d0192 0x87407980350a56))))) (q (q (q (q (w 0x9541a2854901f6 0x141aa80110156 0x6c14482f70802 0x151400f80010aa2) (w 0xad41514011802e 0x8430883d30dea 0xc041574015835e 0x5e07a80c500e2)) (q (w 0x16408485c30325 0x13442598517002a 0x34c02184cf0926 0xaa00ac001000a) (w 0x134425981430212 0x6e00280d3099e 0x1406980030495 0x5434580088007))) (q (q (w 0x16dc0eb800501a6 0x69400d40098002 0xa40aa82f70a92 0x16dc22580030012) (w 0xbc00f800103ae 0x9f4001c5450022 0x652004c54d0aa2 0x95401e80ff0106)) (q (w 0xc21c815b0a56 0x14055801f0002 0xb02008c551068a 0x2ac1a2801104aa) (w 0x242008551000a 0x77402080148013 0x46000800900b2 0x14ac06581f1073d)))) (q (q (q (w 0x2ac001836d0022 0x342a44011800a 0xc004820d0022 0xe0a006c5470002) (w 0x2422d8439090e 0x46001801f0802 0x68401b802d0985 0x58c14083950a92)) (q (w 0x6ac2d685a10d46 0x4429581c100b2 0x405582f7001e 0x151c0048003041a) (w 0xc011800d000a 0x3141574001800a 0x2b4080400381ea 0xf6413d40058002))) (q (q (w 0x260008341007e 0x22a006c0010161 0x2a4297400f8002 0x4bc00440118002) (w 0xa004c001090a 0x1622001c001007e 0x40200ac0010256 0x140c009401b8002)) (q (w 0x188c2af83f50a36 0x152a009c44b035e 0x1cc07080d70276 0x191a00fc00100b6) (w 0x1b9c359813702fa 0xa1a010c05b0276 0x7415b811f097a 0x1acc0108081004a)))))) (q (q (q (q (w 0x112c02d813b0dce 0x3400f854b0002 0x83c009401d86da 0x23406b81350422) (w 0x341b6807301c2 0x400e838d00b6 0xec1a983a48027 0xfdc03d806b0072)) (q (w 0xfc0ed8003002e 0x41c2958267025e 0x540d680d306aa 0x56000836b075a) (w 0x542a382670011 0x740098001035a 0xa641cc40098a9a 0x1b9c1f2810d03e6))) (q (q (w 0x10040ec854b0276 0x440028009001a 0x4fc36c81168027 0x42c6835d00fe) (w 0x5409785f6802b 0x16e419181bf0502 0x34c1aa82f70b5e 0x112c0578019035e)) (q (w 0x5ea00ac00100b6 0xa5c03782e307fa 0xd4417f807b01e6 0xc0bc80cd01fe) (w 0x4097803f0682 0xe3429580150a8e 0x24006815b0026 0x27c2a28011000a)))) (q (q (q (w 0x10e417540038002 0x34400140098006 0x6ec01f82748027 0xf9423a825d0d9a) (w 0x14aa00ac0010896 0x151c241815700aa 0x153409d800d002a 0x400180070a96)) (q (w 0x2400980050a8a 0x7c42e2812c800b 0x10d409080b3025e 0xe00080050006) (w 0x4ba002c0010209 0x40a440078002 0x36000803e8013 0x40a009c00102ed))) (q (q (w 0x3400240018002 0x560b6854e800b 0x121c0e3800d0cc5 0x3400d80eb0002) (w 0x1600380048003 0x442a380130001 0x12000c00f0006 0x42a68191084a)) (q (w 0x542a4854702a6 0xc00084390316 0x2c009852e800f 0x42a380070872) (w 0x10bc00440018006 0xc0068341000a 0x2 0x0)))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2677677 : (runProg 5 (evenMask 217) (s2677677,get4 s2677677 0) p2677677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  intro h28 h36 h43 h44 h52 h58 h59 h63 h64 h78 h79 h92 h96 h100 h106 h107 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u17 := (R (R Z3997 u43 43) u107 107)
  have u81 := (R (R Z3998 u43 43) u107 107)
  have u33 := (R (R Z4083 u43 43) u107 107)
  have u97 := (R (R Z4084 u43 43) u107 107)
  have u53 := (R (R Z4127 u43 43) u107 107)
  have u117 := (R (R Z4128 u43 43) u107 107)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2677677 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2859,(R u1 Z3 1)⟩,⟨Z373,Z1712,(R u96 Z3308 96),Z373⟩,⟨(R (R u79 Z771 79) u80 80),Z2047,Z3697,(R (R u79 Z771 79) u80 80)⟩,⟨(R u21 Z1080 21),Z2586,(R u21 Z1080 21),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1391 u92 92),(R u121 Z2936 121),(R u65 Z64 65)⟩,⟨(R u106 Z489 106),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3422,(R u106 Z489 106)⟩,⟨Z920,Z2268,Z3823,Z920⟩,⟨(R u21 Z1142 21),Z2641,(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1524 u14 14) u32 32),(R (R Z3100 u92 92) u122 122),(R u65 Z129 65)⟩,⟨(R (R Z534 u15 15) u43 43),(R u101 Z1938 101),Z3500,(R (R Z534 u15 15) u43 43)⟩,⟨Z954,(R u106 (R u78 Z2368 78) 106),(R (R Z4040 u43 43) u107 107),Z954⟩,⟨Z1201,(R Z2699 u100 100),Z1201,Z1201⟩⟩,⟨⟨Z175,(R u63 Z1571 63),(R (R (R Z3179 u58 58) u64 64) u190 190),Z175⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 Z2000 101),Z3608,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1242 57),(R Z2803 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1339 u122 122),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u65 Z19 65)⟩,⟨(R Z404 u80 80),(R u106 Z1755 106),Z3317,(R Z404 u80 80)⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u121 (R u106 Z2100 106) 121),Z3747,(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1103 85),(R Z2592 u122 122),(R u85 Z1103 85),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1452 21),(R u121 Z2941 121),(R u65 Z69 65)⟩,⟨(R u78 Z497 78),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3428,(R u78 Z497 78)⟩,⟨Z927,(R u37 Z2284 37),Z3868,Z927⟩,⟨(R u85 Z1156 85),Z2645,(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨Z149,(R u78 Z1536 78),Z3105,Z149⟩,⟨(R u79 Z543 79),(R u37 Z1961 37),Z3519,(R u79 Z543 79)⟩,⟨Z969,Z2382,(R (R Z4125 u43 43) u107 107),Z969⟩,⟨Z1214,Z2766,Z1214,Z1214⟩⟩,⟨⟨Z184,(R u96 Z1584 96),(R Z3206 u122 122),Z184⟩,⟨(R (R Z614 u80 80) u92 92),(R u36 Z2017 36),Z3639,(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1039 u92 92),(R (R (R Z2511 u17 17) u33 33) u53 53),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u121 Z1265 121),Z2813,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨Z35,Z1358,Z2909,Z35⟩,⟨(R u1 Z421 1),(R u36 Z1771 36),Z3322,(R u1 Z421 1)⟩,⟨Z896,(R (R u106 Z2164 106) u122 122),Z3765,Z896⟩,⟨(R u85 Z1109 85),Z2607,(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1482 85),(R (R u121 Z2945 121) u122 122),(R u1 Z92 1)⟩,⟨(R u106 Z501 106),(R u37 Z1906 37),Z3471,(R u106 Z501 106)⟩,⟨(R Z934 u81 81),Z2329,Z3931,(R Z934 u81 81)⟩,⟨(R u85 Z1167 85),Z2677,(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨Z155,(R u96 (R u78 Z1540 78) 96),(R u63 (R u57 Z3117 57) 63),Z155⟩,⟨(R u79 Z555 79),(R u101 Z1985 101),Z3525,(R u79 Z555 79)⟩,⟨Z980,(R u79 Z2417 79),(R (R Z4131 u43 43) u107 107),Z980⟩,⟨Z1221,Z2771,Z1221,Z1221⟩⟩,⟨⟨(R u78 Z288 78),(R u79 Z1596 79),(R u63 Z3231 63),(R u78 Z288 78)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u36 Z2024 36),Z3645,(R u79 (R u78 Z645 78) 79)⟩,⟨(R u21 Z1050 21),Z2548,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u121 Z1277 121),(R u63 Z2824 63),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u57 Z2925 57),(R u1 Z43 1)⟩,⟨Z462,(R (R (R Z1813 u97 97) u100 100) u107 107),Z3327,Z462⟩,⟨Z901,(R (R u106 Z2169 106) u122 122),Z3816,Z901⟩,⟨(R u21 Z1131 21),(R (R (R Z2616 u52 52) u59 59) u179 179),(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1500,Z3052,(R u65 Z116 65)⟩,⟨(R u106 Z505 106),(R u37 Z1911 37),Z3489,(R u106 Z505 106)⟩,⟨Z944,(R (R Z2354 u14 14) u42 42),Z3938,Z944⟩,⟨Z1180,Z2684,Z1180,Z1180⟩⟩,⟨⟨(R u36 Z160 36),(R u78 Z1545 78),(R (R Z3155 u117 117) u127 127),(R u36 Z160 36)⟩,⟨Z570,(R u101 Z1995 101),Z3550,Z570⟩,⟨(R Z988 u81 81),Z2444,Z4144,(R Z988 u81 81)⟩,⟨(R u96 Z1226 96),Z2792,(R u96 Z1226 96),(R u96 Z1226 96)⟩⟩,⟨⟨(R u79 Z334 79),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u79 Z334 79)⟩,⟨(R (R u78 Z719 78) u80 80),(R u36 Z2029 36),Z3665,(R (R u78 Z719 78) u80 80)⟩,⟨(R u85 Z1066 85),(R (R (R Z2563 u52 52) u58 58) u178 178),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1305,Z2839,Z1305,Z1305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1336 u92 92) u122 122),Z2862,(R u1 Z5 1)⟩,⟨Z391,(R u36 Z1724 36),(R u96 Z3309 96),Z391⟩,⟨(R (R u79 Z774 79) u80 80),Z2053,Z3701,(R (R u79 Z774 79) u80 80)⟩,⟨(R u21 Z1081 21),(R Z2588 u122 122),(R u21 Z1081 21),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1392 u92 92),(R u121 Z2937 121),(R u65 Z65 65)⟩,⟨(R u106 (R u78 Z492 78) 106),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3424,(R u106 (R u78 Z492 78) 106)⟩,⟨Z923,(R (R Z2274 u100 100) u107 107),Z3825,Z923⟩,⟨(R u21 Z1143 21),Z2642,(R u21 Z1143 21),(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1527 96),(R (R Z3101 u92 92) u122 122),(R u65 Z130 65)⟩,⟨(R (R Z538 u15 15) u43 43),(R u101 Z1941 101),Z3501,(R (R Z538 u15 15) u43 43)⟩,⟨Z956,(R u106 (R u78 Z2373 78) 106),Z4046,Z956⟩,⟨(R Z1203 u32 32),Z2753,(R Z1203 u32 32),(R Z1203 u32 32)⟩⟩,⟨⟨Z178,(R (R Z1574 u15 15) u32 32),(R (R (R Z3180 u58 58) u64 64) u190 190),Z178⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z2009,Z3613,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1245 57),Z2806,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1340 u92 92) u122 122),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u65 Z21 65)⟩,⟨(R Z405 u80 80),(R u106 Z1758 106),Z3318,(R Z405 u80 80)⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u106 Z2154 106),Z3752,(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1106 85),(R Z2593 u122 122),(R u85 Z1106 85),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1455 21),(R u121 Z2942 121),(R u65 Z71 65)⟩,⟨(R u106 (R u78 Z498 78) 106),(R u101 Z1889 101),Z3445,(R u106 (R u78 Z498 78) 106)⟩,⟨Z929,(R u37 Z2285 37),(R (R Z3908 u43 43) u107 107),Z929⟩,⟨(R u85 Z1157 85),Z2646,(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨(R u36 Z150 36),(R u96 Z1537 96),(R u63 (R u57 Z3106 57) 63),(R u36 Z150 36)⟩,⟨(R u79 Z544 79),(R u37 Z1969 37),Z3521,(R u79 Z544 79)⟩,⟨Z970,(R u63 Z2385 63),(R (R Z4126 u43 43) u107 107),Z970⟩,⟨(R u96 Z1216 96),Z2767,(R u96 Z1216 96),(R u96 Z1216 96)⟩⟩,⟨⟨(R Z191 u100 100),(R u96 (R u79 Z1585 79) 96),(R Z3207 u122 122),(R Z191 u100 100)⟩,⟨(R (R Z616 u80 80) u92 92),Z2019,Z3641,(R (R Z616 u80 80) u92 92)⟩,⟨(R Z1040 u92 92),(R u121 Z2516 121),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u121 Z1268 121),(R u63 Z2814 63),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2910,(R u1 Z37 1)⟩,⟨(R Z429 u137 137),(R u36 Z1775 36),Z3323,(R Z429 u137 137)⟩,⟨Z897,(R (R u106 Z2166 106) u122 122),Z3767,Z897⟩,⟨(R u85 Z1111 85),Z2610,(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1490 85),(R u121 Z3027 121),(R u1 Z102 1)⟩,⟨(R u78 Z502 78),(R u37 Z1907 37),Z3473,(R u78 Z502 78)⟩,⟨Z936,Z2332,Z3932,Z936⟩,⟨(R u85 Z1168 85),Z2678,(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨(R u36 Z156 36),(R u96 Z1541 96),(R u63 (R u57 Z3118 57) 63),(R u36 Z156 36)⟩,⟨Z565,(R u101 Z1986 101),Z3545,Z565⟩,⟨Z981,(R (R Z2429 u107 107) u127 127),Z4133,Z981⟩,⟨(R u96 Z1222 96),(R Z2776 u53 53),(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨(R u78 Z290 78),(R u96 Z1641 96),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u78 Z290 78)⟩,⟨(R u79 (R u78 Z647 78) 79),Z2025,Z3651,(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2551,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1288,(R u63 Z2826 63),Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1388 u92 92),(R u57 Z2926 57),(R u1 Z44 1)⟩,⟨Z473,(R u36 Z1825 36),Z3328,Z473⟩,⟨Z903,(R u106 Z2261 106),Z3820,Z903⟩,⟨(R u21 Z1133 21),(R (R (R Z2618 u52 52) u59 59) u179 179),(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1507,Z3083,(R u65 Z117 65)⟩,⟨Z512,(R u37 Z1913 37),Z3491,Z512⟩,⟨Z945,(R u106 (R u78 Z2362 78) 106),Z4017,Z945⟩,⟨Z1182,Z2688,Z1182,Z1182⟩⟩,⟨⟨(R u36 Z161 36),(R u78 Z1546 78),Z3158,(R u36 Z161 36)⟩,⟨Z576,(R u101 Z1996 101),Z3551,Z576⟩,⟨Z989,Z2450,Z989,Z989⟩,⟨(R u96 Z1228 96),Z2793,(R u96 Z1228 96),(R u96 Z1228 96)⟩⟩,⟨⟨(R u79 Z335 79),(R u96 (R Z1656 u80 80) 96),(R u96 Z3303 96),(R u79 Z335 79)⟩,⟨(R (R u78 Z720 78) u80 80),(R u36 Z2030 36),Z3666,(R (R u78 Z720 78) u80 80)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2842,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1337 u92 92) u122 122),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u1 Z9 1)⟩,⟨(R Z400 u80 80),(R u36 Z1728 36),(R u96 Z3310 96),(R Z400 u80 80)⟩,⟨(R (R u79 Z775 79) u80 80),(R u57 Z2083 57),Z3703,(R (R u79 Z775 79) u80 80)⟩,⟨(R u21 Z1083 21),(R Z2589 u122 122),(R u21 Z1083 21),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1393,(R u121 Z2938 121),(R u65 Z67 65)⟩,⟨(R u106 Z495 106),(R u37 Z1875 37),Z3425,(R u106 Z495 106)⟩,⟨Z924,(R u37 Z2278 37),Z3854,Z924⟩,⟨(R u21 Z1144 21),Z2643,(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨Z141,(R u96 (R u78 Z1529 78) 96),(R (R Z3102 u92 92) u122 122),Z141⟩,⟨(R u79 Z539 79),(R u37 Z1959 37),Z3505,(R u79 Z539 79)⟩,⟨(R Z959 u17 17),(R u106 (R u78 Z2374 78) 106),(R (R Z4055 u43 43) u107 107),(R Z959 u17 17)⟩,⟨(R Z1206 u32 32),Z2764,(R Z1206 u32 32),(R Z1206 u32 32)⟩⟩,⟨⟨Z179,(R u96 Z1580 96),(R (R (R Z3181 u58 58) u64 64) u190 190),Z179⟩,⟨Z600,Z2011,Z3632,Z600⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2488,(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1248 57),(R u63 Z2811 63),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1341,Z2887,(R u65 Z25 65)⟩,⟨(R u1 Z408 1),(R (R Z1761 u97 97) u100 100),Z3319,(R u1 Z408 1)⟩,⟨Z883,(R u106 Z2156 106),Z3755,Z883⟩,⟨(R u85 Z1107 85),Z2594,(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨Z87,(R u21 Z1456 21),(R u121 Z2943 121),Z87⟩,⟨Z499,(R u101 Z1895 101),Z3469,Z499⟩,⟨(R Z930 u81 81),(R u37 Z2287 37),Z3916,(R Z930 u81 81)⟩,⟨(R u85 Z1159 85),Z2674,(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨(R u36 Z151 36),(R u96 (R u78 Z1538 78) 96),(R u57 Z3111 57),(R u36 Z151 36)⟩,⟨Z546,(R u37 Z1970 37),Z3522,Z546⟩,⟨Z971,(R u63 Z2390 63),(R (R Z4129 u43 43) u107 107),Z971⟩,⟨(R u96 Z1217 96),Z2768,(R u96 Z1217 96),(R u96 Z1217 96)⟩⟩,⟨⟨(R u78 Z284 78),(R u96 (R u79 Z1587 79) 96),(R Z3209 u122 122),(R u78 Z284 78)⟩,⟨(R (R Z617 u80 80) u92 92),(R u36 Z2022 36),Z3642,(R (R Z617 u80 80) u92 92)⟩,⟨(R Z1041 u92 92),Z2541,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u121 Z1271 121),(R u63 Z2815 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u57 Z2923 57),(R u1 Z38 1)⟩,⟨Z455,(R (R Z1791 u33 33) u43 43),Z3325,Z455⟩,⟨Z898,(R (R u106 Z2167 106) u122 122),Z3769,Z898⟩,⟨(R u85 Z1112 85),Z2613,(R u85 Z1112 85),(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1493 85),(R u121 Z3029 121),(R u1 Z103 1)⟩,⟨(R u106 (R u78 Z503 78) 106),(R u37 Z1908 37),Z3475,(R u106 (R u78 Z503 78) 106)⟩,⟨Z941,Z2343,Z3933,Z941⟩,⟨(R u85 Z1170 85),Z2680,(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨Z158,(R u96 (R u78 Z1542 78) 96),(R u121 Z3137 121),Z158⟩,⟨Z566,(R u101 Z1987 101),Z3546,Z566⟩,⟨Z982,Z2435,Z4134,Z982⟩,⟨(R u96 Z1223 96),(R Z2778 u53 53),(R u96 Z1223 96),(R u96 Z1223 96)⟩⟩,⟨⟨(R Z296 u69 69),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R Z296 u69 69)⟩,⟨(R u79 (R u78 Z648 78) 79),Z2027,Z3661,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u85 Z1060 85),Z2560,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1294,(R Z2829 u53 53),Z1294,Z1294⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1389 u92 92),(R u57 Z2927 57),(R u1 Z45 1)⟩,⟨(R (R Z481 u14 14) u42 42),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3412,(R (R Z481 u14 14) u42 42)⟩,⟨(R Z906 u17 17),(R u106 Z2262 106),Z3821,(R Z906 u17 17)⟩,⟨(R u21 Z1140 21),(R (R (R Z2619 u52 52) u59 59) u179 179),(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1518,Z3084,(R u65 Z118 65)⟩,⟨Z515,(R u101 Z1936 101),Z3495,Z515⟩,⟨Z946,(R u78 Z2365 78),(R (R Z4024 u43 43) u107 107),Z946⟩,⟨Z1189,Z2691,Z1189,Z1189⟩⟩,⟨⟨Z172,Z1553,Z3166,Z172⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 Z1997 101),Z3598,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1235,Z2794,Z1235,Z1235⟩⟩,⟨⟨(R u79 Z343 79),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u96 Z3305 96),(R u79 Z343 79)⟩,⟨(R (R u78 Z721 78) u80 80),Z2031,Z3668,(R (R u78 Z721 78) u80 80)⟩,⟨(R u21 Z1077 21),(R (R (R Z2567 u52 52) u58 58) u178 178),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2851,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1338 u92 92) u122 122),(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R Z403 u80 80),(R (R Z1737 u33 33) u42 42),(R Z3311 u127 127),(R Z403 u80 80)⟩,⟨Z795,(R (R (R Z2086 u33 33) u42 42) u43 43),Z3742,Z795⟩,⟨(R u21 Z1085 21),(R Z2591 u122 122),(R u21 Z1085 21),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1449 21),(R u121 Z2940 121),(R u65 Z68 65)⟩,⟨(R u78 Z496 78),(R u37 Z1879 37),Z3427,(R u78 Z496 78)⟩,⟨Z925,(R u37 Z2281 37),Z3866,Z925⟩,⟨(R Z1154 u151 151),Z2644,(R Z1154 u151 151),(R Z1154 u151 151)⟩⟩,⟨⟨(R u36 Z148 36),(R u96 Z1530 96),(R (R Z3104 u92 92) u122 122),(R u36 Z148 36)⟩,⟨Z541,(R u37 Z1960 37),Z3517,Z541⟩,⟨(R Z962 u17 17),(R u78 Z2375 78),(R (R Z4124 u43 43) u107 107),(R Z962 u17 17)⟩,⟨(R u96 Z1213 96),Z2765,(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩,⟨⟨Z181,(R u96 (R u79 Z1582 79) 96),(R (R (R Z3184 u58 58) u64 64) u190 190),Z181⟩,⟨(R (R Z612 u80 80) u92 92),(R u36 Z2016 36),Z3635,(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1037 u92 92),(R u57 Z2490 57),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u57 Z1251 57),Z2812,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1355,Z2908,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u1 Z415 1),Z1765,Z3321,(R u1 Z415 1)⟩,⟨Z894,(R u106 Z2158 106),Z3756,Z894⟩,⟨(R u85 Z1108 85),Z2606,(R u85 Z1108 85),(R u85 Z1108 85)⟩⟩,⟨⟨Z88,(R Z1470 u157 157),(R u121 Z2944 121),Z88⟩,⟨(R u106 Z500 106),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3470,(R u106 Z500 106)⟩,⟨(R Z932 u81 81),(R u101 Z2317 101),(R (R Z3930 u43 43) u107 107),(R Z932 u81 81)⟩,⟨(R u85 Z1166 85),Z2675,(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨(R u36 Z154 36),(R u96 Z1539 96),(R u57 Z3112 57),(R u36 Z154 36)⟩,⟨(R u79 Z550 79),(R u37 Z1972 37),Z3524,(R u79 Z550 79)⟩,⟨Z972,(R (R Z2404 u15 15) u43 43),(R (R Z4130 u43 43) u107 107),Z972⟩,⟨(R u96 Z1219 96),Z2770,(R u96 Z1219 96),(R u96 Z1219 96)⟩⟩,⟨⟨(R u78 Z287 78),(R u79 Z1591 79),(R Z3210 u122 122),(R u78 Z287 78)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u36 Z2023 36),Z3644,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1046 21),Z2547,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u121 Z1274 121),(R u63 Z2823 63),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u57 Z2924 57),(R u1 Z39 1)⟩,⟨Z459,Z1810,Z3326,Z459⟩,⟨Z899,(R (R u106 Z2168 106) u122 122),Z3810,Z899⟩,⟨(R u21 Z1130 21),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1496,(R u121 Z3040 121),(R u1 Z104 1)⟩,⟨(R u106 (R u78 Z504 78) 106),(R u37 Z1910 37),Z3488,(R u106 (R u78 Z504 78) 106)⟩,⟨Z943,(R (R Z2351 u14 14) u42 42),Z3936,Z943⟩,⟨(R u85 Z1171 85),Z2682,(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨(R u36 Z159 36),(R u78 Z1543 78),(R u121 Z3138 121),(R u36 Z159 36)⟩,⟨Z567,(R u101 Z1988 101),Z3547,Z567⟩,⟨(R Z983 u81 81),Z2439,Z4137,(R Z983 u81 81)⟩,⟨(R u96 Z1225 96),Z2791,(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨(R u79 Z331 79),(R u96 (R Z1654 u92 92) 96),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R u79 Z331 79)⟩,⟨(R (R u78 Z718 78) u80 80),(R u36 Z2028 36),Z3663,(R (R u78 Z718 78) u80 80)⟩,⟨(R u85 Z1062 85),(R (R (R Z2562 u52 52) u58 58) u178 178),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1296,Z2838,Z1296,Z1296⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1390 u92 92),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u65 Z63 65)⟩,⟨(R (R Z484 u14 14) u42 42),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3417,(R (R Z484 u14 14) u42 42)⟩,⟨(R Z908 u17 17),(R u106 Z2265 106),Z3822,(R Z908 u17 17)⟩,⟨(R u21 Z1141 21),Z2630,(R u21 Z1141 21),(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1521 u14 14) u32 32),(R Z3099 u122 122),(R u65 Z126 65)⟩,⟨Z520,(R u101 Z1937 101),Z3496,Z520⟩,⟨Z953,(R u106 Z2367 106),Z4030,Z953⟩,⟨Z1195,(R Z2698 u100 100),Z1195,Z1195⟩⟩,⟨⟨Z173,(R u63 Z1566 63),Z3178,Z173⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1998 101),Z3603,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R (R Z1012 u52 52) u148 148),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z1012 u52 52) u148 148),(R (R Z1012 u52 52) u148 148)⟩,⟨(R u57 Z1239 57),(R Z2802 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u79 Z346 79),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u96 Z3306 96),(R u79 Z346 79)⟩,⟨(R (R u78 Z723 78) u80 80),Z2046,Z3670,(R (R u78 Z723 78) u80 80)⟩,⟨(R u21 Z1078 21),Z2583,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2856 u117 117) u127 127),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2677677 ok2677677)
