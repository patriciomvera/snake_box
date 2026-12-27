import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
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
private def s2539998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139654620758136) (lf 57349) (lf 57349)) (lf 12684992653) (lf 120960776290500) (lf 68726725247036)) (node (lf 84122371432581) (lf 12685058213) (lf 140202833862863) (lf 3178789)) (node (lf 10256777027746147745798) (lf 1564849) (lf 8121032745) (lf 3244399)) (node (lf 56628003282983) (lf 14832771277) (lf 508967238281003056) (lf 136350717116456))) (node (node (lf 1089541) (lf 16040468655) (lf 136904298930329) (lf 9445881521099734106334)) (node (lf 11745239183) (lf 1384601) (lf 123710025179345) (lf 3211569)) (node (lf 10268876937) (lf 5167947781) (lf 1941739) (lf 126453501706256)) (node (lf 468400752277372964) (lf 7449862223) (lf 9445818464106941382832) (lf 15033172035))) (node (node (lf 4764803079) (lf 11879702697) (lf 1810525) (lf 17249050873)) (node (lf 936845489248239752) (lf 16845856923) (lf 129757943185604) (lf 3162439)) (node (lf 120958896734348) (lf 5436399625) (lf 16980484269) (lf 10201423896)) (node (lf 368675) (lf 62128917192783) (lf 1859795) (lf 15435874390))) (node (node (lf 22541666164743) (lf 1466419) (lf 1810637) (lf 3326211)) (node (lf 10268876947) (lf 2072765) (lf 9076870068535266394310) (lf 3293533)) (node (lf 1466531) (lf 1794253) (lf 132507192058031) (lf 1335403)) (node (lf 1925307) (lf 1080987069898670284) (lf 8523833403) (lf 131956831289446)))) (node (node (node (lf 286739) (lf 1433647) (lf 120960776175764) (lf 1153060609606779068)) (node (lf 756688309476966532) (lf 4228276247) (lf 17114587343) (lf 3211559)) (node (lf 1253401) (lf 2105521) (lf 136905372803303) (lf 3342703)) (node (lf 6912598055) (lf 15906480325) (lf 132507192107217) (lf 13087703092))) (node (node (lf 2483200005) (lf 12819226767) (lf 6241869907) (lf 9445881518900173848766)) (node (lf 13892968591) (lf 136351522816152) (lf 1013431976714764496) (lf 3309885)) (node (lf 155037179789339) (lf 1613957) (lf 1941613) (lf 136349106503696)) (node (lf 97318121824421) (lf 14966989007) (lf 1007667) (lf 1925187))) (node (node (lf 10134560903) (lf 16174686383) (lf 1567320846287716428) (lf 141303956250849)) (node (lf 3422740499) (lf 68723570810925) (lf 129757942939812) (lf 3195211)) (node (lf 122058542629006) (lf 57179302821896) (lf 69826572574823) (lf 138548666662936)) (node (lf 483375) (lf 62128917192781) (lf 17114800375) (lf 16643981398))) (node (node (lf 1140924421) (lf 483379) (lf 53332690034775) (lf 3178773)) (node (lf 10268876933) (lf 1564735) (lf 9076870068535266164902) (lf 3293535)) (node (lf 29139809902597) (lf 1925327) (lf 140203773452495) (lf 16644333688)) (node (lf 4094042157) (lf 1080987069898653840) (lf 17114816731) (lf 16107044971)))) (node (node (node (lf 1335429) (lf 4228243495) (lf 52232641372183) (lf 69827243663455)) (node (lf 13758505101) (lf 4161159190) (lf 53332690051105) (lf 3326247)) (node (lf 18143619751945) (lf 581699) (lf 16175145129) (lf 83572547584016)) (node (lf 127004935774343) (lf 8707854109071898083468) (lf 132507057856721) (lf 12080472116))) (node (node (lf 13221568645) (lf 1450033) (lf 6376087579) (lf 141304358969585)) (node (lf 44533509529617) (lf 8254890043) (lf 1153045214430691536) (lf 3277119)) (node (lf 14832328853) (lf 6912925767) (lf 13429734148749316948012) (lf 10939990040)) (node (lf 11342766217) (lf 16040714439) (lf 67076786634802) (lf 16107724912))) (node (node (lf 11208351879) (lf 132503030833321) (lf 16980353243) (lf 9482770506747171700960)) (node (lf 10403111059) (lf 1548475) (lf 56631493189671) (lf 3342667)) (node (lf 158331889188880) (lf 630851) (lf 69826572574767) (lf 12080021539)) (node (lf 10994736881380318609442) (lf 62128917192721) (lf 17249018089) (lf 15033262176))) (node (node (lf 22541666230281) (lf 1482805) (lf 69825498701903) (lf 3227927)) (node (lf 1237015) (lf 1564859) (lf 7584161895) (lf 3228003)) (node (lf 11611218085) (lf 1679437) (lf 8855513644349823500462) (lf 11274838056)) (node (lf 7315365933) (lf 12470404365078690807826) (lf 2072701) (lf 16912449643)))) (node (node (node (lf 1597575) (lf 7449600047) (lf 51682885550102) (lf 69827176546366)) (node (lf 918828891648401540) (lf 1482905) (lf 53332622934048) (lf 3260715)) (node (lf 17593863929864) (lf 1630403) (lf 893035) (lf 9664225296)) (node (lf 26940786663461) (lf 7449747535) (lf 9445818464107210014928) (lf 138550545711156))) (node (node (lf 13221798021) (lf 62125695672337) (lf 14832853147) (lf 17249067249)) (node (lf 792713258540826760) (lf 12819341499) (lf 15906709701) (lf 3195205)) (node (lf 103364428988556) (lf 56630687883271) (lf 16175177901) (lf 13087473688)) (node (lf 15637815465) (lf 8781650092566125265038) (lf 2023603) (lf 16913031292))) (node (node (lf 13356032135) (lf 11879653521) (lf 1843421) (lf 3227907)) (node (lf 29138736029701) (lf 1548469) (lf 468430992672604198) (lf 3342675)) (node (lf 417827) (lf 876635) (lf 110621361578709332567638062) (lf 704547)) (node (lf 1925293) (lf 132506252353741) (lf 8523849851) (lf 138553498501216))) (node (node (lf 79790579942186610048679940) (lf 32988906012708) (lf 12913288357932669026382) (lf 3211553)) (node (lf 47830433718279) (lf 2089151) (lf 7047274537) (lf 3309933)) (node (lf 12148056197) (lf 6241755205) (lf 62129856946225) (lf 126455112319016)) (node (lf 15906250925) (lf 14832787653) (lf 68726792364093) (lf 136355548954736))))) (node (node (node (node (node (lf 155653) (lf 139654889193596) (lf 155653) (lf 155653)) (lf 15906349229) (lf 120960776290452) (lf 141304224653533)) (node (lf 92918464454789) (lf 12685058197) (lf 15101321423) (lf 3195173)) (node (lf 10268893331) (lf 2105535) (lf 16175145191) (lf 3260783)) (node (lf 2751782919) (lf 15906513101) (lf 508967238012370992) (lf 138549740404776))) (node (node (lf 1409359877) (lf 12819226791) (lf 136354476007576) (lf 9445881521099734106302)) (node (lf 13892722831) (lf 2039977) (lf 123709890961617) (lf 3260721)) (node (lf 14563877001) (lf 1459208065340948484) (lf 1958123) (lf 9664552976)) (node (lf 468396903785332744) (lf 7449731087) (lf 9445818463007429755056) (lf 15033983072))) (node (node (lf 2617434119) (lf 97318524493969) (lf 68725987057755) (lf 141304224686305)) (node (lf 1204243) (lf 9224227824150620029082) (lf 129757943185572) (lf 3211591)) (node (lf 104463940632718) (lf 5436383241) (lf 15906480301) (lf 15771828248)) (node (lf 483373) (lf 6510223437) (lf 1859763) (lf 876630))) (node (node (lf 1677795335) (lf 434227) (lf 2072797) (lf 3350935)) (node (lf 1220755) (lf 12685058221) (lf 9076870068535266394278) (lf 3342685)) (node (lf 1859747) (lf 1925325) (lf 140203907735759) (lf 1925283)) (node (lf 1053944579064430754) (lf 1008921229322190992) (lf 17114833147) (lf 136354877866086)))) (node (node (node (lf 9518817198302440767492) (lf 3288719399) (lf 52232641470535) (lf 1139548160517701820)) (node (lf 1155085) (lf 3422871575) (lf 1144037465621479630) (lf 3227943)) (node (lf 18143619768341) (lf 140750240579760) (lf 132506789404841) (lf 3252619)) (node (lf 6912532487) (lf 13758931085) (lf 132507192107185) (lf 12080300084))) (node (node (lf 4630683653) (lf 16040583343) (lf 8255152219) (lf 9408965512754617893054)) (node (lf 927837190414786694) (lf 4228358203) (lf 1153045214564942040) (lf 3162431)) (node (lf 1269907) (lf 1630279) (lf 68727060930637) (lf 138548129792016)) (node (lf 11342766245) (lf 16040730831) (lf 811091) (lf 1597547))) (node (node (lf 11208302727) (lf 132503030849681) (lf 15101305051) (lf 17249018097)) (node (lf 3025491222364862709779) (lf 1423171021246464044) (lf 1892455) (lf 3244363)) (node (lf 122058542596238) (lf 57179973926920) (lf 62129856897103) (lf 139648178307096)) (node (lf 876591) (lf 7584096337) (lf 16712130791) (lf 16912449622))) (node (node (lf 22541666164741) (lf 417811) (lf 69825498701915) (lf 3227925)) (node (lf 12147957909) (lf 8523341883) (lf 9076870067985174806694) (lf 3318163)) (node (lf 29140078338053) (lf 1794243) (lf 140203773452463) (lf 16912769148)) (node (lf 7315267629) (lf 1728595) (lf 17114816699) (lf 16108052592)))) (node (node (node (lf 1597573) (lf 3154436111) (lf 51682885648454) (lf 69827243532351)) (node (lf 11610988677) (lf 3355754518) (lf 53332689952801) (lf 3162411)) (node (lf 17593863946260) (lf 680003) (lf 16712016041) (lf 10939924496)) (node (lf 127005338427527) (lf 1695823) (lf 132507057856689) (lf 15772057652))) (node (node (lf 11074117765) (lf 62125695688745) (lf 4501428942933745877018) (lf 141304358969569)) (node (lf 2951695233922430500872) (lf 4228341811) (lf 1859683) (lf 3309887)) (node (lf 12684845197) (lf 5839052807) (lf 13429788191944845393964) (lf 92369177608216)) (node (lf 15637749927) (lf 13893165199) (lf 2056439) (lf 16643981379))) (node (node (lf 13355835527) (lf 11879686289) (lf 1810651) (lf 3162371)) (node (lf 12013756563) (lf 16980091067) (lf 61029808136231) (lf 3162451)) (node (lf 158336117121040) (lf 876621) (lf 69826438291535) (lf 12080930868)) (node (lf 1433773) (lf 132506252353743) (lf 16712016089) (lf 15772418144))) (node (node (lf 1677860873) (lf 33538661834773) (lf 69825364451415) (lf 3195163)) (node (lf 1677910035) (lf 17114325179) (lf 62129454243881) (lf 3309923)) (node (lf 12148088997) (lf 5436448837) (lf 9372026984762365821102) (lf 13087604776)) (node (lf 11879686309) (lf 1794259) (lf 68727732019293) (lf 16913358972)))) (node (node (node (lf 1335443) (lf 4058562945784431820814) (lf 16711950553) (lf 69827176415294)) (node (lf 1216014783430647814) (lf 2039989) (lf 53332622835744) (lf 3309867)) (node (lf 10268893333) (lf 1728707) (lf 909419) (lf 13087408144)) (node (lf 22542605918217) (lf 6375989319) (lf 9445818464107210014896) (lf 139650057355316))) (node (node (lf 1105927) (lf 62125695639569) (lf 14967070875) (lf 17249067233)) (node (lf 936828446616682632) (lf 12685107379) (lf 15906709669) (lf 3227973)) (node (lf 120956615032972) (lf 98531217821735768159698950) (lf 139104396091597) (lf 10201251864)) (node (lf 15637749897) (lf 1712209) (lf 2056419) (lf 17046683715))) (node (node (lf 7305658333200028598407) (lf 16174686377) (lf 15101305037) (lf 3252619)) (node (lf 1243006692703223812) (lf 16980091061) (lf 495453140528185382) (lf 3178845)) (node (lf 811043) (lf 12175328519692063703106) (lf 110621361574202983892762670) (lf 1335382)) (node (lf 1433763) (lf 123709085556881) (lf 8389615707) (lf 139653010145376))) (node (node (lf 84122371432583) (lf 32988906012692) (lf 12913288357382577635406) (lf 3244321)) (node (lf 5838675991) (lf 17114325179) (lf 8121098345) (lf 3342701)) (node (lf 6641602578041397330052) (lf 7315497029) (lf 62129856716849) (lf 11275165736)) (node (lf 12684992677) (lf 14161584277) (lf 68727664902236) (lf 138554572243056))))) (node (node (node (node (lf 286725) (lf 15906218125) (lf 118761350267028) (lf 1153060609606910172)) (node (lf 684626317392527492) (lf 12148056213) (lf 17114603743) (lf 3227941)) (node (lf 10268893319) (lf 1548465) (lf 16712016103) (lf 3285391)) (node (lf 6912548903) (lf 14027432077) (lf 508966138500743216) (lf 139649252048936))) (node (node (lf 2483101701) (lf 11745419407) (lf 1794139) (lf 9445881521099733975230)) (node (lf 11745222791) (lf 2039961) (lf 141302345474265) (lf 3178813)) (node (lf 972861642219094152) (lf 1679557) (lf 1925347) (lf 15771762704)) (node (lf 468400752277372936) (lf 4058707078566841466894) (lf 1007715) (lf 15435874371))) (node (node (lf 4764917767) (lf 132503030849705) (lf 68725987057741) (lf 17249050865)) (node (lf 1543675923) (lf 1548349) (lf 127558517031076) (lf 3227975)) (node (lf 122056126677134) (lf 57179973926980) (lf 9298240007368015970476) (lf 131951596797976)) (node (lf 876589) (lf 7583965261) (lf 1728691) (lf 1925206))) (node (node (lf 2751537159) (lf 3959857203) (lf 16980353229) (lf 3211529)) (node (lf 10268876933) (lf 16980091061) (lf 8781695141208057757862) (lf 3211615)) (node (lf 1351717) (lf 1695939) (lf 140203907735727) (lf 16107462768)) (node (lf 1417261) (lf 1080978823360118928) (lf 16980599003) (lf 138553901154406)))) (node (node (node (lf 1106053) (lf 4228259887) (lf 52232641470487) (lf 1153060608667254972)) (node (lf 9731940485) (lf 4228177943) (lf 1843297) (lf 3260711)) (node (lf 13745439023113) (lf 1597507) (lf 136904835915945) (lf 3187075)) (node (lf 88859811084653856798556166) (lf 15906611405) (lf 141303419363537) (lf 123157382692916))) (node (node (lf 4630814725) (lf 16040452239) (lf 6241869851) (lf 141304359002361)) (node (lf 1187857) (lf 4094124083) (lf 1153045214564942032) (lf 3211583)) (node (lf 1532059) (lf 5839118407) (lf 68727060930605) (lf 139647641436176)) (node (lf 11879653543) (lf 14027448463) (lf 811059) (lf 1925315))) (node (node (lf 13355786375) (lf 11879686313) (lf 139103322218715) (lf 17249018081)) (node (lf 10134659219) (lf 1423205656064114732) (lf 61029808365639) (lf 3260747)) (node (lf 999903581216882830) (lf 57179973910536) (lf 62129856897071) (lf 11274616867)) (node (lf 483363) (lf 6510223377) (lf 17114783975) (lf 17046683734))) (node (node (lf 1677795333) (lf 12550840499) (lf 53332690001999) (lf 3277077)) (node (lf 1220741) (lf 8523341871) (lf 1908841) (lf 3162467)) (node (lf 10773096719422698307588) (lf 1925339) (lf 131407143362735) (lf 17046986878)) (node (lf 4094009381) (lf 6107619411) (lf 16846119099) (lf 16643981419)))) (node (node (node (lf 1204359) (lf 7449468967) (lf 51682885648406) (lf 69826438225983)) (node (lf 13758472325) (lf 4161060886) (lf 53332555735073) (lf 3195179)) (node (lf 13745371906056) (lf 811075) (lf 1117024664621465768) (lf 92368640737296)) (node (lf 783718705347707014) (lf 5436465223) (lf 132507057660081) (lf 131953475846196))) (node (node (lf 13221601413) (lf 62125695688721) (lf 14967087323) (lf 17249067257)) (node (lf 97316511015053) (lf 4228341787) (lf 13060772241828601151522) (lf 3350935)) (node (lf 14832328845) (lf 6912794631) (lf 16980517101) (lf 98966247473176)) (node (lf 11879653541) (lf 16040845519) (lf 2023651) (lf 16644595832))) (node (node (lf 11208417415) (lf 16174686381) (lf 15101305037) (lf 3187075)) (node (lf 1220629) (lf 16980091067) (lf 495453140528414790) (lf 3227987)) (node (lf 303139) (lf 745551) (lf 69826438291503) (lf 1335363)) (node (lf 1417379) (lf 123709085573265) (lf 1153058410315186392) (lf 131956428636256))) (node (node (lf 2751602697) (lf 29140480991253) (lf 69825364418639) (lf 3244315)) (node (lf 47830433718291) (lf 1564847) (lf 8121032807) (lf 3342691)) (node (lf 11342749829) (lf 6241787981) (lf 1974385) (lf 11274993704)) (node (lf 12685025453) (lf 1728659) (lf 68727732019261) (lf 17046683755)))) (node (node (node (lf 1597587) (lf 11879702695) (lf 15101272217) (lf 69826371108926)) (node (lf 9731956871) (lf 16711590057) (lf 53332488618016) (lf 3326251)) (node (lf 10268893321) (lf 1859779) (lf 876643) (lf 9664380944)) (node (lf 26940786663433) (lf 7449731143) (lf 8892402629997261095088) (lf 704579))) (node (node (lf 1543577607) (lf 11215841098488869093392) (lf 14698569883) (lf 141304224751857)) (node (lf 936845489248256140) (lf 12819325083) (lf 15637979301) (lf 3293509)) (node (lf 120958896783508) (lf 127007486173319) (lf 139104396091565) (lf 123155503644696)) (node (lf 8560081976655523119240) (lf 6510223439) (lf 2056403) (lf 17047249022))) (node (node (lf 1122313) (lf 132503030800529) (lf 16980386013) (lf 3260675)) (node (lf 1243022085866012676) (lf 1548461) (lf 128108608413863) (lf 3195229)) (node (lf 1351843) (lf 1695949) (lf 140203907735783) (lf 15033720928)) (node (lf 1532079) (lf 132505178579089) (lf 8389615675) (lf 15435915366))) (node (node (lf 92918464454791) (lf 29140413874196) (lf 140202833862875) (lf 3293473)) (node (lf 5838659603) (lf 17114325167) (lf 66528037642281) (lf 3162479)) (node (lf 1368103) (lf 7315628109) (lf 62129722499121) (lf 15771959336)) (node (lf 11611185293) (lf 14832836805) (lf 68727664902204) (lf 139654083887216))))) (node (node (node (node (lf 155655) (lf 8707709976289488437388) (lf 120960373522580) (lf 1153060609606910140)) (node (lf 756683911430455428) (lf 846776247694688404) (lf 17114587355) (lf 3309861)) (node (lf 83573018345606) (lf 2105533) (lf 15638257833) (lf 3309935)) (node (lf 3154436103) (lf 14832738501) (lf 141303419363565) (lf 12080144436))) (node (node (lf 4630585349) (lf 16040452263) (lf 6376104027) (lf 9445881521099197104318)) (node (lf 13892706439) (lf 16711491737) (lf 141302345441489) (lf 3244349)) (node (lf 155037179535378) (lf 13758931077) (lf 2056427) (lf 131951059927056)) (node (lf 468400752277356552) (lf 14027448519) (lf 1007699) (lf 15436636262))) (node (node (lf 4765048839) (lf 11879702673) (lf 1567305453124927564) (lf 17249050849)) (node (lf 5570207763) (lf 68723570860085) (lf 129757540286628) (lf 3162443)) (node (lf 122058542629014) (lf 43985163288584) (lf 1957999) (lf 136349643374616)) (node (lf 385059) (lf 5436448785) (lf 1126035161941164210) (lf 16107044950))) (node (node (lf 22541129293829) (lf 3557187603) (lf 1826911) (lf 3211535)) (node (lf 1253525) (lf 16980091053) (lf 9076843046387410583718) (lf 3277151)) (node (lf 29140078370853) (lf 1794255) (lf 132507191861423) (lf 16643981347)) (node (lf 3288703013) (lf 1080987069898670224) (lf 16980598971) (lf 139653412798566)))) (node (node (node (lf 1204357) (lf 7449485359) (lf 47834326425623) (lf 2089087)) (node (lf 11611021453) (lf 4161159206) (lf 53332690051153) (lf 3309863)) (node (lf 18143619768329) (lf 565315) (lf 16712081641) (lf 3219847)) (node (lf 127005338443943) (lf 15906480269) (lf 141303419347177) (lf 126455917625396))) (node (node (lf 11074084997) (lf 8781505959783715618958) (lf 6376087635) (lf 17249067261)) (node (lf 26940249612297) (lf 4094124059) (lf 1153045214564909264) (lf 3244351)) (node (lf 1794203) (lf 6912860231) (lf 62129722466349) (lf 10200834072)) (node (lf 128104984289447) (lf 14966972615) (lf 679987) (lf 16107044931))) (node (node (lf 10134610055) (lf 97318390276241) (lf 15101305051) (lf 17248952545)) (node (lf 10403094675) (lf 12685107381) (lf 61029808365607) (lf 3293515)) (node (lf 53328528744465) (lf 647245) (lf 69826572574799) (lf 11275624488)) (node (lf 876603) (lf 7583965201) (lf 2039929) (lf 126458870415456))) (node (node (lf 2751537157) (lf 837768498751226002) (lf 69825498701911) (lf 3211543)) (node (lf 1482901) (lf 1432213954964701230) (lf 66528037642343) (lf 3195235)) (node (lf 10773132750418740527108) (lf 1053962173398220994) (lf 140203773255855) (lf 98967321215016)) (node (lf 7315234853) (lf 5839151123) (lf 9372081034554964132026) (lf 16644923512)))) (node (node (node (lf 1335431) (lf 4228243471) (lf 47834259308566) (lf 69827176546398)) (node (lf 13758734477) (lf 1482921) (lf 53332622934096) (lf 3244331)) (node (lf 17593863946248) (lf 1614019) (lf 1925227) (lf 98965710602256)) (node (lf 1384489) (lf 6376005711) (lf 132506789224625) (lf 136351522422836))) (node (node (lf 11074183301) (lf 62125695672361) (lf 16846135515) (lf 141304358904033)) (node (lf 114908697059465) (lf 4501284810151336230938) (lf 1892579) (lf 3178821)) (node (lf 14832279693) (lf 56630687948871) (lf 16175177933) (lf 10201096216)) (node (lf 15637749925) (lf 16040714383) (lf 2023635) (lf 16912449603))) (node (node (lf 13355901063) (lf 132503030833297) (lf 16980386013) (lf 3195139)) (node (lf 29138736029715) (lf 12685058221) (lf 495453140528414758) (lf 3277139)) (node (lf 319523) (lf 876623) (lf 110620845065368920025317422) (lf 1597603)) (node (lf 1532077) (lf 132505178595473) (lf 2056315) (lf 136354475212896))) (node (node (lf 2751668233) (lf 33538661720085) (lf 12913153249393756520526) (lf 3178785)) (node (lf 1677910023) (lf 17114325167) (lf 66527500754985) (lf 3178861)) (node (lf 12148121765) (lf 7315529805) (lf 62129856946257) (lf 123156577386536)) (node (lf 11879686285) (lf 14564352197) (lf 68727731888189) (lf 17047576702)))) (node (node (node (lf 873787397950718084) (lf 12819243183) (lf 16711884953) (lf 141304358985967)) (node (lf 113809185431687) (lf 16711590041) (lf 123710025212121) (lf 3178801)) (node (lf 14563877015) (lf 1613893) (lf 1007723) (lf 123154966773776)) (node (lf 216195324652584968) (lf 5302181903) (lf 9445818464107209818288) (lf 1597526))) (node (node (lf 2617319431) (lf 11216124826914795126800) (lf 9224371956933029675162) (lf 141304224751841)) (node (lf 936845489248256136) (lf 12550824091) (lf 15906414757) (lf 3342661)) (node (lf 120958896783500) (lf 113263053914246) (lf 16980484301) (lf 126454038577176)) (node (lf 385069) (lf 7583965263) (lf 2056371) (lf 15033172054))) (node (node (lf 1140924423) (lf 16174686353) (lf 16980353229) (lf 3293443)) (node (lf 10268876947) (lf 16980091053) (lf 131407143297191) (lf 3277149)) (node (lf 1368227) (lf 1679555) (lf 132507192058063) (lf 15436374118)) (node (lf 1925295) (lf 132506252353681) (lf 8523833435) (lf 15772467302))) (node (node (lf 92919001325703) (lf 32988905898004) (lf 15101321435) (lf 3326241)) (node (lf 5838659591) (lf 1564861) (lf 7584161833) (lf 3211631)) (node (lf 3154452519) (lf 14027432133) (lf 508967238281003088) (lf 131952670539816)) (node (lf 15906218149) (lf 14564237461) (lf 68727664771132) (lf 138555109113976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x182a402c3310825 0x176430d480788c6 0x7ec0fe81389013 0xbde17b81e29017) (w 0x169c30d42f385e6 0x203e31d84b0901b 0xa4a408c38b0131 0x1062409c4d90b5a)) (q (w 0x5fc14748158662 0x5b40e882ed102f 0x195432d86810d2e 0x206600586530cb2) (w 0x181240dc0fb0225 0x207e2f2881d8a6a 0xa42410c073022d 0x11fc1b748238b52))) (q (q (w 0x16bc20a48258906 0x20a62de8402904f 0x1812415c2630521 0x41400f482d8bc6) (w 0x1c14346482f8206 0x20c6316882c8d1b 0x20ce320864d0fb1 0x20d617882f503c5)) (q (w 0x20de2f1862f0c11 0x20e631a86411005 0x1e0241dc70f0d91 0x1dda41ec2a50542) (w 0x18ec255483f883a 0x18bc4004841890a 0x1d1a421c8390ffe 0x211641e87330546)))) (q (q (q (w 0x104c423c5a70c2d 0xa6414b87329093 0x21362f186069097 0x402339c70f0ce5) (w 0x9340f1466f8cde 0x85c109828e909f 0x85e131827c8427 0x1832428c5c90f99)) (q (w 0xa843b748538a6a 0x1bac36748558532 0x215e0e8835b0d36 0xe7e1cf83a31091) (w 0x1a721d1c2db0c11 0x52a34ec1d10cc6 0x179c0f1484985f2 0x19c6385867090b3))) (q (q (w 0x7a42dc4630805 0x186a3dac7690f6a 0x179421f485d8bbe 0x1a6e34d81d090bf) (w 0xdba30ec5490c39 0x12c41d78435070e 0x96c2d04861895e 0x2126242884890c7)) (q (w 0x20be3ad879f105d 0x17fa432c5290985 0xe0c26048678bb2 0xf84435c37f10d3) (w 0x21be21d848a90db 0x21c60a58143075e 0x1bfa439c1971089 0x21d62ab835b1076))))) (q (q (q (q (w 0x125a43bc46f0825 0xc6419f48798882 0xa3a43ec05910f7 0x98c147487f85d2) (w 0x220e2f186209103 0xa4c442c0f10295 0x65439a822304c6 0x173c42281970536)) (q (w 0xc8a443c17d02be 0xd6c36386550d6e 0x13140ff85449113 0x5f4149488b8982) (w 0x223e194888a911b 0xd12448c26304f1 0xebc443489389fe 0x16418c833f0766))) (q (q (w 0x2256097843e910f 0xb9e16a82e703c5 0x198244bc1730985 0x14a42fd46618cc6) (w 0x34408346638bb2 0x226e2ec85fa9133 0xa3a44ec3cb092d 0xf2c24d489f8b52)) (q (w 0x228e2eb85fe9143 0x21ea439c5cf10e5 0xb1418548a5875e 0x22a61e5849c914f) (w 0x18a2455c2a30329 0xc6419f83af05f2 0x22b62e584df00b2 0x6b610e81ad0329)))) (q (q (q (w 0x22aa457c5eb03c5 0xf2c1a548ab82be 0x22ce03b88b189fe 0x63c2d087750f8e) (w 0xcfc1d388ab043a 0x137c02c832b0632 0xcac45948ab89ba 0x22de07d8418916b)) (q (w 0x98c14948b988de 0x1dba45ec0fb1177 0x1ff245ac8bd116a 0xcfc1d385a11172) (w 0xa6c0ca821d116a 0x5f40af832b0632 0x13fc0d2421d80b2 0x137426f821c867f))) (q (q (w 0x22b444382a31156 0x137e1e8849a843b 0x196632d86590015 0x51a32dc14f0939) (w 0x1c408b48ab825a 0x22f61bd85fa916b 0x1b1c32a86f70a61 0x63c0f148bf86b6)) (q (w 0x230e17486189183 0xd2a462c12d027d 0xf2c32d48c780ee 0x2326454877e8cb7) (w 0xd12465c26304f5 0x1a5c0e848cd8796 0x233e2d6828e8d2f 0xd6a468c0770691)))))) (q (q (q (q (q (w 0xb3c0f146cb8d96 0x16fc14348d385c6 0x121c44a43a38746 0x150c26148d58bd2) (w 0x34e069826e91af 0x1c5246cc08d0281 0x130a46dc07700e6 0x16a430d48dd8a82)) (q (w 0x1954329800a91bf 0x195607d84168ca7 0x149c45748e18656 0x238e243862a915f) (w 0x45a472c0710e39 0x178c31148e781ee 0x6b60af81ac91d3 0x100a475c0d90231))) (q (q (w 0xa4a476c0d50882 0x16bc14948ef81f6 0x23ce07d88f1882e 0x105a47ac3290989) (w 0x8ec0d248f78b5e 0x23ee19588b091f3 0xa4c17480f110e1 0x4ac09e48fd851e)) (q (w 0x21f41d988fc91ff 0x5f4307848d04c6 0x240604780bc91fb 0x240e13d85a90bfd) (w 0x5f419588f30f99 0x23f647e8635110e 0x1022482c3cd0935 0x11bc3c249078652)))) (q (q (q (w 0x22640a549098eea 0xbec31548998292 0x23f4479878a9217 0xa6c443832b02fa) (w 0x2441f0421d843a 0x872443c0b9017e 0x1d447c421d854a 0x23f6097813c91f3)) (q (w 0xb0616082bf0b8d 0x243629682c90bf9 0x11ec1ad883b0dc9 0x20ee2f5890a88f7) (w 0x185a485c12b0289 0x172c2ea490f8aa2 0x22b43ed841b1223 0xcfa26ec4dd043a))) (q (q (w 0xe24261433f80ee 0x1022489c4c5115b 0x1dc0d24915863e 0x87432687da922f) (w 0xf3c2c2491989ba 0x137431a89189237 0x246603b811489bb 0x24762d083830b35)) (q (w 0x105c48fc5ab09a9 0x248e1e7834a9243 0x185a492c0a90291 0x12dc27349278a92) (w 0x502494c5cb0a0a 0x15ac0f1492b811e 0xb6c3f988d2925b 0xb4416e81e2925f))))) (q (q (q (q (w 0x24c6242862485a3 0x1ae2499c31f098d 0xec42b946b98e1e 0x24de0fe8140926b) (w 0x24e62a9855510ad 0x138a49dc5ab09b1 0x61426d493d896e 0x25062ec8616927f)) (q (w 0x20963c487931049 0x10124a1c44f0955 0xcac2754945897a 0x25262208408928f) (w 0x1d44a5c3cf0699 0x5f419584e6929b 0x254649d8416929f 0x4f24a9c12d0585))) (q (q (w 0x14a42634955825a 0x256619887c692af 0x139a4adc5030b35 0x119c0a5404d809a) (w 0x257e075840492bb 0xd324b0c5491281 0x19840054963863e 0x25962e684e28cc3)) (q (w 0x1cb24b3c0750699 0x105a4b4c7fd0476 0xcc426d496b8662 0x25be294859e92db) (w 0x16024b8c5370b3d 0x175c30549738a92 0x28c1dc49758a52 0x25e62a4896c92ef)))) (q (q (q (w 0x1c824bdc8af0c45 0x2e24bec7e10476 0x100a4bfc04b00a2 0x12dc270498188ae) (w 0x26162ec86189307 0x18a43128565115d 0xa441748624930f 0x261a4c4c5a90bae)) (q (w 0x17342ae883b05ee 0x78c17d86249317 0x16cc314498d915e 0xd440846278c4e) (w 0x9be0b0826e8c53 0x15c22f7c5270bdd 0x57c0ca45718a46 0x15ce2918572832b))) (q (q (w 0x5ea2a2c5210a89 0xafc069417b82ba 0xafe291893481a7 0x14c2299c5190a65) (w 0x55c0c645318a32 0xfc618983f0831b 0xcea191c30f0645 0x146c2ac433b8622)) (q (w 0x156e28d855a8ab3 0x12d22abc51b0aad 0x5540b644b58a3a 0x5be0aa816e82db) (w 0xe7a408c31710c1 0x13c44bc439f88ea 0x24d628d893890c3 0x2a40cc1551031))))))) (q (q (q (q (q (q (w 0x195c005465f8cbe 0x2e32e800a8caf 0x74232ec69303a1 0x1a640e846938d2a) (w 0x1a56363835a83a3 0xd6a34cc6c906b5 0x1b3c1ad46c78d9a 0xd6e368835a8d93)) (q (w 0xfc2366c6d507e1 0x1b641f846cf8dae 0xfc636983f08da3 0x12d2369c6f10969) (w 0x1bbc25a46d58dea 0x1b6637984b48daf 0x1aaa25ac6ed0969 0x1c3436046ab8e1a))) (q (q (w 0x1bb638686fc8d83 0x1a5232ec70d0cb9 0x1c341f846958e1a 0x12d638684b487e3) (w 0x1b72341c70f0d05 0x1c3c32b46dd8e1e 0x1a4e38786928caf 0x1b5a34cc70f0d31)) (q (w 0x1c2c33546d78e1e 0x1a1638586848cd7 0x1aea345c70b0d15 0x1c2c36246bb8e16) (w 0x1b3638586cc8d8b 0x1c0a369c70b0da5 0x1c1435146ef8e0a 0x2e382800a8d47)))) (q (q (q (w 0x1b1a0e8c70503a1 0x1bac33e46c78e0a 0x1af637586bc8cfb 0x1ba2370c6eb0dc1) (w 0x1bac32f46e98dd6 0x1b2637586c88cbf 0x19fa348c6b50d21 0x1eb400f467f8d6a)) (q (w 0xd961b2801e8d6b 0x7a18dc31b003d 0x1eac00f4317862e 0xc36186801e8dd7) (w 0x7a18cc319003d 0xd7c00f431d863a 0xdae1b5801e86bf 0x7a378c773003d))) (q (q (w 0x1ef400f46f38f72 0x1bf63d8801e8deb 0x7a381c79f003d 0x1ce400f47058f4e) (w 0x1c363d1801e8e17 0x7a387c789003d 0x741b7401f8e36 0x1c6e3ab836e803b)) (q (w 0xdba009c01306dd 0x1d8c38d40198032 0x1ad63b186b486df 0x1baa069c16101a5) (w 0x1d5418646eb8ec2 0xc760b1831c861b 0x1b6236ac15b0da9 0x56c25a46d982b6))))) (q (q (q (q (w 0x1b5e0ad86d6896b 0x1bc20adc15b0da5 0x1dac37946d38e9e 0x1bce3b686f48de3) (w 0x1c0a37ac7650df9 0x1d7c38246fd8eb6 0x1c16398870a8e07 0x1c3a385c75d0e19)) (q (w 0x1c4c00f470d8ea6 0x1c3e27f894c803f 0x11042e089570c01 0x1ed2389c409080a) (w 0x1fbc0098019003a 0x1ce6198878e8e37 0x10641f783330cb1 0x15243c74757882a))) (q (q (w 0x13ec48d47738f2a 0x1e7e03881a68f13 0xc7c20347a38476 0x98613082908f4f) (w 0x21623d5c3cb0699 0x7e6306860903f2 0x78a3d6c5e30c49 0x19623d8c253048e)) (q (w 0x11ac42e47b981e6 0xf041e4835a8f7b 0x2176136895290b3 0x246e08b828d0349) (w 0x24e628c851b0b01 0x25360ab81550341 0x1da43f787b10e51 0x42c130828692f3)))) (q (q (q (w 0x1be4299498f81aa 0x153c1ad45338d92 0x264e13582909323 0x16bc148499581e6) (w 0x266604e814a932f 0x1362005c00b0cd9 0x3bc201499b830a 0xe34304499d88c6)) (q (w 0x2686228871a933f 0x178c4268609071a 0x15fc4ba86169347 0x26960c1829292eb) (w 0x1fdc00980190de5 0x26a6294857e934f 0x2e24d5c2f90615 0x12724d6c09d011e))) (q (q (w 0x146c2bf49af8792 0x3dc3dc49b18a32 0x26ce03b81168f73 0x1fc24dac5490afd) (w 0x26de28c851f0bfa 0x19744dcc6a50595 0x1a544dc49bb8562 0xbbc0e886b0937b)) (q (w 0x147c4dd49bf8556 0xc2a4ddc6010bf6 0x147c2fd49c185d2 0x271613485b09387) (w 0x18624e3c5dd0bfd 0x21324e4c20d041e 0x20d418549cb8c5e 0x82c44f89c8939b)))))) (q (q (q (q (q (w 0x18e44d5489f841a 0x8fc32e869e939f 0x9a4175828e93a3 0x27562d684d893a7) (w 0x275e106820b0529 0x270a4ecc20d051d 0x5540d149c38a32 0x7a430049db82ae)) (q (w 0x2e00580dc93bb 0x376021804509b1 0x27363b687f71399 0x11224efc55d0b41) (w 0x185a224c6c70dbe 0x186a363c51f0a36 0x19143fe46df8bc2 0x18e440149e18c5e))) (q (q (w 0x189a4f0c9e10ff6 0xe6430b49e38aba 0xd2a4f2c4710936 0x31400549e7877a) (w 0x27ae01c831693d3 0xd324f6c0770231 0xa40d149ef879a 0x27ce29885fa93e3)) (q (w 0xa4a4eec1eb13b9 0x1dac49749f58336 0x5744f5492f85b6 0x27de380855693d7) (w 0x27e6396825f0ff9 0x2f24fdc5e10c31 0x95418549fd826a 0x27fe31c82f9130e)))) (q (q (q (w 0x1bf2500c7090aad 0x1f1400e80130032 0x28162dd862a9407 0x25ea232c4651341) (w 0x18e412a824905e6 0x268617c862692f7 0xc2a503c1850345 0x151c30b4a0984be)) (q (w 0x28362f386069417 0x283e238846b0d91 0x2846238846b0d95 0x269e3fb801d134d) (w 0x1602509c62d1099 0xe9c1f04a158ab6 0x95412481e2942f 0x286e361833a9433))) (q (q (w 0x17ea50ec2890b61 0x89c0ca4a1f8bb6 0x682510c4e709c2 0x8ac2b84a23830a) (w 0x267e4cf8a12944b 0x50221bc4370bdd 0x28405e4a138122 0x6142ad4a278496)) (q (w 0x28ae1d585729453 0xa1a4f7c07313dd 0x62c1494a2d81de 0x1a6c34b865f0f72) (w 0xe641ca84d4945f 0xc4418783449463 0x28d61bf871a9467 0x137627084dd09c5))))) (q (q (q (q (w 0x241251bc5c90c1e 0x4143694905829e 0x190c3024a398206 0x28f622b84089477) (w 0x25ee2e6855d12f5 0x23a2026c04b0099 0x2840a14a3f8c5e 0xf461e885849483)) (q (w 0x13524abc31f12ad 0x1de2521c54b065e 0x16d42624a4589ea 0x29261f98406948f) (w 0x130a525c93b1009 0x1dfa526c53902ee 0x12fc2034a4f89f6 0x138410e84e294a3))) (q (q (w 0x294e25b84c2843b 0x141452ac4b70981 0xb84231883694af 0x141425b821c94b3) (w 0x3ec20a4a5b8b96 0x3d407c866094bb 0x297e365835b0eae 0xcb41cfc39f0749)) (q (w 0xc7c20043a58a9e 0x298e198834a94c3 0x252a532c6350c49 0x115c3064a6780e6) (w 0x110c234849894d3 0x55c0ac828e94d7 0xc4c188865494db 0x151c174898494df)))) (q (q (q (w 0x1eec2ec87b694e3 0x29ce255863b0c8e 0x12aa53ac4b70b8d 0xb843044a778c9a) (w 0x29ee067830c94f3 0xc5418982630b61 0x189a53fc5d914fb 0x8b40a54a818aca)) (q (w 0x3a453d4a838c4e 0x2a1643b87ba94f7 0xc541898a730b61 0x2a1e537879c94e7) (w 0xc3c18884fb1199 0x2a261ef84ac919b 0x2a2e2e6855d0c41 0x2a36189831110ed))) (q (q (w 0x105a158c2b11389 0x189a547c3130622 0xeb40a54a918902 0x2a5628083489527) (w 0x17454bc30f0622 0x2a6e0ff817a9533 0x105c0788a990249 0x1e7453d83130622)) (q (w 0x1e9253dc2a10ee2 0x189c2a3855d09aa 0x119c3dd82f90c72 0x23343d7841310ee) (w 0x10743d0879d0a02 0xc44150877114f6 0x183253dc3150626 0xc444cd4a9985c2)))))))) (q (q (q (q (q (q (q (w 0x12143134a9d862a 0x2a862448626953f 0xb7c30345638ac6 0x5b2551c5410bc6) (w 0x2a1c39b4aa58d0a 0x1eca53dca7b154f 0x29ee5538a7b054a 0x175254ec4f91539)) (q (w 0x1752554c5cb0a12 0x11542044aab8a0a 0x64c1da8572955b 0x130a557c4e709c2) (w 0x18cc5554ab18a6a 0x172c5554ab38b96 0x2ad62a1817a9557 0x6419284c1098a))) (q (q (w 0xa7c06985c7087a 0x187c5378737054e 0x1ea425b8a5b0ad2 0x172c3ce8a7b001a) (w 0x2aac2828ab30f42 0x1cdc27f88d08c3f 0xc4414e829f0ee2 0x1ebc53f8787061e)) (q (w 0x1e8431f86490f6e 0x187c55587bb151a 0x21dc3d0461f8f3a 0x1e7418983110836) (w 0x1ebc1e5889291a3 0xa9c3b88a5b0aba 0xc3c18884210f42 0x108432a87368843)))) (q (q (q (w 0xc4c18888d10f76 0xc4420944218f3a 0x108430f48938626 0xa0614084c28843) (w 0x187e3108a250c49 0x1dc453782a70e6d 0x10843d2879d153a 0x108606a827a854f)) (q (w 0x2fc0fb82bd05ed 0x1c6404e80bb0296 0xd241dd83cd00ba 0x1ea43aa83111466) (w 0x64449e41f7861e 0x1dc43d285cd0aba 0x7dc276850109ea 0x2a3c20980f108ce))) (q (q (w 0xc4c18888cd0f5e 0x7de1898311150a 0x29ea15ec0e70249 0x7de15387b303ee) (w 0x216a17bc14f09bd 0x7dc3ce44df81ce 0x10f421c840283ef 0x3c4547879c8873)) (q (w 0x1fc54b8770887b 0x107415e407f80ba 0x1fe03f843d057b 0x2a9a21ec5491309) (w 0x29ec0fb87a100fe 0x4f203fc2a70f66 0x121425641f785b2 0x1c6612d85a2854f))))) (q (q (q (q (w 0x2346543841d0e6d 0x283249ec3f50805 0x8142a24a0d8a6a 0x28ce25b84c4944b) (w 0x1cda537c4590805 0xd2239bca870532 0x1e7253dc30f0622 0x29cc2338a7f8826)) (q (w 0x116413183130622 0x1cde39b878711a2 0x23461d483ab0c4d 0xe0c20085bd0c09) (w 0x80c2a24a7386fe 0x2a1e227843e950b 0x302546c5cb14e9 0x2a761ee8a978122))) (q (q (w 0x168c553c3ab0b35 0x1a9e33586a69567 0x29fa2b3c5670b35 0x51a53fc3130622) (w 0x2a3c3dd80f105f2 0xc4c188879d10ee 0x119c39b87a100fe 0x39c202407f94fe)) (q (w 0x131454d84c08627 0x100253fc5c10e6f 0x7f40bd4a9b88ae 0x2ae627a84d4956f) (w 0x217255dc8270525 0x9044274abd85f6 0x2afe2e684e0909f 0xd6a560c87b09c9)))) (q (q (q (w 0x215a561c37d084e 0x1752562c2eb05da 0xe40bd4ac78836 0x130c26081fb1593) (w 0x214c3028acb8b76 0xd12566c63d0a6a 0x14ac1e285fb06f2 0xd2c087849a959f)) (q (w 0x290e2788a4295a3 0x2b4e17086450c19 0x4c00c801d0e09 0x13ec3f04ad58e86) (w 0x209c1484ad789ea 0xae40f14ad981f6 0x1824302820315b7 0xa43308ac295bb))) (q (q (w 0x9e42ff827b0bfa 0x2b7e08281249587 0xbac1cc869d1401 0x2b8630d861705da) (w 0x5b2571c2c90bfd 0x197c34280ff134a 0x1802572c69b0d2e 0xedc2b84ae783de)) (q (w 0x2b9c13c4ae9845a 0x11c20b4ae78592 0xa4a575c0ff0526 0x276a576c15902ae) (w 0xc7c2644aef80ee 0x2bce195805a95e3 0x23ba423c8470829 0xc2a57ac15902ae)))))) (q (q (q (q (q (w 0xdec1a24af78462 0x151c233862695f3 0x1764237861695f7 0x2bfe2e6862495fb) (w 0x1d32580c4f709ad 0x1d9c2808b03852e 0x2bbc5814b058536 0x2bbe58282990e5e)) (q (w 0x2b0627283a71581 0x138c581c3b110f5 0x10742ba8650960b 0x183c092823f0616) (w 0xbbc02e80750462 0x29b44ed894d05d2 0x1d342808aed01e2 0x70415282a10ece))) (q (q (w 0x1a8c2f881cd038e 0x36c334866d0d56 0x39c13e8279058a 0x55400480050212) (w 0x71e0ac8aef0ea2 0x55c0e388ef0e5d 0x157451b415782b2 0x19b6321881c838f)) (q (w 0x22ca355c4630c11 0x16f4203472f8662 0x1d9e06a89148e9b 0x214a355c5e30d55) (w 0x1a9c06d494d88c6 0x7040048005059a 0x9e413e8157039a 0x2bbc3a8815502b2)))) (q (q (q (w 0x261d484b0800b 0x21da002caf50009 0x5564f283950b4e 0x17520abc509038d) (w 0x143ac41598a1e 0x14ec1ec85a2800b 0x71e1c685448383 0x34c09785ef0b8d)) (q (w 0xc5436c41cd8582 0x56e18a815a8bdf 0x12d2353c3150da9 0xc5436b44b5862a) (w 0x1b5e1c78a248dab 0x273a36cc62f1545 0x172c10e475184be 0x1d661c08a72843b))) (q (q (w 0x207a4edc5c914c9 0x178c4cf481f88a2 0x14ce28c8532933f 0xf9a1d2c4750749) (w 0x13a21f3c3e906ba 0x267a1f4c4e50b6a 0x143c56644e58c5a 0xe961df83a489d3)) (q (w 0x18341d185bd14a1 0x3bc17284630c12 0xe8e2808a4485cb 0x19844cfc6a70b61) (w 0xccc19880fd0512 0x1fc20984151012 0x6141494a25800a 0x29461dd834a948b))))) (q (q (q (q (w 0x105a48cc0fb1231 0xcc4532c3ef01ea 0x6241558a2e94db 0x29ce00282930522) (w 0xfbc30b86611321 0x264600285a707da 0x2a8e15582ad051d 0x83c10688cf09ad)) (q (w 0x2b3619884d4919f 0x104c1a283eb0f4d 0x2bb607d81148f4f 0x2bbe2f1862f15fd) (w 0x11e257ac0f50829 0xa4a57fc6990dca 0x156a583c0fd04d6 0x79c0b74b09842a))) (q (q (w 0x2c2e2b5862a82df 0x173427585231259 0x454015834c925b 0x10641968a5f00da) (w 0x7a586c00501f6 0x1c9400c8013003a 0x2600484aa961f 0x2c461ec845b0959)) (q (w 0x2c4e214842f092d 0x2c5610582150b05 0x14ca498c2f91261 0x2c5e2bf858303d6) (w 0x2492217c42f0d9d 0x80456d46cf85fa 0x51409d813d0452 0x11cc30b4201828e)))) (q (q (q (w 0x208c30c42298bbe 0x11cc23a8856924b 0x17042034adb800a 0x126c1ba84989633) (w 0x24d600289349637 0x195a329c0050ca5 0x143304657800a 0x196600286588cc3)) (q (w 0x1a6a32fc0050cbd 0x1434e469b800a 0x1a5e00286968d3b 0x1a4a32ec0050cb9) (w 0x140e84693800a 0x1d5e002875683a3 0x215a4ddc0051375 0x144e84857800a))) (q (q (w 0x2e002800a93a3 0x26fa4f4c00513d1 0x143dc49bf800a 0x28be0028a2e8f73) (w 0x2b8252fc00514bd 0x145624ae1800a 0x2b0e0028ac2958b 0x215a002c00515c9)) (q (w 0x107c3a24ae5877a 0x197c347818c963b 0x5b432f8686963f 0x2c8e1e585829643) (w 0x2c962e485cb0fcd 0x7400980190e15 0x19841ad4b278fa6 0xa4c2d684d69653))))))) (q (q (q (q (q (q (w 0x2cb6288859a9657 0x2cbe0c482ed1101 0x2cc610282030281 0xfa4460c15f1181) (w 0x1a5436d84469667 0x2c82216c42d166b 0x2c8613c827b0052 0x153c30b83970afd)) (q (w 0x11d41968412966f 0x11b423486ca9673 0x251e0be89469677 0x2cf613180fb0521) (w 0x2cfe3f5825b0ef9 0x181e29085270c0d 0x2d0628084fb167d 0x1faa5a1c46f1011))) (q (q (w 0xf341e5872504be 0x2d1e28184e2968b 0x148c271805909c1 0x56c3654b498a4a) (w 0x2d3643d84ea9697 0xa3a267c4cf051d 0x2cfa5a7c263030a 0xcfa59fc4ef09ee)) (q (w 0xa6c5644b51830a 0x76428784c10986 0x24ca5a9c5250a42 0x69c1a6893382ca) (w 0x6925aac5250a42 0x1df403a8b57830a 0xd8c1b68369161e 0x1fbc59f825f0462)))) (q (q (q (w 0xb843034b3f96a6 0x2d662918a9e96a7 0x149429085150985 0x5942798a2296b7) (w 0x1fac265823116b6 0x215a511c77d167e 0x2d4456a4b5d8a5a 0xdb41b48363054a)) (q (w 0x2d7e0c288ba96a3 0x8c45a84b6181f6 0x2cfc3f58a230efa 0x18d42e486229447) (w 0x2d4630a8294967f 0x14840dc81b50985 0x181a0daca230a4a 0x77c3f9892f0c5e))) (q (q (w 0x24be16388ca8373 0x1f7a511c3310689 0x6b25b1c1b50a0a 0x148c5b184e31692) (w 0x6d43ef85cb0a4a 0x2d8e2e686229693 0x65412c80ab1131 0x2ae180836903be)) (q (w 0x14444cc0550295 0x2ae23380ab16cb 0x2aea5b3c32b07d1 0x1f142378b6981f6) (w 0x2dae29183e902fa 0x1df403982590e49 0x1fbc5a088c70696 0x245c3be4b6d9692))))) (q (q (q (q (w 0x2bc60b28af0922f 0x1df403b81a70692 0x1fac1e7872504b2 0x8c45b683bb0b32) (w 0x2d0419585230a42 0x2aea5b7cb490fde 0x5f43e280fb0156 0x6d43ef8b6f07d2)) (q (w 0xdb456a85230602 0x2d92055c36306d2 0x6bc55d819508ce 0x3ec18081df02fa) (w 0x16e41828286835f 0x2dbe175800483bf 0x98c59e816701ae 0x35401481df0f26))) (q (q (w 0x1dc0d38aed02ca 0x8c412c877d02fe 0x2d8c3fb87a90a2e 0x148c18081b50fbe) (w 0x258a5b8c4ed0a4e 0xf1c0c68b7380ee 0x11641ad868f080e 0x36417686610cbe)) (q (w 0x1ea428b8b3d01ae 0x1cc5764b7581aa 0x77a5bac4ed16ea 0x11643c98407097a) (w 0x1cc57680d516ea 0x2aec02385b7036a 0x1064196841507da 0xa44c841df81f6)))) (q (q (q (w 0x2d5457681a7078a 0x97c3be87eb00ee 0x11c0ef872504b2 0x8c455d8419082a) (w 0x2d8c3fb87a90a2e 0x148c18081b50fbe 0x77e07d84ed0a4e 0xdb456a8b710155)) (q (w 0xf924c8c36306d2 0xda422c84ad0b2e 0x264448b4b7186c6 0x77c2338b7104b2) (w 0x149411881af09d6 0x13b429181b50fbe 0xda41b68ad50156 0xda41b68a0306c6))) (q (q (w 0x6be5a4842306c6 0x6d40efc5030fbd 0x69c4998348922f 0x9643be899180ee) (w 0x2d263f583cf0e4a 0x6bc1958b6d122e 0x13b429285210462 0xda41b68ad50156)) (q (w 0x8c45a441af86c6 0x13b45b685250a42 0xda41b68ad50156 0x226c3f9491786c6) (w 0x245a5a4c44108ae 0x2ac0da87df0a06 0x1a742958a00922f 0x219c42381f1158a)))))) (q (q (q (q (q (w 0x2d2422b84410fe6 0xbac17683ed0962 0x145c2338ad9082a 0x12bc07d87f70f52) (w 0x2d5603b8b549693 0x165c1f282590efa 0x8c41968b490776 0x1f7c5b1836906c6)) (q (w 0x149c2918301036a 0x2ac48b8a0309da 0xd8c1b4836d15aa 0x18143f941af835e) (w 0x125c5868441088a 0x1ea42908517168a 0x11bc07d841507da 0x6d43ef8b630fee))) (q (q (w 0x1f1429385230602 0xdb456a81af164e 0x2ac276836306d2 0x149429089908157) (w 0x2aa0d7c77d09da 0x59426140ab8612 0x16bc32a4597834e 0x148426049178526)) (q (w 0x1d42cb49918a4a 0x2c3c29082311682 0x1fbc12d877d04be 0xdb429280ab054a) (w 0x13022cbc36306d2 0x764586c4c31592 0x1fba5a2c5250a42 0x2d0605582a51682)))) (q (q (q (w 0xcac1f481a90985 0x264418f83cf068a 0x1f7c29285210a46 0xda412c8b0f036a) (w 0x1fac5a0836306da 0x6a61388b450b2e 0x197c2cbc3ef0b61 0xb1c34e869b0d4e)) (q (w 0x66c03782790592 0xa441758ada961f 0x145c1f780c5144a 0x20225a0c5d90f52) (w 0x2d040028ac305d6 0x9dc43385fd06fa 0x176413187a90a2e 0x2d260ad85b09683))) (q (q (w 0xb1c40c869707de 0x59c0b48b4104f6 0xe942ec8b0f034e 0x5fc0c186070fe6) (w 0x1df427687a90a2e 0xbb45b7460784c6 0xa3c583816702d2 0x1ea428b86070342)) (q (w 0x280c131877d09da 0xdb41b483630462 0x181e28187ea86db 0xc145b187f706da) (w 0xc0429185270612 0xc060d481b50fbe 0x10521b6c6130b61 0x173451f4b0f81fa))))) (q (q (q (q (w 0x6a42838300947f 0x52a0d4c1b50fbe 0x2aa0dac05700a6 0x6a43c940ab8532) (w 0x116425640ab8156 0x149429088968353 0x225e46f828e8603 0x237e07d89970ca9)) (q (w 0x19ba5a0c3ed0825 0xcc4525466f8cae 0xce407f89509497 0x2db60c28a4a92a3) (w 0x148c31384670f8a 0x6144ea828e96df 0x2dc603b81a693ab 0x9e25bac69d0e11))) (q (q (w 0x153442b4b7782ca 0xa6c1518b4496f3 0x2dee2ec85fc968b 0xcc42788ad10831) (w 0xcc44634ad18796 0x21860c2886096fb 0x125a5bfc18512d9 0x2e0e1e58b8188de)) (q (w 0x1f7c0c288ef0f89 0x1e4c3be82630a0a 0x1d0c5a2829b0546 0x18e44ad48ef854a) (w 0x2d1605585210a46 0x2ac29085231659 0x2dba5c2c639165b 0x2ac2cd84ed05f2)))) (q (q (q (w 0x2e143be85210a46 0x2d165a287df0c72 0x14843f5852312b5 0x35c517495b8156) (w 0x265432b4b8581b2 0xb44e886a105d6 0xcd40f388cf047e 0x231c0d281a3069a)) (q (w 0x2cb43be818500ee 0xda41b183e3015a 0x167c1dd87a90a2e 0x2ac2cd84ed0fbe) (w 0x2d143fb85210a46 0x594263423f8fd6 0x1df40c281a306c7 0xc7c3ef8525165a))) (q (q (w 0x1c9403983bb069a 0x167c2cd84ed07be 0xda605585210a46 0x8fa1f1c03702f5) (w 0x1d0c3f5895b06d2 0x9ec0f68696847f 0x1b408687b9042e 0xda613187a90a2e)) (q (w 0x2dac19588b90f89 0x125a392cb450fee 0x24bc1b4495b8886 0xb245394369821a) (w 0x59410b827901ae 0xda4149817d037a 0xc7c1a6805d00da 0x98c59784f51322))))))))) (q (q (q (q (q (q (q (q (w 0x1ea428b83010f26 0x148c055859d0776 0x1f7c5a287f70a42 0xc0647787ef0e4a) (w 0x1dc1a68af10345 0xc043be84f7030a 0x23bc3f787250fbe 0x148c055859d0776)) (q (w 0xc1c0a043018a42 0x193c18087d286d3 0xc063f586450fe6 0x9e2392c0d71651) (w 0x1b1419d499184ca 0x274e4e989d094e7 0x79c263831f13de 0x2d5c46781a302ca))) (q (q (w 0x14942908517030a 0x13b43f58b450fee 0x14440ef877d00ee 0x1fac32787d30602) (w 0x11c42a9861683bf 0x1d0c0ef823e8603 0x8fe2398b2883bf 0x1272578c65d0ded)) (q (w 0x2cb61e1834d06f2 0x1d0a5a2c64716a5 0x23bc3f784fd16aa 0x19f40a94b5383be) (w 0x7b45c3c69b16d7 0xaac03b8789034e 0x15445a985770bfa 0x176428b88090c2e)))) (q (q (q (w 0x13f43e98b450fe6 0x1df40ef88ef0fde 0x9ac2d84b898e86 0x1b241ad86610bde) (w 0x2bb4239840b0052 0x130c0d780470f8a 0x1dc1e281a702ca 0x2e245a98397067e)) (q (w 0x1ea429285210a2e 0x1f4c5a287f30bb2 0x77c47787ef09fa 0x2dc20d7c7430efa) (w 0x6bc2658b5b02ca 0x23bc3f784fd0aea 0x6be3a1877d03be 0x2e1a33fc67f02a5))) (q (q (w 0xd6a5a9c5170556 0xe6c463467f8cfe 0x35422c8406970f 0x16dc3e28aed1713) (w 0x5940d1817d09d6 0xd34195831f098e 0x148c3ef8077118e 0x13f43e985250a42)) (q (w 0x1d0c0ef88ef0fde 0x61403b81a29717 0x2d6c3be8165171b 0x13f42ba8b8b0996) (w 0x1df43a188ef0fde 0x2d4c2fe4b5b83be 0x2d6c2bd857d130a 0x6bc11d8233046e))))) (q (q (q (q (w 0x1f4c5a287f30bb2 0x160a0d7c77d03be 0x2d522bdc3970a9e 0x77c27e87430aee) (w 0x27a22bbc8ef0fde 0x69c021802904ee 0xcfc03b81170232 0x1ea430b85770bfa)) (q (w 0x13f45a287f30bb2 0x1df40ef88ef0fde 0x1dc48d49e98e86 0x2d143f98577130a) (w 0x13f43a187d3035e 0x77c47787ef0efa 0x2d6e1ba8b3496a7 0x2d4c2fd8585084e))) (q (q (w 0x1ea428b89e90af6 0x1f4c5a287f30bb2 0x77c47787ef09fa 0x231a0d7c1af0efa) (w 0x2df42f785b10816 0x215c37282b308ee 0x219c21386c90d32 0x8dc11987a90a2e)) (q (w 0x185c4c2852b0afa 0x1fcc2ec81af0af2 0x13f43a187d3168a 0x23bc3f781df0efa) (w 0xaa413882ca8567 0x15ee155865d0d4a 0x8dc11985170566 0x1fcc0d78579130a)))) (q (q (q (w 0x1df40ef87d3168a 0x15f430b8b8711de 0x2d143f985d90af2 0x23bc3f784fd0fa6) (w 0x1df40d7874303be 0x17642bd85fc8567 0x145c4778b450fe6 0x27a603b834c8af7)) (q (w 0x8dc119857b1011 0x1df40ef8b450fe6 0x1ea428b8b348af7 0xde41ba89e896a7) (w 0x17ec2bd842716a6 0x17640d782b3166e 0x1df427e8b450fe6 0x23bc3f781df0e86))) (q (q (w 0x8440d241af8fa6 0x1104170860a8567 0x1a5c0c186588af7 0x2df6170880696a7) (w 0x2e1e3f985210a4e 0x15da5c5c2eb13f5 0x17640ef86170af2 0x13f42bb8b22971f)) (q (w 0x15de47787ef03be 0x15e442b82eb1309 0x11ac23885770466 0x145c296852b171e) (w 0x20222bbc1df0f52 0x17c432880ab1382 0xb142ba848d0c1e 0x17640ef85770bfa)))))) (q (q (q (q (q (w 0x11bc3e2457791de 0x1df40d78b870aee 0x18ec17c8b58835f 0x6145b187de8aef) (w 0x3ec56c8abb05d2 0x148c293863b0f8a 0x6bc3fb87430efa 0xa540c287de8af3)) (q (w 0x15e62bc87d296b3 0xba45c7c63b0c4d 0x119c0d787f70a46 0x17ea5c8c7d30af2) (w 0x2d625c9c5db084e 0x1f145acc5cd01f6 0x149c5c8863b0c42 0x119c0d787f70a46))) (q (q (w 0x1f4c3be87430af2 0x15e41e58b548af3 0x1d0c0ef877d09fa 0x1f7a310c8ef0fde) (w 0xcac0be8185125a 0x76407d84191576 0x2d5629281e10ec6 0x6bc3fb81b90551)) (q (w 0x3e433041b991de 0x2d6431540f581ea 0x119c291852705f2 0x2e4617c862a96b3) (w 0x1d0c0d78b550fed 0xb1c2fe4b558efa 0x2e5e42b8b958bba 0x215a5aacb550f89)))) (q (q (q (w 0x16a413485ff088a 0x1f7c07d81850526 0x26fc174862b0b9a 0x149c236846916b2) (w 0x1fdc3d485170a46 0x2d540dc87c508ce 0x15e43108233046e 0x77c3a1877d035e)) (q (w 0x6e62a88696835f 0xfa22bcc1e910ad 0x148c49387df0a0e 0x169c0be81af03be) (w 0x24b440a87de8c43 0x5f419586210fee 0x3ec55d8419082a 0x14940f0876303b2))) (q (q (w 0x15fa0f0c7c50e86 0x1962310c58303d6 0xccc1a547638666 0x6be14b81ae925b) (w 0x3ec020803f122d 0x2d66211885a96ab 0x1a225ccc1af0f25 0xba41304b9b8d26)) (q (w 0x17ec1ba857e84c3 0x24345624b9d8a56 0x11cc5cfc615173a 0x1ea428b85d908ea) (w 0x2cf40ef8b8703c2 0x2e3c3fb4ba18e86 0x148c59e82e91742 0x1f143e981e108ce))))) (q (q (q (q (w 0xd125c7cb990e86 0x6325ccc3970736 0x14ac2bf4b9b9736 0x11ac2388b9e9743) (w 0x7843d485170bb2 0x2b0a5cfc1df170e 0x24344df88cb01ae 0x84423687a90a2e)) (q (w 0x3ec13182930316 0x18ac2e687df0f8a 0x149c0f0846705d2 0x1e4c5cf87f70a46) (w 0x77c5c38743035e 0x11145734ba3971e 0xbbc35686990d26 0xa4c1088ba30bba))) (q (q (w 0x98c07d846d08d2 0x1ea428b8b9f0f8a 0x2e1c3a18b8f03c2 0x1f120f0c1af0f26) (w 0x6bc3c981e1167a 0x1fbc0ef84fb0e86 0x185420941af91de 0xa640d741df8b56)) (q (w 0x191c22e8a9883c3 0x241e07689068e87 0x56a5c3c41d035d 0x109c56286cb169e) (w 0xfac2d88a251672 0x17643d485170806 0xa406a844104c6 0x2894150877c944b)))) (q (q (q (w 0x9e40f7837d170e 0x6bc2ff88cb0bfa 0x2d143f982630bb2 0x2b7a512c1e10f26) (w 0x18a435a8adf80f6 0x4f40a0812b006a 0x76422c80e70812 0x28941628b87035e)) (q (w 0xa520ecc7d30f8a 0xd40a046b582fa 0x1fdc2bb87d2944b 0x11045c141d983b2) (w 0x1f4e2d284d68aef 0xb325a2c549124e 0x201a5c3c65d0d4a 0x194416285210a4e))) (q (q (w 0x123405582c50616 0x15d417488ef03b2 0x1a5c07e8756971f 0x9e40148167000a) (w 0x11bc3d485171196 0xbb4175826303b2 0x54403a834a973f 0x2b842ab849b065a)) (q (w 0x11bc0d781090a2e 0x19f43848b6d03b2 0x2bf4164869b0d3a 0x1fac32287f30bb2) (w 0x2e7c1628b8f0616 0x145c17482eb05da 0x7643fb846f0156 0x2e0a570c1e10f26))))))) (q (q (q (q (q (q (w 0x76429085270af6 0x1f7c19583e90c0e 0x2d3c3f9817d10ee 0x2b844048881101a) (w 0x7643fb846f0a46 0xa843be81e10f26 0x8642c14521835e 0x7860f087928af7)) (q (w 0xc2a303c46906b5 0x2ac317879385c2 0x1fde07f86588157 0x36a43bcb2303b1) (w 0x194c33481af0212 0x1ea45838abb01fe 0x173447d84ea95c3 0x5f40c2819b0fbe))) (q (q (w 0x232c13c816915c2 0x98c29085250a46 0x21da292c1d903c2 0x145c4df82330432) (w 0x69a43bc5210c1e 0x5440b4823b00ce 0x1a4c34d86790cbe 0xa3c07f80fd02fe)) (q (w 0xb1c16488770522 0x4243d485170a4a 0x19e0f08263035e 0x86447dc9bf1585) (w 0x104426c84db0b4a 0x6144a88b070526 0x2b9c2e687df169e 0x119c23684910c56)))) (q (q (q (w 0x145c291852700ce 0x784131860f0f52 0x1a72033c1d90a42 0xb1c1648877102e) (w 0x149422183c106b6 0x145c24c849b1636 0x7640f082630f52 0x86448688fa8783)) (q (w 0x104426c84db0b4a 0x6144a88b070526 0x18ac2e687df169e 0x19c1e0846708da) (w 0x1fac17c80ab0fe6 0x1ea428b85230a4e 0x7843be82630c1e 0x1f7a033c52103b2))) (q (q (w 0xbe431c8b6316de 0x14843be85230a4e 0xa840d7406780ce 0x1a5a033c0670157) (w 0x62c4a841af954a 0x84410c84d683b3 0xf060f8858483c3 0x1df2033c0670f89)) (q (w 0x23bc3f780670a02 0xe5c2c140678156 0x3fc33040ab8742 0x148621585b08a2f) (w 0xbba291c39d1281 0xbe457745258d5a 0x1df62ee85fc8a4f 0x16123d4c57f0fd1))))) (q (q (q (q (w 0x5bc0d247c583d2 0x4b40a1416f8346 0xb2c0df82ee8fbf 0x195c32f86ad0d52) (w 0x1aa60f48b868597 0x261a3c9c6470f25 0x23a23f5c9ff05ba 0x1fbe2e6856b05fa)) (q (w 0x27c23f9c4cd0b61 0xa40d348178046 0x1ec02d48778046 0x14742d848ef813a) (w 0xa643a5451f8a3e 0x7ae0f581a692a3 0x20624c3c2eb0dbd 0x186a40cc26302ce))) (q (q (w 0x27fe2f089f18556 0x140c2ae84b7157d 0xcb41988b4a954b 0x2b862f785b0957f) (w 0x2bbe11b82330d2d 0x18024c8c2c71321 0x16a42fd4b6f86f6 0xa9e31d82a6971f)) (q (w 0x259a5cfc2630a3d 0x25c0a04ba38776 0x2e9e1bd8584974b 0xd6a55bc033156d) (w 0x1f6a5d3c859174e 0x32a5d4c62f0c8e 0x3f420b40cb81fa 0x2d3c30a84da9757)))) (q (q (q (w 0x184c4cf4bad830a 0x184e1498291030a 0x173425b855d168d 0xccc0328348968f) (w 0x18442a48ae0975f 0x2b8635e86868c23 0x13025d8c5bb0981 0xf642564bb38a06)) (q (w 0x264e07e8992976b 0xd8a5dbc54102f5 0x21fc31343638a52 0x24fc26c85470b5a) (w 0x25443cd45ad830a 0x254625b8bb290ff 0x78a179c06705e5 0x19c40841e380ce))) (q (q (w 0x20d603388349023 0xb9a447c067111d 0x19c46942e780ce 0x222e033888a91a7) (w 0x262a168c06705a1 0x19c4c6498b80ce 0x4e0338012931b 0x1ec20fcc06703f1)) (q (w 0x19c00c47b180ce 0x76033801c8033 0x25ea50cc0671431 0x19c56e497b80ce) (w 0x213e033884e95bb 0x2cca100c0670401 0x19c4604b3380ce 0x1e6c293878e80cf)))))) (q (q (q (q (q (w 0x1d945a3875e8a4f 0x1612460c15f0eda 0x2ece2bf855b0466 0x2ee607f8333082d) (w 0x1c324e2c5dd1389 0x19744dc4bbb8026 0x2ef65628afe9373 0x1c0a5dfc01d0de1)) (q (w 0x2f06009801d0032 0x2f0e31d86390fa9 0x26e25e2c26315d5 0x15941684bc78bba) (w 0x18e412d8627139e 0x645dd4bc985f2 0x2f225e5c01d1777 0x14e42614bcd88ce))) (q (q (w 0x2f462888bcf82e2 0x5425e9c05f0695 0x8d633d8697046a 0x2f56009801d0da5) (w 0x9e25ebc2fd1501 0x141c5194bd98b52 0x4c00c8bbe9467 0x2f665ec85fe977f)) (q (w 0xbec3138ae90295 0x26364c681e30b9a 0x2c2a541c2fd1505 0x189a585c5cd05fa) (w 0x2a0c4c64bdb8a8e 0x28ce0b98a32931b 0x78a541c0a10171 0x78a122c24504a2)))) (q (q (q (w 0x4f40478251825a 0x18325eec2e70282 0x212c39a4bdf83f6 0x806095820097c3) (w 0x2f8e2438489164d 0x2efe1ea83db177d 0x78a5eac01917a9 0x6325f2c2e712aa)) (q (w 0x2c1c4c98be78422 0x2fae03384e297d3 0x1862100c1030401 0x6c1004bed8aa2) (w 0x2fbe1ba834c8403 0x12b25f8c1ef04f1 0x2ec25f9c64307a6 0x2ec640e85110a6a))) (q (q (w 0x5b25fac68b0d95 0xdd41a24bf783da 0x2fee50c830a97f3 0x1434582cb0509cd) (w 0x2ff615f84e28a1b 0x2ffe011802b0f55 0x864600c1f11371 0x30160b888dc9807)) (q (w 0x1ed2603c049020d 0x138a604c103020a 0xf6c38d4c0b8ac2 0x22bc55e4c0d87aa) (w 0x120c38d4abd83c6 0x2fce2418bf2981f 0x1ca2608c4870e35 0xddc1a24c13829e))))) (q (q (q (q (w 0x26b603e89ac982b 0x305e29a85110985 0x2cea60cc54103c5 0x154458f4c1b8cb2) (w 0x2b3260ec61900da 0x93c4d64c1f8a92 0x11b419b8418849f 0x308631a87e6935b)) (q (w 0x1c325aec52b16b9 0x1342864c238206 0x113c22d801c984b 0x26a62a389a8984f) (w 0x2c7a4edc2f913b5 0x15bc3154c29962a 0x30b615187969857 0x30be23e84810e35))) (q (q (w 0x2eea608c4891821 0x55a5ddc44f184e 0x150441a4157896e 0x30ce03181149863) (w 0x21ea61ac54707d1 0xcc44904c378ad2 0x16945664c398a92 0x30f611885829877)) (q (w 0xa4c61fc211137d 0x14c2621cb3d1883 0xbec4554af195e2 0x31161ec84b09157) (w 0x4ea623c4850955 0xb2461f4c49825e 0x31363458b3a9897 0x2ca2286c5cb0a19)))) (q (q (q (w 0x30d2627c339066e 0x5f45794c358656 0x31461d5871a95e7 0x7e2629c5691105) (w 0x9142b342418482 0x2aca16ac2d505ce 0x14d416a8a0d048a 0x7b45c342458a22)) (q (w 0x296a2b3c2ab05ab 0xb9c3044ab3857e 0x315e1748b3c98ab 0x305e0ae8c170ec9) (w 0x2062505ca0b0439 0x2eb4209481982d2 0x31661e1834c975b 0xebe1d783a70959))) (q (q (w 0xbca62dc3cd12cd 0x1d44584c5d8db2 0x188c1da87ac98bf 0x119c40247ad8bc6) (w 0x2c0e5818a2098c3 0xc2a45ac14f1169 0x3ec40a4c63906a 0x319e07d896a98cb)) (q (w 0x26fa634c29b0f35 0xa9439f4c6b82fe 0x31be0fd817a98db 0x1eaa638c0a503c5) (w 0x2edc2624c73863e 0x283450c4bb78982 0x1e1427e87fc941b 0xb9c2b58a3e98eb)))))))) (q (q (q (q (q (q (q (w 0xa843984a3f98ba 0x2ff65fe84e698ef 0x213242ec2f110b9 0x20d45fd4c798a7e) (w 0x906120830a97f7 0x78a0a6c0f10299 0x8742b0855f06de 0x14f42dd85e50bce)) (q (w 0x157c4d3453b8a76 0x14f40f14c7b8aba 0x4bc04b871a98fb 0x5ea63fc13d0282) (w 0x7cc2614c81801a 0x5f461a4c83961a 0x32162818a52986b 0x282a102c2050271))) (q (q (w 0x23a2505c5bb0bae 0x179c60c48e98ae2 0x18142dd8b0c9833 0x2c3640c82788c0b) (w 0x1832030c061022d 0x306617386091832 0x2372474c7ad11d1 0x2de25efc54117be)) (q (w 0x2441c84b798a96 0x32260b38278990f 0x69246cc0e511b1 0x8b45a64c8b80ca) (w 0x1b3a5a6c0a9014a 0x18ec49846cf8912 0x70632181c09263 0x25ca60bc163182d)))) (q (q (q (w 0x13dc5ab497389de 0x32e13580ca96af 0x14ea55ec8d31579 0xc5455f453b8a12) (w 0x2afe28c8b5c862b 0x2de2188c311189d 0x8945a64b5d8a36 0x233e0c488ce844b)) (q (w 0x2fa23f5c2f90fd5 0xc3c5d34007800e 0xb2e15582ca861f 0xc52065c3ef0195) (w 0x37c10043158a3a 0x80631c87ea81bf 0x1382187c939061d 0x1bc59447eb874e))) (q (q (w 0x13e43f04b4d878a 0x179c63e4b7989fe 0x2e9e17386090c1a 0x16025f4c47f181d) (w 0x2d341a44c0f83e2 0x314a5a6c4ff068a 0x4bc0a34c4f8b9a 0x31f60b4827c98a7)) (q (w 0x30ae24482fd1855 0x28da646c0810249 0x323e25b85050ad2 0x1372648c4ff034d) (w 0x12b2649c9a70ada 0x2fa42564c9587aa 0x32660548194992f 0x326e27784f70efd))))) (q (q (q (q (w 0x32763bb84fd0fa9 0x1e12527c501149d 0x11fc2554c9f8a02 0x13d43c74ca1889a) (w 0x1db42ae89649947 0x18224b2c15f02c6 0x13bc3c74ca58b76 0x13ec3ca4ca78f2a)) (q (w 0x308e0828c229953 0x1052655c26704f9 0xf542544cad81f2 0x114422f8bd4995f) (w 0x38c1fa885a9963 0x119c23785269967 0x2a662318a988a4f 0x102251fca3f106d))) (q (q (w 0xca447a8cb5806e 0xc2c12381f8996f 0x126a65cc2e103f3 0xde4191415582aa) (w 0x114422f8ad49977 0x32fe1188b22997b 0x330604680ed0281 0x120c661c0a30295)) (q (w 0x52c1d480be998b 0x79c2c24cc78146 0x87c0f14cc983de 0x14ee29d8608843f) (w 0x23d2416c53f1059 0x10ca665c4b702ea 0x10ce23983ed0bbe 0x4a621886730251)))) (q (q (q (w 0xa544c98c1d15d9 0x208c03f88df0666 0x2d9c46f443181f6 0x1ad407d89250a8e) (w 0x1e54285867381f6 0x4a420a44318862 0x6341f780cb0d12 0x18c03682ab163e)) (q (w 0xa4c57688cb0422 0x3ec03f8263167a 0x191c3a98cb88253 0x65c09484308d6b) (w 0x115c35a44318996 0x24961f78b1e8d6b 0x1e342938abb082a 0x10c417482ed0d6a))) (q (q (w 0x18c03680730e2e 0x4a407d807f15da 0x1e6a218c4cb032e 0x4a4218852794b2) (w 0x211a218c1970996 0x22e455d86b5986a 0x3076071870c96cf 0x98c10b89f50251)) (q (w 0x24643b749f581f6 0x132c2188aed13ea 0x23fe07188fe8863 0x2aec20a82ed1249) (w 0x249607d807f15b2 0x27d623780fb16cd 0xea411782510291 0x1192128c3e10756)))))) (q (q (q (q (q (w 0x2d9e2e68a3f0f5a 0x27d261ac41b1555 0x29643c24cb98a0a 0xaa46188240999b) (w 0x1cc446582c50c1a 0x10c432384570e6a 0x151c6028bea9863 0x179c20086170972)) (q (w 0x32942d985bd0bae 0x218a5f5c6090c1a 0x1d141dd855f0a16 0x117c5c1849715aa) (w 0x108c5f5844108a2 0xb14154873d08de 0x10c439a8c311196 0x28fc3d68cbc90c7))) (q (q (w 0x1d2c2e68a3f85f2 0x218e218873110c6 0x227c2a88b150435 0x1a9432e82ed0426) (w 0x27fc27d83cb059a 0x11c20c42cd88de 0x227e07f82930d4b 0x18bc3a282cd0e95)) (q (w 0x232c0f688630c8a 0x1d1c618873d042e 0x1cd413187410be2 0x18fc61a42cd8862) (w 0x18241fe84c490c7 0x9ec13e82c502ca 0x12dc2828aab1416 0x218c39e846f0c82)))) (q (q (q (w 0x10c439a8263059a 0x30165ef860497d7 0x1cc43f7846318a9 0x2fac3a5862d0bc6) (w 0x21ea166c431059a 0x13ec2bf44318032 0x138c1d884308fdf 0x101c033832509ce)) (q (w 0x16cc2de85e70bca 0x10c622b8507096e 0xc5a5f5c3c50b05 0xc941b78019003a) (w 0x4345474c318652 0x1d5c1ce89f698ab 0x45a4fbc419108e 0x15042184cbd80c6))) (q (q (w 0x2532218c7430c12 0xfac20a494d85c2 0x33461f58b58999f 0x13fc3d584231229) (w 0xdcc1a4491580ee 0x18607c806099a7 0x203265ec0f91979 0x27dc42384150432)) (q (w 0x906170824093ef 0xeec203831f068d 0x2d64323845d095a 0x11c1f5841908ce) (w 0x65c58f8bc5007e 0x98c07d829300fe 0x125accb3d05da 0x2d641544cd582ce))))) (q (q (q (q (w 0x335e06b80d901aa 0x118c17086470861 0x249402388b88863 0x336623780fb1576) (w 0x336e16684cb19ad 0x3ec55d86a51249 0x249606a84308d4b 0xac01184ed0f55)) (q (w 0x65c2658cd913ea 0x24963ca89250f1a 0x2fcc5e585e50cd9 0x142c12d81c108ae) (w 0x249428589f50f1a 0x7061668cdb0552 0xb84231853b15a5 0x20d40fc86288a77))) (q (q (w 0xb843ae81411662 0x2a6430485bd080e 0x3542f8883305c2 0x218c16681c108c6) (w 0x7060e08cb90382 0x27a229dc63d0a75 0xbd40fc463d89fe 0x1fc1318cd48cdb)) (q (w 0x10c621882a8924b 0x70406a8a590fb6 0x65c1544ad3859a 0xe542244cd5963e) (w 0x12346688bc499b3 0x2cf4149821119aa 0x35426580fb04c6 0x2b4c16680d701b2)))) (q (q (q (w 0x324c60c4ad380fe 0x5042f2838f0a0a 0xb8454c8609194a 0x1db42e585f11072) (w 0xb3406a8ad308c6 0x149a41cca590382 0x13820e0c8390382 0x16cc2dd84eb0366)) (q (w 0x149e1e78bd28367 0x11cc569c3ed0829 0xb3406a843097a7 0x36a218c1c10e7a) (w 0x19a603f86530cd2 0x16142c1852f0371 0x6e63658aef078a 0x14be334802904f1))) (q (q (w 0x1eac06280230cd1 0xccc1f5831f082a 0x11043d384030812 0x13ec1e584231706) (w 0x11bc246874701aa 0x2c3e1f78b0e9927 0x1d2c2188c930e89 0x201a649c1c1059a)) (q (w 0x16f413c82c50a6a 0x354334885b0052 0x227c587848d0846 0x10c4649826308de) (w 0x70439a874b059a 0x10c60628668859b 0xb8430485051415 0x1cf4237864108c6))))))) (q (q (q (q (q (q (w 0xb340e0874b10c6 0x218e0bf8880859b 0x18bc51f4a0b85da 0xb340e085cd0e62) (w 0x6e251fc0e70383 0x324e20a83ed0eae 0x30c205dc09d0175 0x28f422b86470012)) (q (w 0x28fc20e898107e6 0xeac00c49818382 0x2fac5624a3d86fe 0x1a7251fc4730c2a) (w 0x264c58786130422 0x20641f780fd160e 0x85c46581ed04c6 0x269607f89a497d7))) (q (q (w 0x18425f5c26317d6 0x264c0c1840d0cbe 0x2a8c4fd89ff0522 0x85c0b48beb05d6) (w 0x25745874ca584c6 0x19a441a8be50152 0x8404a8093164e 0x23fc09e870b025e)) (q (w 0x1fc1628ca50282 0x98c4d2875d0fa2 0x186c20686108153 0xbac2f089fb0522) (w 0x98c4d288190cbe 0x25760cc8a3e8c23 0x18445838993161e 0x232c13c802902ce)))) (q (q (q (w 0xa843bb80a913f7 0x98c3e8810900fe 0x39c23183a509f6 0x28fc30a8c0e8153) (w 0x10641998b1e947f 0x25725f2cb0f1926 0x47c054495d82ce 0x204659870a8153)) (q (w 0x9dc0d3823b0e3e 0x1ddc3e8807f194a 0x324e092805d0542 0x264c587847512b9) (w 0x9e40148611160e 0x1ddc64e8c931196 0x98c3e8807f0542 0x2a63ea80a901ce))) (q (q (w 0xe945f286a9147d 0xa4c3e8807f09f6 0x98c14882eb05da 0x257601085f10c23) (w 0x1a741f78613161d 0xa843bb8167124a 0xbac010895d04f2 0x40c148870b05da)) (q (w 0x1f4426580a901e2 0x19a2054c7d504c6 0x4242f8861101fa 0xcac477871e8c23) (w 0x205c1a4894b02fa 0x3294308802b0046 0x41401d87d100fe 0x13ec1d289fb09f6))))) (q (q (q (q (w 0x1ddc13187d100fe 0x1f6c3ea80a90542 0x132c4c0878d0fae 0xc5c54d40a98382) (w 0x4c00e836f0636 0x2440f83d90032 0x190c20e84570962 0x184e0e080a90c23)) (q (w 0x232a477c69d1401 0x2fea297c2630a5e 0x182430685e70a7a 0x1d74162853d88c6) (w 0x59429a8c8492bb 0x98c322895d04f2 0x702309c0a90c26 0x2a4309878d0c22))) (q (q (w 0x100a054c1c1054a 0xa943a5461187e6 0x3044232882c8c27 0x2f6c49044658912) (w 0x14f6170853c905b 0x52a4aec76916cd 0x284663814310de 0x260614c875290df)) (q (w 0x1ca24fdc0fb1169 0xfcc2e34a0180e6 0x5840b1836f147f 0xbee17d826e96cf) (w 0x30c253cc46314f1 0x2ec640e8bb10bca 0x16f42004245848a 0x131c1f1840697cb)))) (q (q (q (w 0x2a2e23e8a8a87c7 0x2c9a5fdc2f90ac5 0x2ec65d8845108be 0xa4a649c3310fcd) (w 0x305c1224c9d963e 0x151c550424588ae 0x2bee57d8920982f 0x23ca652c18511e5)) (q (w 0x22663c1850662 0xcf42754cd1883a 0x2f6a66ac56d0326 0x3ec46f892105d2) (w 0x336e2db840697b7 0x214c27485bb0501 0xa062878535103a 0x1de240ec36f0635))) (q (q (w 0x214e5bc877f09e2 0x33761e98483095d 0x45a66fc0d50229 0x24ec5d64ce181f6) (w 0x24ee0c283310a02 0x3ec5ed84670831 0x2f6e175869a975b 0x1aa633486a910ed)) (q (w 0x11bc50589ff161e 0x2c32671c263134a 0x98c4d28b0f05d6 0x269436f8818961b) (w 0x98c5878b0d04f2 0x92c0f146df8d8e 0x2a862b78aa08497 0x2d840c28b070cd1)))))) (q (q (q (q (q (w 0x232c40b8263134a 0x2c3c3344b0d830a 0x8c460b858099cb 0x17343bc8c9b1356) (w 0x20dc2948cb10f5a 0x1dfc3c28c5d109a 0xb8435547ad8e9e 0x25a41e8872c909b)) (q (w 0x20d40fc8c178ffa 0x1db430685290a82 0x1eb44268c7508c6 0x20123d6c94d05c2) (w 0x1c9a426c9270b4e 0xba40fc8c75879a 0x110430485d70c36 0x326e3b284990936))) (q (q (w 0x326a658c07719c1 0x25343d682e108de 0x326e3d6846f1142 0x1b7c4ff8ce317d5) (w 0x17c452786df88de 0x27fe3bf87e90f5e 0x27fc671c2990f29 0x19b460c49ff8212)) (q (w 0x1d140a7872708c6 0x2bda336c76513fe 0x14a42a08585106a 0xf2c5c184410c1a) (w 0x27024ffc74f09f6 0x161430d89c18462 0x183430485290bae 0x11bc1e58b830882)))) (q (q (q (w 0x253433689ff09fa 0x19b664d82e10f5a 0x18123d6c0eb080d 0x132c4b985290a2a) (w 0x1aac3ed46058b9e 0x1862355c66d05c2 0x1f3c2a486051382 0x18242a085d70152)) (q (w 0x253433687d50c1a 0xb94355860f05c2 0x1ac07a460588c6 0x224c58785168c1b) (w 0x19b6413889e8a2f 0x2c3c44986610a2e 0x1ae03588ea8a2f 0x2282355c6c70fe9))) (q (q (w 0x19143bf862f1212 0x211a4a6c48d0c0a 0x191430249c1851a 0x155a60cc48d13ff) (w 0x203464dc6170432 0x1bc1914ce78b4e 0x33a61e588b1068a 0x2ecc2ad81bf0a65)) (q (w 0x1adc37f8ce90662 0x2c5c28d86950d32 0x27820dfc07f0796 0x338a299c5f11142) (w 0x2c5e08486df8dbe 0xf2c58b8cb10e89 0x306424d85330d8e 0x224c2468605129a))))) (q (q (q (q (w 0x6fc4f045338be2 0x14cc237846d08d2 0x253424686050be2 0x1bfc58386568a67) (w 0x1bc0ce83311766 0xd3c5968345175e 0xdf42c2837906a2 0x11bc4f083c9093a)) (q (w 0x181429985f11636 0x293a1a8c94d091a 0x18141a883c98c8a 0x64c1174351891a) (w 0x2f743d886d30142 0x4f4096874f11b2 0x1a4059453385c2 0x1a5c32f809b0472))) (q (q (w 0x1b540ad85ef0cce 0x2c3c13182eb0b62 0xba447f85330e2a 0x1fc1f685df0f7a) (w 0x1de41e583a50ef6 0x5040458909109a 0x18bc3c28b830882 0x123430286450efe)) (q (w 0xa643b782e101ce 0x26e4378bdc8117 0x203426f82e9023e 0x39c3c2874f07d6) (w 0x3c4181809a8167 0x2bc38a80b3082a 0x16143d5823100ba 0x22c224837d06f2)))) (q (q (q (w 0x1e9c2a385510666 0x110417080e712ea 0x1dfc5c183a50796 0x18bc32287851212) (w 0x18142f8874f0ef6 0x22e03f8351091a 0x1fc2f886df13c1 0x18bc35586450212)) (q (w 0x1bc3ab87008137 0xc7c1be87ab1766 0xfb42078407037e 0x1e9c198832d07d6) (w 0x2ce1e584970882 0x5442d886d50cf1 0x8e608480ad04c6 0x259c2948933034d))) (q (q (w 0x25a43968c1700ea 0x1c24037851689bf 0x14a41bc8bb30f56 0x175c215860b037e) (w 0x12dc05984df0472 0x1e6c19683310fce 0xb8407382990f4e 0x125c220807f0be2)) (q (w 0x8dc56240b38796 0x1bc3d5802d034e 0xd6c1f7880d0cc2 0x196433d8150837f) (w 0x2ebc3d5870f00de 0xfb41f7844906f2 0x8dc0d2423980fe 0x137e32b869300de)))))))))) (q (q (q (q (w 0x137c33c88f902a1 0x1fc587828d05d6 0x132425b851489bf 0xc7c2948165098e) (w 0x1d44b38585034e 0x137c44b45178476 0x16143d58551033a 0x11241be83790afe)) (q (w 0x1054209833300fe 0xf2c24b83a50472 0x17c4084862f0d56 0x8a410c84de8a67) (w 0x105419985330f7a 0x2cc1d282390826 0x1aac04d83cb092e 0x22c08483510be2))) (q (q (w 0x123430286450c5e 0x67426c8bb28137 0xdec32b85850dfe 0x22c41a2806f00ca) (w 0x11bc2d583ef0816 0x2d9402d40b388da 0x28403d8105036a 0x37c5ee86f305ea)) (q (w 0x118c17080e71982 0x27843b685170e5a 0x26c233846f0926 0x173c2f8862f0c8a) (w 0x22c1a8848d0c0a 0x26e32986b68117 0xcc41f58a610691 0xfac52e41b5900a)))) (q (q (q (w 0x1f8426fc1c1133a 0x11bc03b8463036a 0x17c43bf89e10e8a 0x19142e7808b0846) (w 0x1de20dac48d0c0a 0x1ccc4848ad109be 0x14ce07781c089bf 0x1d2c56889150fce)) (q (w 0xf2c24b8441091a 0x8e45b984008bbf 0x8e622083cb07d6 0x102427084b9100d) (w 0x3bc2a385b70b7a 0x12dc0e08975133a 0x29fa25cc73f05c2 0x14cc28a890701de))) (q (w 0x27a448a831f0802 0x8e4209832b0972 0x11042ef83a5109a 0x19142f886ab092e) (w 0x181431784df0796 0x8e624685cf0846 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17614035677211269466238532514847277060),(3,1324114371378741267),(4,1153045214430691535),(5,2435204416456364179460),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(38,9076843046387410083975),(48,391835709717291015),(51,1040433780048076967),(53,238713322386694149),(63,67),(69,76470756885751332130791511),(77,1463706163987136516),(84,9372085527155850346583),(85,508963938873499696),(89,18777455051249799298177297594089750569),(93,936828446482432135),(101,47830500802579),(105,12081062043),(110,468430992672219143),(111,122060555886739),(122,15089828501747556081668),(148,3763527633344072458260),(166,999903581216817175),(170,4685909895568966672416),(171,140204444623079),(172,1153058410315260120),(173,26643054691),(182,1315075283132653572),(183,88255421988844984502124548),(189,810742502202318980),(198,10847144907794660253702),(202,95668787273862),(212,140752589668560),(214,11879637126),(215,32038674249289998237212676),(217,1130534363857469609),(218,76470756741631196252610647),(220,65799361937179488720926154768555393065),(223,95043005503199349960694571239220964540406559595110406),(224,1139537711398584407),(227,1135039063399309484),(230,76776087812551869449273499),(232,1806001728584532012),(236,57181517570055),(239,4685972948712528855103),(240,468430992672546863),(241,102266259734690),(245,4021858607171692167176),(251,120958427021460),(252,77380587498733948458254481),(256,1148553161084747938),(258,1067456477390913684),(265,3355828239),(267,3557064724),(270,9187550532977523703905),(271,860289795288826018),(274,1108012517094187151),(276,69826371084375),(282,980482667179396270340092207128),(284,42040243187881724079445655873678663713),(287,21103644603738431038246131261432184836),(288,9445872497404046287010),(290,9445872508951267188848),(293,8892168410377017901201),(295,95119098388615),(296,39881383650819292809933953101630554254),(304,12819259414),(311,102266662445202),(320,9445872513350387859624),(339,140202833838288),(344,53881573187643),(345,3837206520499544596488),(350,123705327009928),(351,1144046262788087982),(352,1108009767241474203),(357,311980839500503972109145391108),(358,9372085527155850805335),(360,12685000866),(362,4575269945379467411493),(370,17181941941),(371,139100905914530),(377,140200551743650),(379,508960090515251217),(381,1148522920420991122),(384,572024229798355023),(390,80273342496835),(391,1010193228048634083570570797104),(392,262474421489161483201370275844),(393,118761350267033),(394,445905846972022855),(395,887298196832829572),(396,896305396087570564),(397,950348591616016516),(398,124804368744580),(401,178125984538628),(413,12027736550504854511622),(415,508933148923707417),(424,9334809172561395114016),(429,15053020595190753755202),(431,923326993851793540),(433,124257968168997),(434,932334193106534532),(436,141302009331852),(437,986377388634980484),(438,4685914399718014181426),(439,119860593524899),(463,38387453479846891496267846),(465,126455112474729),(466,69826572378191),(471,1153045214430617799),(480,4169432579004164341805),(484,1157564203730411625),(488,4169450606599229276177),(497,584376010969020972418928574632),(499,131956429430928),(500,1071984270166769830),(504,1751949738842415122),(528,81917643235378),(534,32040076413527476763377691),(535,1801492083522560018),(536,108099036849946628),(537,572007736318550042),(539,1144052860663341242),(540,120411020026004),(542,572025879736934462),(548,37480611536681379444654146),(562,9445881522749135642744),(573,311992929939422362203222278210),(602,26106183779),(615,499956190131241010),(622,75264709141079201391853694),(623,5152358502275595739909714904539176),(626,1148557009912176828),(628,9335174030110164943016),(646,9187519004477435986054),(651,614090801233340466804723884049),(655,7181320242),(656,441403896880578610),(657,572025878461669447),(658,1765480327390117934),(659,508963937195270151),(663,270245116311126022),(664,1639371844329504812),(669,1139547611097522273),(670,140754468872354),(674,1135039063399170220),(683,13503521126143398363182),(684,13503584177088541343790),(685,13503584176538181550126),(689,1153061708514320574),(691,4575269946479180365861),(696,1080995317645164718),(697,1144046262788145326),(699,995365344221339735),(700,2150158270771006118243477641109550),(701,4169432579004298559535),(715,549493036447842323),(726,77380661294670157846200361),(759,27112816739),(770,9445872499601592754263),(771,1010191112170186332089059213378),(774,123615875086324775648419849),(776,120960977666196),(777,139654687866904),(782,572019281996005438),(783,633902378359595187678180262094),(784,508967238012370989),(787,1153061708313116862),(788,108313439240333),(798,508950742921715737),(809,1751936540138848260),(810,47834259308569),(811,1769950938648330244),(812,1787965337157812228),(813,508960090381033489),(814,1751958533056086060),(815,1823994134176776196),(816,1842008532686258180),(817,130300651741276),(820,108097937136992260),(821,3252501),(822,51682885156871),(823,25994340200031293565616132),(824,3252503),(825,8560329651539981877273),(830,3318049),(831,262472305868936625203332784144),(833,3219749),(834,3252517),(837,3252519),(838,3285287),(840,3350823),(841,1769972931565568044),(842,14352044320389790793794),(843,1783483730447679532),(844,14499618272979467206722),(845,1819512527466643500),(846,1842030525603495980),(849,3285297),(850,38387158331941709458644996),(851,27381252195),(852,168797668373251273008837990741442157494278),(853,17046528094),(858,574473998380395573308752715798),(860,3219781),(861,3252549),(862,3318085),(864,3187015),(866,3252551),(867,8523702366),(868,14942340130748496445506),(869,14610298737421724516418),(870,1787978535861379090),(871,140201625510042),(872,1837518131762454546),(873,756685010740740136),(874,26374619235),(875,138554573168781),(876,17114833069),(878,3219805),(880,3318109),(884,3318111),(885,80273342496875),(886,3187055),(887,3285359),(888,1134987379439861884),(889,1143994578694602878),(890,1080944183911415920),(894,80273342496854),(897,1035908187637710950),(898,684627416702812184),(901,1008886589873487968),(902,810728206269186100),(903,62126970707985),(905,7969876235539377528892),(908,9445818463007429755049),(909,1117012568181407864),(914,17614096554156082120614521895129235460),(919,4169428084752130580505),(923,8560307171481238175876),(924,1035926876180766772),(929,16980476129),(934,138003474841748),(936,140203907317905),(939,14647138180723541983236),(940,1153060607324987597),(945,14647106646730057334788),(947,120960775135253),(953,8855473082259450224692),(958,68726724984891),(964,544997684566949905),(969,139103321964720),(975,3837138962656105013265),(977,4169432557562009690129),(979,66496380783476466768281670),(980,8854932610720404930640),(981,508963939007627272),(982,990907379897245849),(984,102266460979345),(986,1116972980930379896),(988,1787965337627713540),(990,69825498669118),(994,4169450606598088532013),(1001,554003234286264358),(1007,104466155225230),(1013,74357719601440902302277839),(1015,544997684701659216),(1017,4501505510174121058354),(1019,14647106643978392584196),(1026,56631157776466),(1027,139105000063164),(1028,69827377741886),(1029,95118830026900),(1031,1148541614803321040),(1032,9445746394416664862917),(1033,468430990793293846),(1034,56631157776406),(1035,468396903785209861),(1036,2576128482901506729126833940480006),(1037,47830903496724),(1038,65894242622850078675615876),(1039,140754468872411),(1040,17593863946257),(1041,8254898198),(1042,1013432525396541492),(1043,51682885394454),(1044,138003475005588),(1045,4161183766),(1046,5192928275057256392261615642787862),(1047,84122774044758),(1048,1148557009912430812),(1049,141303955292256),(1050,12819202210),(1051,140204712886460),(1052,76473081297118850762317849),(1053,1148553160883421371),(1054,10268639272),(1055,977373488384573480),(1056,140202833838296),(1057,141295700902008),(1058,8053391384),(1059,572017632124526614),(1060,140202833264782),(1061,12147032088),(1062,572019281996005463),(1063,102266461036706),(1064,136905774579798),(1065,131956831748201),(1066,10268082216),(1067,262470492037476332793191841836),(1068,123314603042287727034376258),(1069,139102718148756),(1070,137451571470517),(1071,9335052421375286984858),(1072,572019281995948073),(1073,34088417615913),(1074,127558516768877),(1075,69827377725500),(1076,1044959372391325892),(1077,127558517137613),(1078,8855482114753982767310),(1079,628941246813427076643920421000),(1080,9371954905175142088846),(1081,16711491608),(1082,2271904730338006202848682145497134),(1083,468400752277233669),(1084,121502545199184),(1085,13826056326),(1086,13826056359),(1087,139646432870424),(1088,4161183782),(1089,9445881522749001547998),(1090,122058542530583),(1091,72543814246061062355009672),(1092,32039854985043497856811012),(1093,9298240004618700030148),(1094,11207589910),(1095,9298240004618700030085),(1096,4026966052),(1098,1126021967399051474),(1100,999903582089232519),(1101,69827377856604),(1102,62128917299292),(1103,51682885386247),(1104,62128917299232),(1105,137997098647612),(1106,14966907014),(1107,140750240481341),(1108,62128917282848),(1109,140202632241302),(1110,1044959372122824868),(1111,1148555905367113890),(1112,508960088904769544),(1113,508960088904769561),(1114,436871705521209361),(1115,51682885550105),(1116,572010484829044761),(1117,3557081110),(1118,563017029805252677),(1119,277331515939624790701357154348),(1120,89618654298214),(1121,105011884277870),(1122,120958897053836),(1123,468418346409599001),(1124,8855193813450471309344),(1125,4026966036),(1126,66528037576771),(1127,57181517258799),(1128,1153061706366836926),(1129,103915996954786),(1130,140202498285778),(1131,1044959372122628260),(1132,990895282383364229),(1133,92368640614409),(1134,1139538264241578148),(1135,47833453936665),(1136,109407246106649),(1137,9408965512754617868478),(1138,648565628093014025),(1139,17593863831559),(1140,633902378470275652120437309614),(1141,238708374114467845),(1142,118761349423125),(1143,277332120402588641210264829996),(1144,47833453740054),(1145,47833453740057),(1146,127558516768901),(1147,47833453846550),(1149,94295812969522609358311713080224275525216212688715782),(1150,120960977436820),(1151,14765490323),(1152,936845491127328910),(1153,563000534983155732),(1154,53332622385169),(1155,14765719685),(1156,1144006670839177256),(1157,122055858217102),(1158,563017031214342189),(1159,572024230469419055),(1160,1153058409375654104),(1161,127558517104804),(1162,5030592245339742671099959206813721),(1163,391851653038546966),(1164,47831507476500),(1165,31434395815928970195705864),(1166,9445818464106941358256),(1167,495453140528291910),(1168,4058752127208035762198),(1169,508963937195270152),(1170,2150150837085292667578302660231172),(1171,572024230469492830),(1172,136904701427878),(1173,990895283725566097),(1174,468422195371114503),(1175,68723436593172),(1176,140204511772897),(1178,314470321470415540720478142508),(1179,990895283725705364),(1180,62129588469808),(1181,4686017986907825676329),(1182,120960775782547),(1183,495453140528185385),(1184,69827377872990),(1185,1153045214564933848),(1186,1049457474527338644),(1187,9076870067985173766183),(1188,118760410349661),(1189,508963937061052424),(1191,9076843046387409543207),(1192,132506990731460),(1193,1126004373065261234),(1194,120958897053844),(1195,124255820685381),(1196,131948912369735),(1197,563003286044237904),(1198,77380661434360919722803320),(1199,972892981387763865),(1200,572025879736934494),(1201,108308875313160),(1202,1085495069048594558),(1204,9372026932528314458153),(1205,56630687973398),(1206,495453140528324646),(1207,9445818464105330507885),(1208,9445818464105330745520),(1209,4686017992406793510960),(1211,8781650092566125265041),(1212,1116994974048518160),(1213,1148550411634221218),(1214,8855473062466562695209),(1215,792725353370058887),(1216,10939998260),(1217,1108016365787996358),(1218,69827377872958),(1219,8523595835),(1220,9445881518899099295766),(1221,77380661380308377741394082),(1222,77380661375799826956173462),(1223,56826191981866680032894997),(1224,68723436593188),(1225,5838979091),(1226,4160954387),(1227,5570543638),(1228,999903580948406407),(1229,468430992672604201),(1231,1837535725022232626),(1232,140754603065566),(1233,77380661434360918045065336),(1234,47832111587335),(1235,1144034165945630846),(1236,1076490610653593680),(1237,140754602655920),(1238,463924093772226582),(1239,508960090381459488),(1240,62129588469840),(1241,22542136057878),(1242,4685981960860727042128),(1243,16912310332),(1244,3910984495093021786156),(1245,4612172457768168833068),(1246,2150158270771006118243477641134124),(1247,4649056922774018572332),(1248,4685968442364122357799),(1249,8389484636),(1250,68726054076475),(1251,68725651243067),(1252,69827176046639),(1253,140204713017532),(1254,9445876983410548113534),(1255,140203907317936),(1256,33853833920188962826453008),(1257,314470623812366244741155962896),(1258,468430990793490473),(1259,3288719382),(1260,27491079413798),(1261,140204511797470),(1262,68725651152941),(1263,77380661380308928101482672),(1264,141295700902000),(1265,9445881516150925017278),(1266,572024229395554336),(1267,468427692862652424),(1268,468418346275381273),(1269,108312969494662),(1270,22542136057876),(1271,468427692124086289),(1272,572024229194080315),(1273,110016861820450415651160108),(1274,8560329651540653170713),(1275,314470623664994976676175855620),(1276,1144011620587798544),(1277,436896995362414609),(1278,8154397726069541183630),(1279,9335137991963806998615),(1280,1116971880478351369),(1281,119860593524822),(1282,9408947493957323702462),(1283,468430988847120392),(1284,1153054008510218385),(1285,69822545518633),(1286,9445872508948784226466),(1287,122408425186410819356295234),(1288,119688342092277903713206338),(1289,990904630581035153),(1290,7423673909982550660257605573017646),(1291,1080987069898653895),(1292,132503634845858),(1293,14462706768234515324934),(1294,549493036112404503),(1295,68726725247067),(1296,74357498236005667501834374),(1297,468430991934488644),(1298,990900232534524037),(1299,1085481871150817420),(1300,110621361574187586971574311),(1301,1144046262788169902),(1302,103366241173668),(1303,17614360195764927892965315670062546948),(1304,468430992672694351),(1305,127006747828393),(1306,9150566960191495512184),(1307,9408961004756541432034),(1308,756688860172288040),(1309,9335178533710866424028),(1310,1076480171736342663),(1311,1126035161941237938),(1312,855780146803818641),(1313,62129319985231),(1314,56628204609558),(1315,135805256892580),(1316,120960977502356),(1317,468430992404308006),(1318,1085495068713197741),(1319,131952670613609),(1320,114905944997896),(1321,129757943226532),(1322,129757943226564),(1323,136905037242564),(1324,2089213),(1325,136905171460193),(1326,51682885648409),(1327,2150168177918503742550628370685956),(1329,468430991934488584),(1330,47833453633555),(1331,508963937061117969),(1332,1153060608667295932),(1333,563003285842878496),(1334,56630687506451),(1335,123709555359892),(1336,131404458352765),(1337,14647174208971610841094),(1338,1126035162276708530),(1339,1121520017173348568),(1340,17181942010),(1341,6979870728),(1342,8187830325),(1343,8560239617486827618436),(1344,9445881516150320775343),(1345,792729751416569992),(1346,1135039063399170237),(1347,9224385468831423414426),(1348,9445818456959444811921),(1349,77380661420846272550281435),(1350,1126036811544150194),(1351,5839020054),(1352,9445881514501254799550),(1353,999914030134444182),(1354,544974042382540808),(1355,936861434247258248),(1356,17181941996),(1357,1139534415280095428),(1358,1085480221950484616),(1359,1153061708313141438),(1360,1153061706232479919),(1361,4094124070),(1362,140203907670214),(1363,77380144848956864620781744),(1364,1153058409979633880),(1365,140754200355032),(1366,1013428677173084308),(1367,5152341178370962201361577613508743),(1368,1139543212446990500),(1369,76775977105068577468563553),(1370,8744680027829260558468),(1371,98967322140813),(1372,544996034964373574),(1373,51682885287958),(1374,1148517422460141730),(1375,309519165997544756919495245870),(1376,71939646596776409890603142),(1377,170161456337575601869779096912309474443270),(1378,314468809833471633322033012780),(1379,1153058410315186401),(1380,887308094182588581),(1381,9261328502070288220328),(1382,495453140528414807),(1383,4612235519711314026566),(1384,4169428084752600719385),(1385,51683154124822),(1386,981897982155882520),(1387,131956831363177),(1388,51682885484569),(1389,2576128491667288936085707345477676),(1390,77380587633858430155210914),(1391,972861642084851847),(1392,2662693),(1393,563017029805056045),(1394,2150175605558518084890695901233196),(1395,563000534513369133),(1396,131957436235919),(1397,47834259144711),(1398,47830433693704),(1399,14610330271413866733609),(1400,33853944816841031409844268),(1401,5534662808035803062311),(1402,423386199231766547),(1403,140750240579633),(1404,490949539357368390),(1405,5192928265382676990855906528378902),(1406,572025879535558743),(1407,311992929976338370547801489474),(1408,4464607518428148080678),(1409,74357756494929049721045126),(1410,9076843046387410321542),(1411,5838782483),(1412,13503584176538181550119),(1413,1148555359436914863),(1414,3837386685925988671529),(1415,6308945939),(1416,1153054010859307213),(1417,53332421533776),(1418,508963937866604583),(1420,124809335308436),(1421,53332622811168),(1422,1121528263174127640),(1423,252559716987521837668862312452),(1424,163426221028544491710826299398),(1425,508967238012510256),(1426,136905774579814),(1427,1008926177124515936),(1428,262470492037476332790507159556),(1429,495453140527923222),(1431,69825901010991),(1432,130306893258900),(1433,71939646596761015184359593),(1434,32040076413534073967444034),(1435,4686022496006420889679),(1436,69824827506767),(1437,119687567288493311217205314),(1438,47832916992025),(1439,1148555360645005502),(1440,51683154124870),(1441,572025878663061566),(1442,4685981958661636603942),(1443,140203907670182),(1444,1787996129121157170),(1445,32040297801484556246286402),(1446,18777495598732707489532599266479063046),(1447,56629010014249),(1448,572018181947047958),(1449,2150098843603384418182525842767876),(1450,47830433603591),(1451,544992182982221832),(1452,2821381855805134102044765684870913364693499908),(1453,32040076413534074168787010),(1454,279808000370424893023302664236),(1455,56628405936150),(1456,463918593932075033),(1457,9445881521099197178046),(1459,1126035160598937763),(1460,51682885287961),(1461,222657547345936),(1462,468430992404308009),(1463,563000536124137532),(1464,468400752277356569),(1465,887266306565677081),(1466,1652879341253935148),(1467,90713736257586),(1468,131956831232041),(1469,69827377856572),(1470,16980590828),(1471,495453140528324649),(1472,572010485164728400),(1473,572019281593335895),(1474,17614360195764928003663795611616092181),(1475,4575269945379467411500),(1476,123709152591893),(1477,8523726907),(1478,468430988847120409),(1479,68726725247027),(1480,1148555360443678942),(1481,68726725271643),(1482,68726724976693),(1483,20771378196846996932004104412875571244),(1484,57180980633668),(1485,262474118076930293647676858374),(1486,4612235519711716900941),(1487,7181320245),(1488,4612194985665400275021),(1489,941309501288816657),(1490,990904630581239956),(1491,9445872508950931685538),(1492,141304223744096),(1493,47834259308563),(1494,77380660763244850986926105),(1496,77380587593328233538723936),(1497,7423673909982550660257605707481129),(1498,9445818456959444811981),(1499,76473118397796776538341508),(1500,5839142919),(1501,8302030241950336450612),(1502,2150173131189928839054456693186604),(1503,9298172442926566744188),(1504,1035947774888738918),(1505,141304357847136),(1506,47834259169287),(1507,37783470239414393355223084),(1508,1148550411030175906),(1509,981897982156111924),(1510,1148550407473348703),(1511,1085495068713132201),(1512,132506319167657),(1513,69825095983126),(1514,981897982156013608),(1515,1153061708514443439),(1516,563000534983155748),(1517,14905541226988338266156),(1518,9335043388883439091857),(1519,9445872504003532390573),(1520,83566373699608),(1521,1148541065248735328),(1522,138003475005636),(1523,10847144917140509089798),(1524,1117016417612955768),(1525,314468809722737115787770011668),(1526,572024230469156911),(1527,468425493705162760),(1528,490925348289396781),(1529,1139543211977179343),(1530,10884056434532395089986),(1531,1315084628981489668),(1532,468425493705179204),(1533,140754603090127),(1534,628947897750361596845895303334),(1535,508963939007242245),(1536,4021867623168180912174),(1537,33551713361930227492012084),(1538,633901773380113488207689449640),(1539,83573018345609),(1540,1116976830361927800),(1541,74357830281905344559308966),(1542,9150598490336890331256),(1543,4169459613796068098093),(1544,1148554259388268664),(1545,9150233644883486449689),(1546,490949539155984452),(1549,2150175607069896720337864199553028),(1550,810729855536627764),(1551,4685981958661636636759),(1552,1157562008867946598),(1553,810732055700734004),(1554,616568497062355382565319524489),(1555,123709890871443),(1556,18777455063624665444250617059949461508),(1557,1148555360443424943),(1558,98967388880948),(1559,9408956494009484279928),(1560,14631420101),(1561,13745371906055),(1562,140754200355041),(1563,1148549312122773638),(1564,4685981958661636546582),(1565,554003234286264407),(1566,797199263834374224),(1567,4649056922774018555943),(1568,38085074311364760412979222),(1569,2555846079644826292149080385855510),(1570,9445818456959310561485),(1571,1153061707440685272),(1572,120960977109132),(1573,38085775481295445602770983),(1574,89162190343223924555874370),(1575,9445881522747994783951),(1576,9150661540731674001528),(1577,122060489080982),(1578,391850002898657289),(1579,105009199357977),(1580,468427692728418312),(1581,468427692124217361),(1582,140204712648866),(1583,508960088904769553),(1584,122602459422802),(1585,1153024870512427170),(1586,56631157776409),(1587,56630687973401),(1588,139654687866932),(1589,38085074311364760010301479),(1590,136904633532440),(1591,851279296895164548),(1592,837764099563708551),(1593,887271255979073544),(1594,1080943082923106385),(1595,11342733336),(1596,1153061709319610556),(1597,8892407130847169839230),(1598,238718270792957957),(1599,74961518311344329976873080),(1600,810742502202318983),(1601,8707908162161353302184),(1602,132506990731428),(1603,8707854109071898083473),(1604,270245118056177705),(1605,468400752277372935),(1606,7969682573058819367045),(1607,140204444541135),(1608,508933148923691016),(1609,1144040757645729863),(1610,9445746397716005118097),(1611,77380403053827703516528760),(1612,932337493050777734),(1613,906210496653181138927253831743),(1614,2068969202770926079232633208881156),(1615,1144006672785547369),(1616,1153060607929049304),(1617,1035926878462746676),(1618,463918595072925721),(1619,8855473082259047522356),(1620,1080962874736451636),(1621,29139474219027),(1622,423386199231766535),(1623,8302034753247350743185),(1625,16980312211),(1626,990910678431998085),(1627,1044959373129613445),(1628,9187518950046777925657),(1629,178127125389316),(1630,47830903496711),(1631,797199263834374241),(1632,120958896709765),(1633,999912929481638033),(1634,1013423728363749521),(1635,56630687637529),(1636,508963937866588197),(1637,127558852354181),(1638,139099496235048),(1639,116004785676310),(1640,1153045214430617753),(1641,468418896635412488),(1642,9076838540037728886919),(1643,42041865849984028104662701788539068437),(1644,307041169708493862059874246722),(1645,135804451586196),(1646,1153054010859258063),(1647,81915294171144),(1648,47830903496712),(1650,3468379712220525805572),(1651,110621398472192531379150926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539998,get4 s2539998 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539998 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118c2088cdf1229 0x11bc3a580771166 0x18bc0da84df0472 0x22c21183510c0a) (w 0x1812045c48d0b9e 0x22e045848d0792 0xf0c1ad41b58542 0xd465ff86688473)) (q (w 0x1fda1e4c6450e31 0x31ec2d044b981fa 0x146428d87a889bf 0xd1401383228a67) (w 0x1aec59d45df8696 0xd141bc86678bbe 0xfbc5d546df893a 0x9c03c86650cae))) (q (q (w 0xcc40ec83450696 0xa40b6407980fe 0x1c661988bac8ccb 0x1ea606c80d70cc1) (w 0x2bb434c802b18b1 0x2c7c0c6806d0d12 0x11c03f8331065a 0xcc403f86de8fef)) (q (w 0x8a43f984128dbf 0x1cfc22483ed0856 0x17c41388263059a 0x12640aa874100fe) (w 0x29643a5846f1636 0x22c0cb8be1036a 0xfb466c4155836a 0x105424d84991636)))) (q (q (q (w 0x2c82215c6ab0832 0x1ab417781c30556 0x35c14986570422 0xa5c3cd8263167a) (w 0x2d54011842b08de 0x55407d8113022e 0x1fc04581970be2 0x191429e415594b2)) (q (w 0x187229ec7310857 0x1d145a285491382 0x9c4166873f0a7a 0x6d452c874b08de) (w 0x6d4045819717c2 0xb3614b879a836b 0x105410883ed0fed 0x1aac55d8b0f0832))) (q (q (w 0x2964045819715b2 0x94229ec1b501f6 0x2fc05c8645070a 0x93c04e817d03f2) (w 0x1bcc14982e900fa 0x9646608263167a 0xb34170846311fe 0x14f4237876d0e5a)) (q (w 0x5540da80fb029e 0x55652c808b091a 0x1ff20dac1c10e7d 0x35c5ac424f89f6) (w 0x552128c0d501b2 0x191454c415595ae 0x5560aa853d8a6a 0x55414b82a10381))))) (q (q (q (q (w 0x2fcc618408b8116 0x16ec53482df07c6 0x14d451d85bd0bca 0xb6c4ff864308ae) (w 0x27fc29a864314d2 0x2ea42a4893e82ab 0x22c19887770c0a 0x293c04587cf0faa)) (q (w 0x119c42642df82aa 0x2964255878507c7 0x191c3bf8457083a 0x190e3238bac8c3b) (w 0xeec60285290fdd 0x119c56684ad0966 0x190c3c2884d0a92 0xcc4323861d0e66))) (q (q (w 0x145452787790efe 0xb7c22b85cf02aa 0xc7c1f58a9a8c3b 0xeec2338345100a) (w 0x115c20e84b10956 0x293c2e782a90662 0x1d646508bc08c87 0x115c668841d0962)) (q (w 0x173c66b89188d5b 0x29643f386ad036a 0xb7c0aa86430f1e 0xb9416f86470c3a) (w 0x12a20aac2df0c8e 0xfcc46a42df883a 0x190e39c8bac8c3b 0x25ca3f9c99712d5)))) (q (q (q (w 0xfbc57a47f783ce 0x3e419c8920901b 0x9162ba824481f3 0x2964449c2a10e95) (w 0x136a46ac155112f 0x186247cc921051a 0x1cf248ac5491876 0x24ce0aa808b0542)) (q (w 0x552122c6450489 0xcc447c494d8542 0x23544a687450a92 0x259e0aa8933048a) (w 0x259c4a689150e89 0x23540aa8933048a 0x2a9c5d848d589ea 0x14d4322825b0792))) (q (q (w 0x102c1b643c98a22 0x152447c884709a2 0x98c1498a590fb6 0x1f5404580fb167a) (w 0x1e321b6c08b0792 0x13d4045836d052e 0xba43b6824086db 0x22c5d48b3d175a)) (q (w 0x2482120c36d08ae 0x2cf41e4c8150c2a 0xcc4120833101f6 0x90452c82cc8483) (w 0x237a120c15511aa 0xcc4166c0fb0792 0x2b5c46a82410793 0x55446a836d048a)))))) (q (q (q (q (q (w 0xc8403683488483 0x11e457f86e50cae 0x10641f6851b0742 0x76432a807f1242) (w 0x916536833101f6 0x22c3e786470d59 0x4a21b6c2410e7e 0x4240cb85cf04a2)) (q (w 0xa5c52c878f0fce 0x5560aa824106da 0x946270887d09c5 0x22c054862f0c09) (w 0x12fc143436d82aa 0x16f42e2860b08f3 0xa6421184030812 0xdb42e7846305b6))) (q (q (w 0x3ac48c873c8c0b 0xdb43bb860501aa 0x183c44b40eb8116 0xa5c0e080a90212) (w 0x3ae075808b02aa 0x5540458a590151 0x2a606a89188117 0x131a045c2e50115)) (q (w 0x191c04541558652 0x5e40aa408b81d6 0x55611081bc81d7 0x88618582c5136d) (w 0xdb63f483cb0a65 0x52a299c3cb0afd 0x146c58043b38766 0x14d43a146058a3a)))) (q (q (q (w 0x1ab62af89828c17 0x1002372ca250811 0x146c55c487d9862 0x36432c48978a3a) (w 0x24560bf8b5291ab 0x24ce23f844b0951 0x12a24a6c483195d 0x14c24b3c4831526)) (q (w 0x1ee4149497386f6 0x35c06c891512eb 0x1640ca498384c6 0x254a4cbc4e309c2) (w 0x18224cec5b30b72 0x58c2e349c18bca 0x14fc3a149ff82c2 0x289629f8a028e87))) (q (q (w 0x18941d5858d07c1 0x114c30e458d8c56 0x288e2788a228c3b 0x44a51dc52d1641) (w 0x23ca530c1170046 0x2d1a19cc18b0672 0x1002479caa500b2 0x3222534cc3108aa)) (q (w 0x287420a4a938592 0x2afc34b842902b6 0x249c4c3854f0432 0x14b42ec89411012) (w 0x27142068290924f 0x10f40ad869b04d2 0x2b1436586c917da 0x17644938475084e))))) (q (q (q (q (w 0xd6a493c52d06fa 0x11d459a4a1d8886 0x18045e385fa9533 0x2a9e1e785169537) (w 0x131255cc46f1099 0xb440a04ad78a0a 0x8742a38afc95eb 0x17742ed8abe843b)) (q (w 0x2c5e5ae857e9603 0x2cb61f684731009 0x1cda5a2c08b0f15 0x2acc49447378a1e) (w 0x23a2559c1db02be 0x2c12474c5c90c5a 0x2c160b1815f002e 0x2d4e1f684270825))) (q (q (w 0x2d9a5acc37917f1 0x30c41928b658bd2 0x5025b3c529098e 0x5742614ba988b2) (w 0xa3440a4bab82c6 0x2ebe1978344975b 0x14d42634a319462 0x136a5d8c16302ba)) (q (w 0x1da25e3c18b066a 0x6c37e4be1854a 0x26fa5f9c0170022 0xcc449d893f0432) (w 0x1b4c5a78a93161a 0x90427a876b18ee 0x1d8400b80110036 0x1cc45f082630996)))) (q (q (q (w 0x906398898117e6 0x20b617c84851059 0x244e0b1815d1225 0x106249dc4c30a8a) (w 0x323c43d4981865a 0x57c00b8ab31252 0x2acc40a87029567 0x5c008801b0aea)) (q (w 0x5740ea893a961b 0x255c5d9493b82c6 0x1b4c03781bf069a 0x1d5c383893b0a0e) (w 0xccc22286cb0d92 0xfb420c8497065a 0x17c440a84150ebe 0x1d540b1815d0aea))) (q (q (w 0x1ed427d83cb0ec2 0x5c00d8011161a 0x6fc045876a837f 0x4400d8b0d0f6a) (w 0x2acc3b441bf802e 0x2acc3af47578116 0x15d40df80fb0482 0x98c2fb85b092af)) (q (w 0x1c3420783151196 0xd4407382990f4e 0x125c22084450886 0x1dac4ab87b509f6) (w 0x1cc4120875f0eae 0x6fc07d80ff01fa 0x5c008801b0aea 0xb6451641bf8796))))))) (q (q (q (q (q (q (w 0x440df86fc86a3 0x21ea0dfc0170036 0xece23380170766 0x28c4abcc31098d) (w 0x52c2fd801f0a52 0x4400d8491029e 0x119c0b1815d002e 0x1274476881a945b)) (q (w 0x27fc2eb85e9145a 0x15a4294895693ff 0x151c3af89578afe 0xfac1f9862b12d6) (w 0x41c07d89ff0b7a 0x4400d87050846 0x12340b1815d002e 0x24ec27684670796))) (q (q (w 0x173c0df82f90aea 0x15fa4ffc76b17e6 0x13ac1db854716ce 0x57c0ae83b30296) (w 0xece23383cb02c6 0x2ace1b3836116c9 0x58c0ae854712ad 0xfbc0598c1a92af)) (q (w 0xd2c20b806f00ca 0x2acc4ab84eb0656 0x141c36983b301e2 0x27fc08482410ebe) (w 0x57c00b80110036 0xf2c3b0875502c6 0xbe42ba893b09da 0x28b2059cbf3037e)))) (q (q (q (w 0x195408385a70c3a 0x90419886df0212 0x6c05985cd0e06 0xf2c3b080170022) (w 0x15d449d84ed0ed6 0x2ce0df8bf305f2 0x1c0c3698cc70481 0x2cc3b485050a26)) (q (w 0x5c008801b17e6 0x1bf2059c5751276 0x2cc1d9c76d08de 0x6fc00b80110036) (w 0x4400d83b28167 0x23a20dfc1bf002e 0x22c3ab876905f2 0x2cc0df81db0eb6))) (q (q (w 0x116420440b38aea 0x1b4c66386fc837f 0x76e38182410546 0x1d74326841b1556) (w 0x6c00b80110166 0x144e22c84aa8767 0xd4236fc4ed1275 0x32b21a8c15d02c2)) (q (w 0x111c32f83ed08e6 0x1d5e37080d901ae 0x17f236fc5750dbd 0x1d843aa85ff124e) (w 0x22c3b5876d0bb2 0x6c00883b30f6a 0x25341b74927802e 0x1074204838b0c52))))) (q (q (q (q (w 0x50409e8731025e 0x2fac34b80d51306 0x1d843aa81d51416 0x18545ce41d588b2) (w 0xbb406c86a515b6 0xa843828b3d0252 0x1d843aa81d50e9e 0xb24162876d0bb2)) (q (w 0x1c3436f8927058e 0x1ed4045876b06a2 0x4400d80170766 0x25b20eac0b30eba) (w 0x25845ce8adb0422 0x75449dc549087a 0x1b7c49382c9058e 0x1d843aa876d0bb2))) (q (q (w 0x22c3b583510e1a 0x6c00883b30f6a 0x13bc38c41d5802e 0x5c1d987b50482) (w 0x75431d80110036 0x21ea1a8c0b30eba 0x2acc4ab43af875e 0x13ac1d987b509f6)) (q (w 0x173431d8459075e 0x2cc3ae83510ebe 0x75400d80170022 0x6a20b1c15f02c6) (w 0x18ec0b183bb090a 0x2ce059875d03aa 0x58e22a844b06dd 0x17ea059c0b317e5)))) (q (q (q (w 0x116420041d58a56 0x1384113857286a3 0xece282822789ce 0x1b7e44883630c01) (w 0x25223aac5051441 0xc743aa476181aa 0x172c059829d0632 0x249e45987048eab)) (q (w 0xcc4652829f15a9 0x1d54381829d0da6 0xdac1b2835f1406 0x7ec49b429d8166) (w 0x1d5659884c7053f 0xc6c18b841b06a1 0x172c1d949378166 0x15d43798ab90e06))) (q (q (w 0x2c9c5018319063a 0xdac1af8365126e 0x107c18943b38166 0x14143818331124e) (w 0xc742ba85f11116 0x24dc593831b062e 0xd7c15186d31406 0xc4e059836b06ca)) (q (w 0xbec47481dd04dd 0x178c5db85c70a0a 0xecc2e483130de2 0xc742ba829d0546) (w 0xa76059831b062e 0x1dc06082590da5 0x51c078811500ba 0x1bcc233801f05f2)))))) (q (q (q (q (q (w 0x3545c184970cb6 0x10142208131026e 0xf8421183cb0802 0xc6c18b8575164e) (w 0xdac1af83651406 0x4de382829d0166 0xbee31d87190251 0xc4e13f83630bf9)) (q (w 0xd7c1b281291405 0xb1c49d80b306d6 0x1bcc2ec890d0626 0x116420380d505f6) (w 0xc5c18686eb063a 0x22c37884fb0636 0xdac1af83651406 0x1c1414e87b50166))) (q (q (w 0x13ec1e442fb826e 0xd94501829d0f6a 0xc4e059836b06be 0xc4c1b1ca330e05) (w 0xd8a189c0b3062e 0xd8e36980b3062e 0xc4c1b1848d0489 0x13ec36982fb0e1a)) (q (w 0xdac1af83651406 0x1c1414e87b50166 0x2e2448c42fb826e 0xc6c18b813705f6) (w 0xdac1af83651406 0x104a09bc7050166 0x102217dc3ed1726 0x110c593841d01ce)))) (q (q (q (w 0x10741a843138882 0xf2c234849686a3 0xc4c1a88b2706c7 0x22c378831b062e) (w 0xdac1af83651406 0x4dc14e87b50166 0x8cc58a81a08627 0x141c15686d3157e)) (q (w 0x102c18a87030b62 0x1aec0b285df0662 0x11b459d888b098e 0x17ec24b85290a56) (w 0x1bac18e85750bfe 0x1bc427d8317061a 0xd7c1b28a030116 0xa743da80b306d6))) (q (q (w 0x101a189c3cb0626 0xc5c189844101ce 0xc4e09b80b30636 0xc4c593841d0801) (w 0xd7c1b281370636 0x1164059831706d6 0xd7c1b28313164e 0x131a189c0b306d6)) (q (w 0xc74300852916ee 0x1bc418985a9062e 0x280c14e87b50116 0x2cc1b5835f06ca) (w 0x54428b86d286a3 0x83c34986790542 0x17d4164857f0b0a 0x15d41e5849d06a2))))) (q (q (q (q (w 0x4dc08484fb0dd6 0x22c37883130bba 0xd94501829d0f6a 0xd46059836b06be) (w 0x2c9c0dfc41d037d 0xd9418b80e706a2 0x4dc059836b06be 0x27741078a9a86a3)) (q (w 0xece2fa857f0b0a 0x82426381771579 0xecc30085291602 0x2c9c1e5849708da) (w 0xd44386895f083a 0xc5c18686eb063a 0x1bcc09b84fb0636 0x22c37883130bb2))) (q (q (w 0xd94501829d0f6a 0xd46059836b06be 0xc6c1a88441080d 0x1c3421080b3062e) (w 0xd4422085f70f5a 0x1bc409b83130b52 0x280c14e87b50116 0xc5c1b2835f0636)) (q (w 0x105a09bc0b306d6 0x17a451f429d8b4e 0xd46434888a8627 0x140c25b8a4709cd) (w 0x20403d86fc86bf 0x108606b86568793 0x1fc4c98b3d0015 0x17de3198c468b8f)))) (q (q (q (w 0x196e1ea83db134d 0x2c3a3d6c5010695 0x1b22434c007189a 0x111424e48e9865a) (w 0x31a440049278786 0x21446638b24926f 0x141450387e69277 0x24ec3268ac709da)) (q (w 0x1d2c3c2807702ca 0x257e231880292af 0x35c06c89150345 0x2f64573827d058e) (w 0x27fe27f826300ee 0x257a0acc64b02b1 0x11043dd87f513fe 0x59449d81590ffa))) (q (q (w 0x24ee400874b0f0a 0x102414fc29f1591 0x9c43e6891901aa 0x24ee3a587851276) (w 0x1f9a01cc0391969 0x7fc52b895f998e 0x9c401b83ff02f6 0xde3c2874b0f9a)) (q (w 0x27fe06083ad0171 0x141425b8c7b1115 0x11844afc95f14b6 0x1f6c1fe846308a6) (w 0x1e143a587cd12ae 0x101c1f9895e940f 0xa7c3e6874b0f0a 0x14dc260429f8fb6)))))))) (q (q (q (q (q (q (q (w 0x91c168495f8a1e 0x1e8c3968cc10182 0x29fc436802f0066 0x1ff427f81650eda) (w 0x2c644af85d30f0a 0xa7c1ae8325080e 0xdc4ab82710e96 0xcc4458402f940e)) (q (w 0x70414087e70ffa 0x1dc503802f0c82 0x255c3ed893b0f9a 0x1e1413888010e96) (w 0x1062017c801054a 0xb14448403788da 0x2004151802e8503 0x85c3cd402f926e))) (q (q (w 0xa7e077816501aa 0x24de0318043022d 0x4a46ac0d711a9 0x24ee230845313fe) (w 0x239a4abc4551889 0x181c24c48e780c6 0xa4c62588908c0f 0x98c07d87f5167a)) (q (w 0x1682503c08b1006 0x5945034a2d9582 0xbc3e681730f36 0x28ce1638914940f) (w 0x224454980d701b2 0x1e6c1318293042e 0x200c0b287bb0fea 0x28fe3c280fb0116)))) (q (q (q (w 0xfa2523c44b1491 0xcac0be89cd0b0e 0x180414e8293058a 0x254429485fb171e) (w 0xb0a4fcc57513f2 0x234c0f184390606 0x31ec2d985b90846 0x1674273864f0ac2)) (q (w 0xd241dd832b0b46 0xc7c19284bf13d2 0x140c0bb80770212 0x11044fc42c3896e) (w 0x200c2e784230812 0x1f3407d81090116 0xf7c26f44398a06 0x1cb421c864f148e))) (q (q (w 0x10e64a885370a06 0x2643ed82d91751 0x14dc21c80ad116a 0x5dc0bc82c312a2) (w 0x68c11880d502fa 0x1dc5b889190fce 0x173c0b2876d198e 0x327c51f878501f6)) (q (w 0x4b40fb42c38f9a 0xfd43798cd503c6 0x269c3b684070b6e 0x321a21cc459148e) (w 0x105c19582270976 0x115420385b707d6 0x291c32d843906ba 0x12dc0bc817701f6))))) (q (q (q (q (w 0x194416c89cc8873 0xfb45c984148977 0x15f41e28a9b166a 0xc7c4f48349072a) (w 0x5dc25d848d0872 0x9c42e787bb0fea 0x331c3f387a30e5a 0x275c118808b1006)) (q (w 0x1ff45b8823701f6 0x1dc48c80d50586 0x327c0b28785147e 0xb0e01787cd140e) (w 0xe221cc50116e1 0x3104148403988b2 0x12fe16188928977 0x1d43d68af30345))) (q (q (w 0x29c4ff872d079a 0x4bc23086f3134e 0x7ec09c81410256 0x2adc0bd850103e6) (w 0x4e63c281650532 0xc7c3d689511925 0x1cb44b48c5b079a 0x4ac0d386f300f6)) (q (w 0x5ec0ff880b193e 0x1743c2816504e2 0x7cc14c879a83e7 0xb0c3a587db0272) (w 0x4e63e6802f097e 0x19a45838c6b1325 0x98c13c8a93134a 0x8414c879b042e)))) (q (q (q (w 0x1d2c0b287f50272 0x200c25f87850586 0x4e63e6802f0116 0x98c4488a930975) (w 0x1e140b287f501e2 0x1f340458803097e 0x4e4161887f005e 0xb0c43f402f853e)) (q (w 0x5ec0fd8ba88273 0x107401c8271156e 0x12fc017813901ce 0xc8a017c2c30e96) (w 0x1844618403986e6 0x7ce25b8ad68273 0x6fa0fdc4530805 0x2c9426e41bf81ce))) (q (q (w 0x18dc4ef429f896e 0x14dc28885a28587 0xe045e5437387b2 0x10621d4c4350752) (w 0x12fe07d8b69129e 0x137628284b70b96 0x2eea26fc3251559 0x2f2a2bec3d907a6)) (q (w 0x1dba2cec3db07aa 0xcea308c735198e 0xf645e5465b80ca 0x117400447ad87a6) (w 0x1e2c152861090ff 0xd22308c2a30f1e 0x13743c74893866a 0xa8c3b78797198e)))))) (q (q (q (q (q (w 0x13763cb82a50e6a 0x15ac1688cbf0615 0x151c27f8cc70f1e 0x137423382f90c4e) (w 0xa8c3b786350ea6 0x1e5c3c582a50e6a 0x234e168830a89bb 0x18d46638c350f1d)) (q (w 0x1cd4151876f0f16 0x13743c68797054a 0x2456134891489bb 0x1e540ab8cc70f1d) (w 0xa943b7873509ba 0x13763cb878b0546 0x13743cd85d113e9 0xa9439a8cc70f1e))) (q (q (w 0x2aac3cb82a30ede 0xa8c3b78cc70f1e 0x1e2c3cb82a50e6a 0x253e2b08a5a8ba3) (w 0x174c66389f50f1d 0x1e6c20f878b0e6a 0x1dbc3cb85d109ba 0xf745e544dd985a)) (q (w 0x13fc11b85848ba3 0x138c02c81ac846f 0x193461a405989c2 0x13743c68611035b) (w 0x140c48e44dd8f2e 0x9241738a0c8c23 0x30c429b895085cf 0x269e0a7811892d3)))) (q (q (q (w 0x273603680630cb1 0x6c41a583e90e71 0xeac1d380870376 0x3c1dd859d1796) (w 0xe04225805d002a 0x3c61181250806 0x242a007c0e107ea 0x20403d870d1846)) (q (w 0x21ea043c3a9016e 0x328c05bcaa511e6 0x15f43ca41b187c2 0xbc40a441bb89f6) (w 0x2ccc0c8870d0256 0xeac1d383ad07d2 0x2f3c1c083a91796 0x332c25b84fb0f2a))) (q (q (w 0x13b465185010ede 0x6c45c0879a9217 0x11041dd890b06ce 0x1e2c0dd878d0702) (w 0xa443448be68363 0xc404441bb8526 0x27fc275840512fe 0x16f409881350366)) (q (w 0x16340a487b10b76 0x1e6c2e682f91076 0x108c5c183ab075a 0x1e341f08a1707ce) (w 0x11043a9878b08b2 0x1e542e783810752 0x4c61c08bba8063 0x173c0d9caa70edd))))) (q (q (q (q (w 0x332c1b2458d8f2a 0xfa40c8878b001e 0xe9c1d587530a0e 0x4c41ea87170b1a) (w 0x3e01881b10946 0x23409a8c230289 0x2e63d880b88263 0x1e6c2e6883b0262)) (q (w 0x1e3422087531706 0xf9c04383ad0756 0xc41c0800f07c2 0x3e3c587950752) (w 0x173410040318afa 0x1e2c24b846f0f36 0xea422083bb0ea6 0x3e018878d001e))) (q (q (w 0x41c38b80490171 0xc63a98109029e 0x2c1c2d482cb0bfd 0x21540c282950526) (w 0xc439a8c230042 0x1e343c5878703b2 0x344096813501e2 0xeb417c814b0292)) (q (w 0x114c3c68bcb093a 0xea422083bb08b2 0x1e640d8860f0702 0x3e007878f08c6) (w 0x1e6c5c084590f19 0x11041dd878b001e 0x1914173400f89ba 0x21e64d861a8063)))) (q (q (q (w 0xef430b839d0689 0x10419d40b988e2 0x125a068c345069a 0x2502098c471077a) (w 0x219c15585fb1806 0x12aa09ac5d91012 0x13720d8c4af001e 0x3b460e42cb8b9e)) (q (w 0xd9622a8bca85cf 0x22521c0c64f12ad 0x114c62443a988a6 0xf860a78820875b) (w 0x128e1a580390691 0x2440a08a2705a1 0x2f2173c75305ce 0x24417384dd813a))) (q (q (w 0x4f2173c44104be 0xb44462457d85a2 0x187a123c2470f62 0x18e44f1458d8bd2) (w 0x2b7411588828c3f 0x1b2a410c5e30c4a 0x112c1b2483b939a 0x220e115857286cb)) (q (w 0x87a210c0d90841 0x2d320fac2b903ea 0x85a10fc3ed07de 0xae647580d9004a) (w 0xbc63d882f10fbd 0xc5a3efc08b0f6d 0x1bd244ac4c511ea 0x22540bc86f5826e))))))) (q (q (q (q (q (q (w 0x231603b8a94912b 0x623b2c0b30ec9 0x1302189c5690626 0x2ad40f948eb9862) (w 0x141425b8c3111d6 0x112c22a8bd49217 0x278e1558c0092ff 0x8442d385fb0bfe)) (q (w 0x3ec56c8b69082a 0x10401f88f093f3 0xbbc15a80ca807f 0x127434581110d5e) (w 0x844536834117ce 0x2c3c2378b071326 0xa7e282829e8197 0x230215ac5af1771))) (q (q (w 0x171a357c0b309ea 0x206c14a8a61008e 0x2b922e3c0fb11be 0x2c6c24c849b0886) (w 0xa445f3829291e3 0x226c1908c14940f 0x24d434d8b590cbe 0x133c4e243218aaa)) (q (w 0x11cc190840d04d2 0x146c40489930fe6 0x133e0ec833100fe 0x2c3c40283ed0641) (w 0x76426782eb0c2a 0xc8603f851b0662 0x146c36483a50a61 0x226c1bb8af8899f)))) (q (q (q (w 0xfb426747f396b2 0x2b6c37d89410826 0x2502267c69b0d3a 0x285e4048a0d8432) (w 0x230251fc12d0291 0x25943b240b38166 0x25965d887649183 0x332a523c63917f5)) (q (w 0x12145f14a498a0e 0xa7e265829e94ff 0xea2356c5030d59 0x19145d343a987e6) (w 0x2a6e2788c1e952b 0x23ba4f1c51913c5 0x1d944c648ef8a36 0x2ab627b893e931b))) (q (q (w 0x2e3201bc32d006d 0x13c461c4ab389f2 0x2b2606b8caa956b 0xeca0dcc4ff0371) (w 0x65c55343b39362 0x145e27f8516954f 0x2a2e31b85e91515 0x2b5e162852916f5)) (q (w 0x1bd2161c97b0585 0x2d2c2d84add8026 0x7bc448451f8a3e 0x226a572c2c916f6) (w 0x1a5436d8abf088e 0x2be659a889a95e7 0x2c362ed84270bfd 0xa424ecc9d90341))))) (q (q (q (q (w 0x1ab2156c2ad0556 0x12dc4af8019067a 0x106c2fb46ad8b96 0x38c49e45f788b2) (w 0x12ac23f8bc0927b 0x18fc20d845d0012 0x1d643e0808b0fc6 0x22c3f1841b0c7e)) (q (w 0x117431f84b10f82 0x1f0404587e30836 0x148e1cd85228c7f 0xe5e1cc83971281) (w 0xab40f8852b1379 0x1e0a1ccc5ff0bf6 0x86426d49bd8116 0x121c62944db8422))) (q (q (w 0x250e23f8942964f 0x295a599c2a30f05 0x15ac4574b4b871a 0x1d2466387ca96cb) (w 0x2aaa5b3cb33054a 0x2d9c3f2848d1066 0x4bc54348338836 0x2d9e2698846950f)) (q (w 0x8ac43d805710e1 0x8ae15f83b1044a 0x28825bbc2a50e91 0x121c3124b8990f6) (w 0x14c1174b8d8bd2 0x14e281819307d2 0x277a01fc03d007d 0x109c22449df8c72)))) (q (q (q (w 0x265e2818996971f 0x1836089860d0231 0x2e9e23784430269 0x1e9a5d4c46f142d) (w 0x334c1a54bb181ce 0x1bfc3808699139a 0xbec5944bb78ab2 0x279e19689e69773)) (q (w 0xa425ddc4cb0e71 0xc9c20448f791ee 0x92e12b824a864f 0x126a12bcc610959) (w 0x32f43304bcf877a 0x226c4f185fe97b3 0x14044634be18bb2 0x1cd40738140918f))) (q (q (w 0x3960728c8c97c7 0x111424b83770bf5 0x10e6118843897e7 0x19640c1806502dd) (w 0x18025fcc7870d0a 0x8da5fdc5fb0766 0xcc42ad4bff8a5a 0x1b2435d87070bbe)) (q (w 0x300623684691676 0x1df43838a291545 0x1cd2383c8570d92 0x1c1c19688b31762) (w 0x300424b84410886 0x1e442c2857f041e 0x1c1e1e58bff0f0e 0xfc0378b0f0135)))))) (q (q (q (q (q (w 0xcb44f3846d0bbe 0x2adc6378be28137 0xc7c01584c715da 0x1bc39c87ab096e) (w 0x1aec5fc85df0042 0x125c22084430d96 0xf2c04d8791161e 0xa523bec7870ede)) (q (w 0x8cc0bf8b230432 0xc5420889c5157e 0x2cec35d85df0816 0x14a404d877d08d2) (w 0x1dbc3c387910e0e 0x14ac5fd47078796 0x1c1e1e58707088a 0x1e3c39c85471559))) (q (q (w 0x291c17c80b70c4e 0x1e2c165879708ce 0x2a9439c477d8c72 0x291c05b47398656) (w 0x16ac4cd878f1453 0x1e543be87390826 0x1e2c3cd876f0e0e 0x148c43a47078f1a)) (q (w 0x1df65ff8ac48e73 0x26a551c3cb0a9e 0x2a8c5b68875077a 0x2bf45d3880917e6) (w 0x17643c5846f1752 0x1e343c387910e0e 0x2d143cb409b8ede 0x140404d47078596)))) (q (q (q (w 0x1e5c3b787070f32 0x27d439a409b8596 0x17461eb85d08e0f 0x2afc56287c516f5) (w 0xbac17683a517e6 0x32a41e58809174e 0x11bc3c387910f2a 0x1f1616587970bb2)) (q (w 0x1c1a525cbad1495 0x65c3c7850b10aa 0x20243e28a4b0136 0x1e2c2378b450f32) (w 0x1f1616587970f1a 0x328c383819710a9 0x1e343c587c509da 0x1c1e04d82cb0f2e))) (q (q (w 0x26023e2c2a10135 0x11b43e2873501f6 0x8f42c14aa38f1a 0xbbc4fc81c3092a) (w 0x298427784d3029e 0x1a3c359866117ce 0x1a54364835b0d3e 0x11c2d383ed17e6)) (q (w 0x2c3c20c84150422 0x1e1c3c88abb15b2 0x2a8c383809b032e 0x1e643c6873501f6) (w 0x1a561658797168a 0x8442bf8b010b61 0x299427784d309a2 0xfbc0038b0704d6))))) (q (q (q (q (w 0x2984347803f0016 0x1b242e381170226 0x1e442228491091e 0x2a8c04d81970f0e) (w 0x2d143cc873501f6 0x1a5423482cb0f2e 0x13bc503469f8f1a 0x180435883b30d1a)) (q (w 0xa4c1088b0105de 0x169c2ee882315d6 0x1e1c3c883990b52 0x2a8c383809b032e) (w 0x2d143cc873501f6 0x1a5423482cb0f2e 0x1e341e5869f0f1a 0x19840658a648767))) (q (q (w 0x3ec08b803f14c2 0x65c3c387910472 0x1cd45358aa30136 0x1e5c5a287990f1a) (w 0x124c4fc40cb8596 0x1e3439a87910196 0xb2c3cb8b450f32 0x32c5e684968197)) (q (w 0x1c1c3cd809b0ea6 0x32e1d987950f1a 0x291c2e882e71795 0x1cd43c6814f0e2e) (w 0x8e6383879b0c3a 0x2c4348bbb14c9 0x45c0898a61007e 0x1e5406584450472)))) (q (q (q (w 0x1e4439a80fb0766 0x1e6404d81970f0e 0x1e341658797168a 0xfbc4b588688137) (w 0xd1a065c4b90cc2 0x4199803f0646 0x1e2c3e2809a8473 0x96c28589de8137)) (q (w 0xb2c654879685cf 0x16a620e809a8767 0xb2c3cb8ca30c85 0xb9c15445d18f1e) (w 0x193c2e88a8b0f5a 0x1e2c16581090136 0xfb439c42e78f36 0x250440a8a1706e2))) (q (q (w 0x119c41284150832 0x2d1407d8799095a 0x15d43c387910f16 0x1e5c173809b0c9e) (w 0x35420346438596 0xc7c1f9878b15da 0x1eb438b8073069a 0x26c32183bb07be)) (q (w 0x96c1b988248c87 0x26c32785010ede 0x1a3632182cb0f2e 0x1cc57680d51891) (w 0xf7c3d687170132 0x1e2c5248bd1095a 0xdcc65184b70d1a 0x190c280876f04b6))))))))) (q (q (q (q (q (q (q (q (w 0x26c32782cb0f2e 0x1a3607b8c328c87 0x1176321845d0135 0x96c2cf8a710615) (w 0xb1444d82a90a52 0x11743cc85d90bfe 0xb9c084809b0c9e 0xb2c321800f0882)) (q (w 0x6c41c0882485cf 0x1cd404d864f0b52 0x210404d42e785ce 0x1164407445d801e) (w 0x6a222ec45d0136 0x117404d84a5093e 0x127e3cd809b054e 0xd6c11d8691140d))) (q (q (w 0x16745ce85830e2e 0x189431385e90a8e 0xba4199832d07da 0x2b6420c8827082a) (w 0xeec04d87870f22 0x3ec17387951312 0x2e740f28bbc894b 0x17ac2a3856b03c6)) (q (w 0x1d4c17486250c4e 0x26c24687870f22 0x190e2e682e70f2a 0x161458481e916e9) (w 0x9a455f85fd0afe 0x190c14a8291162a 0x26241dd87870f22 0x132c2e684a501f6)))) (q (q (q (w 0x129c25087950ba2 0x1cd41738ca9093e 0x1e6422e809b083a 0x1e2c1658797168a) (w 0x1b464e46438f36 0xd2c4eb85af007e 0x2ac20b8a65118e 0x1dba348c0fb065a)) (q (w 0xc7c2608aa70a0e 0x14a438b8a67096e 0x190c2128b930b3a 0x132c2e684a50d22) (w 0xeec25384a10ba2 0x107439a8ca9093e 0x1e2c5a2879908ba 0x26c16587970f0e))) (q (q (w 0x11763cd82e70f2a 0x1e6224fc3670b19 0xb2c3cb84a1968a 0xece17383b2894b) (w 0x1cd42d480e709bd 0x2bcc1f6841501f6 0x119c412898706e2 0x154424687870f22)) (q (w 0x1e543c5809b0a9e 0x163622e84a505ce 0x1c5c04e83030295 0x6c4150876f154e) (w 0x26c17387950596 0xd941818cc48b53 0x1c3407083f50806 0x6ca070c09b01ca))))) (q (q (q (q (w 0x16a407087170542 0xb9c3ca82cb0362 0x326427540e18136 0x3c1b285b70772) (w 0xa841948409080a 0x384611810501d2 0x12dc04d858d0a8e 0x246406a8a6e801f)) (q (w 0xfa42db85070ede 0x12dc04d854709d6 0x2d445b440e18f16 0x3ec070817d0363) (w 0x11743c5800f0e6a 0x38607d81b0801f 0x101c2ce89771861 0x35438b84590752))) (q (q (w 0x141c3b78919154e 0x13ac1f485b30b6e 0x107439a80e102fa 0x26c2a384b7001e) (w 0x1e5422e858d0f16 0x1e5c65482cb05ce 0x2be2007c2e70596 0x2b6c11484750a5a)) (q (w 0xbb44a081b18f16 0xecc4c28b9d05d6 0x12343c38791001e 0x176417387950136) (w 0x6c2007c45d094a 0x26c24687870f22 0xbac2ec8b9d0363 0x329c4a0898505da)))) (q (q (q (w 0x117417387730f2a 0x129400782cb0f2e 0x1034134851e801f 0x11cc3f988f715e6) (w 0x12343c387910f16 0x132c007832b0136 0x1e542a785510bb2 0x6ce22e880905ce)) (q (w 0x1fcc5798b410f15 0x26c24687870f22 0x153c2a8800f0656 0xbac173879508ba) (w 0x32a422e81b30c2a 0x26e17382cb0f2e 0xb9c3ca81b11281 0x2e7417582ed08ba))) (q (q (w 0x11742ec809b130a 0x12841d982e70f2a 0x1e2a04dc2cb0f2e 0x13542d2861911f2) (w 0x1e3c3b9800f0656 0x1e5c173809b194e 0x2762007c45d0596 0xa64007409b82fe)) (q (w 0x23cc452861e8363 0x12dc4cb41b3954a 0x2d5a165c5cd0aba 0xb9e118825f11ca) (w 0x22f216dc2db001d 0x1d6c168436586f2 0x11f42408a028767 0x128632c81b888bb)))))) (q (q (q (q (q (w 0x129625b85031499 0xb5e16b82530615 0x13562e685e90c49 0x178413482eb056d) (w 0xad615a89a48b1b 0x2a0a2cec89f19c9 0x23f22d4c2d1048e 0x290416845d188a6)) (q (w 0xbd416841338266 0x94c41a8a3e8bd3 0x115419342538f62 0x9ae1358914864f) (w 0x3a321c4d31171 0x162c64146918536 0x1a5623382008b17 0x206410b810d0345))) (q (q (w 0x2d7c17580f301ee 0x2a1a34fc1851102 0x2fcc562470788fe 0x1c362ec8ae51012) (w 0x15540c488cf0435 0x1ee2109c2ed0426 0x24bc177421b8572 0x1b2418886b301b2)) (q (w 0x169c1f6833717e6 0x2cf420a880d0832 0x98c07d82930312 0xc4616389c68313) (w 0xa44156821105a9 0xa467245558526 0x99e13385968d67 0xb245bd81ef04fd)))) (q (q (q (w 0x286416889548b2f 0x22c3e042498492 0x1cd604587be8e2f 0x7cc26183250a89) (w 0x1ce60bd8505096e 0x28ac2b983b71201 0x80c102475383a6 0x2aaa101c80b0986)) (q (w 0xa6c0e042058c82 0x15e02b814a8edf 0x872392c0d90e49 0x2d2a10ec505096e) (w 0x12dc65b888f0652 0x35c59047738a0a 0x20cc3ec478784f6 0x11f623e84d48f17))) (q (q (w 0x1e3666088ff026d 0x1e3e06c80d717b1 0x18323c8c90f10ad 0x110c1de835b0f1e) (w 0x183624c849b1636 0x1e123c7c3b507d1 0xa5c00747958546 0x39403d831a852f)) (q (w 0x11a45694797824a 0xa7c4d484c28f33 0x13fc01784b70a0a 0x1ff40d687db0796) (w 0x119c25f47958f2a 0x78c2f682c1087e 0x31ec28485cb129e 0xa7c26183250a72))))) (q (q (q (q (w 0x1d2c3ed83f7096e 0x192c1528ac71222 0x1db42e587950a12 0x192c554443f805e) (w 0x10fe21f87cc897f 0x288400a829b04dd 0x10dc54682a30b96 0x15140e981d7057e)) (q (w 0x141414f84c30c06 0xe1c1fc802f096e 0x161c26142bf887e 0x142401784b7053e) (w 0xafc21f83fd1552 0x7cc21f83fd1556 0x3fc336429f805e 0xe1e1d28ac4857f))) (q (q (w 0x1cea1fcc90d172d 0x195c50d4437854a 0x14262948a52887f 0x19c0f1815509c5) (w 0x14e6152873c82ab 0x16625b858b00b1 0x14e42a2c64d158d 0x2a4229cc5cb0a0a)) (q (w 0xb2451945878ad2 0x17b613c858b80fe 0x2ff41da83b71131 0x18d418181d30ae6) (w 0x1dcc55587391606 0x70425b850514b6 0x21cc2e584bf0536 0x14e225fc539054a)))) (q (q (q (w 0xd84485421d843a 0x75c13786038626 0x323c14d87390caf 0x542f8821d053e) (w 0x14e452d8b03001a 0x172c28284b710e6 0x7342be421d8aea 0x15841fe83ff07ee)) (q (w 0x1d1414d81570e6e 0x343b78749043a 0x12dc2828a5b1606 0xa9439888730b96) (w 0xa9439d84bf0a72 0x7ee1f981fa839b 0x28da10ec8ad03e5 0x126a25fc5cb1606))) (q (q (w 0x4c40e449b971e 0x157c61886ac8a73 0x17141fd84788afb 0x11e600c8adc87f7) (w 0x113e22d8c27089e 0x87222dc01d08f1 0x138a10ec505096e 0x14e223cc4e70456)) (q (w 0x10d422d45398032 0x178c31684e50c12 0xa4c174814c886b 0x6520a6c2631102) (w 0x15b449481ab1902 0x280c2a084e58762 0x114422f8a5703e6 0x106c3df8a5b07fa))))))) (q (q (q (q (q (q (w 0x42434882711072 0x9c42724451839a 0x29245c4445f8d22 0xc4a272c4b7001a) (w 0x208421a853f0576 0x172c0f185731062 0xc4e28284b717be 0x178e1f985e514e9)) (q (w 0x9bc2f18a2511d5 0x143400a831303ba 0x117c272817b0356 0x20e43ad85cb17be) (w 0x734084869104e2 0x296c3208505096e 0x20e420d87bf0a76 0x734084869104e2))) (q (q (w 0xb040a641ab88a2 0x15b449481e302fa 0x172c1da83b1076e 0x106c3df8a5b0eb6) (w 0x42434882711072 0x12dc28288dd039a 0x5360d581f307ee 0x9bc32082d30c11)) (q (w 0x9c42e58b89002a 0xb0628284b70d22 0x77415d84350ae5 0x19c612815483bb) (w 0x34c42f82c103ba 0x53450185e50bc6 0x8740f988dd07ee 0x296c29d84510356)))) (q (q (q (w 0x12dc282841b0f7e 0x9c441c85cb0eb6 0x8140e681090d22 0x34e17880be80cf) (w 0x53613185ed0525 0x20aa0aac8b30ff5 0x242c50141ab8f72 0xbe45818b8d001a)) (q (w 0x172c64786350546 0x141425b869104e2 0x7760d687bf14b6 0x7ce0e689b30ee9) (w 0x151c1da88c30295 0x1f2c0ee829f0bb2 0x1440f980f100ce 0x296c28282a31606))) (q (q (w 0x172c25b81ad0f7e 0xffc2e8857c80a3 0x15cc0ac873703e7 0x9c40c982d100a2) (w 0x340ee875b0d22 0x296c28282a31606 0x172c25b81ad0f7e 0x1cdc16881f280a3)) (q (w 0x11e40acc1590ac2 0xa8c581800d00a2 0x1a4413885cb03ba 0x296c28284b70eb6) (w 0x562028c1ad0f7e 0x343ad869104e2 0x296c28282a31606 0x172c25b81ad0f7e))))) (q (q (q (q (w 0x1ce4129875282b3 0x2740ac822b155e 0x7741518b03001a 0x7342e5814f0e3a) (w 0x1d6c033869104e2 0x1efc52d8505096e 0x180a028c051035a 0x74c4948bfd0762)) (q (w 0x3439c81d704de 0x54348827100ce 0x172c25b85051606 0x296c0acc88d001b) (w 0x3ec34882630546 0x74e0e680510aea 0x44a0ebc1ad0eed 0xec50386890842))) (q (q (w 0x132c149817d0a1a 0x3ec348826300fe 0x75c25b81cd00a2 0x260c48c41d383a6) (w 0xa4c0bf807f0d2e 0x74a0eec26301f6 0x73402880fb1366 0x16141bd832283a7)) (q (w 0x8ec1e784ff0e1e 0x2e8436541f382a6 0x7cc1e589e70ab6 0x17bc35b89c507da) (w 0x197c32986790dfe 0x269417584210cb2 0x1dc131807f167a 0x246406c80d709fe)))) (q (q (q (w 0x98c54981dd0392 0x14cc0d687d08393 0x13fc0e485190a36 0x1a4402881cd0996) (w 0x15406941ad83a6 0x34026809d10da 0xa8c25f8c8f0e2a 0x141452d89f5053e)) (q (w 0x6b43b285cb096e 0x53c028848d0aea 0x75a006c1cd03a6 0x360d6800d0546) (w 0x195a026c4471385 0x13945c48739002a 0x65c0ac4015991e 0x15d407d869104c6))) (q (q (w 0x1e2c52d8051039a 0x345998067001a 0x32e4028400d80ce 0x2fc42fe4055839a) (w 0x2a4c0ee40d38592 0x260c34b415984c6 0x98c03f8a931196 0x16460588d2835b)) (q (w 0xa4c174817d096e 0x9c432582a3167a 0x73407d869104c6 0x14602885cb160a) (w 0x343ea85cb0a89 0x141414f805500a2 0x12dc00a8a5a80a3 0x141403382710b96)))))) (q (q (q (q (q (w 0x55c02882a30d22 0x55c028401580a2 0x1f543198ac680ab 0x172c282801500aa) (w 0x24f2006c051001a 0x21343ba401588b2 0xb64007405188ce 0x1d3c34a841880ab)) (q (w 0x343bc83310b92 0x173c422877501f6 0xcc445c873280b3 0x343bc8775054a) (w 0x1ddc02c80678f0a 0xe0466e8bd480b3 0x192c20d81579286 0x25fc43e405980b2))) (q (q (w 0x121402887848393 0x343bc841b0a26 0x14632680590efe 0x1443bb8ab90ee9) (w 0x1643bf800d0ef2 0x177a0e9cccd039b 0x119c4d041d78a56 0xa6c1fc800e83bb)) (q (w 0x111417c8b3f0bae 0x152c0ee84970886 0x1dec2bf85470a9a 0xf2c0e687850c6a) (w 0x1ddc42981d30f06 0x1de402c877f00a2 0x23aa0eec771001a 0x2cfc2e984890b76)))) (q (q (q (w 0x18d417c8b8d0c4e 0x14a40e687850b92 0x31943ba41f383ba 0x343bc841f0e66) (w 0xa6c2e98aca840b 0x81423389ab13b6 0x7cc2a38b230462 0x3442981dd0a52)) (q (w 0x1443bb80590efe 0x7360e687850c6a 0x1dda0eec2d910b9 0x7ce02c80511192) (w 0x3ec4d683391651 0x9ec01480d70eea 0x1de43bd877104f2 0x2c5a102c263001a))) (q (q (w 0x1dc42fc82c9058e 0x1114221800d0ef2 0x110c27682050796 0x1443bb81f3088a) (w 0x173c42280590efe 0x3c2e486350baa 0x131a02cc1cd0536 0x100448385c102f6)) (q (w 0x28405e838306fe 0x91c18582dd05a2 0x301c05f41f38122 0x28c468814b04a6) (w 0x24f40f98bd50912 0xa6c15286350e9e 0x73630e82f9039a 0x23440a4825313f9))))) (q (q (q (q (w 0x11845ea84890146 0x1c5417c861d039a 0x18d44228059029e 0x1443bb85cf0e9e) (w 0x144033877680b3 0x74c3c1405180b2 0x97c54b405180a2 0xe643a8877e80b3)) (q (w 0x171c0a784910e2a 0x1dec3b882990e66 0xb64411846908da 0x29643c1882b001e) (w 0xe6430f877e80cf 0xa4c59582630ef2 0x7c44df82110432 0x1dec3b885ff0bf6))) (q (q (w 0x15ea0e6c78505f2 0x2b9c0b641d393ae 0x215410b868704c6 0xd2c01386690cbe) (w 0x3f42088733068a 0x7ce3b880fb01fe 0x18042c289dd137d 0x19c0e981cd1602)) (q (w 0x1dfc52783cb03e6 0x29643c1877b0ee2 0x119c3c280510f02 0x19e3ba846908da) (w 0x254c0e6ca19139d 0x2f5c2d985b905a2 0x119c03386390402 0x19e3c282f90e9e)))) (q (q (q (w 0xb44300856512dd 0x18e43a8825f058a 0xf2c1e6877f0e2a 0x1d3c03384970776) (w 0x19e3c28a590f06 0x232c13c81090d65 0xb6400782a904c6 0x39c39941f3858a)) (q (w 0x1c541248905040b 0x1d3c0f98751139e 0x22020f9c051057e 0x2d741078b9b137e) (w 0xb1c164857f0b0a 0xa64007852f0bf2 0xcb45fa421d8212 0x2b4420c8827140e))) (q (q (w 0xf2c10e873301f6 0xafc0f9877f149e 0x1e043bd8771161e 0x110c220877500a2) (w 0x29643c18067088a 0xfc06541f38f0a 0xfe07d8a61022e 0x2f5210ec6bb0471)) (q (w 0x29c16881e3174a 0x28e40a588ab014a 0x87406580210da6 0xfc39980e701be) (w 0x123c2488b3b06b6 0x18740f9846708da 0x19c2208443088a 0x29643c1877505f2)))))))) (q (q (q (q (q (q (w 0x1e143a7877b0ee2 0x19e2448cc2807f 0x452052c5bd0809 0xaa2065c06d01b2) (w 0x113a0f9c30b05b2 0x18ec257884111a2 0x7ca10ec2f9090a 0x151c41f8a4f187a)) (q (w 0x121431d82f90c4e 0xfc3bb8575043a 0x87602887810f0a 0x121410e83bb0351) (w 0x1e1401f87770c76 0x12b41988a50843b 0x291c30f897f0ef2 0x1e1431d848505f2))) (q (q (w 0x1ddc3ba821d0efe 0xfc41f873311b6 0xb2c11181b28457 0xb0a0d9c3a3168e) (w 0x6cc11583df0a06 0x1d3c3c2821d0efe 0x1443c0803f0eee 0x8ac38c87788457)) (q (w 0x20fc3ba87330366 0x1ddc31d80510f02 0x8743bf8785007e 0xfc3bb863b02ae) (w 0xfe10e877f0f0a 0x2620d9c84b001d 0xd842e883ad05ba 0x11d41768af2843b)))) (q (q (q (w 0x25044c28b8b173a 0x50a115c5d90452 0x1bfc0434239825e 0x9be1de848f0d32) (w 0x18c1a08a651771 0x3bc007429980da 0xa6e536883a81df 0x102214fc46d179d)) (q (w 0x273215dc461064a 0x18c42b142c194da 0x2443a78af48587 0x4fc0fa81428597) (w 0x2f4024824b025a 0x38c369809d0176 0x1d3c51382cb01da 0x3a419340bb8122))) (q (q (w 0x299411f40ed883a 0x160a09fc7f30832 0x1e1a0a1c5511392 0x176448682c704ca) (w 0x8fe04587f083eb 0x92e19884f50599 0x215c57983cb17fd 0xd941e2834c8597)) (q (w 0x147c0648416859b 0xd0c32c84db043e 0x50c0dc8b9d0682 0x14040e5855117da) (w 0x1bc03283a50bb2 0xb7c3e8421f80fe 0x1aac1b683bb08ce 0x15d428087411362))))) (q (q (q (q (w 0x1a9c13342d380ee 0x152411b89b90d3a 0xb2c32c8b9d078a 0x226c22082d30372) (w 0x183c10f8abf16f6 0x1941d285d90a02 0x2d220dcc07f00de 0x1a6c34b865f0192)) (q (w 0x285c20a834117fe 0xfb42398413109a 0x1942ec81b906b2 0x3a032c07f00de) (w 0xb3c00740c985c6 0x87e143800e8373 0x3a11bc283001d 0x9b40074283850a))) (q (q (w 0x5ce0b9800e84db 0x3a0bbc177001d 0x9c4154417982f2 0x5ee138817a850b) (w 0x3a143c98f001d 0x9c427441f783ee 0xb2e172800e8553 0x20e2167cabd001d)) (q (w 0x9c40da42d384e2 0x3ae075800e836b 0x3a0e0c2710381 0xb5c0074271912a) (w 0xb66252800e85af 0x3a16fc3fb001d 0x148c1a5400f83ba 0x1ee408a41dd872e)))) (q (q (q (w 0x25ec17387c085c7 0x15d42e78aa685cb 0x251c1a542e789f6 0x1ba423b4313834a) (w 0xb1c501869b084a 0x2c440d48ac307a6 0x202410a84670742 0x1f2c0f285d9130a)) (q (w 0x1f3407b860b106a 0xbe44ca882b051e 0x1d6c3e1848d05d2 0x98c3e3864f0f3a) (w 0x6a6150873b052e 0x261440485531585 0x12145e441e58bb2 0x3dc58f81e50f9a))) (q (q (w 0x1d6c3e1882b051e 0x224401482630f3a 0x82416288cb01ae 0xa5c17087cb0766) (w 0x6a418582a10e76 0x1f1c3ba825b0c9e 0x2a041b9845c83cb 0x1f02147c25b0c9e)) (q (w 0xbac2948a2f190a 0xa3c3e68ae516f6 0x35c1d9820903ca 0x232c3e581650052) (w 0xc2c16282e11122 0x193c3ce87c30352 0xa5c13187c704b6 0x6a63ba82a10e76)))))) (q (q (q (q (w 0x7960cb85cf0509 0xa3e08481a98352 0xc9e229846108b5 0xce62ba8487093d) (w 0x30c41b9cb19098d 0x2a842ba83270672 0x9ec13c80d502ca 0x18d400682c50766)) (q (w 0x1a4413187cd10a2 0x1f3431a82f90616 0x26ac118833e8673 0x1dd40c287cd0c6a) (w 0xe6600687c10546 0x2c640b285d30989 0x232c13c80d50812 0x2a141c6838904c6))) (q (q (w 0x15d41cc82c505c2 0x1e8c38e43898d22 0x3cc07b881903f2 0x220414982e905d6) (w 0x98c3ce875b0f86 0x13cc17088370f9a 0x1a4432082a90f8e 0x1f041518775030a)) (q (w 0x2062154c463001a 0x2474501438d85d6 0x1f345c682c30aca 0xc2c34b83b305d6) (w 0x2a4c3e182e9041a 0x1f2c32582a30eea 0x8c434882630552 0x1e740b487b9169e)))) (q (w 0xa8c3ba800d0f82 0x2acc3e3850f0d22 0x343e082a30eea 0x1f0427c8185034a) (w 0xa8c3ba8077001a 0x587 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17614035677211269466238532514847277060),(3,1324114371378741267),(4,1153045214430691535),(5,2435204416456364179460),(6,2040039),(7,16778747956),(9,119860593524869),(10,15101264019),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(23,17047003262),(24,139104395600034),(27,53332153065494),(28,178126320082948),(31,11275321384),(38,12839496884085584511052),(40,16711483432),(41,72846562322396472862433415),(42,1548340),(43,999908531435061383),(44,1085481873164083336),(48,391835709717291015),(50,314474553374970567414339936265),(51,1148531717184864401),(53,238713322386694149),(60,31435871731116693440888848),(63,67),(67,110621398517234025747955790),(69,16979533911),(77,468401852191678500),(82,138003206406292),(84,81919455076377),(85,508963938873499696),(89,10939777126),(91,140203907670222),(92,4686022491057880162372),(93,72845898136035273689145384),(100,12684992564),(101,29138736037893),(104,98531291680774055686422596),(105,563017027187785773),(110,468430992672219143),(111,122060555886739),(112,572018181410177049),(114,972861642219069573),(117,129757539770420),(118,123708816695429),(119,1220660),(122,15089828501747556081668),(124,4058752127208035393543),(148,3763527633344072458260),(152,69825498677327),(153,7010614017409712005261),(154,4686036002956072681524),(155,80273342496881),(156,990910679103348884),(159,1416267478904535568893308359296495644053651460),(161,4686022496006152257583),(166,309517048311104395588531273732),(170,76171181631376703397109785),(171,9445818456959041732648),(172,37782842964545845110054937),(173,26643054691),(177,123709890871459),(182,1315075283132653572),(183,88255421988844984502124548),(185,11342749748),(187,11611185204),(188,11074052148),(189,774711505958502453),(196,20937876497287303204485386083500466201),(198,10847144907794660253702),(202,95668787273862),(212,8301719446840628920373),(213,14647012066189207871492),(214,309517048569435383161589932057),(215,32038674249289998237212676),(216,1253428),(217,3489988632),(218,9334737104521325355032),(220,12685107252),(221,14462706748440755486726),(223,15101100185),(224,1139537709519003701),(227,1135039063399309484),(228,68010121106632010500472872),(230,1148550408748613794),(232,1806001728584532012),(233,4169432579004298551318),(234,563017031214661709),(235,97927603583770078795661382),(236,57181517570055),(237,9187514466241648574596),(238,572025879132758024),(239,4685972948712528855103),(240,468430992672546863),(241,102266259734690),(242,83571004317737),(245,4021858607171692167176),(249,9445849962912295485592),(250,2576175538828173128982547298197510),(251,120956615032884),(252,77380587498733948458254481),(253,14698610836),(256,1148553161084747938),(257,1044959369974988948),(258,92368976281624),(265,572014334193319983),(267,3557064724),(269,14647012061239996260375),(270,120406456533124),(271,846774597487591476),(272,1153060055824072811),(274,1108012517094187151),(275,628947897750361596845895565510),(276,69826371084375),(277,2576175538829796654158257530265666),(282,980482667179396270340092207128),(283,12684795956),(284,120409275154574),(287,68177841971287),(288,10939588632),(290,4649047937567345532953),(291,990889235673391244),(292,1085488468354941076),(293,572023680042459161),(295,1144046255204147305),(296,9076870068535266394318),(297,999896434928132238),(299,77379554481075710623146066),(304,12819259414),(307,549493036447866899),(309,32038969419713175794016260),(310,12550823988),(311,172883715394664809134959159140970698211394),(312,72544109484030537740894260),(320,12684009508),(321,11074183220),(322,136350717378613),(323,56825564333195514358210581),(327,8301579830302633009177),(331,1384500),(332,20771378196846090348328870580936974345),(333,2150190460839210879395576554921993),(334,67625804152854),(335,53332153065504),(339,140202833838288),(340,139104931725337),(342,4094124054),(344,53881573187643),(345,3837206520499544596488),(346,5838807047),(348,29139205824517),(349,14497194132),(350,123705327009928),(351,6308945927),(352,14647178713120188342281),(353,9187586495794112569367),(357,17181941812),(358,4612235519711314026504),(359,1148513574035144756),(360,12685000866),(361,9335092916379678318617),(362,4575269945379467411493),(363,1153025969822507060),(364,132506654711860),(365,16980090932),(367,1067469123385524276),(369,14647012045846028025860),(370,631422264347052773365369872409),(371,66528037117969),(376,797226204553945230),(377,140200551743650),(379,508960090515251217),(381,563009333156831302),(384,572024229798355023),(390,80273342496835),(391,1010193228048634083570570797104),(392,68725651234869),(393,4990062091780815244786372289306632),(394,445905846972022855),(395,887298196832829572),(396,896305396087570564),(397,950348591616016516),(398,124804368744580),(400,38388006958739643840520236),(401,178125984538628),(403,16107937998),(412,9187541494984896028758),(413,12027736550504854511622),(415,508933148923707417),(424,9298240004618700071108),(429,15053020595190753755202),(431,8892371083906732310692),(433,508960090381574231),(434,68727664648261),(436,141302009331852),(437,986377388634980484),(438,131948576833633),(439,119860593524899),(441,1062970471493173396),(448,132506252411085),(451,2576145826152495665359322417193004),(452,9187545971095860068377),(454,2576128482901691196567571035996166),(459,69827377635407),(463,38387453479846891496267846),(466,69826572378191),(468,16779034843),(470,14698053772),(471,1153045214430552198),(473,12685000790),(480,4169432579004164341805),(484,689131017068421206),(488,4169450606599229276177),(496,53327991848977),(497,1004372543476129879),(499,131956429430928),(500,1071984270166769830),(504,1751949738842415122),(508,170161456479584663999728471862468642512942),(528,14499438108649850052614),(533,16980517026),(534,32040076413527476763377691),(535,1801492083522560018),(536,108099036849946628),(537,572007736318550042),(539,16710811672),(540,797203657249816601),(542,572025879736934462),(543,252565762797351157964002607108),(548,37480611536681379444654146),(557,131956026753228),(562,9445881522749135642744),(572,628947897750361596845895712934),(573,311992929939422362203222278210),(574,9445881510652964200638),(589,2515281263461018213571061480964128),(592,172882219891435472146736214172273341415428),(593,1459223458570371076),(602,26106183779),(604,1787976885251268612),(605,4649056921673768730646),(615,172884213794315995133209796394834230362156),(618,9445881510652762874046),(621,468430990793498671),(622,936845489248239751),(623,123709555318932),(626,1108013067185799301),(644,127558852313197),(649,140752589668568),(651,74962256009929254590816273),(655,302088200514816231442559287346),(656,441403896880578610),(657,69827377619015),(658,1765480327390117934),(659,508963937195270151),(663,270245116311126022),(664,1639371844329504812),(668,981900731069595794),(670,2072817),(682,4575269945378930466838),(683,13503521126143398363182),(684,13503584177088541343790),(691,4575269946479180365861),(696,1080995317645164718),(697,1144046262788145326),(699,995365344221339735),(700,2150158270771006118243477641109550),(707,9445881510652964102334),(709,309517048606306346713332465668),(710,69823015378970),(715,572025875709927444),(718,3468379726514378416132),(724,8117418661831949516936),(726,77380661294670157846200361),(744,14698381460),(751,1459223459242016838),(756,12819341474),(759,27112816739),(763,17114800353),(770,544994385696464934),(771,8275485590898055752009130818682912),(773,16980517089),(774,20771337609746078179342376382230691865),(776,9445818464106874249392),(777,139654687866904),(782,2089179),(783,1148550411634589886),(784,508967238012370989),(787,1153061708313116862),(788,108313439240333),(798,508950742921715737),(799,139103657795686),(801,38387490413872933589278745),(809,1751936540138848260),(810,47834259308569),(812,1787965337157812228),(813,98531217821735768159494153),(814,1751958533056086060),(815,1823994134176776196),(816,1842008532686258180),(817,130300651741276),(818,1315075283132653589),(819,2150192938835204822921503102779458),(820,108097937136992260),(821,3252501),(823,25994340200031293565616132),(824,3252503),(825,8560329651539981877273),(830,3318049),(831,262472305868936625203332784144),(833,3219749),(834,3252517),(837,3252519),(838,1677885447),(840,2039860),(841,1769972931565568044),(843,1783483730447679532),(844,14499618272979467206722),(845,1819512527466643500),(846,1842030525603495980),(847,314468810350093051878153986073),(849,3285297),(850,38387158331941709458644996),(851,27381252195),(852,168797668373251273008837990741442157494278),(855,89618654371945),(858,574473998380395573308752715798),(860,3219781),(861,3252549),(862,3318085),(864,3187015),(866,3252551),(867,8523702366),(868,14942340130748496445506),(869,14610298737421724516418),(870,1787978535861379090),(871,140201625510042),(872,1837518131762454546),(874,26374619235),(875,138554573168781),(876,17114833069),(878,3219805),(879,8338811095569333190709),(880,3318109),(882,990910677894987909),(885,80273342496875),(886,3187055),(887,3285359),(888,1134987379439861884),(889,1143994578694602878),(890,131951194325124),(894,80273342496854),(897,1035908187637710950),(898,684627416702812184),(899,137454054760658),(901,1008886589873487968),(902,2576175536713696800435846708215861),(903,62126970707985),(905,7969876235539377528892),(907,139103656943718),(908,9445881440825787473945),(909,1117012568181407864),(914,2150158270771006118239077379776518),(919,4169428084752130580505),(922,139103254290528),(929,16980385997),(934,138003474841748),(936,140203907317905),(938,1017934475219542164),(939,67294743390343628106073905321132367893),(940,1153060607324987597),(944,118760409899029),(945,14647106646730057334788),(946,1966243),(947,120960775135253),(958,172884213875445634454658452788479907061801),(963,163426221028544491710826356742),(964,544997684566949905),(966,990895281846403185),(967,8560329704324594188454),(968,172883715414947216320500868356935667630124),(969,139103321964720),(971,534853873785703163543575216273),(972,53332421566486),(975,3837138962656105013265),(977,4169432557562009690129),(979,66496380783476466768281670),(980,15089733919008555704326),(981,508963939007627272),(984,102266460979345),(986,1116972980930379896),(988,1787965337627713540),(990,69825498669118),(1001,554003234286264358),(1007,68177841807427),(1013,74357719601440902302277839),(1015,544997684701659216),(1017,572025879132741702),(1019,38387859393796452441759781),(1026,56631157776466),(1027,139105000063164),(1028,69827377741886),(1032,9445746394416664862917),(1033,468430990793293846),(1034,56631157776406),(1035,468396903785209861),(1037,47830903496724),(1039,140754468872411),(1044,138003475005588),(1045,4161183766),(1046,633902377436618397519471755286),(1047,84122774044758),(1049,138555177050236),(1050,12819202210),(1054,10268639272),(1057,141295700902008),(1058,8053391384),(1059,572017632124526614),(1060,140202833264782),(1062,572019281996005463),(1063,102266461036706),(1064,136905774579798),(1067,262470492037476332793191841836),(1068,123314603042287727034376258),(1069,139102718148756),(1072,572019281995948073),(1073,34088417615913),(1074,127558516768877),(1075,69827377725500),(1077,127558517137613),(1079,628941246813427076643920421000),(1080,9371954905175142088846),(1082,2271904730338006202848682145497134),(1083,468400752277233669),(1084,121502545199184),(1085,13826056326),(1087,1153060607929024719),(1088,4161183782),(1089,1144046262788145343),(1090,122058542530583),(1091,72543814246061062355009672),(1092,32039854985043497856811012),(1093,9298240004618700030148),(1096,4026966052),(1097,468430990658830343),(1099,66527634972742),(1101,69827377856604),(1102,62128917299292),(1103,51682885386247),(1104,62128917299232),(1105,137997098647612),(1107,140750240481341),(1108,62128917282848),(1109,140202632241302),(1111,1148555905367113890),(1112,508960088904769544),(1113,508960088904769561),(1114,436871705521209361),(1115,51682885550105),(1116,572010484829044761),(1117,3557081110),(1119,277331515939624790701357154348),(1120,127558852305022),(1122,544974042382540825),(1123,544979540074897433),(1125,4026966036),(1126,66528037576771),(1127,57181517258799),(1128,1153061706366836926),(1129,1153025970024071330),(1130,14647012061239526465542),(1131,1044959372122628260),(1132,990895282383364229),(1133,92368640614409),(1135,47833453936665),(1136,109407246106649),(1137,9408965512754617868478),(1139,2147688455),(1140,122407650351096630683951170),(1141,1062977070576648398),(1142,118761349423125),(1143,33854018585804027250196524),(1144,2535563673064706714421764238442528),(1145,140203907670151),(1146,127558516768901),(1147,47833453936662),(1148,4058752127208035762239),(1149,94295812969522609358311713080224275525216212688715782),(1151,14765490323),(1153,563000534983155732),(1155,14765719685),(1156,1144006670839177256),(1158,563017031214342189),(1161,15570935971),(1163,391851653038546966),(1164,47831507476500),(1165,31434395815928970195705864),(1166,9445818464106941358256),(1167,495453140528291910),(1168,4058752127208035762198),(1169,508963937195270152),(1170,2150150837085292667578302660231172),(1171,68725986926624),(1173,990895283725566097),(1174,468422195371114503),(1175,68723436593172),(1176,140204511772897),(1177,123709756735696),(1178,314470321470415540720478142508),(1179,21442624430087),(1180,62129588469808),(1181,8154253593838028390533),(1183,495453140528185385),(1184,69827377872990),(1185,140752589643992),(1186,1049457474527338644),(1187,9076870067985173766183),(1188,118760410349661),(1189,508963937061052424),(1190,1013430876934627473),(1192,132506990731460),(1195,1153054010859258061),(1196,131948912369735),(1197,563003286044237904),(1198,77380661434360919722803320),(1199,1121528813534683332),(1200,572025879736934494),(1201,108308875313160),(1202,16980148387),(1203,8302025743848468627606),(1204,1085494518420717773),(1205,56630687973398),(1206,495453140528324646),(1208,9445818464105330745520),(1209,1639371844329447468),(1210,14647012059591131471876),(1212,1116994974048518160),(1213,1148550411634221218),(1214,8855473062466562695209),(1215,1013431426019033128),(1216,51682885623830),(1217,8052379075887457743594241323638805),(1218,69827377872958),(1219,8523595835),(1221,77380661380308377741394082),(1222,9445881515600564813974),(1224,68723436593188),(1225,5838979091),(1226,4160954387),(1228,999903580948406407),(1229,468430992672604201),(1230,135802438254779),(1231,1837535725022232626),(1233,77380661434360918045065336),(1234,47832111587335),(1235,436862909092601864),(1237,140754602655920),(1239,508960090381459488),(1240,62129588469840),(1242,4685981960860727042128),(1243,16912310332),(1244,3910984495093021786156),(1245,4612172457768168833068),(1246,756672915240050728),(1247,4649056922774018572332),(1248,1153060607593504956),(1249,8389484636),(1250,68726054076475),(1252,69827176046639),(1253,140204713017532),(1254,1787965337627672585),(1255,140203907317936),(1256,33853833920188962826453008),(1257,314470623812366244741155962896),(1258,468430990793490473),(1261,140204511797470),(1264,141295700902000),(1265,490926998093725742),(1266,572024229395554336),(1267,468427693399597064),(1268,468418346275381273),(1269,108312969494662),(1270,22542136057876),(1271,468427692124086289),(1272,572024229194080315),(1273,110016861820450415651160108),(1274,8560329651540653170713),(1275,314470623664994976676175855620),(1277,436896995362414609),(1279,932341889620869256),(1280,1116971880478351369),(1281,119860593524822),(1282,9408947493957323702462),(1283,10847144909993683369990),(1284,1153054008510218385),(1285,69822545518633),(1286,572025878461538351),(1287,122408425186410819356295234),(1288,119688342092277903713206338),(1289,990904630581035153),(1290,7423673909982550660257605573017646),(1291,69827377741871),(1292,132503634845858),(1294,1010196854899879905402200621122),(1295,68726725247067),(1297,508963388580823108),(1300,17114734823),(1301,1144046262788169902),(1302,5192893617573409778599405383106694),(1303,17614360195764927892965315670062546948),(1304,468430992672677956),(1306,9150566960191495512184),(1309,20771479616315401206964439781539463174),(1310,1076480171736342663),(1313,62129319985231),(1314,56628204609558),(1315,17114734799),(1317,468430992404308031),(1319,131952670613609),(1320,114905944997896),(1322,129757943226564),(1324,2089213),(1326,51682885648409),(1327,2150168177918503742550628370685956),(1329,468430991934488584),(1331,508963937061117969),(1332,8302016736649415344333),(1334,56630687506451),(1337,14647174208971610841094),(1339,1121520017173348568),(1340,17181942010),(1341,6979870728),(1342,8187830325),(1343,140202699489376),(1348,9445818456959444811921),(1349,1148550411634614491),(1351,5839020054),(1353,562979093835259945),(1354,1139543211641258146),(1356,2576128491969815615468933743214658),(1357,572019281996038231),(1358,1085480221950484616),(1359,1153061708313141438),(1362,140203907670214),(1363,9150665986599893147665),(1366,544996034964144169),(1368,1139543212446990500),(1369,56627600588825),(1370,572019281995948054),(1372,572019281996030039),(1373,51682885287958),(1375,309519165997544756919495245870),(1376,71939646596776409890603142),(1377,170161456337575601869779096912309474443270),(1378,314468809833471633322033012780),(1380,29139474259987),(1382,495453140528414807),(1383,4612235519711314026566),(1384,4169428084752600719385),(1385,51683154124822),(1386,981897982155882520),(1387,130304812507261),(1388,51682885484569),(1389,2576128491667288936085707345477676),(1391,972861642084851847),(1392,2662693),(1393,563017029805056045),(1394,69827377405997),(1395,563000534513369133),(1396,131957436235919),(1398,47830433693704),(1399,14610330271413866733609),(1400,33853944816841031409844268),(1401,172884213875445636268416117091897860112430),(1403,140750240579633),(1404,2576175537318491760643687322320962),(1405,5192928265382676990855906528378902),(1406,572025879535558743),(1407,311992929976338370547801489474),(1408,37783470270965980770877486),(1411,5838782483),(1413,1148555359436914863),(1414,68725852823612),(1415,6308945939),(1416,1153054010859307213),(1417,53332421533776),(1419,18777536198221792417160497933645725740),(1420,124809335308436),(1422,1121528263174127640),(1423,252559716987521837668862312452),(1425,508967238012510256),(1426,136905774579814),(1427,140202430939286),(1430,69825901322327),(1431,69825901010991),(1432,130306893258900),(1434,32040076413534073967444034),(1435,4686022496006420889679),(1436,69824827506767),(1437,119687567288493311217205314),(1438,47832916992025),(1441,572025878663061566),(1443,140203907670182),(1446,18777495598732707489532599266479063046),(1447,56629010014249),(1449,51133398310982),(1450,47830433603591),(1451,544992182982221832),(1452,57180846399558),(1453,32040076413534074168787010),(1454,279808000370424893023302664236),(1455,56628405936150),(1456,463918593932075033),(1457,9445881521099197178046),(1458,9408970012505484394658),(1459,38387195225429858958237718),(1460,51682885287961),(1461,222657547345936),(1462,468430992404308009),(1463,563000536124137532),(1464,468400752277356569),(1465,887266306565677081),(1467,138555176222744),(1468,131956831232041),(1469,69827377856572),(1470,16980590828),(1471,495453140528324649),(1472,572010485164728400),(1473,572019281593335895),(1474,17614360195764928003663795611616092181),(1475,4575269945379467411500),(1477,8523726907),(1478,1153061708849963198),(1480,1148555360443678942),(1481,68726725271643),(1482,68726724976693),(1484,57180980633668),(1485,262474118076930293647676858374),(1486,4612235519711716900941),(1487,7181320245),(1489,941309501288816657),(1492,572025878663061551),(1493,15839592611),(1495,468430991464718404),(1497,7423673909982550660257605707481129),(1498,9445818456959444811981),(1499,1405099412452998472800808536914027672087240722),(1502,2150173131189928839054456693186604),(1503,9298172442926566744188),(1504,1035947774888738918),(1505,141304357847136),(1506,47834259169287),(1507,60480119693319),(1513,69825095983126),(1514,981897982156013608),(1515,1153061708514443439),(1517,14905541226988338266156),(1518,9335043388883439091857),(1520,4686035995257410584622),(1522,138003475005636),(1523,10847144917140509089798),(1524,1117016417612955768),(1525,314468809722737115787770011668),(1526,572024230469156911),(1527,468425493705162760),(1529,563017030140936269),(1531,1315084628981489668),(1535,563012081197359145),(1540,1116976830361927800),(1542,9150598490336890331256),(1543,4169459613796068098093),(1544,1148554259388268664),(1545,9150233644883486449689),(1549,2150175607069896720337864199553028),(1552,1157562008867946598),(1556,18777455063624665444250617059949461508),(1557,1148555360443424943),(1559,9408956494009484279928),(1560,14631420101),(1563,1148549312122773638),(1564,4685981958661636546582),(1567,4649056922774018555943),(1568,38085074311364760412979222),(1569,2555846079644826292149080385855510),(1575,9445881522747994783951),(1576,9150661540731674001528),(1578,391850002898657289),(1579,105009199357977),(1582,140204712648866),(1583,508960088904769553),(1585,1153024870512427170),(1587,56630687973401),(1590,136904633532440),(1592,837764099563708551),(1593,887271255979073544),(1594,1080943082923106385),(1595,11342733336),(1596,1153061709319610556),(1597,8892407130847169839230),(1598,238718270792957957),(1599,74961518311344329976873080),(1602,132506990731428),(1605,468400752277372935),(1608,508933148923691016),(1610,9445746397716005118097),(1611,77380403053827703516528760),(1618,463918595072925721),(1625,16980312211),(1629,178127125389316),(1632,120958896709765),(1634,1013423728363749521),(1635,56630687637529),(1636,508963937866588197),(1639,116004785676310),(1640,1153045214430617753),(1642,9076838540037728886919),(1645,135804451586196),(1648,47830903496712),(1650,3468379712220525805572),(1651,110621398472192531379150926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539998 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbac13e80d9145d 0x98c4408a0b071a 0xe6607b80f3030a 0x1e743e182c310a2) (w 0x1dd400687c11526 0x98c15487cb0546 0x1f040c282930d22 0xa8c3ba8263001a)) (q (w 0x8c448d42c38d22 0xe6408583890672 0x1e743e188810526 0xaa43e58a93030a) (w 0xb0c279869104c6 0x1dd403b800d0f82 0x2bbc19f43398546 0x9f4163816912ea))) (q (q (w 0x1e743e183391196 0x98c00687c1030a 0xa8c3ba82a90f96 0x31f2154c2c30d22) (w 0x27242bc42c381b2 0x2cdc2c08b930556 0x2e744a0898516f6 0x6e410f42ab8bb2)) (q (w 0x1ad420c41b984da 0x19cc30a826d9576 0x2bf4115433981f6 0xe6656289848713) (w 0xe8e32c867b02a5 0x1f1a0b3c16703d5 0x7ae28085cf154e 0x14c21d8c2a9086d)))) (q (q (q (w 0x283c47843b586fa 0xfee1d887c8876f 0x107e10a82191101 0xbbe0e886b105dd) (w 0x13f4119841f0b05 0x70c1da8b94886b 0x121c3088a02876b 0x1d6c30f897b0aba)) (q (w 0x10de52382f90c72 0x151c5018a5112e1 0x1142d6893f090e 0x205c062866f007a) (w 0x1e7416283051196 0x22ec52381090c72 0x10dc3e084f7030a 0xa843ba83fb0362))) (q (q (w 0x8c403a8b56807b 0xf43a889cf0e3a 0x1dd41fd84370f82 0xc2a01ec7c70542) (w 0x1f1c31c82f90766 0xc163e3825b0aca 0x247446884871405 0xbe428886270b42)) (q (w 0x1f1c31c825b060a 0x173c17c81f2860b 0x1d6c17241f38c72 0xc1439d81f30eea) (w 0xf61fd803d0f8e 0x7ce1fa83f30a71 0x211c29184d310e9 0x110c5b488b90d8e))))) (q (q (q (q (w 0x2d0c44d82ed088a 0xb9607d846f00fe 0x2da445c8b670d49 0xc1606c846f01f6) (w 0x26aa1d9c5b51409 0x269c00f4437858a 0xbcc311444f8e0a 0x1146077840885e7)) (q (w 0x152c19b891f0825 0x11bc423445d88da 0x55e327815688bf 0x2e6a243c4591299) (w 0x22ec486882b05d6 0x17c15e81b101e2 0xc7c511894b00ba 0x17e1e785d9037e))) (q (q (w 0x3ec53387670229 0x50c02f873311b6 0x24327877f079e 0x26f43bd803f0bb2) (w 0x116424387150eea 0x293c327800880bf 0x100a02fc05f08b2 0xaf6204837f03e6)) (q (w 0x38430a8993163d 0x4fc198822b0d4a 0x3ec08a806d00c6 0xe9424687710ef6) (w 0x55c527877f0286 0x1dd44de803f0bb2 0xaf410280d50776 0x102209fc05f12fe)))) (q (q (q (w 0x4e602f897f0272 0x12a4399846714b9 0xd840e483eb01ce 0x4fc3ba805f12fe) (w 0x24cc22d41398272 0x4fc0ab805f0272 0xf1414c811680bf 0x19f43c4858502a6)) (q (w 0x2e6c34781e90a5a 0x8ac2a880e1031a 0x3ec156824b074a 0x92416c8c6281c3) (w 0xa14327845901de 0x1dec070877f0273 0x12342e787710e9e 0x92c3bc89bd058a))) (q (q (w 0x1074399803f0eea 0x4e452740e180be 0x92c3bc85cf0e9e 0x1074399803f0eea) (w 0x7c457c413980be 0x237c2398475158a 0x38419982bf0fe6 0x12343b8877b0272)) (q (w 0x26f402f841d0e66 0x386162803f0eea 0x4e643a83ed14b9 0x4e407d8ad315e5) (w 0x1dc44de803f1282 0x4fe198832d0ef6 0x4fc0a1cb0d1669 0x2dec2ec85ff06fa)))))) (q (q (q (q (q (w 0x1074399803f01c2 0x1dec3b8848d137a 0x4fe3ba805f065a 0x285a0abc2eb007d) (w 0x1234196877b0286 0x2dec2ec85ff06fa 0x1dd44de803f01c2 0x4fe0ab813f0ee2)) (q (w 0x12343b8877b1531 0xdf445b8143807e 0x2d4c20e873316f6 0x176407085ff027e) (w 0x1dd44de805f007e 0x2024586814280bf 0x2dec2ff837d00be 0x26f401f85d901c2))) (q (q (w 0x2f9c5b4405f8eea 0x2e0c22186cb0d16 0x2fcc40487710ef6 0x17c3bb846f0bb2) (w 0xcc41998139137a 0x2ea457e87710ef6 0x148c23785d917e6 0x22e402f8777137a)) (q (w 0x1982070c05f0eee 0x5dc10f40418082 0x386070803e827f 0xf7405d41438366) (w 0x183c01f40bb88c2 0x1dec1d2870c807f 0x26f43bb89090ee2 0x13d452541578f0a)))) (q (q (q (w 0xca410e418d90ea 0x2ce41f584071862 0x110c0ab818d0726 0x2b41e68b810882) (w 0x39c0a187710ef6 0x2ea457e80e10e66 0x1e142ec8bf31012 0x26f402f87771212)) (q (w 0xeb407881328393 0xcb45ea84190ba2 0x1ccc073874f0726 0xabc47740e181c2) (w 0x10cc4028ae30bfe 0x3840c683ed0886 0x1dc43bd877f0176 0x2fcc5d48afd0286))) (q (q (w 0x1ddc40482e90bb2 0x55a05dc9bd00be 0x26f405d8b830886 0x1ddc48487850286) (w 0xfc0e4871500be 0x17e0b28508807f 0x19745078a0d0f79 0x4c437b86f9117e)) (q (w 0x186205dc5f90a62 0xfc3ba40e1883e 0x4c62308a12807f 0x50e23182e11981) (w 0xfe01f80510f01 0x1fba028caf70b09 0x82c3e941578796 0x61c4dc418d9392))))) (q (q (q (q (w 0x61e07b82ad052a 0x10e44080431055 0x21fa0e4c5011915 0x120c64a42058c8e) (w 0x1524275863e8417 0x186451583a702fa 0xba417a84ad1102 0xa1442787930906)) (q (w 0x1d6c14787cd0aea 0x106c22b8cd10116 0x16ec2d98a59040a 0x191c53c85e70bae) (w 0x10ac55a87f88457 0x200407d82d30fc6 0x296411587690f92 0x106c323845719a2))) (q (q (w 0x20543e44205840a 0x191c20d80088457 0x22c39d428f88ae 0x3344102828f0e8e) (w 0xfa102c64708ae 0x331c01f428f8542 0x345e042998546 0x11344e042a18e36)) (q (w 0x191c170874308b6 0xfa102c60b040a 0xaf628082af852e 0xb2a1bfc3ab0fd5) (w 0x216a102c2050c8e 0xfbc4b542cb8b7a 0x38617680e08867 0xd9e1b3836107c9)))) (q (q (q (w 0x11360cb85cf0a2d 0xe5c2a98475073d 0x115e47685fe873f 0xd341a280230081) (w 0x3cc07b86528083 0xbb45728bda890f 0x138c61b84e6891f 0x5ce0b9803e893f)) (q (w 0x129629482e11395 0x317425283cb00a1 0xb843df862f0eb6 0x14601e84fd040a) (w 0x238c31584891405 0x12fe120875e894b 0x2662269c3cb18e9 0x1f8a274c7b51812))) (q (q (w 0x69c0c284ed14aa 0xe5c3d3419f833e 0xa8c01f41a788ea 0x13ae27c8b6c8547) (w 0x115c46544f388de 0xa8653482a088af 0xefc01c840f1699 0x162c21a86b71176)) (q (w 0x26940b489250ca6 0xb1c1f683ef04c6 0xb3447483488073 0x19a434d806f0056) (w 0xb1c01c82170136 0x169c1f783ed0a5e 0x2a4c4d2850100fe 0x176c364403984c6))))))) (q (q (q (q (q (q (w 0x1a9c19683c50b62 0xac0c28349069a 0x2eca27bc06f102e 0x176c2fa86c9078a) (w 0x25ac1cd899f0bb2 0x196425c8b0f082e 0x1a6c34e870909ee 0x26c44889910d2e)) (q (w 0x2a4c4d28501042e 0x2c0450a44f784c6 0x1c240cc85b10bb2 0x1a5c34e8b0702b6) (w 0x14160b48263124a 0x339429584270629 0x2e544e288cb0bfe 0x98c4d282c70bba))) (q (q (w 0x8cc1a081a48a13 0x1424282843502fe 0x2a4c280807f0662 0x14260b4803904c6) (w 0x2dec5ca827717d5 0x2a9464287db0a52 0x1fc19583310f9e 0x1f3a286c1650fa2)) (q (w 0x1f6c30f86390b5a 0x66c44082e9071a 0x3f432986b70946 0x1434209841708ce) (w 0x14043e8807f02d2 0x12e2209c263134a 0x1fc0c28a45102e 0x25ec1d385a08a2f)))) (q (q (q (w 0x18e4552855d016e 0xbec22345338a06 0x1f6c3f984cf1136 0xbee3e8869d0dc6) (w 0x133e3ae897b139d 0xcb4043840b133d 0x133c3ed82fb0bb2 0x1a5c38485170f9e)) (q (w 0x22444c8869d058a 0x1f4403f82170136 0x98c54985010aea 0xe3429987da85f7) (w 0x128c3e7819b1102 0x194c28686b71336 0x5a420985ab07de 0x1f4403f89a505f6))) (q (q (w 0xbee28082630eba 0x245a205c75d0a65 0x1384271832b02fa 0x14ac4da441381f6) (w 0x10c60148430899f 0x13ec3f144e18086 0xcb40d344e389e2 0x226c1148b5a834f)) (q (w 0x140c05985290672 0xd241ca875f190a 0x343da850113d2 0x1bd466380770ebe) (w 0xc7c01f830d0dd6 0x1bf4246831713d6 0x58c24084ae8453 0x193c18b82a707fa))))) (q (q (q (q (w 0x14440de43398dea 0x424114808504b6 0xf7c1b78a8b097e 0x57c4f5833907a6) (w 0x1bc437a8325062e 0xcc41a34339840a 0x2b0425f870300e6 0xc7c18e8bab0b12)) (q (w 0xeec37e831702be 0xdbe37a83df003e 0x12fc38183311189 0x144428187b5007e) (w 0x1bd41b783958a1e 0xdbe37e8317063e 0xc5c18f83950de9 0x81411486f0872b))) (q (q (w 0x123c5b581168453 0x151c07d80ad130a 0x6f42d0805d010a 0x424114825b052e) (w 0xc5c0af89eb0dd6 0xe5437a864f091a 0x21637e82050de2 0x12bc408878f02c5)) (q (w 0x1cc425f841d0962 0xc5c0af8395010a 0x1bcc37a864f0dfa 0x215a042c36f0672) (w 0x17407083470a46 0x96c5ca82c9037a 0x110c5bd826f057a 0x140401f889b088a)))) (q (q (q (w 0xc34375813709ea 0x214385815f063e 0x27ac55886f10bb2 0x2eac29486f5063a) (w 0xa8a0b1c4ed062e 0x34381822989f2 0x58e18b81630ed2 0x1da214bc3170d5e)) (q (w 0x58c05982970452 0x340ed4163862e 0x31c02041db862e 0x9bc139835b0a3e) (w 0x226c5bd84450886 0x32142ec80b90a52 0x90425f81b10166 0xb9437e40c78e62))) (q (q (w 0x140c64288c10a52 0xc5c4f581370dea 0x1982114c0850e16 0x35c06c89cd1126) (w 0xb141ad86cb043e 0x226c5bd84450886 0x9ce06a85d90602 0xa5e37a82c50ea1)) (q (w 0x273424a80dd022d 0xd6c36580410cc2 0x180451884450886 0x36414b85fd0b4a) (w 0x1db44f7801f01ae 0x8a4381852904e6 0x58c37a8137018e 0x27ac0b080850e16)))))) (q (q (q (q (q (w 0xc5c375830d063e 0x37602a821e8083 0xc5c06a81610082 0x27ac06e404193d6) (w 0x27ca0b0c31702c2 0xd6c22185db15c6 0x35c06c86610df6 0xcbc19a83c302c2)) (q (w 0x144401f88c513d2 0x8a438180411756 0x4dc37a80d5018e 0x27ac18f830d0dd6) (w 0x76c3da80850e16 0xfa020c163062e 0x2eac1bb851113d2 0x1bcc44d85290176))) (q (q (w 0x240c1648297058e 0xc3437581370dea 0x58c18b89ef003e 0x2ee042870b063e) (w 0x31e4f4849513d9 0x17408c84950699 0xfc288825d037a 0x27ac37a80bb018e)) (q (w 0xc5c4f7801f02be 0x214385831f02c6 0x2ec07781608177 0x2ea4362865a8177) (w 0x215c365834d068a 0x2e54222844304de 0x165c05c85291136 0x2cc642803f0bb2)))) (q (q (q (w 0x90425f8c770362 0x1bd402080bb0e62 0xc7c18686eb026e 0x1c2c18b816313d6) (w 0x14f43b54041810a 0x10618b86f50082 0x1bd421586f112ca 0x3461040858de2)) (q (w 0x2ee08482d28167 0x162063c35d12d1 0x1584029405987ba 0x4de28c8af080a7) (w 0x21d20b0c76504e1 0x146445f41638a36 0x76e046893a837b 0x632099c5e90265))) (q (q (w 0x173424f418d841e 0x8a619b839e841f 0xc82120c1691249 0x93401f426f89ea) (w 0x96612c803e849b 0xfa12dc25b007d 0x141c01f42718a22 0xa5e285803e84e7)) (q (w 0xfa12ec25d007d 0x20c01f42438486 0x1f603e803e8107 0xfa0dbc1b7007d) (w 0x64401f418f831e 0x5c60b8803e8323 0x65201fc175007d 0x65c0bd4175832e))))) (q (q (q (q (w 0x6560cb851482f7 0xa12044c1970111 0x15d45534197832e 0xaf628d8bb6850b) (w 0x1bca169c5750899 0x2dea172c4411136 0x13120b3c2c902ce 0x7fc0bd430182e6)) (q (w 0x13120ffc4c1098a 0x11b447d431784e2 0x2a4c2d28b07083e 0x61455684eb169e) (w 0x13d40ec83311336 0x1bac18684f304c6 0x1040ff85030e06 0x21414786f5063a))) (q (q (w 0x6fc38543218dfa 0x5d2190c0410642 0xc840d841758446 0xc8613883008447) (w 0x88e11182a50f69 0x1c1219bc50f03fd 0xce637e822318ae 0x7fc0bd8593098d)) (q (w 0x1bca12ac25b04aa 0x14a42c88b7b054e 0x9fc0b284c5098e 0xce412a830b058a) (w 0x193c042831d0082 0x2b5c2cf427f8dea 0x95c381436f8616 0x1314263835f0b22)))) (q (q (q (w 0xfac18d815d02be 0x1bd432783af080e 0x35437e831d0082 0x113a0afc45904fe) (w 0x282412d801f00e2 0x1bd448182c50616 0x21411187050672 0x7c280879e80e3)) (q (w 0xc2c504823104b6 0xce437a82c504ee 0x1c2c03882230e0a 0xc7402086df02be) (w 0xfac633401f810a 0x2dc21184010e06 0x88c38280410dea 0x291c0af85cf0dfa))) (q (q (w 0x1bd431c801f0882 0x1a5c4c18216803f 0x7c3798ba915ca 0xc3437582230e0a) (w 0x1c2c37e80851322 0xc1410b407182be 0x1c2c00f86f300e2 0x88c38286fd02be)) (q (w 0x10418b86f480e3 0xdba12bc165063a 0x131c12a85910b1e 0x1c40b2825703fe) (w 0x2bf4404854705d2 0x1bd400f86f308de 0x1c2c042831d0082 0xa8a00fc6fd02be)))))))) (q (q (q (q (q (q (q (w 0x1bd400f87b5066e 0x1c1200fc31d0082 0x343818223198e 0xc7402086f50642) (w 0x1c637e801f0f6a 0x22e45f9839d0271 0x17642378ba915fa 0x101c55282e48273)) (q (w 0x13140ae831b0632 0x3544a885030a52 0xc8466389190e06 0x88c382801f0dfa) (w 0x21437a8041063a 0x1eac1bc84488083 0x57601a874c810b 0x35408889630e99))) (q (q (w 0xcc40658b1e82bf 0x2840a44223808e 0x95e0068c6c84ab 0x14dc12d864f0b45) (w 0x1404276827f87b2 0x354140814085cb 0xa0636b8165042e 0x12dc26084c50602)) (q (w 0xb943e387e10116 0xc9427a84fb0a02 0x89a172c4ed08aa 0x944168856b11c2) (w 0x101c2db83eb0282 0x1f24489835d01aa 0x1b5c20e874708aa 0xc9425b84c10a7e)))) (q (q (q (w 0xb941b080c709da 0x5cc0b282170836 0x31c3fc84ff098a 0xc9427684b706c2) (w 0x1fe20b9c2e50836 0x1f8c27184f904fe 0x106c27682e502e6 0x193c13885a282e7)) (q (w 0x151c179427184b6 0x1da454d8acd1002 0x16ec2da87c904ff 0x2a6c40042e58966) (w 0xbce25987e30c76 0xc363948a011245 0x12cc0b882f304fd 0x23ac26485b50b76))) (q (q (w 0x1f8c0b9836106ba 0x9c43fc83250f92 0x9fe20d838f070a 0x1fe40b9809705c9) (w 0x106c1c7838504e2 0x6de0db84c6812f 0xe3c19287e3012e 0x9fa04bc27f0836)) (q (w 0x6de192838f036e 0x20040db84b31535 0x1f243f180970c76 0xe3c1c282710ff2) (w 0xf8c0a340978836 0x1da415388351002 0xfd420380cf019a 0x14dc2a180410ff2))))) (q (q (q (q (w 0x3041c8808300fa 0xc943e4825907b6 0x9c2066c41b08aa 0xe42067c3d90a6e) (w 0x25e1928455012e 0xd8404b8c0d0619 0xcc420e874702e6 0x33c3fc87c90fc6)) (q (w 0xcc418640978836 0x14fc36b80cd0fc6 0x5cc06787f9012e 0x1f8c20e87470f92) (w 0x10743a38cc70836 0x25e20d87c90fc6 0x1f22066c6bf0945 0x10743a3807719c2))) (q (q (w 0x2d9431241b78836 0x14fc14042718c4e 0x9cc4758301098a 0x1154192835d036e) (w 0x25c25b8361018e 0xcac1918348836f 0x64433084e70d7e 0x16dc1fa831b0076)) (q (w 0x44406c80d7080e 0x1da4131827d01aa 0x13140b2803f0f66 0xc941b882730602) (w 0x5940cf427f896e 0xe0c39484c70476 0x67e03b8361181a 0xe440fe803302f5)))) (q (q (q (w 0x2dec4004033898e 0x1ffc0a082c5054e 0xcc05486d70a52 0x12dc3e480bb033e) (w 0x9fc1b080c70ff2 0xc940b98097036e 0x106c20e874708aa 0x3bc02a81408153)) (q (w 0x31c29f86d70177 0x115404b80a906c2 0x2443d1872882f7 0x9fc1b080c70ff2) (w 0x10743a38173036e 0x12dc26381650836 0x11540bd8391012e 0xe1405d4097864a))) (q (q (w 0x25e22a80a9012e 0x3ec32a84d11175 0x12405f40a98b56 0x5ce04587488177) (w 0x9944c8866504f5 0x5ee3418693058e 0x67e225845515a9 0x40e08281030081)) (q (w 0x9cc25b803f11e9 0x4b46388070807f 0x4160a3814b0256 0xe3432f806f0345) (w 0x7645a78b07091e 0x1e840d8828f030a 0x1f5c39a87d90fa2 0xa943eb84f5054a)))))) (q (q (q (q (q (w 0xb1c4c98ac280df 0x98c2ec898705d6 0x1a9c01c85b0828f 0x1f541d281470d3a) (w 0x1f443d082fb056a 0x98c572806f0212 0x1cd43ec85d901c2 0x6c414782a50fae)) (q (w 0x19c2128c3080df 0x2c1c45d8b4d01e2 0xd0438f8165098e 0x1d41df81a10686) (w 0x9cc25b81a50392 0x1f542c085830a52 0x1f6c3e887a10816 0x83417481b100de))) (q (q (w 0x1f5c27682190422 0x25b43e74147854a 0x86410884ed028e 0x1f5c27a896c828f) (w 0x86410887cf054a 0x68402f8580836f 0x102c3ea828f09fa 0x84410c8147036e)) (q (w 0x1f6c15287d7041a 0xa3c0d8886300de 0xb4015821680bf 0x224421888ca828f) (w 0xe427b41a1937e 0x1f443d08431036f 0x269439a87d90212 0x72613182a50fae)))) (q (q (q (w 0x85c46582c70481 0x1f4407e81c903fb 0x6c439a87d900be 0x1f6c20587d5051e) (w 0x72615287d700de 0x4243e887a1036d 0xa943eb87350fb2 0x6dc0b48668836f)) (q (w 0x6de13189a50212 0x1f6408487d10a11 0x13dc15287d70e6a 0x2c3c1f784170736) (w 0x1f643e887a1036e 0x6de15287d70e6a 0x2c3c1f780ab0a09 0x232c0fe8199058e))) (q (q (w 0x72445d81b7042e 0x98c14784fd1526 0x6c402f87d10f42 0x1f5c39a87d90996) (w 0x1f6c20587d5054a 0xe6c20a40ab80de 0x2a4c0d041b7882e 0x1f441318b4f134a)) (q (w 0x6c402f806f0212 0x1cd43ec80ab0f9e 0x6c45af82a50fae 0x2ef202fc0ab0f9e) (w 0x17c147406f959e 0x16b423384ea80bf 0xbe430f40ab8662 0x15ac12681e28343))))) (q (q (q (q (w 0x1894313830b0bd6 0x78c0b888d68393 0x189c2f5845b0ad6 0x12dc3b2862509aa) (w 0x93666387e48433 0x116a0afc3bb02bd 0x189213fc58708fa 0x115424284ad02be)) (q (w 0x24c20afc5cd04fe 0x2dfc39f42818b7e 0x64009804085cb 0x10742574013803a) (w 0xf4c22580128033 0x107400c89570956 0xfb41618a5e8033 0x4a00ec8050b5e))) (q (q (w 0x28b2179c9430906 0xa5c2b0818f00a6 0x14e12d88d3096e 0xa1e18582e9050d) (w 0x1efa17dc1710985 0x7a41e0405f80be 0xc3621485208603 0x2fc048809f08b5)) (q (w 0xf5422d409f89ba 0x4a04fc09f07b6 0x62c40943178146 0xc66034894a8317) (w 0x1eac0128023042d 0x17e458b431d828e 0xa6a190c443088a 0x1174511834b06ca)))) (q (q (q (w 0x44a14dc3310796 0x4a10dc07f0436 0xce6593833780ce 0x16021a1c4b310c9) (w 0x17e45178b5d119e 0x264413c80d90592 0x13bc13182171592 0x24bc16481ae86bf)) (q (w 0x1cf21b0c8cb042e 0xf2c614436f80be 0x1d121c1c07f063a 0x12dc209438589f6) (w 0x1b1419180d0871f 0xe461e586cb0d76 0x22821cac3330a4d 0x2fda1cdc9271676))) (q (q (w 0x197c10b88cb0d0e 0xd821cfcb0f19ca 0x1c41580db03a6 0xebe335868b0972) (w 0x12442ff8ae3187d 0x2f1444f81170b4e 0x22ec1088b1f16aa 0x8621e0c0d901ae)) (q (w 0x8ba10cc58704e6 0x63c17e80a10486 0xc044df42438ad6 0x326064813e85fb) (w 0xbe40b284390615 0x9c209fc055043e 0x3c419c427185f2 0x100622289ae87c7))))))) (q (q (q (q (q (q (w 0x121c086868102dd 0x19a40fe440b902e 0x2242212c263134a 0xfbc28f442b8332) (w 0x5fc135837b1602 0x161443b800b13ce 0xad419f89e917fe 0x1e641e5891900ee)) (q (w 0x9a4177400b81f6 0x5d2135c2950526 0x2a4a0bacb4711e6 0x7c42fd437b84c6) (w 0xb8c34b41f18bfe 0x1dc4f3801c85c7 0x1f404186f4803b 0x4ec095801e8873))) (q (q (w 0x1184048807d0106 0x10200fc25d153a 0x4600d8011002e 0xc8200bc5d708ad) (w 0x221a00dc8cb125e 0xe0a027c04f0092 0x1f64ca88810086 0x20e2bf85471721)) (q (w 0x1a8407b83e10479 0x83417e817b0f0e 0x18ac29685470b06 0xf2c131860f0106) (w 0x1272041c07d05d2 0x1ee445d425d8936 0x70c0de8b948643 0x112e0e982ee8893)))) (q (q (q (w 0x81a226c0e71425 0xb54465417182e2 0xc5c05f4207842e 0x152403e40bf953a) (w 0x9f218bcb8b05d6 0x2e2227c27b0ace 0x5a40de86bd0646 0x2e541da89910df2)) (q (w 0x110c22285d90386 0xcec21086c28173 0xcee13984c28387 0xf6e1ea83db0025) (w 0x27fc04f808d00e1 0x24400940718872 0x10e460680710182 0x24bc164885680e3))) (q (q (w 0x2ba4313408d9196 0xcbc19a8724813f 0x115601683228183 0x4ac47f81330275) (w 0x9f2071c01101c6 0x4ce191845501b2 0x16602e80591401 0x114e23084530025)) (q (w 0x116e16382c90d2d 0x2d40518327048d 0xd2a05ac01105e2 0x440f14247808e) (w 0xbc6008883483c7 0xb42230c011115d 0x444c542d18022 0x121e00887b08903))))) (q (q (q (q (w 0xdaa18dc0110635 0x4450c436b8022 0x127e008897a8937 0xb3a100c0110401) (w 0x4454a42cf8022 0x12fe0088bdc8967 0xc20fcc01103f1 0x4412440318022)) (q (w 0x130600885a88493 0x94a268c0110f2d 0x440e642538022 0x4160088104839b) (w 0x722029c01100a5 0x4446941c98022 0x46008827089ab 0x2afa138c3bd175d))) (q (q (w 0x151c18943bd858e 0x6040c681a489bb 0x3cc62089948303 0x283c42c84ce81e7) (w 0x151c423418d88d6 0xb440c780a1045e 0xbdc39482590616 0x11bc07d880905d2)) (q (w 0x1fe43e48ab90fc6 0x1f8c0e087ff0ca2 0x20043fc848d1572 0x30e2117c7470f92) (w 0x1f2407d87e309c6 0x8b402b887a85ef 0x94411388830ae6 0xb4447f405786fe)))) (q (q (q (w 0xfa40c8818f0f6a 0x9cc01f83ab074e 0x16cc3838c30831f 0x12dc2568057031e) (w 0x954314418f84e6 0x4f409d82f105a2 0x2cc417d413b8406 0x29c1dc856d03c6)) (q (w 0x4bc37a871b067a 0x129c09d812b025a 0x2fa41ff83f7031e 0xfc13980971116) (w 0x110417b8205096e 0x1fe4400822f0fae 0xe9c1f4412f8e8e 0x21ac1b383e5147a))) (q (q (w 0x9b209dc4b706a2 0x3ec09d84a908ce 0x4ee48380150dea 0xfcc38385b300ad) (w 0x964038847f1266 0x9cc37a81910276 0x241c17b8015096e 0x20043eb82050882)) (q (w 0x1d1c09787c90ff2 0x2ae43eb4015845e 0x1f240e082050fc6 0xde41ba863c80af) (w 0x560cb801480e3 0x11bc22184450f21 0x25c38d412f8bb2 0x11d44a0413b8542)))))) (q (q (q (q (q (w 0x15c3ff418f8a9e 0x17fa02bc8010ff2 0x200402b85d9002a 0x98c07d8a068383) (w 0x1f2401f86f50076 0x5fc19f42038fc6 0x116447f82030466 0x2b6c36587d70d16)) (q (w 0x1fb43d9847508de 0x80e3fc88010f92 0x80c1d28a1710ad 0x20043e487ed0f66) (w 0x2b1459e42038ff2 0x80a113c2c908ea 0x1d1c16482c7058a 0x7520e0c1c100ae))) (q (q (w 0x543fc88010bb2 0x2f4a0e0c1c100ae 0x704400874701f6 0xf144da41c18f92) (w 0x11cc5978227157e 0x138c43382c708ea 0x1f243f687b3109a 0x540e084cb0e8e)) (q (w 0x563fc880100ae 0x15e00a8a590ffd 0x35c3d489cd1259 0xdc59d881b06b6) (w 0x70607d83cb0922 0x724313856b05a1 0x83a0e4c5cd0c76 0x13b43d484b70076)))) (q (q (q (w 0xdc0e0881b06b6 0x1fe43f687b30922 0x4ea0eac7c901f6 0x161c23e86250b7a) (w 0xba40ea87d70c76 0x17341498b3d02fa 0x1f2407d82630fc6 0xbe40e4413b88ce)) (q (w 0x111403887d702fb 0x1f8c3fc84670276 0x1ea401b835a80e3 0xde07d88cb057e) (w 0x1f243a387ed0f66 0x1ecc4c08b348277 0x4ec3e480fb0fda 0xba456c413b8e8e))) (q (q (w 0x11143eb863b04fe 0x54038813b06e2 0x1f243a387e300ae 0x3ec1318c4280e3) (w 0x1fb40eac2c90277 0x1d1c00a860f0f92 0x1c602b80710407 0x354107c0970575)) (q (w 0x8b652e87c8844f 0x1dc08a827716e1 0x109c214822c845f 0x9fa038c74700e2) (w 0x25e28982f9012e 0x15a40a0838b0e35 0x20a4585862b05a2 0x187417c85cd0812))))) (q (q (q (q (w 0x18ac2de8016845b 0x35411683270ad2 0x240c17c84670b9a 0x1f5c21183cb092e) (w 0x1f8c02b80150ff2 0x89c481401780e2 0x5c31d8097185e 0x1c43f18057002a)) (q (w 0x5c1018056802f 0x11a422281c0802f 0x232c088834a80e3 0x13c43e483311152) (w 0x1ecc03881d50796 0x1c627887c90fda 0x1fe427883311059 0x1f2400b874701f6))) (q (q (w 0x1c400a87d70c76 0x543078057002e 0x3ec11587470ff2 0x5600b87470f92) (w 0x5e29484b70675 0x1f243f1846f0455 0xd741e98c9680af 0x193c0678c9680e3)) (q (w 0x1d1c3e48cc7002a 0xeb40ae83a8812f 0xf645f4871b043a 0x280408a80d5012e) (w 0x193c22c80710e8e 0xf7c04b40cf802a 0x543f18459019e 0x15e40080570fae)))) (q (q (q (w 0x280402c8be91511 0x45c00f8c12812f 0x45454f80d50fae 0x1c6c16880590aca) (w 0x331c12d861d139e 0x291c31c87c90e8e 0x1f8c02b82f9002a 0x246414b826c803f)) (q (w 0x3644fb405788de 0x132c2ba846f00ae 0x166514880080af 0x1d1c00a87b300ae) (w 0x45202bc01f0f92 0x1d1c3278459012e 0x87438d4097802a 0x11640388b111512))) (q (q (w 0x11fc06340718c9e 0x35401f807117d2 0x1f5c0cb8097002a 0x1d1c07d801f00ae) (w 0x1d6462840158f92 0x7e40f859b0b46 0x224202bc83d0029 0xccc1488b0f071a)) (q (w 0x1fb43e4846f04c6 0x1f2423784190f66 0x210c17c895c80e3 0x29143f180711002) (w 0x1c602b87ff04c6 0x7c2b083fd0965 0x14d44a885030b36 0x89200fc7e30062))))))))) (q (q (q (q (q (q (q (q (w 0xc62e68b0b0b76 0xe1a027c56f009d 0x22744ad8445121a 0xf2c23785d91012) (w 0x24c05386f4812f 0xb440f1814118fe 0x47c455814b0062 0x39c17c80df045a)) (q (w 0xc9466784068063 0x39c01884671822 0x98c52287e30882 0x18aa049c7c9002a) (w 0xc2067c5cd1146 0x33c2b4815d864e 0x1f8c049889d08ce 0x200417c8263148a))) (q (q (w 0x1f243fc8015012e 0x24aa049c7b30fda 0x2d7c3f140cf85fe 0x1c404980568407) (w 0x11bc0d088008127 0x2a4c47741a188ce 0xbac22f8419073a 0x896131880905da)) (q (w 0x1f8c0d0857500b2 0x24c3e48263148a 0x1c3a02cc07100ae 0x8432986b71976) (w 0x14fc2a080988043 0x201c639874c80e3 0x1ca403a802100e2 0x13fc07f80fd0f66)))) (q (q (q (w 0x164073814100ae 0x118c17080150f92 0x21bc25f40938ffe 0x1f240498b82844f) (w 0x12fc17a886e8127 0x118c0738093016a 0x5402c80f1091a 0x8ae40087f90ffe)) (q (w 0xc6a116c8790805 0xfd4049807b0102 0x8ac0918121045a 0x1f2400a880108de) (w 0x2632040c7f90796 0x24e31786d908ca 0x1ffc02c80f10102 0x20429e87fe8103))) (q (q (w 0x4862088c5e8103 0xc1c168856b16c5 0xcc3a686d70282 0xbe40188c11064a) (w 0xce25b801501ce 0x1f8c01984411139 0x2b41f3812109d6 0x1f243fc848d0be2)) (q (w 0x24409184c08243 0xce419381310576 0x484394806701ce 0x200400a82f901e2) (w 0x1fb43d987f9012e 0x1f24040805900ae 0x103c18a85b08243 0x1d42ec82630696))))) (q (q (q (q (w 0x8ae23783cd12b6 0x186c176816315f9 0x11bc2ba87b30726 0x1392128c5d90f92) (w 0x30c212ac32919b6 0x12dc12a81ff043a 0x111411584ed04a2 0xf344ad80ad0882)) (q (w 0x11bc27587e301ce 0x2e043e480151002 0x2b640087c9079a 0x104618809d0471) (w 0x3c4128825503fe 0x12dc400801501ce 0xbc20ffc7e30a06 0x38c0ff80cf819e))) (q (q (w 0x1104221844501ce 0x13cc056872901e2 0x17fc3e480151002 0x1f8a056c8010bb2) (w 0x13e449f40e389d6 0x104431387e30a8e 0xbe431c84670342 0x28a407141a18f92)) (q (w 0x4843e480ad0342 0x166040805900ae 0x12fa040c301170d 0x29c02d87290326) (w 0xe2c37a871b0e1e 0x101c091831f006a 0x10641f5832b10b6 0x174447f8141082a)))) (q (q (q (w 0x164162844101ce 0x2ae43f1883d08de 0x1f2400a87ff0ff2 0x1b94604405b9002) (w 0x110402d811f0236 0x1f2402c82c51706 0x16e00a88010ff2 0xb241d2812f1705)) (q (w 0x1fb43d9805b058e 0x1fe43e4880100b2 0x2364010872880b7 0x3242010c4410f66) (w 0x29e39480750476 0x16416280210029 0xb542eb89f08043 0x11bc03880a7100e))) (q (q (w 0x1ffc01080e70282 0x282c02d80fd01fe 0x20f422087ed0ff2 0x1f2400a8059058a) (w 0x1ec11340719002 0x1bd403880b5019e 0x110407388ff0042 0x1fe42468059058a)) (q (w 0x3fc07e80f1107a 0x1ffc3e4801500b6 0x4bc2a78afc8043 0x2e0c01082c70592) (w 0x1643f687b30ff2 0x7a010c7c91002 0x20f4237864509d6 0x8400a87c91002)))))) (q (q (q (q (q (w 0x2546048104803f 0xe4c2458c7f0e36 0x1fb43d982e9158a 0x111440481411002) (w 0xb2423784410886 0xb1400a80e70ba2 0x863e48801091a 0x126202dc3cd1701)) (q (w 0x1a6c33e805b02a2 0x11bc3f6880905da 0xb1c16480211002 0x54084801f0ffe) (w 0x80a00fc7c900b2 0x3044627809301e2 0x268c63c8015107a 0x164162860f1086))) (q (q (w 0x268c523801f0ffe 0x16416287ff1086 0xc2010c01f0c1e 0x8ec189405b8882) (w 0x3022038c4ff00ea 0x1ca4033811d03b6 0x189c1d9830900e2 0x1fe4018815d0ad2)) (q (w 0x13a2018c5cd05f2 0x80a038c0df11b2 0x15c3fc83cb0062 0xc6233801f002a) (w 0x1ca4038806708a5 0xc4078841118be 0x1643e482c508ce 0xbe400a80570ff2)))) (q (q (q (w 0xf9c0194031803e 0x110402d8c11089a 0x17c400f82c5091a 0x5402b80590042) (w 0xc402b87c901c6 0x863fc8031113a 0xbe40e6899d0401 0x127c071403188ce)) (q (w 0x841478031139e 0xb1400a87c9003e 0x114c124401f80b2 0x12fa010c9cf148e) (w 0x4ac020403188c6 0x12c40048a348067 0x134431440419286 0x100c63f814111fe))) (q (q (w 0x104181830712ce 0x107422c81bf01ce 0x10600f87d7002a 0x6fc289803506d1) (w 0x3b40748be908b2 0x7c3eb8015083a 0x5602080151812 0x1c7a00fc0fb04ad)) (q (w 0x1c9c390872d1572 0xbe404f40358e3a 0x1060788849090a 0x15e2a488f90879) (w 0x5202cc2a50e89 0x7e401a405b8546 0x7c41588b505d2 0xb84231864114b2))))) (q (q (q (q (w 0x343e787e504ae 0xd600a805b0762 0x5402d8cc70761 0x29643094067806a) (w 0x19c1b78b771572 0xd600a83b1006a 0x1663f0829900b1 0x541d8800d006a)) (q (w 0xd41028832806b 0xef44654035802a 0x133c235847107f2 0x176459783cb09e2) (w 0x1aec0eb406792c2 0x11ac50880c1136a 0x25841e584f1099e 0xec400a406780ce))) (q (q (w 0x1dc00f811680e3 0x41c02782d080f7 0x5240a589ab0256 0x189c2f58ae9090e) (w 0x1f9c05982f913b6 0x13e006846708de 0x343ee87a5012d 0x1b2c4d286588127)) (q (w 0x232c22280d901ae 0x1f743d2895b113a 0x279c0ea82630796 0x53c390804f0126) (w 0x1f745bc810900f6 0x54006803500ee 0xd602d80710e5e 0x1efc0068cc70f9d)))) (q (q (q (w 0xd602d8015006a 0x25640068ca50fc1 0x1f1c00a800d0fc2 0x211401ac05b006a) (w 0x1ee0b68890809f 0x2914049cae91109 0x119c17c862704c6 0x13ac31a800d0e7e)) (q (w 0x3439f8ab90e96 0x16c01a836f07f6 0x25600a82a5002a 0x28c07280330289) (w 0x298c24484d315be 0x49415d805d0026 0x13cc52287fd01e2 0x2de43a280e704c6))) (q (q (w 0xfec00687e1009e 0x1d1407381fb06de 0xd400a8095163a 0x5420d8a768067) (w 0x5201ac03308b2 0x8bc465404f8552 0xf6c26f897d01aa 0xd45bc847f05e6)) (q (w 0x12c402d804f01f6 0x106c22c800d0c9a 0x13c5b08033002a 0x17dc309403580b6) (w 0xd41fd825710c2 0xce019801500b6 0x1f1c00a800d00b1 0x255c17940338066))))))) (q (q (q (q (q (q (w 0x117c3218aba806b 0xd4255404f88de 0x89201ac41b08b2 0x9342378575003e) (w 0x3403880330a7a 0x16c663805b002a 0x192401a401f80e2 0x16601987cf006b)) (q (w 0x331c00a800d003e 0x2f200fc07100b6 0x4c050809107ba 0x291c17c8b8d05a2) (w 0x27ec390825f139e 0x343f38b250166 0x7c02d8033002a 0x30c44af401f80e2))) (q (q (w 0x331c00f405d8026 0x3402c805b00e2 0x16c0388cc7002a 0x7e07a80cc801b) (w 0x95a02cc21509b1 0x54309846f09d6 0x1c602d800d07f6 0x119c4ed85bb00b9)) (q (w 0x18c42e482f9171a 0x13ac0198a47002a 0x341fd801504ae 0xca02dc05b00e2) (w 0x54006836f006a 0x173c211400d80b6 0xb2c53c4015801a 0x9ec00a80d50f96)))) (q (q (q (w 0x64423c403384c6 0x32cc42d86fd0b6e 0x1f04139803f096e 0x3542e786510846) (w 0xd6006826304f6 0x2dea01fc2ed035d 0x5e39f874b002e 0x1eac57280630f0d)) (q (w 0x1fc3e387cd09f6 0x22440b28713063e 0x34131827b01aa 0x59400b80150f7e) (w 0x5601a80331122 0x1fec40185770fb1 0xa741f584570806 0x84458f8047178a))) (q (q (w 0x3ec59e84230526 0x1fc2e780150116 0x35c06a88910052 0xce006826304f6) (w 0x273432c82470525 0x1f417686970f72 0x1fc13183170796 0x5400b8172806b)) (q (w 0xcc006889102ca 0xc7418b803e802b 0xce1b687c700fa 0x7b401984fb0f8d) (w 0xce006826304fa 0x3641e583010069 0x1f1c27d836d01ae 0x1612019c00d0066))))) (q (q (q (q (w 0x130c17e8529041a 0xf2c03e8273096e 0x1ff43f387f5005e 0x4a201ac00d049e) (w 0x11c251403f860a 0x1ee44e6829300b7 0xdb434b86bb0cb2 0xfc019405d80fe)) (q (w 0x4a43df4033806a 0x1f6430a8388806b 0x1efc39a8b3d0d4a 0x1f4427d803501b2) (w 0x1fc01987d50fb6 0x2e6c1904033801a 0x34201ac07f0d2e 0x15442a7845b02e6))) (q (q (w 0x14a418f86c102ae 0x130c26286810d0a 0xc043a0816502da 0x12dc139800d0796) (w 0x5cc39d40718e7e 0x16c41f7873a8123 0x116c335815b01b6 0x85c04885d901c2)) (q (w 0x1d2c3a0826300e2 0xe1439e8745063a 0x5600a8033001a 0xc5c2a48621145d) (w 0x13d4109807f0796 0x9ec06b88910052 0x19d2019c00d04c6 0x11ac41581270f72)))) (q (q (q (w 0x17844c382eb056e 0x35c448802900fe 0x1f1a038c26304f6 0x92c27a836d0066) (w 0xc5c0404033801a 0x84c03f80670796 0x1f1c006826309ea 0x13d41b680330496)) (q (w 0x22c3e64033801a 0x3dc0c54067801a 0x14ac51d84430182 0x19c4018b950622) (w 0x13d418e807f145e 0x34131827b01ae 0x107c4678b2280cf 0x19a048c00d09ea))) (q (q (w 0x3427a88911992 0x1f32033c0910796 0xf2c03383010276 0x13d41b680330ffa) (w 0x7bc3fb4033801a 0x9ec01480d7145e 0x1fc00682631122 0x13d4109820680cf)) (q (w 0x342a48b8b04c6 0x2e740998a66812b 0x86c04a85d902a6 0x1a6c33e86970d76) (w 0x13d410985491716 0x1a5c46a800d04c6 0x2f1c131821300fe 0x342a48b8b09ea)))))) (q (q (q (q (q (w 0x2540f48c0e812b 0x15241098b8b00ce 0xcc3ea87db0fa2 0x3400a84f504c6) (w 0x19e0c689608067 0x1a1418e8b8700f5 0x2e2c1e586210d2e 0x1a6c34e80670e82)) (q (w 0x152404886211716 0x1d0439e874b0796 0x5427a80330e8a 0xfc200ac00d00fe) (w 0x1a0425a85b11626 0x11c430b403382da 0x18c1a5407b8a9e 0x5204fc335012f))) (q (q (w 0x3200ac00d03ca 0x1140e140a183ca 0x197c02d81a2808b 0x17fc34d82770d7a) (w 0x3403f85010622 0x8cc1598bec80b7 0x34422a8990814f 0x11bc35d86c50d36)) (q (w 0x249c4508a11141e 0x88c04b40ad8796 0x35c14981d30706 0x98c03e812901f6) (w 0x233427d8a590f96 0x25e00a800d0796 0x2e64041831f17c9 0x183c3e0847b0b9a)))) (q (q (q (w 0x249c27d836d119a 0x110c22088a108ce 0x702059c00d1152 0x228449388cd09f6) (w 0x2cc00688a90886 0x25c27d836d0846 0x2ce00680150b9e 0x17ec047852902e1)) (q (w 0x124404185d708c2 0x173446684fb08ce 0x53c38e82590f82 0x221a041c00d05a2) (w 0xe4421c809d0726 0x111422188ff0f1a 0xb44041889d0882 0x1c7418e824304b2))) (q (q (w 0x13ec1b688cd0f82 0x112a041c14f001a 0x98c03e80fb15ce 0x3418883cb09f6) (w 0x13ec1b6860f0922 0x25c0598083001a 0x75401b407d802a 0x22742218445119a)) (q (w 0x183c041807d001a 0x5404b84fb06da 0x2cf201bc0b3001a 0x98c09480fb0782) (w 0x1f1c04587fb00fb 0x183c01b87af0fd2 0x1f9201bc00d002a 0x10ac18740838e2e))))) (q (q (q (q (w 0x1ea4149879905fa 0x10d407d8b3d15da 0x1f2c15a89e704c6 0x14043d583cb00fe) (w 0x14204bc00d00ee 0x183c04b800d0116 0xdc280836d002a 0x3cc02e4097801a)) (q (w 0x34280836d035a 0x1d84188405d84c6 0xc7402e409d925e 0x345ff8501086a) (w 0x25c02ec09d0796 0x108c30787ab063e 0x140403b85cf002a 0x306a04bc00d006e))) (q (q (w 0x249c030860d01ae 0x18603f806b13da 0x2e54188837d0891 0x1fc07d81590f32) (w 0x1dc006850113ce 0x25c3e3808b0ff6 0x3401b850106da 0x25e52c87ca806f)) (q (w 0xcc422e8b5904b9 0x22a41e588cd09ea 0xdb400a8097001a 0x276006803709ea) (w 0xd2c1318111089d 0x25c19888df09b6 0xf2c04e800d09ea 0xdc27a836d002a)))) (q (q (q (w 0x22c3fd409d801a 0x276006809d0f8e 0x2b9c34b82ef0355 0x1e1a059c2630622) (w 0xd7c664801b04ee 0xc7405984450886 0xf2c04f82630122 0x13d41b687c70f3a)) (q (w 0x43c14e401b801a 0x11a4160829b0736 0x23341e58ad10696 0x246198800d09ea) (w 0x24840f0846d0579 0x2cf40c480a90f32 0x29b404887af01f6 0x183c04e801b0662))) (q (q (w 0xdc27a836d002a 0xcc40aa401b801a 0x24600680970116 0x1f1c3d5831f00b9) (w 0x17600684f500ee 0x231c1e184930039 0x24402e833100c2 0x13d41b6801b00fe)) (q (w 0x54211860f006e 0x6ea00dc00d0b9e 0x4a407d88e70842 0x1efc3d0801d84c6) (w 0xf141f68afe806f 0xd2c32a8419077e 0x44445d82110446 0x4a407d8b3d01ae)))))))) (q (q (q (q (q (w 0xdc02ec00d09f6 0x1e843e887d50c1e 0xde00d80150f7e 0x7ec15d82f9066d) (w 0x27b408b80d501e2 0xe8a030c71f00ee 0x246415a82c301ae 0xefc463409184c6)) (q (w 0x1e840484097865a 0x173c21182e700c2 0x1f5400a87bf006e 0x1ba01bc00d0036) (w 0xa7452183ed121a 0x2cf40548655102a 0xcc400684fb01f6 0xcc457d881480c3))) (q (q (w 0x1f64030803680df 0x1f443d087bf0e6a 0x6e006801b0faa 0x249c59d831d075d) (w 0xf2c450874100fe 0x1cec0b983850e8a 0xde00d873d001a 0x2b9c29582350b09)) (q (w 0xe7c2488b3b0622 0xebc33d8151072a 0xf2c03f8263063a 0x5cc39e87450e82) (w 0xdc00683850e76 0x99c29740378036 0x1bfc5d985f90be6 0x199c34c815b0666)))) (q (q (q (w 0xa7c24e839b08d2 0x1d0403f89271142 0x24600681730796 0x105c25d85091121) (w 0x109401c80fd036e 0x2ffc131831d086a 0xd8a01cc00d0796 0x14ac34c409d8886)) (q (w 0x19dc37686791766 0xd3c19685de8153 0x2a633c86b90152 0x2a417381510121) (w 0x1cec1e58173013a 0x34307807f0e82 0x5439e8745006e 0x56006801b070a))) (q (q (w 0x9e1a580271111 0x2bc26c819d00f1 0x100456785850b4a 0x288c1a580270a56) (w 0x27400a845d0662 0x1cf439d83cb02e6 0x1fc1c287450e82 0x10fa00ac00d0036)) (q (w 0x44c08b80d700c6 0x11408c401b8196 0x6e1df83410036 0x54013c2050f95) (w 0x3840fa8034806f 0x176448688e70572 0x51c18c8152808b 0x1a3434d80350cfa))))) (q (q (q (q (w 0x38457284fb125e 0x2daa03cc00d0bb2 0x2c7c24780470a4e 0x35c08588bb0522) (w 0x1764070807901b2 0x1e6006826309f6 0x232c34682c90069 0x1f343ce8044806b)) (q (w 0x1f343ce8078808b 0x5401b848d008a 0x24649782e2808b 0xa440a681830719) (w 0x24406b810b1176 0xc32048c2630586 0x11c22381a304ea 0x56c32c86e10946))) (q (q (w 0x13ec34b869b0d76 0x35c03b800d00fe 0x1dc166890d00b6 0x11e06b800d09f6) (w 0xc7c462801b13d1 0x2e540b28529098e 0x27b402384b71322 0x3403f84fb00d6)) (q (w 0x13ec05380910f82 0x1fc03b85d9121a 0x123402287cd001a 0x8f200dc037002a) (w 0x11dc37386a3032e 0x26c449c8941079e 0x72c1ac851b0fea 0xdc00d8357038a)))) (q (q (w 0x13ec00a848d0b9e 0x243404a401b801a 0x123401b87cd0bb2 0x6e3e1801b002a) (w 0x28401bc48502f9 0x1163e080150036 0x96418582c51195 0x3c408a80730e3a)) (w 0xbe454f8ae91092 0x173c0cb84cb0c76 0x34022801b002a 0xd7))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,17614035677211269466238532514847277060),(3,1324114371378741267),(4,1153045214430691535),(5,1393950400152392777849470602436581644503949337),(6,983093),(7,16778747956),(8,9445881518899704086700),(9,14631420108),(10,131956428963893),(11,628923111523950583885162938392),(12,1153054010859307161),(13,76775644667293604717699097),(14,30830818430908584566194201),(15,257517824890777137003750293508),(16,140203907317908),(19,15100510294),(23,17047003262),(24,139099899068561),(25,166074744681970909268836713377218255011844),(26,20771337622114596985350971315953238020),(27,140203236532264),(28,20937876514619370707113348733912555544),(30,17113677910),(31,38387158345452509213294617),(32,9445881515601102118935),(33,4161183751),(34,72541157496038996943740953),(35,11419342040930033604729738646565013371282817982468),(38,12839496884085584511052),(39,4685936918815997894678),(40,1148557001321267241),(41,1153054011261698088),(42,1548340),(43,38388006967746843095261254),(44,4095645615356193062959),(45,1393962650317358421385372223177410984902983684),(46,171521090423781434294766552421466500243481),(47,15033639008),(48,2535581006945671980395788323168281),(50,314474553374970567414339936265),(51,67798842475394741524407005097533120578),(53,72541157496030198635896852),(55,77380661150554969770483734),(56,4685909876875389739033),(60,172884213875445638082026153386884479590425),(61,572024230469443663),(62,20937876497287000972998945683070582809),(63,67),(64,307043285808356583421398958126),(65,126452159684710),(66,20605326109426132647664748659154108424),(67,110621398517234025747955790),(68,684622468900487209),(69,16979533911),(70,2535563670948496279326199267049492),(72,172884213733369720842135566224894103592968),(73,8855513642150263242775),(75,4464621020429662101529),(77,468401852191678500),(78,563012082338586711),(79,468430991464275975),(80,10200981545),(82,138003206406292),(83,38387896287282397079478280),(84,3222629204272082805836744147431486679562076201),(85,9445881440825787473961),(86,11602063196714194306019597829955891657386318200864),(91,140203907670222),(92,21104030011616000391473313777149452329),(93,7674638251220450525319),(95,8892312542607792283784),(99,132506655080653),(100,97868145918004),(101,29138736037893),(102,1837525827269492740),(103,120959098060945),(105,563017027187785773),(110,97867541938228),(112,69827176079407),(117,129757539770420),(119,1220660),(124,4058752127208035393543),(129,10268893316),(148,3763527633344072458260),(152,112712559526033),(154,4686036002956072681524),(155,4132561606655657492524),(156,2576175538527417607283763155845145),(159,633902375702822622867633807385),(161,16979730565),(163,4630945797),(172,37782842964545845110054937),(173,26643054691),(175,42540468473847281733835783539785932821),(176,8855482114748747661364),(177,277332120254960645426268094510),(179,38388006927186405009727496),(183,88255421988844984502124548),(185,684615321202122776),(186,1148550411634335785),(187,11611185204),(188,11074052148),(189,118781573940566444449562664),(192,4685941425711475925000),(195,32038821890800980639031303),(199,572025879736803407),(202,1117024664621465641),(207,1013431426018902040),(211,66496380887076301768941647),(212,8301719446840628920373),(216,1253428),(217,3489988632),(218,9334737104521325355032),(220,102815344263220),(222,33853944744784538091667500),(223,15101100185),(227,1135039063399309484),(228,9408879932815751757864),(232,1806001728584532012),(236,57181517570055),(238,572025879132758024),(239,4685972948712528855103),(241,12483674284),(242,83571004317737),(245,1080930436794097681),(248,68727664771117),(249,14161658060),(251,120956615032884),(253,14698610836),(254,309517049565537041295142453266),(258,2072801),(261,1153045214430617745),(263,123708816654456),(265,572014334193319983),(267,3557064724),(268,5192928282312656556380993592213544),(269,1787958191271911444),(271,846774597487591476),(272,1153060055824072811),(273,14456794668666924536489712367167520786),(275,42208120870464438367797764595244998792),(276,572025879065714767),(278,7969939277134644887632),(283,12684795956),(287,68177841971287),(288,262469584605138265085242023954),(290,4649047937567345532953),(292,132505916547220),(293,572023680042459161),(294,9298194909239468957721),(297,122057670140046),(300,11879456808),(301,16174686248),(304,12819259414),(309,4649056913427028819990),(310,8560329651540451844118),(311,38388007003779488404922412),(312,468430992605569092),(320,140204243165363),(321,11074183220),(322,1116954836974510097),(323,633882126121629121193730842645),(327,1253416),(331,132506789404712),(334,67625804152854),(335,53332153065504),(339,140202833838288),(341,314474553079809162984198832194),(342,4094124054),(343,426024),(344,53881573187643),(346,5838807047),(348,29139205824517),(349,14497194132),(350,171520924371698959144977180292695021789202),(352,14647178713120188342281),(358,4612235519711314026504),(359,140199410892852),(361,544997682687844369),(363,1153025969822507060),(364,132506654711860),(365,16980090932),(367,1067469123385524276),(370,69518842933492724703502360),(375,4649056922773817245740),(376,1564844),(377,1153045214632018124),(382,311995045965498104521129697326),(390,53882311630898),(392,68725651234869),(398,508963939007504389),(401,178125984538628),(412,1148530067917422737),(417,127554355568739),(432,37782842811416859837104132),(434,68727664648261),(437,120406322233476),(438,131948576833633),(441,1062970471493173396),(445,68723033874473),(448,132506252411085),(450,1080947481573662744),(452,314474553079809161884552847426),(455,9076870068535265255449),(458,508963938336120839),(459,69827377635407),(460,2576175537922954643422806941384748),(466,69826572378191),(474,13429792697192867651637),(475,551278538441917069414191843611657147613216),(484,689131017068421206),(488,4169450606599229276177),(493,123709689569425),(496,53327991848977),(497,1148530067917381655),(500,1071984270166769830),(517,257511477366028790703314886677),(521,74357719601440902301278233),(528,14499438108649850052614),(534,32040076413527476763377691),(535,1801492083522560018),(536,166646381895917574),(537,56630687481875),(538,4464621016579626623017),(539,140754602557501),(548,309518863065059534166198542389),(552,120960776175668),(557,14610384314609596538926),(576,9445881516150925017260),(579,12483698833),(583,14905541237436584550453),(589,16174760113),(592,172882219891435472146736214172273341415428),(594,77078245480485828571938902),(604,1787976885251268612),(605,4649056921673768730646),(618,140750240481454),(621,468430990793498671),(622,4990044759104865223807284036313096),(624,2287634976262810951701),(629,56631157776425),(655,302088200514816231442559287346),(657,69827377619015),(658,1765480327390117934),(663,270245116311126022),(664,1639371844329504812),(670,2072817),(682,4575269945378930466838),(683,13503521126143398363182),(684,13503584177088541343790),(696,1080995317645164718),(707,9445881510652964102334),(710,69823015378970),(715,572025875709927444),(718,3468379726514378416132),(744,14698381460),(759,27112816739),(770,544994385696464934),(771,8275485590898055752009130818682912),(782,2089179),(809,1751936540138848260),(812,1787965337157812228),(814,1751958533056086060),(815,1823994134176776196),(816,1842008532686258180),(817,130300651741276),(819,2150192938835204822921503102779458),(820,108097937136992260),(821,3252501),(824,3252503),(830,3318049),(831,262472305868936625203332784144),(837,3252519),(840,2039860),(843,1783483730447679532),(844,14499618272979467206722),(845,1819512527466643500),(846,1842030525603495980),(847,314468810350093051878153986073),(851,27381252195),(852,168797668373251273008837990741442157494278),(867,8523702366),(868,14942340130748496445506),(869,14610298737421724516418),(870,1787978535861379090),(871,140201625510042),(872,1837518131762454546),(874,26374619235),(875,138554573168781),(878,3219805),(887,3285359),(902,2576175536713696800435846708215861),(903,62126970707985),(908,9445881440825787473945),(938,1017934475219542164),(939,67294743390343628106073905321132367893),(945,14647106646730057334788),(958,172884213875445634454658452788479907061801),(966,990895281846403185),(972,53332421566486),(980,15089733919008555704326),(981,508963939007627272),(988,1787965337627713540),(1007,68177841807427),(1017,572025879132741702),(1028,69827377741886),(1034,56631157776406),(1035,468396903785209861),(1044,138003475005588),(1045,4161183766),(1047,84122774044758),(1067,262470492037476332793191841836),(1069,139102718148756),(1075,69827377725500),(1080,9371954905175142088846),(1083,468400752277233669),(1088,4161183782),(1092,32039854985043497856811012),(1096,4026966052),(1099,66527634972742),(1101,69827377856604),(1107,140750240481341),(1112,508960088904769544),(1113,508960088904769561),(1117,3557081110),(1125,4026966036),(1128,1153061706366836926),(1139,2147688455),(1146,127558516768901),(1147,47833453936662),(1151,14765490323),(1158,563017031214342189),(1164,47831507476500),(1168,4058752127208035762198),(1171,68725986926624),(1175,68723436593172),(1178,314470321470415540720478142508),(1179,21442624430087),(1184,69827377872990),(1186,1049457474527338644),(1187,9076870067985173766183),(1188,118760410349661),(1190,1013430876934627473),(1203,8302025743848468627606),(1205,56630687973398),(1206,495453140528324646),(1209,1639371844329447468),(1212,1116994974048518160),(1218,69827377872958),(1219,8523595835),(1224,68723436593188),(1225,5838979091),(1229,468430992672604201),(1234,47832111587335),(1240,62129588469840),(1243,16912310332),(1245,4612172457768168833068),(1249,8389484636),(1256,33853833920188962826453008),(1257,314470623812366244741155962896),(1258,468430990793490473),(1264,141295700902000),(1265,490926998093725742),(1266,572024229395554336),(1268,468418346275381273),(1270,22542136057876),(1274,8560329651540653170713),(1275,314470623664994976676175855620),(1277,436896995362414609),(1281,119860593524822),(1283,10847144909993683369990),(1285,69822545518633),(1288,119688342092277903713206338),(1294,1010196854899879905402200621122),(1295,68726725247067),(1297,508963388580823108),(1300,17114734823),(1303,17614360195764927892965315670062546948),(1309,20771479616315401206964439781539463174),(1334,56630687506451),(1337,14647174208971610841094),(1341,6979870728),(1342,8187830325),(1343,140202699489376),(1348,9445818456959444811921),(1351,5839020054),(1359,1153061708313141438),(1369,56627600588825),(1375,309519165997544756919495245870),(1382,495453140528414807),(1383,4612235519711314026566),(1389,2576128491667288936085707345477676),(1391,972861642084851847),(1392,2662693),(1394,69827377405997),(1399,14610330271413866733609),(1401,172884213875445636268416117091897860112430),(1406,572025879535558743),(1411,5838782483),(1415,6308945939),(1420,124809335308436),(1423,252559716987521837668862312452),(1425,508967238012510256),(1430,69825901322327),(1434,32040076413534073967444034),(1438,47832916992025),(1441,572025878663061566),(1447,56629010014249),(1451,544992182982221832),(1463,563000536124137532),(1465,887266306565677081),(1469,69827377856572),(1470,16980590828),(1473,572019281593335895),(1474,17614360195764928003663795611616092181),(1477,8523726907),(1481,68726725271643),(1482,68726724976693),(1487,7181320245),(1489,941309501288816657),(1492,572025878663061551),(1498,9445818456959444811981),(1502,2150173131189928839054456693186604),(1503,9298172442926566744188),(1505,141304357847136),(1507,60480119693319),(1513,69825095983126),(1515,1153061708514443439),(1520,4686035995257410584622),(1527,468425493705162760),(1529,563017030140936269),(1535,563012081197359145),(1544,1148554259388268664),(1557,1148555360443424943),(1560,14631420101),(1578,391850002898657289),(1597,8892407130847169839230),(1602,132506990731428),(1634,1013423728363749521),(1635,56630687637529),(1642,9076838540037728886919),(1651,110621398472192531379150926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539998 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1964104845b1475 0x27c2b882630afe 0x2a7c1dd88d10a8e 0x13ec31d82f9054e) (w 0x1164265879d0f86 0x36406b800d004e 0x1c741ed82a680e7 0x116430e807303d6)) (q (w 0x6c006804500d6 0x116094801b802a 0x200a035c01b1232 0x200a039c2050496) (w 0x1cc03540958116 0x1ae006801b002a 0x1ce1a983590099 0x18204fc9190251))) (q (q (w 0xcc444b80fb151e 0x1ac04f8061801a 0x1ae00d8015091a 0xd2c1ca83c50cfd) (w 0xbb40888b1f0446 0x2cf400e8bd31176 0x35c06c84fb01f6 0x341d287df047e)) (q (w 0x2f4c17584a0813f 0x36407d8b3d056a 0x8fc04f83a501ae 0x1ac246800d0fbe) (w 0x3400d8015012a 0x1ea408680cc813f 0xcc42a480f91242 0x6c3ef8095013e)))) (q (q (q (w 0x1ac06c800d09f6 0x1e603c801c812b 0x222436587630691 0x3427d82cd013f) (w 0x9942f7830c815f 0x16c05780470eae 0x24341d280d701b2 0x176403b82cd014e)) (q (w 0x11e03c800d09f6 0x11c02dcc5514f5 0x194a023c00d09f6 0x1b6c391878d0076) (w 0x1cc1e78441058a 0x11c4d889c3136e 0x16c2f880d701b2 0x7201dc00d09f6))) (q (q (w 0x1fd402d801d80ba 0x28401d800d09f6 0x123400d806b012a 0x1234030403b802a) (w 0x6c00a80950076 0x11e31d87188077 0x17631d82f9153d 0x8fc307848d0039)) (q (w 0x54050800d0fbe 0x54023801b0076 0x3400d803b09f6 0x121417c821880d7) (w 0xf3c39140798b9a 0x13ec246801d1362 0x88204ac60f001a 0x96459e801d05d2))))) (q (q (q (q (w 0x183c246863b012a 0x11402d800d0116 0x6c01d84fb002a 0x18400681e5001a) (w 0x54246801b00d6 0x76086801e8037 0xd1a00fca0b0121 0xee1b28153078e)) (q (w 0xbac56d80458cfa 0x34c0e487fd091e 0xa74031893708ce 0x8441118b1f0832) (w 0x3ec59e88bb05d2 0x1fa43d7848d04c6 0x3404587fb0fc2 0x5409480d701b2))) (q (q (w 0xed202dc01b0f8e 0x5643d483110df6 0x1fec030c919056a 0x1ebc3f4800d0116) (w 0x16e00d87c700b6 0x2612035c01b0f8d 0x165c49a885709b6 0x13d41148b2d0fe6)) (q (w 0x246006892f0662 0x11e00684f5008d 0x1b2c06c82c1013d 0x8a459687f30122) (w 0x34536833109ea 0x24402387fc8123 0x54035808b0ff6 0x16c00d87e90f5e)))) (q (q (q (w 0x8143a4401b801a 0x40808a06808f 0x19c413183610006 0x1d04465845b0d16) (w 0x11c2ec80e10036 0xd2202dc01b002a 0x942d88a07081e 0xd840ad8001028e)) (q (w 0x116c345821704c6 0x16c2ec80e11196 0x11c3a0800d070a 0x1d2a02dc01b002a) (w 0x5439f805b006e 0x59400b40378036 0x6c39d40179122 0xfb41668af280b7))) (q (q (w 0x56c06d85b10046 0x5c163845b0cd6 0x12340bd8689000e 0x183c01b874100fe) (w 0x98c3a2890d074a 0x341c2805b01c2 0x6c00a80470bb2 0x1d2c31d8078802f)) (q (w 0x6c39f8015002e 0xcc41c28056802f 0x6c00b874502e6 0x1ba01bc05b001a) (w 0x5431d82f90082 0x3400d83850996 0xdc3a5805b002e 0x121c38840158036)))))) (q (q (q (q (q (w 0x340f28014802f 0x6e01e87cc802b 0x1f2a01bc0c70025 0x14a01ec0150a7a) (w 0x2cf4020c64f05d2 0x1f640068083008f 0xf400a808b007e 0x15741c74053801a)) (q (w 0x14c40180578b9a 0xf40458083052e 0x14e050800d002a 0x27da028c0510f99) (w 0x11ac1cc405b8196 0x249c4f280870aae 0x1254019406b8bb2 0x224443380d901ae))) (q (q (w 0x2b9413185d91196 0x10bc1aa8ce68067 0x35c01a40798d9a 0x56c2d880790006) (w 0xcc163845b03a2 0x98c0bd86ff00d6 0xe2ec80e115ca 0x1bfc38084210435)) (q (w 0x384572806b11ce 0xe5c04340338bb2 0x1fc3e18002806b 0x5402985750f7e) (w 0x1fc00f80328007 0x34280807702ce 0x14c00a85750f86 0x32001c7bf0006)))) (q (q (q (w 0x7e00a85750352 0x18c01d40038006 0x88c23a8bbd0cfa 0x16c247865f126e) (w 0x36406b8bd31176 0x3ec59e80e10fa2 0x176401f812915ca 0xc02980150aea)) (q (w 0x1145de403380fe 0xee57285d9091e 0x26dc327825b114d 0x11d403189370076) (w 0x16c1748b1f0446 0x36406b8bd31176 0x4a407d8b3d01c2 0x12342ba85d90be2))) (q (q (w 0x14c00a807f0066 0x2bf43e840338006 0x15d4030803b8a36 0x1b8c039403f80fe) (w 0xad403089190f52 0xcc01f848d00fe 0x542ba800300a6 0xce2ba801a8007)) (q (w 0x1f201fc003002a 0x1f6a022c7f50f76 0x1163f38045008e 0x1f743d2807d0f9d) (w 0x11c5148014808f 0x11e01f800300a6 0x2f5c12d82f909a9 0x11402384850c6e))))) (q (q (q (q (w 0xfc0018053002a 0x73c0e58524808b 0x18448c8b3d0842 0x542ba807f056a) (w 0xfc022800300a6 0xfe16380708007 0xd82022c2631709 0x176453e80450196)) (q (w 0x98c27a821315ca 0x4dc44d4047801a 0x51c1a683c3092a 0x86c02387b9021e) (w 0x13d41098697008a 0x176453e8ae504c6 0x1b4201fc00d007e 0xa3408980d70f52))) (q (q (w 0x26145e384d70922 0x14744e186c7173e 0x13d401f83590a36 0xfe00685d914fa) (w 0x226c4a084cd0619 0xf1c36481371726 0x51c1a4834d065e 0x86c3dc810f02a6)) (q (w 0x1a6c34b80470cfa 0x98c27a8213125e 0x342ec8a7d15ca 0xdf42a9842c808f) (w 0x2e541888b8b0b1a 0x1f440238045058e 0x84c5728a7d007e 0x176400684f504c6)))) (q (q (q (w 0x5401e80030aea 0x14c450f401f803e 0xd341e18495011a 0x51c03686fb04e2) (w 0x13d4517869d0572 0x85c0f68263125e 0x6a01ec00d1196 0x7e00a8575003e)) (q (w 0x232a01fc24b0019 0x98c07d82170aaa 0x2cf426d803c808b 0xcc444b8a6d09ea) (w 0x225c2ba8045001a 0x13d4122800d0662 0xaf201ec03f001a 0x16ac1f683a100b2))) (q (q (w 0x13d440a896b1242 0x740068a6d0662 0x15d401f803d01b2 0x1fc00684f50662) (w 0x760018015003e 0x340c286050d3d 0x7e00684f500fe 0xca01ec42f0b61)) (q (w 0x740018015003e 0xe001801d198e 0x7646581ed042d 0xd1a00fc0030e75) (w 0x281c207840d006a 0x40a380250b62 0x24bc34b800502b6 0x1c37f8263042e))))))) (q (q (q (q (q (q (w 0x1764070817b0d12 0x51c01183468003 0x1a5c25c8523072e 0x3844c3826d010e) (w 0x1044c240058bb2 0x11d423785570e7a 0x5ec37f8001000a 0x1fc2ba85d901c2)) (q (w 0x6d43a482970e82 0x7c00a80030e7e 0x16514873e8003 0x2003c0150006) (w 0x1d24003874b15ca 0x6001801f036a 0xbac4c884e10521 0x9bc1cc400784c6))) (q (q (w 0x2cb419887f30452 0x1d0403f800d09ea 0x34000801f02e6 0x10dc29740238006) (w 0x76417c806f01fa 0x427a801f0006 0x5431c825b001a 0x8e00180230e96)) (q (w 0x34001817315ca 0x5ac3344025803e 0x76400e889101fa 0x1bc164800d09ea) (w 0x943a5863905f2 0x13d40b980150046 0x7c00680030002 0x11145b783448003)))) (q (q (q (w 0x79400040038786 0x2e41884001801a 0x161a00ac00d0a02 0x7631b80b702ea) (w 0x1f0a00fc0270f7d 0x22c00f4023847e 0x342778066804b 0xce2228a1c804f)) (q (w 0x14a41b940358c0e 0x26445ca844102ca 0xa3c000403f8622 0xe0417980188083) (w 0x10c413d40198c9e 0x116000810904f2 0x438e80e70061 0x98c07f80448063))) (q (q (w 0x4084859c808f 0x98c13d82790052 0xf34034834c8053 0x11c219852e80a7) (w 0x13d40ec80010212 0x23fc1e44059801a 0x3404584630e3a 0x1aa410b405b8002)) (q (w 0x261c58782411122 0x408489a508de 0x282c131800d0046 0x14f43e340618082) (w 0x89a031c0610f96 0x121c17a8143105e 0x4b4018871d00b6 0xb84231813d03d6))))) (q (q (q (q (w 0x183c000848d01ce 0x1843e580630aea 0x1202018c00d0082 0xb74041802908ce) (w 0x1fec01080ab058a 0xc4401804113c2 0x400680e70f96 0xac420788b080b7)) (q (w 0x198410b86a70336 0x220441589930cd2 0x1fc17e8081169e 0x269401180010212) (w 0xf2c21a831d04c6 0x1372011c00d0082 0x20c25b8b230b9a 0x16445d81990336))) (q (q (w 0xf2c01180471122 0x343e5804100b6 0x142011c0311006 0x10401880230116) (w 0x107400c4023801a 0xca41b58c308033 0x1e34162852f0186 0x1c3c3958adf129a)) (q (w 0x39c0df8459063e 0x2694000841d0212 0x643fd804104c6 0x7c012800100be) (w 0xd3200cc023001a 0x226c298897306ee 0x8e03f81dd0066 0x4c405f83d71405)))) (q (q (q (w 0x249c1db40258ba2 0x1bdc011807502a2 0x1a6c32e869d0cfa 0x4084807f002a) (w 0x54405640158082 0x1a6c34e867d004e 0x8e000810900fe 0x40848007125d)) (q (w 0x282c1bd8014800f 0xb4c01140158082 0x1c00a807b0796 0x1041bd8a0b0bb2) (w 0xf8a00ac7c3001a 0x98c16284bb0262 0x20ac02180448047 0x20bc19c402784c6))) (q (q (w 0xbbc01f8329064a 0xa1438e8023004e 0x39c3e1837b0b9e 0x10400d87cd0002) (w 0xbe41e58435001a 0x10400a87cd0036 0x148c3864015801a 0x205c14687990832)) (q (w 0x2c3c34b81fd0cb2 0x2d0c237803b000e 0x12341bd807f1416 0x1e0208263134a) (w 0x51c43b805313a1 0x12ec07e84b903fa 0x98c03f82c708b6 0x1122011c04106f6)))))) (q (q (q (q (q (w 0xbbc2368311088a 0x11c01380290f32 0x1041bd807f0046 0xa7c01a4023800e) (w 0x69403a8151124e 0x1984329820d0cee 0x26c583888102d2 0x42403f802302fe)) (q (w 0x10413189a50002 0x40848039002a 0x8e00a80070082 0xdb45668a290fb9) (w 0x8c28d851d0fea 0x259a003c015000e 0x40c00980090606 0x116415d832903f6))) (q (q (w 0x17c20e80e7037e 0x600c80070002 0x1e2e881310025 0x10400685010001) (w 0xaba004c1b10003 0x924185400d8002 0x56000845900aa 0xbc43ec80d50c9e)) (q (w 0x28a440189f51232 0xabc126850305b2 0x400487490f96 0x13f40428b828033) (w 0x2ea011c09700ee 0x120c0518cc504a6 0x1c3c680cf177e 0x422c80550ba2)))) (q (q (q (w 0x1edc5e980230fb2 0xabc48c80d50fe2 0xb3a011c00101f6 0x1c2e28c2b0192) (w 0xc7c02a8405014a 0x35424687ab0846 0x200c2e680771232 0x173c142872b0046)) (q (w 0x93400c87fb09fa 0x1f2c0048749055e 0xb5c00840278002 0x4631d848505f2) (w 0x200c2e680270fb2 0x934142872b0046 0xabc00c87fb09fa 0x243a485cf0f96))) (q (q (w 0x8e29e80198002 0x1eac18f846308a1 0x12342e7842300ee 0x3401187c709fa) (w 0x2400c808b0e76 0x64045801f0002 0x2df416f84088033 0x118c07782db10b6)) (q (w 0x118c07788290002 0x1ffc10284230002 0x1a4200cc0190012 0x6600c801f8002) (w 0x8e00081b10e75 0x6144ea81df09b1 0x140439f82e50662 0x110c0d38162804f))))) (q (q (q (q (w 0x2fcc5f080ef0882 0x11bc5a18ba915fa 0x52014c0010bb2 0x56000864f01de) (w 0x12b418f8ba30e21 0x7cc0cf84071512 0x166422086628063 0x2ed40184033895a)) (q (w 0x157c0194031833e 0xc6280803107a6 0xce241847f006d 0x13142ca83ff095d) (w 0x8dc141830b190a 0x1cf432780330062 0xb6428182f10052 0x140401384cb096e))) (q (q (w 0x6c403f80190aea 0x5a013c0010046 0x2afc118812d07a2 0x1104221830b027a) (w 0xba45f080ef00aa 0x2ea403d8651130e 0x17c4246846f1686 0x1d142ec860f00fe)) (q (w 0xe2200bc0010362 0xa627e807f0a92 0x1e0008055000d 0x9a4148840d0a3d) (w 0x11cc2ec807f15e6 0x104415680648063 0x14ac56782cd16f6 0xa42ec88090062)))) (q (q (q (w 0x13f41c48551074a 0x56c577403180fe 0xa3414481a50b62 0xb3457983ed17a6) (w 0x154401882eb00ca 0x5c01483a50712 0x8c013874509fa 0x340d887410e8e)) (q (w 0x400c85d900fe 0xc4f185fa802f 0x156437f8699088a 0x27544cd84db0b4a) (w 0xcc44b6846d08d2 0x140403f818509d6 0x251c14a40038002 0x5e447a402391ee))) (q (q (w 0x40d940278002 0x15d400180048053 0xe3a5873b0e82 0x266c33385a506c9) (w 0x1fc19884eb1446 0x20a431540058796 0x127424485690882 0x17340778151000e)) (q (w 0x1cfc054800105f2 0x2741428711000a 0x108c00187450796 0x1d0403f873d0a02) (w 0x5c3a5873b0032 0xe01480090e8e 0x7431b80ab0e7d 0x151c02e40058e76)))))))) (q (q (q (q (q (q (w 0x1cec28084cb05ca 0x1cfc2e680108063 0x1d1414287110062 0xa40018501000a) (w 0x5c00487470e96 0x13c09c40038002 0x2c62002c0fb00fe 0x17c407780c9038e)) (q (w 0x2600085c30032 0x5e28180570fb5 0x1bfc37786d50079 0x7744c288090aae) (w 0x6143e040298bb2 0x1fc4f681170816 0xc600080770a02 0x60430281e713a5))) (q (q (w 0x14040c28ab316ae 0x2b84191403380ee 0x27a4016836502de 0x2acc5ab80330162) (w 0x176403b8501030a 0x6401887c10002 0xa400d402d8036 0x102c0bf828d0516)) (q (w 0x1fc4f68117018a 0x132c03b85010032 0xfa2014c001005a 0x224024804b10e2) (w 0x1c012855f0146 0xbc4077805504be 0x424246814f0e3a 0x12dc281802705b2)))) (q (q (q (w 0x52012c0010c1e 0xb6401287bf05e2 0xb4014801b0002 0xd0c26b401b8f8e) (w 0x152430281650556 0x13f403f81851566 0x642ba81950f82 0x96001800d0036)) (q (w 0x2f840c38a731421 0x403f8867026a 0xa407789488053 0x1eac2118bff063e) (w 0x42424683cb1166 0x176416680a703ba 0x43e184fd00ee 0xee42b681e28053))) (q (q (w 0x28c096833d011e 0x1e340a0848307aa 0x15422c800703ee 0x1efc016c00101de) (w 0x94265871d0052 0x6c00c84fd050a 0x1322012c003001a 0x1eac18f84c50012)) (q (w 0x121404940098aea 0x1efc13582f900ba 0x5940f382330012 0x1f040c28ab316ae) (w 0x1f0c03b8575032a 0x6c27e80250f9a 0x1292004c003001a 0x29417c80070ad2))))) (q (q (q (q (w 0xc7c07780550262 0x42424687ab0846 0x1f342e6807709fa 0x443df40298002) (w 0x1c7400485cd0052 0x13f414280250f9a 0x400680030036 0x123401d80048013)) (q (w 0xa1c0bb82f0800b 0x5422c82490c9e 0x3543f087cf00aa 0xd945f740118002) (w 0xd944f4401b966a 0x226c0f881bd06ee 0x52012c5010bb2 0x1fa43e8861905d2))) (q (q (w 0x14012801b0a36 0x1fc280807703ba 0x6407d8bd30bb2 0xf2c1b6877c800b) (w 0x562ba807f1686 0x19e436e804d0d31 0x45c166801502a6 0x13f40c78077050a)) (q (w 0x1fc2ec8bd3000a 0xc00480fb001a 0x15401040058032 0x5600087e10fce) (w 0x16e42e6802f01b9 0xaec0fd8c7b0826 0x6e0008503096e 0x16f42df8945043d)))) (q (q (q (w 0x122420980218c56 0xbe42e680070ad2 0x6c3fe872700aa 0x27ec2118015096e) (w 0x3546638109091a 0x2400680051232 0x45a00ac0010006 0xa1a008c0770022)) (q (w 0x6e432780550936 0x35400b801d005e 0x9840af40178002 0x1ff43ea8bc3027e) (w 0x45c06a8501002e 0x331c48c801100ee 0x3400a800101f6 0x4600280030012))) (q (q (w 0x2224220852b1375 0xc7c01584090466 0x1eac2118bff0016 0x12343cc83cb06da) (w 0x15d407d810900fe 0x25c663807709fa 0x2e000891901aa 0xe3c1748a7f0041)) (q (w 0x7ec00985690046 0x173425b80550576 0x4243ed87cf0846 0x35407d8cc7000a) (w 0x24008800b1232 0x400c8003001a 0x18ec10580068017 0x1e3f3872108b2)))))) (q (q (q (q (w 0x4fa00ac02d0e59 0x431d85cd0502 0x140058007002a 0x35427e8285198e) (w 0x3400480111232 0x1e3e480058006 0x224025833d07d1 0x97c1eb80be8013)) (q (w 0x2407d83e10e52 0x12dc281855f004e 0x4c0068cc70fc6 0x123421182bb03f6) (w 0x140018109000e 0x25e2004c00101de 0x1542de830b001e 0x19441f0822d05d2))) (q (q (w 0x17c4307846f1686 0x123421180ef01f6 0x243fc83cb0212 0x1400380030032) (w 0x4ac0b0400b8002 0xb3c25e8cd50d9e 0x16fc05280c9043e 0x304402a82f90c56)) (q (w 0x2c40085cd0ad2 0xaec0fd80130012 0x12dc084848d0846 0xc0038cc70fc6) (w 0x40778005001a 0x10ec2af80128013 0x97c1ef8a890b42 0x1540fb81410132)))) (q (q (w 0xb6428180270c9e 0x1c66387e3096e 0x83c22c800d0006 0x3bc00280090fae) (w 0x2dcc3aa400b8002 0xb43948099079e 0x1b5c07587f909fe 0x83c22c80550282)) (q (w 0x2c00487d701de 0x1f8c25b80190be2 0x340018007198e 0xf8001000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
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
  intro h15 h27 h28 h36 h44 h58 h59 h64 h78 h79 h92 h96 h100 h106 h107 h114 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2539998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4166,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1110 85),(R (R u106 Z2164 106) u122 122),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z178,(R u92 Z1325 92),Z2416,Z3488⟩,⟨(R Z534 u15 15),(R u96 (R u92 Z1637 92) 96),(R u36 Z2667 36),Z3821⟩,⟨Z943,(R u101 Z1933 101),(R (R Z2881 u64 64) u184 184),Z4031⟩⟩,⟨⟨Z35,(R u85 Z1159 85),Z2268,Z3258⟩,⟨(R u79 Z334 79),(R u96 (R u92 Z1437 92) 96),Z2466,Z3546⟩,⟨(R u92 Z605 92),(R u36 Z1725 36),(R u101 (R u85 Z2736 85) 101),Z3911⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1972 37),Z2910,Z4085⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1213 96),Z2329,(R u96 Z3303 96)⟩,⟨(R Z405 u80 80),(R u85 Z1493 85),(R (R u114 Z2588 114) u122 122),Z3642⟩,⟨(R (R u78 Z723 78) u80 80),(R u36 Z1825 36),(R u114 Z2797 114),Z3934⟩,⟨(R u21 Z1045 21),Z2019,(R u121 Z2942 121),(R Z4126 u107 107)⟩⟩,⟨⟨Z149,Z1235,(R u106 (R u78 Z2373 78) 106),Z3327⟩,⟨(R u106 Z489 106),(R u96 (R u78 Z1542 78) 96),Z2641,Z3747⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1891 101),Z2839,Z4007⟩,⟨(R u85 Z1073 85),(R Z2058 u100 100),(R u57 Z3118 57),Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1129,(R (R u106 Z2169 106) u122 122),(R Z3207 u122 122)⟩,⟨(R Z191 u100 100),(R u27 Z1353 27),(R u79 Z2428 79),Z3500⟩,⟨Z565,(R u96 (R u92 Z1650 92) 96),Z2678,Z3825⟩,⟨(R u27 Z954 27),(R u101 Z1937 101),Z2888,Z4037⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1169 85),(R u37 Z2281 37),Z3262⟩,⟨(R u79 Z346 79),(R u92 (R Z1444 u91 91) 92),(R Z2483 u80 80),Z3603⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u114 (R u106 Z1758 106) 114),Z2753,Z3915⟩,⟨Z1016,(R u101 Z1986 101),(R u57 Z2925 57),Z4092⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1217 96),(R (R Z2354 u14 14) u42 42),Z3307⟩,⟨(R u1 Z420 1),Z1518,(R (R u114 Z2593 114) u122 122),Z3663⟩,⟨(R (R u79 Z774 79) u80 80),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2811,Z3938⟩,⟨(R u21 Z1050 21),Z2025,(R u121 Z3026 121),(R Z4130 u107 107)⟩⟩,⟨⟨(R u36 Z154 36),(R u57 (R u27 Z1248 27) 57),Z2383,Z3412⟩,⟨(R u106 Z500 106),Z1553,Z2645,Z3755⟩,⟨Z897,(R u101 Z1896 101),Z2849,Z4012⟩,⟨(R u21 Z1078 21),(R Z2063 u100 100),(R u121 Z3143 121),Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1140 21),Z2188,Z3225⟩,⟨(R u78 Z288 78),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2439,Z3506⟩,⟨Z576,(R u37 (R u1 Z1672 1) 37),(R u114 Z2686 114),Z3895⟩,⟨Z972,Z1957,Z2897,Z4044⟩⟩,⟨⟨(R u65 Z65 65),Z1182,(R u37 Z2291 37),Z3295⟩,⟨Z373,(R u21 Z1456 21),(R Z2487 u80 80),Z3610⟩,⟨(R u78 Z704 78),(R u36 Z1773 36),(R Z2776 u50 50),Z3921⟩,⟨(R u92 Z1023 92),(R u101 Z1996 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4096⟩⟩,⟨⟨(R u65 Z126 65),Z1221,(R u106 Z2361 106),Z3311⟩,⟨(R u65 Z443 65),(R u96 (R u78 Z1529 78) 96),Z2610,Z3670⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u37 Z1874 37),Z2815,Z3983⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2031,(R u92 Z3096 92),Z4135⟩⟩,⟨⟨Z158,Z1288,Z2390,Z3425⟩,⟨Z512,(R u96 (R u79 Z1582 79) 96),(R u36 Z2653 36),Z3769⟩,⟨(R u114 Z922 114),Z1905,Z2855,Z4020⟩,⟨(R u21 Z1085 21),(R Z2086 u42 42),Z3158,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1144 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z296 u69 69),(R u96 (R u92 Z1432 92) 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3522⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z3904⟩,⟨Z990,(R u37 Z1961 37),Z2906,Z4048⟩⟩,⟨⟨(R u65 Z71 65),Z1198,(R u101 Z2311 101),(R u96 Z3299 96)⟩,⟨(R Z400 u80 80),(R u85 Z1475 85),(R u114 Z2579 114),Z3633⟩,⟨(R (R u78 Z718 78) u80 80),Z1785,(R u114 Z2792 114),Z3927⟩,⟨(R u92 Z1033 92),Z2009,(R u121 Z2938 121),Z4100⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1225 96),(R u106 (R u78 Z2368 78) 106),Z3321⟩,⟨Z473,(R u96 (R u78 Z1538 78) 96),(R (R Z2618 u59 59) u179 179),Z3706⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1885 37),Z2830,(R Z3997 u107 107)⟩,⟨(R u85 Z1064 85),Z2051,(R u57 Z3106 57),Z4139⟩⟩,⟨⟨Z162,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2406 u15 15),Z3470⟩,⟨Z521,(R u96 (R u79 Z1589 79) 96),(R u36 Z2657 36),Z3816⟩,⟨(R u114 Z929 114),(R u37 Z1910 37),Z2863,Z4027⟩,⟨(R u85 Z1106 85),(R u106 Z2148 106),Z3178,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4167,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1111 85),(R (R u106 Z2166 106) u122 122),Z3198⟩,⟨Z179,(R u92 Z1326 92),(R u79 Z2417 79),Z3489⟩,⟨(R u79 Z539 79),(R u96 (R u92 Z1639 92) 96),(R u114 Z2674 114),Z3822⟩,⟨(R u27 Z944 27),(R u101 Z1934 101),(R (R Z2884 u64 64) u184 184),Z4032⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1166 85),(R (R Z2274 u100 100) u107 107),Z3259⟩,⟨(R u79 Z335 79),(R u96 (R u92 Z1438 92) 96),Z2472,Z3548⟩,⟨(R u92 Z611 92),(R (R Z1737 u42 42) u50 50),(R u101 (R u85 Z2742 85) 101),Z3912⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1974 37),Z2911,Z4086⟩⟩,⟨⟨(R u1 Z102 1),Z1214,Z2332,Z3304⟩,⟨Z406,Z1496,(R (R u114 Z2589 114) u122 122),Z3644⟩,⟨(R (R u79 Z771 79) u80 80),(R u36 Z1831 36),(R u114 Z2798 114),Z3935⟩,⟨(R u21 Z1046 21),(R u36 Z2022 36),(R u121 Z2943 121),(R Z4127 u107 107)⟩⟩,⟨⟨(R u36 Z150 36),(R u57 (R u27 Z1239 27) 57),(R u106 (R u78 Z2374 78) 106),Z3328⟩,⟨(R u106 (R u78 Z492 78) 106),(R u78 Z1543 78),Z2642,Z3749⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1892 101),Z2840,Z4008⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2059 u100 100),(R u121 Z3132 121),Z4151⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1130 21),Z2181,(R Z3209 u122 122)⟩,⟨Z247,(R u27 Z1355 27),(R Z2429 u107 107),Z3501⟩,⟨Z566,(R u96 (R Z1656 u80 80) 96),Z2680,Z3854⟩,⟨(R u27 Z956 27),(R u101 Z1938 101),Z2889,(R Z4040 u107 107)⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1170 85),(R u37 Z2284 37),Z3263⟩,⟨(R Z349 u69 69),(R u21 Z1449 21),(R Z2484 u80 80),Z3606⟩,⟨(R u79 (R u78 Z645 78) 79),Z1765,Z2767,Z3916⟩,⟨(R u92 Z1017 92),(R u101 Z1987 101),(R u57 Z2926 57),Z4093⟩⟩,⟨⟨(R u65 Z117 65),Z1218,(R u106 Z2356 106),(R u96 Z3308 96)⟩,⟨(R Z429 u137 137),(R (R Z1521 u14 14) u32 32),Z2594,Z3665⟩,⟨(R (R u79 Z775 79) u80 80),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2812,Z3939⟩,⟨(R u21 Z1052 21),(R u36 Z2028 36),(R u121 Z3027 121),(R Z4131 u107 107)⟩⟩,⟨⟨Z155,(R u57 (R u27 Z1251 27) 57),Z2385,Z3415⟩,⟨(R u106 Z501 106),(R u27 Z1566 27),Z2646,Z3756⟩,⟨Z900,(R u101 Z1898 101),Z2850,Z4014⟩,⟨(R u21 Z1080 21),Z2064,(R u121 Z3144 121),Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1141 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3227⟩,⟨(R u78 Z290 78),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2444,Z3517⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),(R u114 Z2688 114),Z3899⟩,⟨Z981,Z1958,Z2898,Z4045⟩⟩,⟨⟨(R u65 Z67 65),Z1189,(R Z2299 u173 173),Z3296⟩,⟨(R Z376 u136 136),(R u21 Z1458 21),Z2488,Z3611⟩,⟨(R u78 Z705 78),(R u36 Z1774 36),(R Z2778 u50 50),Z3922⟩,⟨(R u92 Z1024 92),(R u101 Z1997 101),(R u121 Z2935 121),Z4097⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1222 96),(R u106 (R u78 Z2362 78) 106),Z3317⟩,⟨(R u65 Z449 65),(R u96 Z1530 96),Z2613,Z3697⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u37 Z1876 37),Z2823,Z3984⟩,⟨(R u85 Z1060 85),Z2045,(R u92 Z3098 92),Z4136⟩⟩,⟨⟨(R u36 Z159 36),Z1294,Z2394,Z3443⟩,⟨(R u27 Z515 27),(R u96 Z1583 96),Z2654,Z3773⟩,⟨(R u114 Z924 114),(R u37 Z1906 37),Z2856,Z4021⟩,⟨(R u85 Z1103 85),(R u121 (R u106 Z2096 106) 121),Z3166,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1154 u151 151),(R u106 Z2261 106),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z326 u5 5) u15 15),(R u96 (R u92 Z1433 92) 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3524⟩,⟨(R u92 Z594 92),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37),Z3905⟩,⟨Z992,(R u37 Z1969 37),Z2907,Z4049⟩⟩,⟨⟨Z88,Z1201,(R u101 Z2317 101),(R u96 Z3300 96)⟩,⟨(R Z401 u80 80),(R u85 Z1478 85),(R u114 Z2580 114),Z3635⟩,⟨(R (R u78 Z719 78) u80 80),Z1791,Z2793,(R Z3930 u107 107)⟩,⟨(R u92 Z1035 92),Z2011,(R u121 Z2939 121),Z4101⟩⟩,⟨⟨Z139,(R u96 Z1226 96),(R u78 Z2370 78),Z3322⟩,⟨(R (R Z481 u14 14) u42 42),(R u96 Z1539 96),(R (R Z2619 u59 59) u179 179),Z3742⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R Z1888 u5 5) 37),Z2832,(R Z3998 u107 107)⟩,⟨(R u85 Z1065 85),Z2052,(R u57 Z3111 57),Z4140⟩⟩,⟨⟨Z172,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2408 u15 15),Z3471⟩,⟨(R u27 Z522 27),(R u79 Z1595 79),(R u36 Z2664 36),Z3817⟩,⟨Z930,(R u37 Z1911 37),Z2869,Z4028⟩,⟨(R u85 Z1107 85),(R u106 Z2152 106),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1112 85),(R (R u106 Z2167 106) u122 122),(R Z3205 u122 122)⟩,⟨(R Z189 u100 100),(R u92 Z1328 92),(R u79 Z2418 79),Z3491⟩,⟨(R u79 Z543 79),(R u96 (R u92 Z1643 92) 96),(R u114 Z2675 114),Z3823⟩,⟨(R u27 Z945 27),(R u101 Z1935 101),(R (R Z2885 u64 64) u184 184),Z4033⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1167 85),Z2276,Z3260⟩,⟨(R u79 Z343 79),(R u96 (R u92 Z1439 92) 96),Z2473,Z3598⟩,⟨(R Z613 u80 80),(R u114 (R u106 Z1755 106) 114),(R u101 (R u85 Z2745 85) 101),Z3913⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z1983 u167 167),(R u57 Z2923 57),Z4089⟩⟩,⟨⟨(R u1 Z103 1),Z1215,Z2343,(R u96 Z3305 96)⟩,⟨(R u1 Z408 1),Z1500,(R (R u114 Z2591 114) u122 122),Z3645⟩,⟨(R (R u79 Z772 79) u80 80),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2803,Z3936⟩,⟨(R u21 Z1048 21),(R u36 Z2023 36),(R u121 Z2944 121),(R Z4128 u107 107)⟩⟩,⟨⟨(R u36 Z151 36),(R u57 Z1242 57),(R u78 Z2375 78),Z3352⟩,⟨(R u78 Z496 78),(R u78 Z1545 78),Z2643,Z3752⟩,⟨Z883,(R u101 Z1894 101),Z2841,Z4010⟩,⟨Z1076,(R Z2060 u100 100),(R u121 Z3137 121),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1131 21),Z2183,(R Z3210 u122 122)⟩,⟨(R u78 Z284 78),(R u27 Z1358 27),Z2435,Z3503⟩,⟨Z567,Z1659,Z2682,Z3866⟩,⟨Z959,(R u101 Z1939 101),Z2893,Z4041⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1171 85),(R u37 Z2285 37),Z3291⟩,⟨Z353,(R u21 Z1452 21),(R Z2485 u80 80),Z3608⟩,⟨(R u79 (R u78 Z647 78) 79),(R u36 Z1770 36),Z2768,Z3917⟩,⟨(R u92 Z1020 92),(R u101 Z1988 101),(R u57 Z2927 57),Z4094⟩⟩,⟨⟨(R u65 Z118 65),(R u96 Z1219 96),Z2358,(R u96 Z3309 96)⟩,⟨(R u65 Z434 65),(R (R Z1524 u14 14) u32 32),Z2606,Z3666⟩,⟨(R u79 Z776 79),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2813,Z3981⟩,⟨(R u21 Z1053 21),(R u36 Z2029 36),(R u121 Z3036 121),(R Z4132 u107 107)⟩⟩,⟨⟨(R u36 Z156 36),(R u121 Z1268 121),Z2387,Z3417⟩,⟨(R u106 (R u78 Z503 78) 106),(R u27 Z1571 27),Z2647,Z3765⟩,⟨(R Z906 u50 50),(R u101 Z1901 101),Z2851,Z4016⟩,⟨(R u21 Z1081 21),(R u57 Z2076 57),(R u121 Z3150 121),Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1142 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3231⟩,⟨(R u78 Z291 78),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2450,Z3519⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 (R u1 Z1678 1) 37),(R Z2698 u100 100),Z3900⟩,⟨(R Z983 u91 91),(R u37 Z1959 37),Z2901,Z4046⟩⟩,⟨⟨(R u65 Z68 65),Z1192,(R u101 Z2304 101),(R u96 Z3297 96)⟩,⟨Z382,(R u21 Z1461 21),(R Z2511 u50 50),Z3613⟩,⟨(R u78 Z706 78),(R u36 Z1775 36),(R u114 Z2790 114),Z3923⟩,⟨(R u92 Z1026 92),(R u101 Z1998 101),(R u121 Z2936 121),Z4098⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1223 96),(R u106 Z2366 106),Z3318⟩,⟨Z459,(R u78 Z1536 78),(R (R Z2615 u59 59) u179 179),Z3701⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1879 37),Z2824,Z3991⟩,⟨(R u85 Z1061 85),Z2046,(R Z3099 u122 122),Z4137⟩⟩,⟨⟨(R u36 Z160 36),Z1296,Z2399,Z3445⟩,⟨Z516,(R u96 (R u79 Z1587 79) 96),(R u36 Z2655 36),Z3774⟩,⟨(R u114 Z925 114),(R u37 Z1907 37),Z2859,(R Z4024 u107 107)⟩,⟨(R u85 Z1104 85),(R u121 (R u106 Z2100 106) 121),Z3167,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1156 85),(R u106 Z2262 106),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z331 79),(R u92 Z1435 92),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3525⟩,⟨(R u92 Z599 92),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2719 21) 37),(R Z3908 u107 107)⟩,⟨Z995,(R u37 Z1970 37),Z2908,(R Z4083 u107 107)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1203 u32 32),(R u101 Z2320 101),Z3301⟩,⟨(R Z403 u80 80),(R u85 Z1487 85),(R u114 Z2583 114),Z3639⟩,⟨(R (R u78 Z720 78) u80 80),Z1810,Z2794,Z3931⟩,⟨Z1038,(R u36 Z2016 36),(R u121 Z2940 121),Z4102⟩⟩,⟨⟨Z141,Z1227,(R u78 Z2371 78),Z3323⟩,⟨(R (R Z484 u14 14) u42 42),(R u96 (R u78 Z1540 78) 96),Z2630,Z3743⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1889 101),Z2837,Z4000⟩,⟨(R u85 Z1066 85),Z2053,(R u57 Z3112 57),Z4148⟩⟩,⟨⟨Z173,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2411,Z3473⟩,⟨(R u27 Z528 27),(R u79 Z1599 79),Z2665,Z3818⟩,⟨Z936,(R u37 Z1913 37),Z2875,Z4029⟩,⟨(R u85 Z1108 85),(R u106 Z2154 106),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1128,(R (R u106 Z2168 106) u122 122),(R Z3206 u122 122)⟩,⟨(R Z190 u100 100),(R Z1339 u122 122),(R u79 Z2424 79),Z3495⟩,⟨(R (R Z562 u91 91) u107 107),(R u96 (R u92 Z1645 92) 96),(R u114 Z2677 114),Z3824⟩,⟨(R u27 Z953 27),(R u101 Z1936 101),Z2887,Z4036⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1168 85),(R u37 Z2278 37),Z3261⟩,⟨(R u79 Z344 79),(R u92 Z1440 92),Z2478,Z3601⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u106 Z1756 106),(R u101 (R u85 Z2746 85) 101),Z3914⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1985 101),(R u57 Z2924 57),Z4090⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1216 96),(R (R Z2351 u14 14) u42 42),(R u96 Z3306 96)⟩,⟨(R u1 Z415 1),Z1507,(R (R u114 Z2592 114) u122 122),Z3661⟩,⟨(R (R u79 Z773 79) u80 80),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2806,Z3937⟩,⟨(R u21 Z1049 21),(R u36 Z2024 36),(R (R u121 Z2945 121) u122 122),(R Z4129 u107 107)⟩⟩,⟨⟨Z153,(R u57 Z1245 57),Z2382,Z3384⟩,⟨(R u106 (R u78 Z498 78) 106),(R u78 Z1546 78),Z2644,Z3754⟩,⟨Z894,(R u101 Z1895 101),Z2842,Z4011⟩,⟨(R u21 Z1077 21),(R Z2062 u100 100),(R u121 Z3138 121),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1133 21),Z2185,Z3211⟩,⟨(R u78 Z287 78),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2437,Z3505⟩,⟨Z570,(R u37 (R u1 Z1666 1) 37),(R u114 Z2684 114),Z3868⟩,⟨Z969,(R u101 Z1941 101),Z2896,Z4043⟩⟩,⟨⟨(R u65 Z64 65),Z1180,(R u37 Z2287 37),(R u96 Z3294 96)⟩,⟨Z370,(R u21 Z1455 21),(R Z2486 u80 80),Z3609⟩,⟨(R u79 (R u78 Z648 78) 79),(R u36 Z1771 36),Z2769,Z3920⟩,⟨Z1022,(R u101 Z1995 101),(R u57 Z2928 57),Z4095⟩⟩,⟨⟨(R u65 Z125 65),Z1220,(R u78 Z2359 78),(R u96 Z3310 96)⟩,⟨(R u65 Z437 65),(R u96 Z1527 96),Z2607,Z3668⟩,⟨Z795,(R u37 Z1873 37),Z2814,Z3982⟩,⟨(R u21 Z1057 21),(R u36 Z2030 36),Z3052,Z4134⟩⟩,⟨⟨(R u36 Z157 36),(R Z1282 u91 91),Z2388,Z3424⟩,⟨(R u106 (R u78 Z504 78) 106),(R (R Z1577 u15 15) u32 32),Z2652,Z3767⟩,⟨(R Z908 u50 50),(R u101 (R Z1904 u69 69) 101),Z2852,Z4017⟩,⟨(R u21 Z1083 21),(R u57 Z2080 57),Z3155,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1143 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z293 78),(R u96 (R u92 Z1431 92) 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3521⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),Z2700,Z3901⟩,⟨Z989,(R u37 Z1960 37),Z2904,Z4047⟩⟩,⟨⟨(R u65 Z69 65),Z1195,(R u101 Z2310 101),Z3298⟩,⟨Z386,(R Z1470 u157 157),(R u121 (R u114 Z2516 114) 121),Z3632⟩,⟨(R u78 Z715 78),Z1782,(R u114 Z2791 114),Z3926⟩,⟨(R u92 Z1030 92),(R u101 Z2000 101),(R u121 Z2937 121),Z4099⟩⟩,⟨⟨(R u65 Z129 65),Z1224,(R u106 Z2367 106),Z3319⟩,⟨Z462,(R u96 Z1537 96),(R (R Z2616 u59 59) u179 179),Z3703⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1880 37),Z2829,Z3992⟩,⟨(R u85 Z1062 85),Z2047,Z3105,Z4138⟩⟩,⟨⟨(R u36 Z161 36),Z1305,(R Z2404 u15 15),Z3469⟩,⟨(R u27 Z520 27),(R u96 Z1588 96),Z2656,Z3810⟩,⟨(R u114 Z927 114),(R u37 Z1908 37),Z2862,Z4025⟩,⟨(R u85 Z1105 85),(R u106 Z2145 106),Z3168,Z4161⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1157 85),(R u106 Z2265 106),Z3239⟩,⟨Z333,(R u92 Z1436 92),Z2462,Z3545⟩,⟨(R u92 Z601 92),Z1712,(R u37 (R u21 Z2720 21) 37),Z3909⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1971 37),Z2909,(R Z4084 u107 107)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1206 u32 32),Z2325,Z3302⟩,⟨(R Z404 u80 80),(R u85 Z1490 85),(R u114 Z2586 114),Z3641⟩,⟨(R (R u78 Z721 78) u80 80),(R (R Z1813 u100 100) u107 107),(R u114 Z2796 114),Z3933⟩,⟨(R u21 Z1044 21),(R u36 Z2017 36),(R u121 Z2941 121),(R Z4124 u107 107)⟩⟩,⟨⟨(R u36 Z148 36),(R u96 Z1228 96),(R u106 Z2372 106),Z3325⟩,⟨(R u78 Z486 78),(R u96 Z1541 96),Z2639,Z3746⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1890 101),Z2838,Z4004⟩,⟨(R u85 Z1068 85),Z2057,(R u57 Z3117 57),Z4149⟩⟩,⟨⟨Z175,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2412 79),Z3475⟩,⟨(R u27 Z532 27),(R u96 (R u92 Z1633 92) 96),(R u36 Z2666 36),Z3820⟩,⟨(R u27 Z941 27),(R u101 Z1932 101),(R (R Z2880 u64 64) u184 184),Z4030⟩,⟨(R u85 Z1109 85),(R u106 Z2158 106),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4165⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
