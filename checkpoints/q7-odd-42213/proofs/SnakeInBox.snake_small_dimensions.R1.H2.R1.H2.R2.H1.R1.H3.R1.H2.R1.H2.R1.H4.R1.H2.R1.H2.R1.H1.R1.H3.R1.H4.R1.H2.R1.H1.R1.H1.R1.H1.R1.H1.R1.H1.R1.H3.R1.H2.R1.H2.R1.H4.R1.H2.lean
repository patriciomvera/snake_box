import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s2691754 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2064579) (lf 57349) (lf 57349)) (lf 1368103) (lf 1695949) (lf 9445818463007429755056)) (node (lf 92919001325703) (lf 7315267629) (lf 123709085556881) (lf 3178785)) (node (lf 30238247673875) (lf 32988906012708) (lf 6510338135) (lf 3342701)) (node (lf 14832279693) (lf 105015844126878) (lf 136905372803301) (lf 14362632278))) (node (node (node (lf 873787397950718084) (lf 126459138850916) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338443943) (lf 7315628109) (lf 17249018041)) (node (lf 96216999387271) (lf 3154436111) (lf 6174572564) (lf 3162411)) (node (lf 118208171548823) (lf 104465954168998) (lf 53332689952801) (lf 9664225296)) (node (lf 122608365592719) (lf 1630403) (lf 13429734148749317144652) (lf 123156577386536))) (node (node (node (lf 7231862348606289805445) (lf 2064619) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26391030824968) (lf 7449731143) (lf 67077592039486)) (node (lf 7674638256168252850312) (lf 1450033) (lf 136904298930391) (lf 3350935)) (node (lf 17593863946260) (lf 1116994424494424216) (lf 106993846205060452603936802) (lf 13087473688)) (node (lf 123705863954585) (lf 5839118407) (lf 62129856897071) (lf 15772057652))) (node (node (lf 13356032135) (lf 385069) (lf 5436465169) (lf 3326211)) (node (lf 1677893651) (lf 97318390276241) (lf 1810525) (lf 3277149)) (node (lf 155035032051730) (lf 16980091067) (lf 56631426072614) (lf 14362591318)) (node (lf 55528894308389) (lf 4765294601) (lf 62129856716849) (lf 14362894422)))) (node (node (node (node (lf 548871) (lf 14362173526) (lf 548871) (lf 548871)) (lf 30239321546759) (lf 1695939) (lf 811091)) (node (lf 92919001391241) (lf 12685025453) (lf 1008921229322190992) (lf 3326241)) (node (lf 47832447000599) (lf 103916265447589) (lf 12913153249393756520526) (lf 3285391)) (node (lf 990879889287708812) (lf 4094042145) (lf 1117024664621465768) (lf 15436374118))) (node (node (node (lf 2483200005) (lf 136354743648356) (lf 2483200005) (lf 2483200005)) (lf 127005875364007) (lf 14027432077) (lf 1007707)) (node (lf 96217938911367) (lf 4058562945784431820814) (lf 51682885648406) (lf 3309867)) (node (lf 100615985488019) (lf 101717107974313) (lf 53332622835744) (lf 125353990062096)) (node (lf 8191210140627843104910) (lf 5167947781) (lf 139104396091621) (lf 15771959336))) (node (node (lf 4764803079) (lf 101716168335497) (lf 4058707078566841466894) (lf 141303956250849)) (node (lf 1812111379) (lf 7583703087) (lf 136354476007638) (lf 3342663)) (node (lf 84122774184073) (lf 4228341811) (lf 59930162274341) (lf 126454038577176)) (node (lf 15100813457) (lf 5839052807) (lf 7449927727) (lf 12214362166))) (node (node (lf 1677795335) (lf 876603) (lf 7583965261) (lf 3178773)) (node (lf 3556974613) (lf 797232803100295312) (lf 139103322218715) (lf 3211615)) (node (lf 12550660251) (lf 1135011022429913260) (lf 131407143297191) (lf 1294443)) (node (lf 55528894275589) (lf 43985163288584) (lf 62129655382064) (lf 15302418532)))) (node (node (node (node (lf 1204357) (lf 16913186902) (lf 1204357) (lf 1204357)) (lf 56628540203047) (lf 1925339) (lf 2072825)) (node (lf 95117487743109) (lf 12684992653) (lf 679955) (lf 3309861)) (node (lf 10256777027746147745798) (lf 34638307581975) (lf 123710025162911) (lf 3187075)) (node (lf 990895282853150860) (lf 4161142816) (lf 909419) (lf 16644333688))) (node (node (node (lf 10000343173) (lf 131956831289446) (lf 10000343173) (lf 10000343173)) (lf 1384489) (lf 14832738445) (lf 8255299679)) (node (lf 927837191354310790) (lf 16040468655) (lf 122610110881991) (lf 3309873)) (node (lf 118209782210711) (lf 136901614297257) (lf 141302345441489) (lf 136349106503696)) (node (lf 53328528744465) (lf 6778626117) (lf 132507057627309) (lf 100067638165556))) (node (node (lf 9597689991) (lf 128104984289417) (lf 14966972615) (lf 3162371)) (node (lf 5570224147) (lf 3288670225) (lf 6241869907) (lf 3260747)) (node (lf 119309428007061) (lf 12685107355) (lf 59380406452260) (lf 136349643374616)) (node (lf 417827) (lf 98531217821735768159698950) (lf 132507192058031) (lf 125356540198966))) (node (node (lf 1677795333) (lf 1925293) (lf 6510223377) (lf 3227927)) (node (lf 99516071190675) (lf 3959857203) (lf 15101305037) (lf 3162467)) (node (lf 14698373275) (lf 4228309039) (lf 127558852591782) (lf 2064542)) (node (lf 95119098552453) (lf 647245) (lf 141303419314385) (lf 1925187)))) (node (node (node (node (lf 1335431) (lf 15772418144) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 6241787981) (lf 2072757)) (node (lf 13758472325) (lf 3288719399) (lf 6241689621) (lf 3227943)) (node (lf 100615582834835) (lf 34088551759894) (lf 1008928926708973774) (lf 10939924496)) (node (lf 122606218076303) (lf 581699) (lf 1958123) (lf 100066832859176))) (node (node (node (lf 13221601413) (lf 16108052592) (lf 13221601413) (lf 13221601413)) (lf 26940786647049) (lf 5436465223) (lf 8188182622)) (node (lf 114908697043081) (lf 12819226767) (lf 999917878962077846) (lf 3178813)) (node (lf 18143619768341) (lf 136901614182553) (lf 9445746397716005126304) (lf 92369177608216)) (node (lf 10805829785) (lf 125358017388738) (lf 8855504637150434525356) (lf 123157382692916))) (node (node (lf 11208351879) (lf 8560081976655523119240) (lf 8781650092566125265038) (lf 3252619)) (node (lf 10403111059) (lf 91882494582086001678942224) (lf 6376087579) (lf 3211601)) (node (lf 7969822190145161576596) (lf 4094124085) (lf 56631493189671) (lf 12080889908)) (node (lf 1351717) (lf 127008023044231) (lf 1076488969238724782) (lf 131953610063926))) (node (node (lf 2751668233) (lf 1053944579064430754) (lf 132506252353743) (lf 3195163)) (node (lf 99516071190661) (lf 92484965266054652776169490) (lf 1826911) (lf 3178861)) (node (lf 10403094669) (lf 4228309039) (lf 128108608659625) (lf 548899)) (node (lf 99517413499013) (lf 745551) (lf 9445818464107210014896) (lf 16107724912))))) (node (node (node (node (node (lf 155653) (lf 123159664394326) (lf 155653) (lf 155653)) (lf 30239724216359) (lf 1679555) (lf 1007715)) (node (lf 84122371432581) (lf 4094009381) (lf 132505178579089) (lf 3211553)) (node (lf 47830433718291) (lf 32988906012692) (lf 6510338127) (lf 3211631)) (node (lf 14832607381) (lf 4228358193) (lf 132506789388457) (lf 15033720928))) (node (node (node (lf 1409359877) (lf 15301697636) (lf 1409359877) (lf 1409359877)) (lf 100616656707719) (lf 14027432133) (lf 16712016089)) (node (lf 113809185431687) (lf 7449468967) (lf 1761367) (lf 3195179)) (node (lf 100615582834823) (lf 104465954168982) (lf 53332555735073) (lf 13087408144)) (node (lf 7010483411371519295630) (lf 1613893) (lf 13429734148749317144620) (lf 125355600674856))) (node (node (node (lf 1105927) (lf 136355548954736) (lf 1105927) (lf 1105927)) (lf 97318121824421) (lf 5302181903) (lf 141304224751857)) (node (lf 7674638256168252833928) (lf 3288719401) (lf 123709622509721) (lf 3211591)) (node (lf 13745371906056) (lf 4228358203) (lf 1876069) (lf 117657945423896)) (node (lf 123705863954577) (lf 6912860231) (lf 7584211023) (lf 131953475846196))) (node (node (lf 7305658333200028598407) (lf 483373) (lf 62128917192783) (lf 3350935)) (node (lf 3556941843) (lf 132503030833321) (lf 6510321755) (lf 3293533)) (node (lf 155037179535378) (lf 12685058221) (lf 60480052314150) (lf 15033679968)) (node (lf 55528088969221) (lf 5436399625) (lf 62129789829200) (lf 15033172035)))) (node (node (node (node (lf 548883) (lf 15772336214) (lf 548883) (lf 548883)) (lf 56628540153895) (lf 1794255) (lf 811059)) (node (lf 756683911430455428) (lf 11879686285) (lf 1080978823360118928) (lf 3178789)) (node (lf 47832446984211) (lf 846777897163456660) (lf 123710025195735) (lf 3309935)) (node (lf 990895282853200020) (lf 34088887386144) (lf 1117024664621449384) (lf 1335403))) (node (node (node (lf 4630683653) (lf 16913301604) (lf 4630683653) (lf 4630683653)) (lf 127005875298439) (lf 14832738501) (lf 1007675)) (node (lf 113810124955783) (lf 11879702695) (lf 47834259308566) (lf 3326251)) (node (lf 118208171532435) (lf 101717107974297) (lf 53332488618016) (lf 126453501706256)) (node (lf 8191210140627843072142) (lf 827461) (lf 132507057823917) (lf 131952670539816))) (node (node (lf 2617434119) (lf 128104984289445) (lf 14027448519) (lf 141304157634800)) (node (lf 3422724115) (lf 3288703017) (lf 136354006220952) (lf 3162443)) (node (lf 119309428007063) (lf 8254906427) (lf 59380406698052) (lf 10201423896)) (node (lf 123705863905425) (lf 6912794631) (lf 7449731119) (lf 13087719478))) (node (node (lf 2751537159) (lf 10994736881380318609442) (lf 62128917192781) (lf 3326229)) (node (lf 3556941829) (lf 1080961229026328744) (lf 15101305051) (lf 3293535)) (node (lf 14698143899) (lf 1564735) (lf 130857454854342) (lf 1925278)) (node (lf 88253503491431971867082756) (lf 4698177544) (lf 132507192107217) (lf 15435874371)))) (node (node (node (node (lf 1335429) (lf 125359358771296) (lf 1335429) (lf 1335429)) (lf 56628003266567) (lf 1053962173398220994) (lf 2040037)) (node (lf 11611021453) (lf 15906218125) (lf 6107619411) (lf 3326245)) (node (lf 10256777044238889312262) (lf 34088551858214) (lf 123710025097375) (lf 3219847)) (node (lf 122606352326811) (lf 4026925088) (lf 876643) (lf 2064419))) (node (node (node (lf 11074084997) (lf 136354877866086) (lf 11074084997) (lf 11074084997)) (lf 26940786663461) (lf 15906480269) (lf 8255299647)) (node (lf 1187857) (lf 12819226791) (lf 119311441649815) (lf 3195187)) (node (lf 118209782145159) (lf 136901614297241) (lf 9445746397716005191888) (lf 16912613392)) (node (lf 6509830169) (lf 5167947781) (lf 139104127590605) (lf 12080144436))) (node (node (lf 10134560903) (lf 128105521160329) (lf 16040714439) (lf 3187075)) (node (lf 3025491222364862709779) (lf 7583703081) (lf 8255152219) (lf 3293515)) (node (lf 119309428007049) (lf 12819325083) (lf 1062977070777794724) (lf 16912678936)) (node (lf 811043) (lf 127008023109831) (lf 131407143362735) (lf 126456051843126))) (node (node (lf 2751537157) (lf 1532079) (lf 7583965201) (lf 3277079)) (node (lf 12147925139) (lf 3557187603) (lf 16980386013) (lf 3228003)) (node (lf 120409073901723) (lf 516151) (lf 130857387475110) (lf 11275624488)) (node (lf 125905692598437) (lf 630851) (lf 141303419314353) (lf 1597547)))) (node (node (node (node (lf 1597575) (lf 131956428636256) (lf 1597575) (lf 1597575)) (lf 88859811120685952352403462) (lf 7315529805) (lf 1876149)) (node (lf 13758734477) (lf 4228259887) (lf 6174687300) (lf 3260711)) (node (lf 118207768879251) (lf 105015777091751) (lf 1843297) (lf 92368640737296)) (node (lf 122608365592731) (lf 680003) (lf 1941613) (lf 11274838056))) (node (node (node (lf 11074183301) (lf 16643981419) (lf 11074183301) (lf 11074183301)) (lf 26391030841380) (lf 6376005711) (lf 8188182590)) (node (lf 6493974569610265067656) (lf 16040583343) (lf 122060287959190) (lf 3244349)) (node (lf 13745439023113) (lf 1116994424628740264) (lf 9445746397715736690848) (lf 98966247473176)) (node (lf 10805829777) (lf 112163408068740) (lf 1957999) (lf 125356405981236))) (node (node (lf 13355835527) (lf 8560118005452542083208) (lf 1712209) (lf 3260675)) (node (lf 84672462880915) (lf 97318524493969) (lf 4501428942933745877018) (lf 3293521)) (node (lf 7969822186296669536392) (lf 4094074925) (lf 61029808136231) (lf 12215107638)) (node (lf 29140078370853) (lf 963883583311200390) (lf 1974385) (lf 136351656640566))) (node (node (lf 79790579942186610048679940) (lf 1417261) (lf 123709085573265) (lf 3244315)) (node (lf 12147925125) (lf 1482805) (lf 53332690034775) (lf 3244397)) (node (lf 12684845205) (lf 105015911309471) (lf 136905372803303) (lf 1335363)) (node (lf 125905692565637) (lf 745539) (lf 8892402629997261095088) (lf 16643981379))))) (node (node (node (node (node (lf 548869) (lf 125358687682646) (lf 548869) (lf 548869)) (lf 25841275035655) (lf 1794253) (lf 1007699)) (node (lf 92918464454789) (lf 7315234853) (lf 132506252353681) (lf 3277089)) (node (lf 30238247673863) (lf 29140413874196) (lf 6376087639) (lf 3244399)) (node (lf 14832607373) (lf 4228358177) (lf 136905372803241) (lf 15301640227))) (node (node (node (lf 2483101701) (lf 15772450916) (lf 2483101701) (lf 2483101701)) (lf 127005875314855) (lf 14832771277) (lf 16712016057)) (node (lf 96217938927759) (lf 4228243471) (lf 52232641372183) (lf 3244331)) (node (lf 118207768879239) (lf 101167352037526) (lf 53332622934096) (lf 117657408552976)) (node (lf 8191075032088930599054) (lf 630853) (lf 13429734148749316948012) (lf 126455112319016))) (node (node (node (lf 1543577607) (lf 16913399920) (lf 1543577607) (lf 1543577607)) (lf 101716705222823) (lf 7449862223) (lf 141304224751841)) (node (lf 1204243) (lf 62125695688745) (lf 136903762043033) (lf 3227975)) (node (lf 17593863946248) (lf 4094124083) (lf 59930162520101) (lf 123155503644696)) (node (lf 10805780625) (lf 5302181895) (lf 7584210991) (lf 136351522422836))) (node (node (lf 1122313) (lf 876589) (lf 53331750412305) (lf 3211529)) (node (lf 29138736029701) (lf 132503030833297) (lf 6510321741) (lf 3342685)) (node (lf 155037179789339) (lf 16980091061) (lf 131407277777095) (lf 15302115428)) (node (lf 29140078338053) (lf 5436383241) (lf 62129789829168) (lf 15033983072)))) (node (node (node (node (lf 9518817198302440767492) (lf 131955757547606) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613383) (lf 1925327) (lf 679987)) (node (lf 756688309476966532) (lf 15906250925) (lf 712787) (lf 3227941)) (node (lf 47832446984199) (lf 1499191) (lf 123710025195679) (lf 3342703)) (node (lf 990895282853200012) (lf 4161241136) (lf 1925227) (lf 1925283))) (node (node (node (lf 4630814725) (lf 15435915366) (lf 4630814725) (lf 4630814725)) (lf 8486285992611741450374) (lf 15906480325) (lf 17249050845)) (node (lf 113811198828687) (lf 12819243183) (lf 51682885550102) (lf 3178801)) (node (lf 118209782145171) (lf 136901614297269) (lf 141302345490649) (lf 15771762704)) (node (lf 1318945) (lf 565253) (lf 139104396091597) (lf 136350717116456))) (node (node (lf 4764917767) (lf 101716168319113) (lf 14966989007) (lf 141304157634784)) (node (lf 5570207763) (lf 62125695672361) (lf 136354476007576) (lf 3195211)) (node (lf 101715094446217) (lf 4501284810151336230938) (lf 59380406698020) (lf 15771828248)) (node (lf 303139) (lf 56630687948871) (lf 110620845065368920025317422) (lf 117659958689846))) (node (node (lf 13745036271621) (lf 1433773) (lf 53331750395921) (lf 3162391)) (node (lf 10182836929063844724740) (lf 1080961229026328720) (lf 16980353243) (lf 3318163)) (node (lf 12550627475) (lf 4228341815) (lf 130857454854310) (lf 16107421808)) (node (lf 88255274378863047984037892) (lf 5369282568) (lf 141303419363505) (lf 15436636262)))) (node (node (node (node (lf 1597573) (lf 126458870415456) (lf 1597573) (lf 1597573)) (lf 56628540137479) (lf 1679437) (lf 2039989)) (node (lf 13758505101) (lf 8707709976289488437388) (lf 5839151123) (lf 3162407)) (node (lf 10256777044238822162438) (lf 34088551858198) (lf 122610245099679) (lf 83572547584016)) (node (lf 122608365609119) (lf 1597507) (lf 1007723) (lf 2064547))) (node (node (node (lf 13221568645) (lf 16913317990) (lf 13221568645) (lf 13221568645)) (lf 22542605918217) (lf 8707854109071898083468) (lf 8255168575)) (node (lf 44533509398537) (lf 11745419407) (lf 122609976533143) (lf 3277107)) (node (lf 6715326495144419672198) (lf 101716973658265) (lf 8302034753247350751392) (lf 10604445720)) (node (lf 6509830161) (lf 6778560517) (lf 139104127590573) (lf 13087703092))) (node (node (lf 11208302727) (lf 6789194545579406164104) (lf 13893165199) (lf 3195139)) (node (lf 10134659219) (lf 62125695639569) (lf 6376087635) (lf 3342667)) (node (lf 6789122479188201341064) (lf 104466222637210) (lf 1892455) (lf 1335454)) (node (lf 1351843) (lf 118211393151111) (lf 1080995317913796782) (lf 12214689846))) (node (node (lf 1677860873) (lf 1925295) (lf 62128917192721) (lf 3293463)) (node (lf 10268876933) (lf 3959873587) (lf 16980353229) (lf 3309923)) (node (lf 981886983952621714) (lf 516143) (lf 132506789404901) (lf 12080930868)) (node (lf 99517145063557) (lf 745549) (lf 132506789224625) (lf 1925315)))) (node (node (node (node (lf 1335443) (lf 136354475212896) (lf 1335443) (lf 1335443)) (lf 100617059377319) (lf 6241755205) (lf 2039929)) (node (lf 918828891648401540) (lf 7449485359) (lf 6174687252) (lf 3309863)) (node (lf 87421443301511) (lf 105015777091735) (lf 53332690051153) (lf 98965710602256)) (node (lf 105014031999119) (lf 811075) (lf 62129722662989) (lf 13087604776))) (node (node (node (lf 13221666949) (lf 16644923512) (lf 13221666949) (lf 13221666949)) (lf 22542538801160) (lf 7449747535) (lf 8188051518)) (node (lf 7674566190327676371080) (lf 16040452239) (lf 118761685827734) (lf 3277117)) (node (lf 18143619768329) (lf 1116994424628740248) (lf 9445746396616225063072) (lf 100065759117336)) (node (lf 15100813471) (lf 125357547602052) (lf 7584211047) (lf 126455917625396))) (node (node (lf 11208417415) (lf 8560118009301034123400) (lf 6510223439) (lf 3293443)) (node (lf 1220629) (lf 132503030849705) (lf 14967087323) (lf 3342673)) (node (lf 7969822190145161576584) (lf 1423171021246464044) (lf 60480052543558) (lf 1294403)) (node (lf 55528357437477) (lf 1035941177349128326) (lf 62129856946257) (lf 16912924726))) (node (node (lf 84122371432583) (lf 3288703013) (lf 132505178595473) (lf 3293467)) (node (lf 810731505810817156) (lf 29140480991253) (lf 6510338139) (lf 3260781)) (node (lf 12684845197) (lf 105015642808479) (lf 132506789404841) (lf 1597603)) (node (lf 6641602578041397330052) (lf 876635) (lf 9445818464107209818288) (lf 16644595832))))) (node (node (node (node (node (lf 155655) (lf 126458199326806) (lf 155655) (lf 155655)) (lf 56628003282983) (lf 1925325) (lf 1007667)) (node (lf 92919001325701) (lf 7315365933) (lf 1080987069898670284) (lf 3293473)) (node (lf 47830433718279) (lf 32988905898004) (lf 6376054863) (lf 3260783)) (node (lf 846764701211852940) (lf 4228259873) (lf 1117020816129425576) (lf 15302156388))) (node (node (node (lf 4630585349) (lf 131956697071716) (lf 4630585349) (lf 4630585349)) (lf 127004935774343) (lf 15906513101) (lf 1153058409375531192)) (node (lf 113810124972175) (lf 7449600047) (lf 51682885648454) (lf 3260715)) (node (lf 118209782161559) (lf 104465886920854) (lf 53332622934048) (lf 123154966773776)) (node (lf 8191210140627843104918) (lf 6778626117) (lf 13429720636300764741676) (lf 11275165736))) (node (node (node (lf 2617319431) (lf 16913465464) (lf 2617319431) (lf 2617319431)) (lf 128104984289447) (lf 7449731087) (lf 141304224686305)) (node (lf 1543675923) (lf 3288719377) (lf 136904298930329) (lf 3293511)) (node (lf 17593863929864) (lf 8254890043) (lf 55531981545509) (lf 125354526933016)) (node (lf 15100813465) (lf 6912925767) (lf 7449927759) (lf 16912908340))) (node (node (lf 22541666164743) (lf 483375) (lf 6510223437) (lf 3260681)) (node (lf 1677893637) (lf 132503030800529) (lf 1567305453124927564) (lf 3162463)) (node (lf 10671579283) (lf 16980091053) (lf 128108608413863) (lf 15436333158)) (node (lf 55528894341157) (lf 5369282628) (lf 62129789599792) (lf 15301640259)))) (node (node (node (node (lf 1106053) (lf 136353804124246) (lf 1106053) (lf 1106053)) (lf 30239724199943) (lf 1794243) (lf 67076786634802)) (node (lf 9731940485) (lf 12684992677) (lf 745555) (lf 3260709)) (node (lf 10256632912558071889926) (lf 30239992635415) (lf 123710025162959) (lf 3252619)) (node (lf 990895282450497676) (lf 4161241120) (lf 893035) (lf 16107462768))) (node (node (node (lf 9463472261) (lf 15772467302) (lf 9463472261) (lf 9463472261)) (lf 8486322024707295297670) (lf 13758931085) (lf 1153060608667254972)) (node (lf 927837190414786694) (lf 11879702671) (lf 423386199232135190) (lf 3211569)) (node (lf 118208171532423) (lf 101717107875993) (lf 141302345474265) (lf 131951059927056)) (node (lf 2214797329) (lf 6778560517) (lf 139104396091565) (lf 16912810024))) (node (node (lf 4765048839) (lf 128105521225897) (lf 14027448463) (lf 141303889133792)) (node (lf 3422740499) (lf 7583703085) (lf 6376104027) (lf 3244363)) (node (lf 119307280490633) (lf 12819341499) (lf 55531914428452) (lf 131951596797976)) (node (lf 319523) (lf 56630687883271) (lf 132507192058063) (lf 123157516910646))) (node (node (lf 22541666164741) (lf 1532077) (lf 7584096337) (lf 3211543)) (node (lf 10268876947) (lf 3691421747) (lf 139103322218701) (lf 3342687)) (node (lf 14698111123) (lf 516155) (lf 1071984270166769830) (lf 16644292728)) (node (lf 88255274414894044026257412) (lf 5369266184) (lf 132507057856721) (lf 876611)))) (node (node (node (node (lf 1204359) (lf 15033262176) (lf 1204359) (lf 1204359)) (lf 88858040197222780681601030) (lf 5436448837) (lf 2072805)) (node (lf 11610988677) (lf 1433647) (lf 6241804357) (lf 3211559)) (node (lf 87421443301523) (lf 30239925518358) (lf 122609976598687) (lf 10604380176)) (node (lf 105014032031887) (lf 565315) (lf 1941739) (lf 98967321215016))) (node (node (node (lf 10000375941) (lf 16107044971) (lf 10000375941) (lf 10000375941)) (lf 26940786663433) (lf 1695823) (lf 7449862207)) (node (lf 2951695242168969052168) (lf 16040452263) (lf 122060287959238) (lf 3309875)) (node (lf 1253401) (lf 136901614280857) (lf 9445746397716005191840) (lf 10939990040)) (node (lf 1297089471455625232) (lf 125907840311429) (lf 139104127393965) (lf 117659824472116))) (node (node (lf 13355786375) (lf 8560118009301034123428) (lf 16040845519) (lf 3227907)) (node (lf 10403094675) (lf 7583703057) (lf 8255168603) (lf 3178833)) (node (lf 7969714099905612644488) (lf 1548349) (lf 61029808365607) (lf 11275583528)) (node (lf 1368227) (lf 127007486173319) (lf 1080995317913600174) (lf 15772074038))) (node (node (lf 2751602697) (lf 1925307) (lf 101553901350691461298487312) (lf 3326231)) (node (lf 12147957909) (lf 3691405331) (lf 1135030266232520908) (lf 3342691)) (node (lf 12684894363) (lf 4228341815) (lf 136904835916005) (lf 12215148598)) (node (lf 125905424130181) (lf 647235) (lf 9445818464107210014928) (lf 16107044931)))) (node (node (node (node (lf 1597587) (lf 16913268832) (lf 1597587) (lf 1597587)) (lf 96218610196615) (lf 7315497029) (lf 17249018089)) (node (lf 87420906365063) (lf 4228243495) (lf 5503483924) (lf 3326247)) (node (lf 100615985504407) (lf 855785096552431766) (lf 53332690051105) (lf 100065222246416)) (node (lf 122608365592727) (lf 1614019) (lf 62129722662957) (lf 117659019165736))) (node (node (node (lf 13221798021) (lf 2064491) (lf 13221798021) (lf 13221798021)) (lf 26391030841352) (lf 6375989319) (lf 7382745150)) (node (lf 7674638256168252850316) (lf 8781505959783715618958) (lf 122060220711062) (lf 3326269)) (node (lf 18143619751945) (lf 1116994424628641944) (lf 6913040483) (lf 10201096216)) (node (lf 88521357598865) (lf 1630279) (lf 62129856897103) (lf 12080472116))) (node (node (lf 13355901063) (lf 8560118009301034107016) (lf 7583965263) (lf 3318163)) (node (lf 29138736029715) (lf 132503030849681) (lf 122060556427418) (lf 3178845)) (node (lf 7969822190145161560200) (lf 12685107381) (lf 60480052543526) (lf 1597598)) (node (lf 29139809902597) (lf 5436399685) (lf 62129856946225) (lf 14362001475))) (node (node (lf 92918464454791) (lf 4094042157) (lf 132506252353741) (lf 3326235)) (node (lf 1237015) (lf 33538661720085) (lf 53332690001999) (lf 3309933)) (node (lf 14832328845) (lf 105015844192430) (lf 136904835915945) (lf 14362001443)) (node (lf 8412526040113556504708) (lf 12175328519692063703106) (lf 9445818464106941382832) (lf 2064451))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2a424c3c7094d 0x212e07d81f906c6 0x213607d81f50615 0x126a427c48d0951) (w 0xeac2a848518c0a 0x2156302863c90a7 0x144c0d5805f08b1 0x9cc15682b102ea)) (q (w 0x2166074830290af 0x3a40a0485b85de 0xde4101831290bb 0x1a2c35281ed04d6) (w 0x194432b86530cb2 0x16f431d485f801a 0x6441a8817490c3 0x181c18a48638312))) (q (q (w 0x104a433c63d10cb 0x12a2434c5130a1a 0xbbc18a486b8c1a 0x21be246849c90db) (w 0x21c60b380f3030d 0x21ce08b811d0041 0x190234dc7090d35 0x16a43dd46418c06)) (q (w 0x211a43ac7c30f8e 0x21e630a88778c32 0x157243dc1c102b9 0x19042ae487d8a7e) (w 0x21fe38986cc8c83 0x1bf637087090df9 0x12ea440c6090a9d 0x181431c48838a22)))) (q (q (q (w 0x127a443c4a7110b 0xdcc31e4889891a 0x223611380629117 0x43a33cc7130cf1) (w 0x6e40d1488f8cde 0x224e33781109123 0xc1244ac0f702a9 0x94011889785de)) (q (w 0xa9415083129133 0x226e1b983908543 0x1f1a44ec1b90349 0x228630a889f8c22) (w 0x19d2451c5a90c5d 0x1bb4369465f8cbe 0x19d613583ff0d52 0x221a452c2230649))) (q (q (w 0xc8a221c443088e 0x198c355444786d6 0x88c18f46ab84d6 0x229e305854e910f) (w 0x19c2454c1b902ad 0x16f431f46718e1e 0x22b60dc876e9157 0x22be3cb832f0f61)) (q (w 0x22bc19a832b0f31 0x19de3318676915f 0x1ff401048b1821e 0xce43ed47fd8f22) (w 0x16b431748b3865e 0xc7a45bc4f5116b 0x6e43b148b9843a 0x166c31748bb838e))))) (q (q (q (q (w 0x22fe0e3815c917b 0x18f2460c5110971 0x181c31e48c38c52 0x231e2888756918b) (w 0x9aa464c60d093d 0x114c2ec46a98d52 0x23360b784de9197 0x82467c5bb0c7d)) (q (w 0x46c3afc7550ebe 0x1d82468c121024a 0x23443c087e110e6 0x75c192877690e7) (w 0x23561b9838e91a7 0xc4a46bc2ef0605 0x236e17788d986e6 0x57a46ec1e10601))) (q (q (w 0x140425348df81ea 0x238e306830291c3 0x17341ff887f0e05 0x2364303888a91cb) (w 0x1c52474c50111cf 0x1c3c32b48eb80ee 0x23be00686a511db 0xffc00688ed0d9d)) (q (w 0x23c6177830091db 0x23ce0b584ed09bd 0x9e247ac2ef0625 0x6441b0c36106ce) (w 0x23e60f0854e91ef 0x6ac0d2835306fd 0x1986331866086a7 0x126c331c6090a95)))) (q (q (q (w 0x23f6098873491f7 0x129a47fc1e10475 0x7641824901891a 0x24160f085509207) (w 0x1d4a483c46f0a51 0x11bc29549098c22 0x11bc1f6490b8366 0x243e28a84ba921b)) (q (w 0x1282488c07907d9 0xeac24d49138756 0x245e48987d0922b 0x195e32c86570019) (w 0x1966182860d0939 0x51a48cc3ab07d5 0x5a40d3491b8366 0x247e03c8918923b))) (q (q (w 0x13e425d49218f76 0x249603c83ea9247 0x1c32493c3ab0f75 0x3fc0a049298d56) (w 0x24b61d587d09257 0x18ea01fc03f0779 0x5a40c6492f86d6 0x24ce07488969263)) (q (w 0xc0a477c8ef04d5 0x11bc1f349358c0e 0x1a96352826a926f 0x9e2367c6cf07fd) (w 0xf9a1afc36306be 0x24ee23789398756 0xc1249ec2d311fd 0x3a4182493f9192)))))) (q (q (q (q (q (w 0x250e04781909283 0x23624a2c4870185 0x139424d4947918a 0x80447a88a09293) (w 0x324a5c7dd06e6 0x8f2328c6530ca2 0x184c415465380f2 0x253e0748146929b)) (q (w 0x8943d780791142 0x20aa4a5c1b31296 0x254630988a103c2 0x252e48486111295) (w 0x23824a9c079028d 0x4242554955891a 0x256607f84ac92af 0x104a4adc1050289))) (q (q (w 0xe841ed495d82d6 0x17341b7892892bf 0x24a631c863d054e 0x8f24b0c2ef062d) (w 0x1784294496383c2 0x259e388868a92cb 0x51a4b4c0790289 0x24c05f496b81ca)) (q (w 0x25be17280be92db 0x36a4b8c07912c5 0x254243497382ce 0x25d60e280bb0182) (w 0x24fc06e81c502b1 0xeac49c84710e66 0x184c3d7882b12a2 0xefc26281270c22)))) (q (q (q (w 0x252c19982251142 0x1be449d85a4927f 0xc0436582870e22 0x138c272860b07fe) (w 0xeac24d88f90aa2 0x1ebc415848d12a2 0x184c3ff883f1022 0x20c05e494b8c22)) (q (w 0x59c0b6838092a3 0xf6c21b894a92ef 0x1841d083bf127e 0x1dc249fc8a1044a) (w 0x1844420494b8372 0x25ee10088da92f3 0x4843b8497d8fba 0x24fc308897c92ff))) (q (q (w 0x35c0d2493f9142 0x26060dc81aa92fb 0xe8425a845107b5 0x12d6237852487b7) (w 0x21fe1ff887f0dd1 0xda24a8c08f12a1 0x3fc255435186a2 0x261616883929307)) (q (w 0x25724c3c5c50c71 0x21a40d581a708aa 0x181424f48698742 0x2626225853492bb) (w 0x262e199811f0645 0x2636182860b0a99 0x8fa058c2b50161 0x18242ae498f80f2))))) (q (q (q (q (w 0x29406049918956 0x26562de86389327 0x1a824cbc50f096d 0x259e13581ef12ce) (w 0x157a4ccc12d0979 0x184192499b8a7e 0x764185499d80be 0x268622985d6933f)) (q (w 0x268e2e385c90ce9 0x5724d2c6090ac1 0x16f42ae49a780aa 0x26ae2de85e49353) (w 0x126a4d6c6030ab9 0x144429d49af87be 0x234e09388d29363 0x26ce23c850f0a75))) (q (q (w 0x26d628584eb0a6d 0x16ec4dbc3bf0ae5 0x12f42b383249373 0x26f6301863c9377) (w 0x26fe0ae803102b1 0xfba4e0c0f70615 0x29415f49c388e6 0x27161df8570857f)) (q (w 0x267a1aac16906a9 0xf1c255499f81ba 0x16262b98588938f 0x324e4c4270a79) (w 0x15d42b846618cc2 0x273603b83ee9397 0xc924e7c11f0ed5 0x8ac19249d180aa)))) (q (q (q (w 0x275608f877093a7 0xc924ebc0a50355 0x179a4ecc3230566 0xc7a4edc4730b7a) (w 0x277e10089dd86d6 0x278616982d10e5d 0x6aa4f1c36b0641 0x27961be831f056a)) (q (w 0x30a4f3c4730bd1 0x14fc2b049e9890a 0x21124f6c3c713d7 0x2ea4f7c73305aa) (w 0x1c524f8c05500b2 0xc3446949f388e6 0x27d61d5882a91a7 0x1762058c0590161))) (q (q (w 0x16642ea45d98b32 0xf761d083dc8bab 0xeea1dcc39f0771 0xe7c1de43bb873e) (w 0x8be0eb822e877b 0x175a116c1d70459 0x165c2dc45d78b32 0x7f60ea81fc8b73)) (q (w 0x232a0ffc1d503fd 0xe7c01f48cb8b32 0xe7e2cc89a0807f 0x169a2d0c58f0b41) (w 0x163c2d245a78b1e 0x168e2c785a28b4b 0x86a10bc1cf042d 0x73c10c421b839e))))))) (q (q (q (q (q (q (w 0x7460e882f88433 0x7aa17cc39907a1 0x16442e641eb839a 0x15062c9854087a3) (w 0x7ba0f6c1cd03d9 0x7144a841ef839a 0x21a60de88688b9b 0x268a221c5070885)) (q (w 0xabc42b49518b22 0x215e0e6885e855f 0x3232ec65d0019 0x196c00646558caa) (w 0x196e350826a801b 0x9aa350c6a304d5 0x1ad40e8426b8d4e 0x1a9e35981d08d47))) (q (q (w 0xffa0e8c6b703a1 0x1b341ff46b38d96 0x1ade36883fe8d6b 0xffa365c6d307fd) (w 0x1bcc2a043ff8daa 0x1b4637b85408d9b 0x1502369c6f50a81 0x1c4433645418de2)) (q (w 0x1a5638886948cdb 0x196a36ac7110dcd 0x1c44359465b8e22 0x150638885408d67) (w 0x1a8232ac7130ca9 0x1c4c35346a18e26 0x1ad638986b48d4f 0x1a62346c70f0d19)))) (q (q (q (w 0x1c3c36246998e1e 0x1b3638786cc8d8b 0x1c1a347c7090d1d 0x1c2433346e78e12) (w 0x36384800c8ccf 0x1ada135c70904d5 0x1bb433e46b78e12 0x1a1e37686868cfb)) (q (w 0x1b6a363c6ed0d8d 0x1bb437146db8dda 0x1bae37686ea8dc7 0x1b2a32ec6ed0cb9) (w 0x1b0434946cb8dda 0x19fe360867e8d27 0x19aa34fc6c10d3d 0x1b0435f466b8d82))) (q (q (w 0x1a2636086888d7f 0x82360c7f50041 0x1fcc01044098812 0xe561ca80208ddb) (w 0x821d0c3a10041 0x103c01044038806 0x1bc63ce8020881f 0x82379c7e90041)) (q (w 0x1fe401046f59002 0x1c1e3f080208def 0x82384c7cb0041 0x1d04010470f8fda) (w 0x1c4e3f280208e23 0x823a0c7b50041 0x7c20940218e46 0x1c8e3be8412803f))))) (q (q (q (q (w 0x104a00ac0150825 0x1e34391401b8036 0x1b063c686c08827 0xe52376c78b0dd9) (w 0x74c36843958ef6 0x1b4e0e986d28da3 0x1b322a0c1d30a81 0x1dcc37846cd83a6)) (q (w 0x1bce3c386f28de3 0x1bda37ac7950de9 0x1e0438346f78f1e 0x1c263bb87088e0f) (w 0x1c42387c7890e1d 0x1e0c38947118e6e 0x1c8e3ba87408e27 0xaba010c7190041))) (q (q (w 0x182c18242af802e 0x1d060f0898c8e33 0x7843bec8a70601 0xbcc17888ee8f3b) (w 0xc1c18181df0f6b 0x6c00f87fc8f97 0x15c23f0c83d002a 0xf1c3de47e5844a)) (q (w 0x12541e486568fd3 0x1ef23f6c4a9095a 0xe423f9c7c30b7a 0x11e429947f585ae) (w 0x2006112856c8ff3 0x20f609989f10649 0x12f242fc5bb0c75 0xae405d498d81fe)))) (q (q (q (w 0x123c47649a1855a 0x11bc1f748ed8922 0x27c6235852a9347 0x182418581d90a9d) (w 0x27de250849b01ba 0x23ba464c8c90605 0x195a477c207041a 0x13d40c649f98202)) (q (w 0x27f627e88c293f7 0x27fe231846b07fd 0x178a500c6330c1d 0xc4411f4a038b3a) (w 0x1ae41ae4a05828a 0xb4c1c946b98cb6 0x163c2c885e4940f 0x73c0e6823a9413))) (q (q (w 0x23ce28a88f2839f 0x3cc0b3812b01b5 0x283627183fe9417 0x283e08a800d0ce5) (w 0x8fc07380e10096 0x28460e78147028a 0x169a509c1390629 0x50250ac6cb0dfe)) (q (w 0xc5250bc10101c2 0x286e0808a1985ee 0x126a50ec0dd093d 0x13f42934a1f89c6) (w 0x138445e4a2189c6 0x289630683149447 0x1f9c24f899f0a9d 0x267e1cd8397073a)))))) (q (q (q (q (q (w 0x9024f8c4e513e1 0x3fc4334a2780f2 0x28a625b84bd09f2 0x28ae28b85150fc1) (w 0x17a2516c53f1351 0xfbc2a4c2410a92 0x30a517c07908de 0x181c1894a31811e)) (q (w 0x18ac27286749467 0x18fc31e85250b86 0xeac1f74a3593fa 0x2ea51cc079146f) (w 0x178a51dc09f0126 0x27e251ec58f0b22 0x27c37a49f9820a 0x179c2228528947f))) (q (q (w 0x290650489ff07fe 0xe8c04781f90081 0x126c37a827901ba 0x27c0528169093a) (w 0x19c0d581a711da 0x4c40dd806500de 0x1ccc3b88a111416 0x14ac27c847508c6)) (q (w 0x21043ca81cf0a4e 0x14fc10d44638fba 0x167c0ee823b0a9a 0x28441ae806704c2) (w 0x138c520869f0d7e 0x28244f882fb08c6 0xe441b5834306e6 0x1ffc41581b30726)))) (q (q (q (w 0x183a231c61905a6 0xb4c517447585ea 0x118e23188050d7f 0x2846095812f0ff9) (w 0x28be14d829d0c75 0x29061cd83970935 0x290e14d829d0c7d 0x29162ca85910c75)) (q (w 0x19c0a2804b0479 0x29261d588fa948f 0x292e35986f90b49 0x29362c782810836) (w 0x2904526848f1229 0x292429585270876 0x292a526c4630366 0x293e1408a4b8b1e))) (q (q (w 0xa6c14c8a33145d 0x294632d86ac9467 0x1b5a529c02b0aa1 0xddc18946d78d66) (w 0x295e14085a494ab 0x196c11982f514a9 0xe5c1ce86f90a9e 0x163c52585a50ef2)) (q (w 0xafe1be82be94ab 0x29661cc83971249 0x18ea52dc5930a99 0x182c2b04a5d87a2) (w 0xa6c14c831894bf 0x298e14d831294c3 0x51a532c04d0ac1 0x1532533c06f01ce))))) (q (q (q (q (w 0xec44764a698a7e 0x29ae520849d0942 0x29b621f84450ab9 0x152a532c04b14c9) (w 0x78c5294a6f8a7e 0x1074210855094a7 0x1b3c070865694e3 0x29d622083ec94e7)) (q (w 0x29de37c866d0229 0xfb2527c421149d 0x1c0c52e4a79809a 0x164c33a86b506de) (w 0x29c42a68a690c06 0x295c355870094bb 0x164431c4a7b8b1e 0x180c31c4a7d8b2a))) (q (q (w 0x293c1b789fc94ff 0x180c4944a8194f6 0x29f4540854d14d2 0x180c53d854c9503) (w 0x10f431f863906de 0x29ca540c4191502 0x10741f74a7994f2 0x78c0a2814714f2)) (q (w 0x140c5278a5d0472 0xb0c0d9851d099e 0x293e3c9883f0596 0xdbc52ec62b0c79) (w 0x152c21e8a7e94f3 0x126453c8a7b0cea 0x2a0411c81471442 0x1e4c52785290832)))) (q (q (q (w 0x29342318619107e 0x293616582c30366 0x295c52a8a770289 0xfec2a7854b0472) (w 0x2c1cb839d07e6 0xb2c52683f70012 0x8e623181b30586 0xffa231c4210a95)) (q (w 0x1984526c4e309ca 0x293e0a28101020a 0x18e252ac53f14c9 0x29de2818529087a) (w 0xfb252dc58f14b5 0x19e40b14a7f88ba 0x2a0623883ee8cf3 0x256a541c6191055))) (q (q (w 0x8e45414a8580ce 0x7c00d86f28473 0x1bc1204a87802a 0x186441f4a8983c6) (w 0x2a361ba83909517 0x86c34b8a770d69 0x29a42a68603148e 0x1ae40ee82870476)) (q (w 0x138c2728343039e 0x1ffa523c2fb1516 0xdd45234a8f8c32 0x8e41c98391151e) (w 0xc4424c8140948f 0x774143823b0aa2 0x267c00686bd06ba 0xc3450b8a85067e)))))))) (q (q (q (q (q (q (q (w 0xd5c1a18a89148e 0x4dc1c98391039e 0x73e11c823105f6 0x73a19fc0dd0315) (w 0xdac31e41cf8366 0x267e09883268d7b 0x23ea50bc4f90971 0x285a523c4170836)) (q (w 0x12c4764a17877e 0x8fc520849b0b1e 0x291c22e88fb028a 0x7340a380e707de) (w 0x8e403c83ab0482 0x140c31e41cf839e 0x163c2c9854a9523 0x2a56315863a9527))) (q (q (w 0x73a215c42b0081 0x5fc05f41cf8366 0x29c23e80be952f 0x2a6e10083269533) (w 0x51411f87d101fe 0x259a502c36b140a 0x1bc100823b0506 0x1d940988a05064e)) (q (w 0xd0c1b983750fa2 0x6cc1c9839106d6 0x1e14411823905f6 0x1c341e841cf839e) (w 0x24c2d782948473 0xbe436286ce92cf 0x23b4527849a940b 0x119c1f5804d141e)))) (q (q (q (w 0x299c51c83ab08ba 0x1e40a28147018e 0x201440487df0efe 0xb2c35441cf839e) (w 0x8a42b6477f8586 0x6c3834a4f8ba2 0x2a76405801f002a 0x19d20e7c1b3039d)) (q (w 0x123c24d4a9f94f2 0x13d427687e09543 0x2a961d783ea9547 0x2fa553c3bf0971) (w 0x220424d4aa9811e 0x73e30a81ce9557 0x2ab628184fd0d95 0x2abe28184fd0d9d))) (q (q (w 0xc9250fc48f143d 0x112c2434ab18402 0x2ad623885289567 0x12fa55bc6c305f1) (w 0xf6425e4ab9877e 0x7c00d86f69577 0xdcc4334abd9072 0x2b0604a8190957f)) (q (w 0xb7c561c0a5017d 0x2b1e36482f8958b 0x14a2540c0751501 0x2b2622e83e7087e) (w 0xb62565ca6d0a51 0x8441894a5194a2 0x85418b4acd86e2 0x1a9432e89f9159f))))) (q (q (q (q (w 0x10e42ae4ad18d52 0x2b2e5658ad3887a 0xf9a56ac3bf07cd 0x7aa56bc399072e) (w 0x114c1ee4ad9850a 0x17c1ed45658aca 0x34339810e87b7 0x2b7607f831e95b7)) (q (w 0x69c0d282b9015d 0x279a56fc40b0a1a 0x15c1ee4ae185ae 0x12ec25e850f15c7) (w 0x130c090888295cb 0x2ba6041815e95cf 0xf72575c1270979 0x2bb625e84bb08a2))) (q (q (w 0x1f40df811d02b9 0x1714315867495df 0x129c31f863d0882 0x26964d2884895e3) (w 0x2bce2b5893f0ad9 0x55257ac3c712a9 0x17f257bc0f50106 0x2bca57cc59b08b6)) (q (w 0x170c31c45778aee 0x2bf61428a4a95f7 0x1fb408181070cc1 0x11223f6c6cf07fe) (w 0x110e2e183c10886 0x14fc224c3ab0a9d 0x2c0603a89c295ff 0x127a581c2ab0459)))) (q (q (q (w 0x135424e4b058cc6 0xe644ab4b07899e 0x4ec2554b098736 0xe5c1cd83991112) (w 0xe6c074849e9617 0xdcc18a4b0d872e 0x2c4604388de961f 0xfaa589c1b30281)) (q (w 0x14da58ac3970732 0xbbc3074b17838e 0x15da58cc39d0736 0xe6449b45778b76) (w 0xbfc2a74937872e 0xe741cb854a9637 0x2c7e22d8ad6963b 0x2c8632384850a71))) (q (q (w 0x1dec04780a511ed 0xe6447048f78fe2 0x19c43524b238736 0x1de443683590222) (w 0x19c600580090fde 0x19c43f787790d71 0xe3c1c8827f1466 0xd1c23a4671826e)) (q (w 0x19c423ac39d0736 0xb7c05d4671871e 0x1fdc0c888f706c2 0x1ffc520893709c2) (w 0xe5407a808f0106 0x6b40da872102ce 0x19c247bc7f10ef6 0x1d7447b867186e6)))))) (q (q (q (q (q (w 0x1f243f18b230fc6 0x2626287898891ef 0xfaa431c09910c5 0x116c1f44b2580ca) (w 0x14440ab853500ca 0xe640e3875d0242 0xe6c50e84c3072e 0x14443ae43e9872e)) (q (w 0x2ca60e0875c964f 0x2cae1cd83990955 0x2c961cb83991649 0x1fdc333847300f5) (w 0x1ffc27386470dc2 0xfec1f98009000a 0x2cb609b86678a36 0xb4c1c683571285))) (q (q (w 0xdcc3ff86470fee 0x2b5c59680770e42 0x1f241cb839907d6 0x14e422d83e6965f) (w 0xe645208b2f1663 0x222406e84f9072e 0xe5c1cd8399094e 0x23dc1f487df1652)) (q (w 0xfa40b3839487d3 0x138452043e98eba 0x2ca6121856c91ef 0x2cbe00f80150729) (w 0x23e21f4c8f707d1 0x1f7a599c39d072e 0x27ac3f54b358956 0x2ce630c87b2966f)))) (q (q (q (w 0xfa459dc73f161a 0x9fc35c43e98ffe 0xe441c78a3308ea 0x2cf6586837308eb) (w 0x55a59fc1b90eb9 0xbe07a8191005e 0x114625d84510979 0x552441c4c11105)) (q (w 0xe425a0c1bf0112 0x255c3ef4b4385a2 0x2d161cd83990982 0xe6c1cc8109095d) (w 0x2c9e59387de895f 0x2d1e25b805f0975 0x12f25a4c3d50971 0x19143ff4b4b80ba))) (q (q (w 0x2d3e0de8536969b 0x26a25a8c2ef161d 0x23a24d4c39d0732 0x1de459e48e98416) (w 0x1cfc3e481b30fde 0x29042918ad6967b 0x28740ab46718ce2 0x2d561cb839b16a7)) (q (w 0x1f2459186711679 0x2cf622d85248ce3 0x129c27c8b1f0a71 0x71c279839b0732) (w 0xe325abc6710fc6 0x153c10c82ff1466 0x185c3f38b33145a 0x1a5433580ed11ea))))) (q (q (q (q (w 0x290427386df0dca 0x191c44487f706e6 0x24002839916ae 0xfcc1ce83970016) (w 0x19c43f187c907f6 0x255c39f4009826e 0x1f241cd83990012 0x1fbc3bc84748013)) (q (w 0x1424433400b86e6 0x1b7c36a800b0272 0x2c34520849f09ce 0xfcc1cb839b07ee) (w 0x18ba1f9c37307f6 0x15c5aa43f79392 0x130c0e38125097a 0xfa400487df1676))) (q (q (w 0x263ff86710fc6 0x146c3e48b0907e5 0xfce0de875c87d3 0x8c419d835f0315) (w 0x55429c82b9165a 0x1940e081a7034a 0x1d7427c80ff08b6 0x2cac56b83eb01ba)) (q (w 0xe64520849f1202 0xe5c1cd87f10ef6 0x130c3ef861d0012 0xfa61f4873f11ee) (w 0x1ffa1fdc0dd1111 0xfcc58f853d0c8e 0x71c29e447587d2 0x11d647b84748cd7)))) (q (q (q (w 0x1d72338c01b165d 0x1fc433846d58a26 0x143c0928b488ce3 0x2726286875c90cf) (w 0x62a596c50b09bd 0x241f984f306ca 0x1940ab4b2f8ffe 0xe6c50e8b2e9693)) (q (w 0xe6c50e4b2f872e 0x143c3384a1d872e 0x13e425387df0a16 0xe6c1cc8b1f0a6a) (w 0x2d5e1b9838c96ab 0x2d5404a872105ae 0x71c0c4818b06ae 0x2c3439f8a4109c2))) (q (q (w 0x2cbc50e87b30012 0x11d43fb87c907d2 0x13c45a6866a87d3 0x11d4257873e88eb) (w 0x14d223ac4f9164e 0x1d74257c4f1037a 0x1f241f487fb08ea 0xb5c23985e688eb)) (q (w 0x272436a86708cd7 0x19c41f9853a8ce3 0xfa43fd8b4d08ea 0x2d143e443f3963e) (w 0x1fec1f984c70e7e 0xb4c2f343e987d2 0x11d607b815887e7 0x30a338c1210975))))))) (q (q (q (q (q (q (w 0x236236ac483012a 0x6cc00547218402 0x2c341f487e30f92 0x1fbc3bc8a509393) (w 0x294649b87f68ef3 0xcfa58fc3dd096d 0xe5c1cd849f0372 0x23dc4e4873f0012)) (q (w 0x9f43bc433f8eba 0xe341808b33036a 0x18ac1b08297071e 0x1f8c3f8877b1632) (w 0x176c17787ff07d2 0xcfc1ab87c906e6 0xcfe1f487e314a2 0x3dc0c581ad0015))) (q (q (w 0x272439f800906ca 0xcfc3d987ff11ee 0x1ffc30b87e70f92 0x2e1b583268013) (w 0x49c192822515c9 0x374481433f8012 0xe6c1cc898287d3 0x1de60e381588ebb)) (q (w 0xe6407f81271669 0x166c2f447c98736 0x260e30b87fe91ef 0xc7a451c6471145) (w 0x89459b46bd8d7a 0x294617e860e9393 0xcbc3d98b330f35 0x1ffa58cc0090656)))) (q (q (q (w 0x1e6a593cb331672 0x241cc8b271392 0x49c00483250402 0x2c8c3ef8b190012) (w 0xf724e4c9830fce 0x49c1914b1980c2 0x2cfc19f815c9647 0x1f9c599879b065e)) (q (w 0x27243f181271306 0x2cfc0ae433f8012 0x2c94599879b065e 0x1d744c187e70012) (w 0x14e219fc33f0fbe 0x13e422d8667038e 0x129c1f58ad709c2 0xe6c1cc8a411666))) (q (q (w 0x130c3ef8137072e 0x1f9c4e487e3067e 0x894192433f9306 0xd7c3e489d88ccf) (w 0x28742a781d90616 0xe741cb87f10ef6 0x1ecc19589830fce 0x2baa19fc009067e)) (q (w 0x13e429a475d80ae 0xd2e1a5838c8f93 0x1fda3f3c6990435 0xcfc59d49839352) (w 0x296439f49a98ffe 0x27c44649c9867e 0x2540c4488d87b2 0xac615885d693b3))))) (q (q (q (q (w 0x17e21e6c3cd12a9 0x18bc1b085d105ba 0x296624684aa943b 0x2b5e21084cf07fd) (w 0x2c961bb83790ce9 0x15742b082a3042d 0x2cbe0da8716964f 0x198259ac1b30e69)) (q (w 0x1c4259bc0e301d6 0x1d3400a801b003e 0x2cee0f085a69673 0x2cb24bec0d512f9) (w 0x21ac18a4b2d89d2 0xd3c13c486b8212 0x20e400a8abc967f 0x1ed63da8302957b))) (q (q (w 0x562454c11d1151 0xb456d4b458992 0xc0c18382ef05e6 0x130c25c4adb8932) (w 0x15e43f24b4d824e 0xc5c02784aa96ab 0x12344e34b59821a 0x229609988a496b7)) (q (w 0x7360e981cd0891 0x22320e9c8850951 0xcd45a0488580fe 0x2d76238852a911b) (w 0x2d7e091808102a9 0x22f25b0c4c70c4d 0xa4c2dc4b6386ae 0x13240ab42938866)))) (q (q (q (w 0x16e616d89928867 0x183a5b2c44d0a79 0x10642f44b678c52 0x7343c24b698842) (w 0xd5c51141cd8c2e 0x16b423f86008f0b 0xfde27783f68b5b 0xfba0e6c1cd0f25)) (q (w 0xcfc39f479380ca 0x1b4e1ce86d2867f 0x1b42366c39d0d99 0xe742a046d1873a) (w 0x1506584833e873b 0xcfa39fcb0d067d 0x4bc4424a239616 0x2b5e2c78ad6910b))) (q (q (w 0x2bb2584c32f16bd 0x102c1574aed802e 0x28562c78a14855f 0x2cea585c1af1685) (w 0x141c2214b0d8506 0x28762be8a1c8887 0x110a523c419148d 0x78444b444388be)) (q (w 0x2cdc506849a9677 0x119c22e806b11da 0x73407583e707d6 0x2d7e29f88f8941b) (w 0x127a475c07911d5 0x292c476862914a2 0x106c1428025008e 0x28b44f583e707d6)))))) (q (q (q (q (q (w 0x73429f854b0a9e 0x24543c2890494a3 0xa4c0c847858f3a 0xf842a742938c5e) (w 0x2db6368860e96d7 0x24525b7c1e90609 0x82c18b4b71891a 0x2dd622d83ec96e7)) (q (w 0x245424f8b371499 0x132c29b4b77839a 0x181c4c387b496f3 0x734183830303ce) (w 0xd0c1a28312930f 0x2df61e3855c96f7 0x158a543c825150d 0xf242de84ab0096))) (q (q (w 0xffc36586610da6 0x2dfe0e686090886 0x2e06040822304b5 0x2e0e1d3859d0a95) (w 0xbdc18b4b858c12 0x19a40764b878216 0x7ba5c4c1cd0ca2 0x3e45744b8b84fa)) (q (w 0x46c078815895d3 0x11bc238872e971b 0x152c14285a4971f 0x14da5c8c6090a9e) (w 0x4345c44b6596ca 0x14e25c9c1090216 0x2e5e23f8b9589e2 0x135626884d50a49)))) (q (q (q (w 0x2e6614c82a30bcd 0x28525cdc60515f5 0x2e762f185e70502 0x1a3432b806703d9) (w 0xa4459f4b9f839a 0x22740c4818b0572 0x12c0884291834e 0x12e215cc3150626)) (q (w 0x19d259fc05300ae 0x153c2a6841f0b3e 0x141431c4ba1839a 0x70c0d24ba38c52) (w 0x2e9e432863a974b 0x21625d4c3b3093d 0x10642934bab85e2 0x7344944bad8a52))) (q (q (w 0x25460e689509253 0x1f2a51ac1cd1469 0x73447747cb839a 0x19460e6865091df) (w 0x1952006c1cd0019 0x7344764655839a 0x19860e6866091db 0x197232bc1cd0cad)) (q (w 0x734354465d839a 0x1aae0e686aa8d53 0x196a352c1cd0d49 0x734350465b839a) (w 0x9ae0e6826a8d43 0x283a535c1cd14d5 0x73454f4a0f839a 0x19d60e68674953f))))) (q (q (q (q (w 0x1ae23bfc1cd0efd 0x73453946b9839a 0x29ee0e68a7a94e7 0x2b424fcc1cd13f1) (w 0x7345784ad1839a 0x1fb60e687ec95e3 0x2b6a592c1cd1649 0x7343da4adb839a)) (q (w 0x7360e68b368f6b 0x1caa59bc3a70a95 0x20c25d7c7490112 0x1ff25d8c5c30b8e) (w 0x8625d9c0ef01ea 0x1f725dac65d0d3a 0x1aa25dbc753065e 0xf2c2b04bb98cba))) (q (q (w 0xf4432b87049777 0x212447084410792 0x8942bc856c977b 0x20140f0879e977f) (w 0x2f0e23887329783 0x17ea5e2c1cd07fd 0x107c2d24bc78bb2 0x78429f8b5f0a9a)) (q (w 0x714044815c9793 0x1a9434c82169797 0x1d445e58730979b 0x2f3e23785e69797) (w 0x7c00a801b0e25 0x19841ff4bd19032 0x13d42768b3897a7 0x11741e083e697ab)))) (q (q (q (w 0x2f6609684ba97af 0x63e0c781930321 0x95a0c9c1e10609 0x1d3a12ec25d0066) (w 0x7ec2a949f393e6 0x127c17f855083f7 0xf042534bdb8756 0x7343684bdd8a0e)) (q (w 0x223a5efc3c70792 0x79c180488f8caa 0x89c1ec857097c3 0x2f960638b8897c7) (w 0x2f9e27f84fb0d9d 0x2f4a5f4c29d07a1 0x8044db4beb874a 0xbbc084831497db))) (q (q (w 0x2fc6279862e97df 0x15ca5f9c2250ae5 0x8042b64bf58402 0x1384317884097ef) (w 0x15c4af4bf98b2e 0x2ff62a9882497f7 0x8d40aa80dd112d 0xbbc18a88f501fe)) (q (w 0x7841204bff80ca 0x16641258b289803 0x15b4030856a8497 0x26742b94b298b32) (w 0x1d32601c5990456 0x49c1924c0581ee 0x46409186c0980f 0x302e10588f49813))))))))) (q (q (q (q (q (q (q (q (w 0x2f4a606c5bd179d 0x185c4204c0f821a 0x2454609c8251823 0x2a1c0f08658982b) (w 0x101c317861709c2 0x305e2cb8411081a 0x64260cc1310ed5 0x3a40a14c1b89ee)) (q (w 0x2a9e5538562983b 0x8fa60fc1210ed5 0x3a460b4c218416 0x15aa60bc6190f82) (w 0x263c3d44c238b32 0x309e288876a984b 0x15cc19383bf12b1 0x2a1c03b8c0092b3))) (q (q (w 0x104420684070aea 0x16645fb823e9853 0x30b606e88d69857 0x257a604cc090645) (w 0x16c4c04c2f8246 0x45c0ac4c3180be 0x1644c04c3381e2 0xeac4124c3580ba)) (q (w 0x17602e89a6986f 0x206432484850bed 0x269e2cb859915e6 0x12142fb86471081) (w 0xba41758c398b2e 0x30ee2cc827504e2 0x30f602f805b06a5 0x165c1d183ab17f9)))) (q (q (q (w 0x30fe30c87c097fb 0x23b4330849f01c6 0x119c50f845d07fe 0x1cc0ec8bfd07ce) (w 0x163411f823b00d6 0x2ff2620c3bf0fe2 0x116c11d83e703b2 0x165c620864d0bee)) (q (w 0x30ec40c87a90582 0x9c417482eb134e 0x15b413a8201077e 0xe822fbcc230b32) (w 0x7140ab80f501de 0x25de4bb80da934f 0x20c1d080ef064e 0xba43c68127134e))) (q (q (w 0x17dc2b3827504e2 0x30043e049a787b2 0x30ee41282c1039e 0x309c29d81c30ed5) (w 0x1d3403c8c3b1032 0x17cc17487a9134e 0xbac2fb85750bea 0x269e251827504e2)) (q (w 0x247e261891f0e99 0x210261dc0791875 0x2ddc5fc87c106ca 0x119c22e88ed0936) (w 0xfac1f3806b00e6 0x269c48f88190756 0x1ea43f8858d077e 0x17dc2ba88250be6))))) (q (q (q (q (w 0x247e13a827105d6 0xeac1ab8bf913ed 0xcac191836b071a 0x49c11d81e10f82) (w 0x20941608c3b0e9a 0x2c42e649a78946 0x2d344cc85110d82 0x17d4174840d0986)) (q (w 0x8044d388190456 0x15d42cc891f0ae6 0x9d413882eb0be6 0x1d32058c7a90bee) (w 0x15cc10080b1131e 0x1ea41608599123e 0x17d648c88248163 0x2f4a48fc88f0955))) (q (q (w 0x31c20c84cf0876 0x126c25384ab07ce 0x163424683ab093e 0x10c2fa80730fe2) (w 0x1ea420683bf12be 0x21022fac80b104a 0x27de3e089a78c32 0x15cc100823b03c2)) (q (w 0x166405885f51877 0x15d441287a90582 0x9d413882eb0bee 0x17d617b8b0e8163) (w 0x30ea620c7851081 0x15d441282c10b32 0x9d413882eb0bee 0x2fd411f4c3b8f52)))) (q (q (q (w 0x2e245f285f49887 0x1cc49287f1093e 0x1ea41d583eb00d6 0x30ec1df80b10fae) (w 0x9c41758575104a 0x23622fac5f704ea 0x1834304854f046a 0x31042fa4c458756)) (q (w 0x30ec1df83eb188a 0x2c43eb85f30756 0xbac2fb8575104a 0x2c63d4827504e2) (w 0x1f5a2fac2c116ad 0xb042b682251136 0xf9a2fbc5990162 0x92c2b583bf17fa))) (q (q (w 0x2c42cc85f70a42 0x30ee1df89388bef 0x20e423785990ae6 0x15e42be8247104a) (w 0x17de40c80b10bee 0x17142cf86ab1499 0x14945e785e90b86 0x209441c846f14f2)) (q (w 0x1fc42c685790afa 0x17dc40c80b10582 0x31162cc88009883 0x311e2cc8c410ad9) (w 0xdcc6238201128d 0x2c462287d70bee 0x3ec1d045f79882 0x1dac0d3856b01ae)))))) (q (q (q (q (q (w 0xd5c0d680ff0616 0xdcc5ab83910632 0x89c122824306fe 0x9d43c685990402) (w 0xc3405882c104ee 0x42451289568487 0x1664121856c848b 0x16645fb88f48487)) (q (w 0x90e1b982430f82 0x130c0aa83fb1015 0x116c09e85350e9a 0x13cc1d5893907d6) (w 0xbbc18a884101fe 0x914405413d835a 0x3dc1d0874d07b2 0xefc3c6884d01e6))) (q (q (w 0xefc09e87c10616 0x17dc2cc824b0ae6 0xe44127824704a2 0xe341ab8579104a) (w 0xdcc16080b10486 0x4f460c87d6827b 0x1f5c622824f0cce 0x257a121c0b1027a)) (q (w 0x15cc12782431806 0x4f43eb8225188a 0x4f6058840d0b32 0x90e09e84f90d79) (w 0x1814121888b0fad 0x13e4058824f094e 0x18409e83db077e 0x1842b683d91016)))) (q (q (q (w 0xa0c35042438b32 0x8645d082458d2e 0x170c2e286030c52 0x29e431f888b0096) (w 0xdcc4a38abf16ae 0x155416087f10b1a 0x209409e84f90462 0x2c42be88390af2)) (q (w 0x4f427c88e68497 0x92c2cc856d0402 0x311412789ba84a3 0x257c25882510fae) (w 0x2c420683db0486 0x16645f9413d827a 0x1664125856e8487 0x92e05882430fae))) (q (q (w 0x166412582470ad5 0x1cb2058c13d0162 0x19d209ec83905ce 0x106c1438ad3159a) (w 0x2a5430386030c52 0x16f443089ab0bce 0x20bc16087f10b1a 0x2df2123c3730162)) (q (w 0x20e42de88610c06 0x2c4417872d05ce 0xcbc08f831e8497 0x16f41e3899084a3) (w 0x2a421edc0b1105e 0x2c44178acb070a 0x1704109899a87f7 0x163433a88ed1496))))) (q (q (q (q (w 0x2182109c48f0fe2 0x1b7c41c865b06ea 0xfec40c84e70c8e 0x1384210862f0426) (w 0x127c2508605091e 0x153c2a582ff03d2 0x20bc29f85970b1a 0xd641ad83570162)) (q (w 0x20941d582139082 0x27c1ee43fb9822 0x1af64cf876a8bef 0xe341b58b570fae) (w 0xc9a1fdc2c107f6 0xdac1c280e91256 0x2f323c6c3730fae 0x26ac083899b0b3e))) (q (q (w 0xb9c41c83db0b7a 0x1e341c981af0e5a 0x1f5c3b582510e9a 0x16341b7837306ea) (w 0x2c441782310582 0x2cc125478d86d6 0x13cc317864705da 0x1e341c683571082)) (q (w 0xb042cb827504e2 0xe440da824a909b 0x1e3442688190582 0x304441283fb1016) (w 0x1e36252831887f7 0x5521fdc3fb13ed 0x213619a80f70242 0x24ae1ac835b0d55)))) (q (q (q (w 0x264617882f311dd 0x2cf24ddc657155d 0x28e44124a2589c2 0x2c7e5a38b1e967b) (w 0x2e86058840d184e 0xbac40c85991871 0xfec13a827105d2 0x82c52f88d885d3)) (q (w 0x2fce33086c894bf 0x8340638029141d 0x8fc1208145028e 0x2fde0d980791842) (w 0x2092601c3ab16bd 0x21046018c198c2e 0x307c192832b0f82 0xb042518bf70e9a))) (q (q (w 0xfec3d482e90fe2 0x224a613c0b1105e 0x1ac03982f70caa 0xdcc610831911b2) (w 0x2fdc61387d70416 0x20bc3d487f10946 0xb0417483fb0162 0x1f040ef824085ef)) (q (w 0x1d34447832b00e6 0x1fb2449c7d70fe2 0x2eb40a382410052 0xc7c44981b300f2) (w 0x1f5c31c836b0b8e 0x125442a80ff14ca 0x297c30286090926 0x14041e38849095a))))))) (q (q (q (q (q (q (w 0x163417482f71016 0x2c441782c10fe2 0xc9a174c3fb0f52 0xf1c4d242f781fe) (w 0x12b60d98390892b 0x2d02449c0ef0d81 0x1a924d2c0ef022e 0xf1c4804bf78d1a)) (q (w 0x30e609884be984f 0x30f4620c1ad0721 0xb04206827507ba 0x12fc1b9830d0162) (w 0x311e1608390987b 0x22ac41c4c4986e6 0x31240da872d05ce 0x20bc27c85111032))) (q (q (w 0x312661e83730162 0x82c61e84f9128d 0x2c44178c490f52 0x82c18c4c3d86e6) (w 0x91c0d7813c9893 0x31243d48b570722 0x30f407f81210e9a 0xdcc058882f0582)) (q (w 0x91e1058946827b 0x161a09ec13d0ed5 0x25e417480b11822 0x12f45718156987b) (w 0x1af61b586bc9893 0xc9419081310701 0x9dc13a8c3d049e 0x4f609e87d705d2)))) (q (q (q (w 0xd02477c8ef0475 0x305c3d44c3d849e 0x6bc1ab824b1082 0xc841b58391071a) (w 0x202c160874d187a 0x17cc4bc89a7027a 0xf343594c1785d2 0x206437c83b113fa)) (q (w 0x20942798bc916be 0x93c30b862f0f52 0xd5c1ad83251082 0xdac1c0838d023e) (w 0x165c2c6827704ea 0x4f440582c10fe2 0x2c441789a70f82 0x305c17485f30bb6))) (q (q (w 0xf3660b89cf064e 0x2b722f9c0e3111d 0x93c12583db06d6 0x20e417682eb0166) (w 0xba413a8271079a 0x251a125c13d1016 0x82c1b98a5f0f1a 0x1f5c1fd87a9049f)) (q (w 0x202c058882f0496 0x1845a5413d827a 0x92e355870c80c3 0x304c4f68ba11015) (w 0x4f410080b1105e 0x13cc323862e85d3 0x165c1c983571082 0xf1c40542ed8582))))) (q (q (q (q (w 0x6bc17643cd8986 0xba44f583cd0e9a 0x16f441c82e70e5a 0x4f41008c131336) (w 0x3092176c0b1105e 0xbb4160813d0402 0xf344f58c1285db 0x80417482ed0e9a)) (q (w 0x2064058882f027a 0x3044109882485d3 0xbb62e086748427 0x19940da81b300f5) (w 0x119c32a839307de 0x7a447684910426 0xeac1e5854f16ee 0xb043f8858d0462))) (q (q (w 0x27ac4cd84410a7e 0x20bc608882505d2 0x1ea409e82010162 0x4f410082c111fe) (w 0x2c64fb8c11104a 0xe4a09ec1b31809 0xeac444421385fe 0x236a1edc0e905d3)) (q (w 0x140425a43fb8416 0x1e3607488c8896b 0x19d252fc0890e59 0x224a56ec59f0b3a) (w 0xf725a5c159137e 0xeac24f4b5f80b6 0xc0c14186a49743 0x1c409d89f9112e)))) (q (q (q (w 0x2f2617787f10b1a 0x152a602c1010281 0xd4a56cc54f15b2 0xeac4644c11815e) (w 0x14142534c1781d2 0x1be2612c3c70926 0xbcc5074c3d8cb6 0x77416582409897)) (q (w 0x1b5e36b847683bb 0x29542528109164d 0xed42a74c4d8a7e 0xf3c4f54c4f83c6) (w 0x141c1ff4c51841a 0xfbc20e852a98a7 0x185c2c34c5588ce 0x21044bc85550b0f))) (q (q (w 0x195c025896298af 0x292c0e78a530f82 0x13f42818501155e 0x31c03c87f10b1a) (w 0x1dfc5464a53904a 0x24a431486cb153e 0x294c53c852908ba 0x20bc2ba882503ba)) (q (w 0x5143f8858d18ae 0x1ea403c8c55028e 0x191c40c874d0366 0x26ea529c8391082) (w 0xfbc294804d0056 0x294c2fd845b1222 0x5140a380c718aa 0x191c40c81b300f2)))))) (q (q (q (q (q (w 0x1fc42cb858d0b32 0x21043a688390162 0x185c59e49bb8f52 0x1ea44dd85fd08b6) (w 0x20e405885970b32 0x153a4ddc8410e9a 0x31c32b83af0052 0x1fc40a2814714aa)) (q (w 0x38424f4a538a7e 0x1fc42c688ed0756 0x294c03880690cae 0x2a363f8858d155e) (w 0x119c1d384630a55 0x2c9c4fc8140874f 0x1c403483e314e6 0x1b2c367869d14a6))) (q (q (w 0xe9c54685291442 0x1fc42c6853f1596 0x195435743a78366 0x294e16c807100d2) (w 0xefc519827f07da 0x2cc1c8838f1436 0x116c24483731846 0x15f462285fb0fae)) (q (w 0x166460c83a7105e 0x1fc42cb840d080e 0x20640d982310162 0x2ce41c88410c8e) (w 0x12143968075146d 0xe9c40c448988b6 0x160c41788250912 0x2cc2fc85fd0afa)))) (q (q (q (w 0x166441c89bb0462 0x2ce3a680b10b2e 0x129a1d3c36f1529 0x3062244c4391736) (w 0x18643e089bb83c2 0xb4c3a680790482 0x28de42080b30f52 0x179a329c20b0ca5)) (q (w 0xfba546c43b0b86 0x308e20c8b3d80f2 0x311635282090cad 0xe3262ac2d30bd1) (w 0x41c3304c5785a6 0x8944ac4c598206 0x16642f385bd105e 0x90a4acca370166))) (q (q (w 0x129c62dc82f077e 0x18a4249899518bb 0xc1a62fca370166 0x19d43f680e503ca) (w 0x122423487f10b1a 0xe1430c87c112b2 0xdbc1ba836b0166 0xdcc3eb874d18be)) (q (w 0x16745df882492b3 0x16f42e18675105e 0x16642f485e7050e 0x28dc05987f10b1a) (w 0x318e1ad8c3e98c3 0x122463184690ce9 0x317c4ac839318c2 0xdd405987f10b1a))))) (q (q (q (q (w 0x12261b987d706de 0x21543eb85bd18b9 0x28dc059886b0c7e 0x122642084890e9a) (w 0x2efc1df89391049 0x179c2de882f0486 0x21404780c308b6 0x1cb40b3809f0d82)) (q (w 0x6b40d781a70356 0x28dc05980b10b32 0x25663a685110262 0x20bc2d38c3b0485) (w 0x179c63085bd07ea 0x1c0451b80b30bd2 0x1f5a61dc58d0d56 0x169a35ec3730d7a))) (q (q (w 0x16f44d5899b0836 0x1af41008225105e 0x318c35587011876 0x2cc2c689590726) (w 0xdbc1ba8841146e 0xdac1b987d70ed6 0x24e42ee8bda8837 0x20941df88550c7e)) (q (w 0x14443e08617097e 0xe343b586190262 0x171435246bd8166 0xc545b7863f13f2) (w 0xd64177882501d2 0x318c30c87c10c2e 0x2cc3f8858d071a 0x1af635e87d70e9a)))) (q (q (q (w 0x13844acc3570c5d 0x202c20d86bc98c3 0x122642088190912 0x180c0838bcd0abd) (w 0x74e2de899503a6 0x129c2218b850ce9 0x90c5df83bf104a 0xdbc62f81d3105e)) (q (w 0x2cc3f8858d0b32 0xc343a68a370462 0x317235ec3730fae 0x163453c885503a6) (w 0x21ac3eb82310166 0xb2435e874d146e 0xc8a0e9c0b3059e 0x261c5cf46bd8652))) (q (q (w 0xc1c013804505e6 0x1e340a081470606 0x1d343f8858d01d2 0x4c435e87c10166) (w 0x1f5c1b7876b0d4a 0xdac1c3838306e6 0xb241678a370b1a 0x2cdc412486b8166)) (q (w 0x177c4178675177e 0x180c31485bd0b86 0x166431e863f14f2 0xb3c51b87f10b1a) (w 0x8622efc0b30592 0x1f5c4a388650096 0x16f435086970bbe 0x163431e863f14f2)))))))) (q (q (q (q (q (q (q (w 0xb241678a370462 0x74c405886b0166 0x17c4af41d38912 0x10341128243063e) (w 0x1226167838c80bf 0x1d342efc1b3120d 0xe4a0e9c0b303a6 0x2092432c2cf18c6)) (q (w 0x90c5df83bf1276 0x21ae0598a370b32 0x139a49dc0e9187d 0x141435bc6b70dc2) (w 0x74c3f8858d0a0e 0x141c35b46e1883a 0x2224370886e930f 0x1b86420874d1276))) (q (q (w 0x106a59bc41d0d6d 0xe243c64b9f870e 0x1064210841d0bd2 0xb3c16486a8987f) (w 0x1acc2e18a8d152a 0x30fc27386df0dc6 0x2c1c05987f10b1a 0x18643e0893b03a6)) (q (w 0x19d261fc8410e9a 0x17142e18c3b082e 0x18ec631838906b2 0x128430686050606) (w 0x18643e08c3f093a 0x2c1c05987f10b1a 0x21045cf893b03a6 0x1ed25cfc8190e9a)))) (q (q (q (w 0x1f044648307005a 0xdd435e8383059e 0x1fc42c6836b0836 0x210449d8a370166) (w 0x11a4365441b8e9a 0x20941df89390876 0xd643548617097e 0x318c16486190f82)) (q (w 0x163420d838f0722 0x2c1c27c80b30fe2 0x51c02280ff03a6 0x1d34420893b0282) (w 0x2064370880b173e 0x170c53588568837 0x12c0168c6306b2 0xc544a083030c76))) (q (q (w 0x183430287c10626 0x30fc24e84a10c32 0x1fc42c683731436 0x1d34420893b0166) (w 0x2f2235ec41b0fae 0x28cc30c87c106b2 0x51c1b9838f0722 0x1d343eb893b0282)) (q (w 0x106e420841b0d7a 0xd5c1648bab0d51 0x2fe443285e7155a 0x1fc42c6851d09ca) (w 0x193c3a681b303a6 0x146c05985db12f2 0x11ac01688ec8d7b 0x14ac24e84a10cb2))))) (q (q (q (q (w 0x163428185bd0d7a 0x74c435882f0fe2 0x3a40a08147008a 0x2cc0d986190f82) (w 0x139429541d38e9a 0xd645e481468d7b 0x18643e080e910ba 0xdcc1c783910592)) (q (w 0x1d340d981d30fae 0x5fc0d240b38166 0x2cc420417f8176 0x1a8434b40b38836) (w 0x10ec21f83e683a7 0x74e0e982188837 0x6f43b546e18b8a 0xdd41b786a88e9b))) (q (q (w 0x2182435caad10cb 0x9432b493b935a 0x2e1c11d823f021a 0xf445f482a30632) (w 0x163436786b50e06 0x15b441749ad8fe2 0x162c47f8c030402 0x25e42cc8a37904a)) (q (w 0x29ae30b85db0f52 0x20ba5c3c0f50165 0x1dc61483ed078e 0x116c242872d05a2) (w 0x166432385f90bfa 0x28da5cfc0b10b2e 0x1ea44bc85990c2e 0x2e7c41c8a3785a6)))) (q (q (q (w 0x1f04059832f0f52 0x2f264208819134e 0x176c3e08231146d 0x8044ee8860946f) (w 0xf345be85630c06 0x1ea21e6c0b30b7a 0xf344178243146e 0x128c4d3840d12be)) (q (w 0x2942121c0b31696 0xeac5be89ed0ab6 0x1234417853f17ba 0x1ea42c1857d104a) (w 0x16643238b9f0bf2 0x2c43f885970b1a 0x277642089a70f82 0x15e404081ff04a9))) (q (q (w 0x20bc3d4822b1652 0x2c413883cd146e 0xf3600789a70166 0xb444ed8573105d) (w 0x1f4040872d0f52 0xf340ae805d00ae 0x273c05985990486 0x20e442080b31792)) (q (w 0x2e6202ec81913ba 0xd640db86a508e6 0x16345ab839118c6 0x2cc46d8373026e) (w 0x2182121c9a70f82 0xb3c10c86a50c56 0x1a0434b82430592 0x163432886550cae)))))) (q (q (q (q (q (w 0x1f0446d83730fe2 0xeb44444243934e 0x42c086824301d6 0x1f041778373062a) (w 0x297c0ab4243934e 0x235c5ab80dd05ae 0xdcc18a80ff0166 0x8c412143cd85de)) (q (w 0x20644ee88391082 0x77c0f088568487 0x2d5c1208c6306b2 0x1ea419d82d317fe) (w 0xc54086810b0486 0x1743eb82ef06e6 0x16344ee88390e9a 0x269c3e080b30fe2))) (q (q (w 0x17642089791032 0xcbc3d482d314d5 0x90e05989a70f82 0x26fc6048ae70701) (w 0x9dc13a874d0486 0x90e05981270986 0x1ea41688c290b0d 0x2b940ae438192f2)) (q (w 0x71c05981270986 0x1cb41c0832f0afa 0x191c2fc85fd090a 0x165c2cc82431072) (w 0x269c3e080b30162 0x28b4370863e8487 0x12ec41283bf09f2 0x318c1ac86171452)))) (q (q (q (w 0x130c2c68231079a 0xc5402580ff0166 0x1f0446d82ef06e6 0x162a1e6c74d134e) (w 0x2ffc4178c2b0c2e 0x1ea419d8c0b05a6 0x2cc2ed874d079a 0x90c3eb897906e6)) (q (w 0x30b21e6c9a70f82 0x15f43178c4906ae 0x1cb41c081c709e6 0x191c2fc85fd090a) (w 0xc5407f83cd1072 0x90c3eb82ef06e6 0x210402e880b0986 0x2c42cb840d0b32))) (q (q (w 0x20644d387c10166 0x9040ed886480bb 0x90e1688077071a 0xe341b58a9b047d) (w 0xf3622083fe8703 0x161e18f82010ac5 0x1b8629484710e59 0x165c2938c610725)) (q (w 0x11ac51a474d80ba 0xe342e2835b15e2 0x163442a863f13fa 0x206602e85010fe2) (w 0x121c36080831461 0x6d4396809f02ce 0x2c420684070e9a 0x6ac02e851b0166))))) (q (q (q (q (w 0x20641b58841034e 0x14642ed82d30c9e 0x128c208840d0a36 0x14044bc89a70f82) (w 0x10ca3a6c7a900ba 0x27c3608b870106 0x25e40da872d02ce 0x206602e851b0166)) (q (w 0xd6c444ca210ce9 0x273e02e87f10b1a 0x18a424988491251 0x273c1c982cb0cea) (w 0x20642948bad08ba 0xdac1ba81ab034e 0x146c28c87f10b1a 0x29e42518411081a))) (q (q (w 0x1ea43a6805d0a02 0x2daa28cc9a70f82 0x804412896303c2 0x20bc2b585730aea) (w 0x23844248603077e 0x14042cc88550c7a 0xeac3ce481980ba 0x1f0428c8818939f)) (q (w 0x1d3441c87a9134e 0x2ca28cc0b3023e 0xea41f748198372 0x11044d68bbd08ce) (w 0x27f45ff874d11c2 0x3fc10188550c7e 0x2afc46d83730216 0x14643eb833b049e)))) (q (q (q (w 0x1fc43d4876b1032 0x25e402e85010166 0x157a1d4c9a70f82 0x16f44ca85198c06) (w 0x80424a882e8e9b 0xcbc251825100be 0x212462d405f8166 0x17c1b5885511c2)) (q (w 0xc0202fc05d0a02 0x1a8432a835b03ca 0xa8c2ad82190d2e 0x43442a863f11c2) (w 0x2afc46d83730216 0x29e43f8858d05de 0x1daa0f2c05d0a02 0x8c40f287d700be))) (q (q (w 0x17e4d387c10752 0x25120f2c07707d9 0x223408e86c1011e 0x6d439689a50112) (w 0x2c42068407035a 0x2cc19a805d0a36 0xe3411988f48753 0x1ea41d4876a892b)) (q (w 0xe341c782d3027a 0x1b021d4c83900ba 0x1cb402a80831416 0x6d409e81550ed6) (w 0xe3c02e80b3035a 0xcac191832506d6 0x17c40580b3024e 0x183c26a83fe827b))))))) (q (q (q (q (q (q (w 0x170c31984210da2 0x2f3c29285e90b7a 0x163418081e108de 0x195a26ac05d0fe2) (w 0x80411d81df00d6 0x135417983270702 0x1fc42c686ab0d4a 0x17c40580b3024e)) (q (w 0x1f0453c82d306d6 0x8ea1c0c375027a 0x76c1c044d59536 0x2cc09382d309aa) (w 0x1f041b5805f1016 0xcbc1914381827a 0x49c1c087a90c67 0xdac02f880b0166))) (q (q (w 0x185c32643819072 0x2c42cb85990bf2 0x223602e851b12f2 0x251605981271535) (w 0x1fc403580e30cad 0x14a422e8a4c932b 0x265411f83870a4e 0x17c40587f1128a)) (q (w 0x29e435286ab06d6 0xdd409e87c100ba 0x8345dd49458b1a 0x251418187cb0c16) (w 0x20944468575105e 0x16340ef81e103b6 0x4f43e083810fe2 0x22221c0c3750f52)))) (q (q (q (w 0xe1c1658a77175a 0xe0418084d50c0e 0x1fc42c68a7906ea 0x17c40580b3024e) (w 0x4f43e0805d06d6 0x2cc09386330f52 0xe061b5805f1016 0x231418081e11825)) (q (w 0x1ea409e87c10702 0x3d445286c0827b 0x1dac3968b41134a 0x49c02e838f036a) (w 0x2cc197805f1016 0x4f61c0813d0c67 0x1c341df8a7f17d1 0x80411b86ab0ae6))) (q (q (w 0x15544a38a790c7e 0x1741b9858d0b32 0x20ba1c0c2c30596 0xe341b98381048e) (w 0x1f5c1b983a90bb6 0x8cc1804247827a 0xe06177838d11ea 0x1f5c1b982470f82)) (q (w 0x343394247827a 0x31c01483a98572 0x21b447a83010096 0x21343e082ef11ae) (w 0x6d43b5872d0112 0x4dc3f8838f035a 0x202c1b9805d0166 0x91c3d4884d80be))))) (q (q (q (q (w 0x209209ec13d0fae 0x24341d588390aea 0x15cc2b683bf07d6 0x1664100820b105e) (w 0x30dc1f7424780ba 0x22439684710c36 0x20e602e80b300ca 0x23c0c88a250185)) (q (w 0xb0c53d48898d82 0x15cc100823b127a 0x126c50684e5077e 0x154441786090e32) (w 0x7841d58c0311f2 0x1743f8858d0b32 0xd641ad8617104a 0x1ea44fb813d1082))) (q (q (w 0x2cc19788a48e33 0x1a945cc85a4911b 0x152c32b845d0df6 0x1394304849111da) (w 0xeac4898b6f093e 0xbbc47a8617104a 0x10c44687d706e6 0x37407a80ef0d82)) (q (w 0x202c05987f10b1a 0x21041ac835b00be 0x6e43b548a580ba 0x2cc1978c08921b) (w 0x9d44bb86c0928b 0x1b824a2c88d128a 0x17405981ad038a 0x251404381548dc3)))) (q (q (q (w 0x251637080b3065e 0x138407583ad0941 0x59c337818b0caa 0x4dc3f8876b0222) (w 0xd4a4bbc0c50166 0x1cb404f80630962 0x17413a81b50ed6 0x117414c86748963)) (q (w 0x14a45d6839109c6 0x1743f8858d0a4e 0x55c2588888932b 0x6d44bb872d0112) (w 0x21b4100804b132a 0x25143eb837311ea 0x2cc05888a50dc2 0xd6c1ab805f1016))) (q (q (w 0x27dc02e813d06b2 0x2d443eb413d8e32 0x27dc09e80ff024e 0x4f602f880b0166) (w 0x2202370c2870bd1 0x31040aa47198756 0x2cc1238065046e 0x26ec26a423786e6)) (q (w 0x116c123c52b070e 0x64406184e109ee 0x2bc04180f5011e 0x103420382750d82) (w 0x146c05980b10822 0x20640d581a702ce 0x4f427c836b0ed6 0x30d419344d580ba)))))) (q (q (q (w 0x4f427c876b0166 0xe4c16586749103 0x1fc42c6851f09ca 0x116c123805d027a) (w 0x23c1ab83690186 0x1b0405784d50106 0x69c0d581671102 0xdbc1ba876b1032)) (q (w 0x9c41b584fd0a06 0x2c4206827704ea 0x17409e84f90166 0x3d4449424785f6) (w 0x159c1ee44d58166 0x18b425f83270bf2 0x2c42cb840d0b32 0x17c405813d09f2))) (q (w 0x30c0c38197090e 0x23c04181910176 0x146c058840d080e 0x1b0405981b900ba) (w 0x2b3c4d512e6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1491011),(5,100616455241791),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(23,66498889919009148279898245),(31,15302434981),(46,1925216),(47,1925207),(48,118761685573767),(88,1925297),(89,1925272),(158,1925214),(191,4503242154706674709499879797932168),(199,8228238752157246062732),(201,454892702778335252),(230,1842008535035191302),(231,8412530502476195242009),(232,14905230450026009223186),(233,262474118076930293647676858374),(238,55528357437448),(242,43985163067409),(245,10773132750418941878276),(246,10773348923201055662084),(247,10773348927599370608644),(253,8707908163811694452869),(254,810742502202318980),(255,1026919682631049348),(265,238717171012993045),(267,10846928735012546469894),(268,10847144907794660253702),(269,10847144912193109417990),(278,1035923583082487942),(279,1035927981531652230),(283,71031180979799900786335783),(284,15053047628335000698926),(289,14905446626106724917265),(290,10884056418588134064165),(291,8670793955842898436137),(293,1652879341253935148),(295,56630687752233),(296,7010586999661312336025),(302,8560118009301034123397),(309,1806001728584532012),(328,38884422116383384638206446840648482964),(329,633901773527669423098173849748),(336,30239925592079),(343,557135889458790364289495687303),(344,131957436039345),(348,84023517582450822507331602),(351,71937838568131166416920721),(372,6778707988),(374,18777597050402363529304283675741339692),(379,104465886920727),(380,12027736550504854511622),(415,548888),(421,67623992123440),(424,1135011022027194523),(425,67102098387169056237207694),(426,104466222637215),(431,1053946228801650850),(432,1139539361270186146),(448,279256165937225769),(458,80273342496835),(462,213861857525859),(463,131957435981998),(464,896305396087570564),(467,901179),(468,1744450652739608897723787269685252),(476,15302492357),(477,13691822212),(478,15302434948),(486,123314529255307582965866562),(488,13503521126143398363182),(493,55531176108057),(494,126457663250566),(500,90719708946482),(505,62129789599785),(507,77380587521266241387331744),(509,56628540252201),(511,15053020595190753755202),(513,923326993851793540),(516,932334193106534532),(519,986377388634980484),(521,119860593524899),(525,6375989316),(533,66800715437450194964250757),(537,614085967227374159194523598984),(545,7584014415),(547,101167351906367),(548,6778798116),(552,118761685901462),(561,454917444675936324),(570,7969822201690503454870),(580,62126568210477),(586,2287666511357753499685),(598,53330475089945),(599,8302034751047790600351),(600,39050474191435125321577003667787145249),(602,62128917282903),(618,15771803782),(652,67627347927078),(672,5839020087),(676,34155881006742070077235208),(690,131407277514886),(691,626468691207104796430812979334),(699,1121523316177100897),(707,57430765657755213477240902),(708,74962256325247207124304038),(720,1639371844329701452),(721,1639371844329701420),(722,1639371844329504812),(723,1639370194458083372),(726,77380587593332632860598448),(732,62870599741582824055120008),(742,936832844864536709),(746,131957436235950),(747,131957436039342),(748,131407076245678),(751,62128917299225),(761,163424407639697964630605348868),(762,11878760503),(763,8486430124841710526607),(793,1058446529087914044),(800,495452590168391742),(808,1751936540138848260),(809,463901000940683289),(810,1769950938648330244),(811,1787965337157812228),(812,50581091942420),(813,1751958533056086060),(814,1823994134176776196),(815,3318039),(816,1842008532686258180),(817,59380406575172),(819,1040432681274646678),(821,7584202769),(822,3186967),(824,999917878961758361),(826,262470492037476332793191841836),(827,3350807),(828,216060074876946),(830,3318043),(831,3350811),(835,3318049),(836,3350817),(838,3252517),(839,3285285),(841,3350821),(842,3186983),(844,3252519),(845,3285287),(847,3350823),(848,1769972931565568044),(849,14757656497436332810258),(850,1783483730447679532),(851,14499402080404399087634),(852,1819512527466643500),(853,1842030525603495980),(857,14352044320389790793794),(858,14499618272979467206722),(859,32040076413534073967444034),(860,3910984495093021786156),(862,53331683287072),(863,508962289739964441),(864,129202415255684),(866,3252551),(867,3318087),(869,14942340130748496445506),(870,218259904036963),(871,14610298737421724516418),(872,224307217989731),(873,222108194734179),(874,8892253978219376681096),(875,2271892347914856037619194541916176),(877,3318097),(880,508950742452011053),(881,3318109),(883,3285359),(885,3318111),(886,80273342496875),(888,756685010740740136),(889,1026900988382969956),(890,138548264091780),(891,1080944183911415920),(894,2990429),(899,963850593599782998),(900,819735405523927094),(903,1035908187637710950),(904,684627416702812184),(905,1008886589873487968),(908,6778675236),(912,11207630898),(913,810728206269186100),(927,548917),(928,486444288650321940),(934,62129319952422),(942,7969961814377993674887),(943,86871217586308),(956,8302007711854148894868),(958,454900949786730532),(959,1819512527466668073),(962,77380586962746211119308841),(966,37387422310425),(969,9194569796),(974,454900949786730537),(986,2150098844208105591415719610859524),(996,8302025743848535490655),(997,2150098844208105591415721020260358),(1008,1117012568181407864),(1010,1044962120432017577),(1011,14647174191377277050886),(1012,1035926876180766772),(1014,2150168177918503742550628370685956),(1017,1080990366486618164),(1018,62126567981073),(1020,77380144799411771899838671),(1022,1116972980930379896),(1024,1071984270166646953),(1052,129204764352649),(1054,532369834232716843631435153543),(1060,56631157776466),(1061,101167217877125),(1062,129203958153271),(1063,6308945942),(1064,8255144004),(1065,7248584740),(1066,6308913214),(1067,144296340263207871467024375518977994047492),(1068,32988906012697),(1069,32989040255001),(1070,29139205824534),(1071,16040017982),(1072,67077793439806),(1073,544759511306622051278283489413),(1074,222108462866476),(1075,8302007728900203028615),(1076,70730462401132714161070230),(1077,32040113316021723254480940),(1078,34088551882774),(1079,6174728212),(1080,6936791011218947203212),(1081,84122774044758),(1082,1067452075250319412),(1083,16644481144),(1084,1482872),(1085,68010047175512486482985096),(1086,60480052568134),(1087,12950091770787864870978),(1088,1058450378318856327),(1089,1121520016703086742),(1090,8523364128893101547655),(1091,7010591510957722353799),(1093,8188051511),(1094,1058464122214359175),(1095,19949268380100378662846468),(1096,7010478905023045746830),(1098,6789217058628868161672),(1099,30240126828564),(1100,30240126607365),(1101,3691380768),(1102,8191070525740457050254),(1103,16711581748),(1104,2039860),(1105,9335137994716412084412),(1106,1058438831164334133),(1107,55529901023268),(1108,7969709596305850957959),(1109,62129319952446),(1110,136350247624824),(1111,833250047327371304),(1112,15089679859869974413318),(1113,833258850064728118),(1114,9445872508950931939516),(1115,1153060609002676412),(1116,7010591510958125162646),(1117,10805780576),(1118,1153060607593250925),(1119,8302007711854148894856),(1120,8302007728899599098006),(1121,6308978750),(1122,6308741171),(1123,1013432526134640680),(1124,37387422310420),(1125,131407076188334),(1126,122060556427411),(1127,16039788606),(1128,118207768879236),(1129,968375087236669593),(1130,4026982432),(1131,32989040254996),(1132,3691397158),(1133,3691421734),(1134,454896551270432809),(1135,7969822190145161461893),(1136,53332153090118),(1137,45633759518740),(1138,2271904730338006202848682145497134),(1139,6308683814),(1140,463924093772029993),(1141,83572547723273),(1142,32039596730626465721270276),(1143,17614360195764927819169330527440355332),(1144,32989040255012),(1145,139102919516319),(1146,34088551882790),(1147,130299711848496),(1148,454917442998018089),(1149,59380406648900),(1150,968374535400382488),(1151,454892702644117542),(1152,6308945990),(1153,90713266470932),(1154,486444289657053225),(1155,62128917299232),(1156,16711352344),(1157,62128917282841),(1158,15771902105),(1159,986407080079646870),(1160,43985163067417),(1161,6778748948),(1162,6778749010),(1163,1026920776773058580),(1164,6778568712),(1165,53327991832584),(1166,8191210155471317229718),(1167,1764772678842775185929809761976324),(1168,8412525984030879195161),(1169,118761685434463),(1170,38487470710809),(1171,125356405727284),(1172,36876370046356342671261740),(1173,1842030525804879918),(1174,125356539945014),(1175,12818792558),(1176,8117414171977224282252),(1177,30240126828569),(1178,67623992074260),(1179,7584096323),(1180,6778650694),(1181,508967237945180222),(1182,508962286787174438),(1183,1121523314164293729),(1184,29140413874201),(1185,8117414157133011886213),(1187,51681207705638),(1188,53331817504836),(1189,16912752793),(1190,16913473636),(1191,29139205824520),(1192,33551491928950896100589612),(1193,22542136057876),(1194,6510272582),(1195,391858252256043033),(1196,1153060608667254845),(1197,247715573369208839),(1198,8254947348),(1199,117661570228358),(1200,30240126844950),(1201,454892702174330888),(1202,4169464113549619372064),(1203,76473450268042321884119185),(1204,22542136057878),(1205,238708374114467845),(1206,7674638263316085088398),(1207,72845455256526777146785932),(1208,454892702174330905),(1209,87421241950355),(1210,594278926303732227210487120008),(1211,4766831770675407535518378918862854),(1212,2040043),(1213,11207630901),(1214,8191075032088595030158),(1215,138552894759063),(1216,8191210140077684605070),(1217,16106971203),(1218,32988100558865),(1219,262472306053471627632829890626),(1220,68010194893611054185111712),(1221,1121500773102117017),(1222,118761685827607),(1223,26391030841369),(1224,2150190453584401461496005454520324),(1225,62870636662092569238446216),(1227,1013428677844263110),(1228,972895730301067411),(1229,60480052568102),(1230,109413756493959),(1231,968378385771577503),(1232,7047444454062500708488),(1233,62128917086216),(1236,67),(1237,62129655570480),(1239,50583038468167),(1240,77379554463065167451390111),(1241,77380144799408473029337248),(1242,9445746396066469306528),(1243,130857387212871),(1244,127004733988935),(1246,6644547646),(1247,7969822190145161576581),(1248,846777897163456665),(1249,62126970511368),(1250,127558852329543),(1251,56630687973398),(1252,548905),(1253,1085494519158849702),(1254,43985028849681),(1255,55529364168745),(1256,828762946817564807),(1257,1040432681274491015),(1258,138550747275415),(1259,67102393539577835217404049),(1260,8117490718327079862417),(1261,62129319575569),(1263,828762946816958503),(1264,131951059410985),(1265,101167352037439),(1266,67102172214685994126139542),(1267,62129655119889),(1268,72846082459336082153635976),(1269,56631627399206),(1271,1135039057156775977),(1272,62128917159968),(1273,1080947483116970008),(1274,16913301573),(1275,1925172),(1276,14647012062339038109700),(1277,9334975842585475760268),(1278,6510305342),(1279,123314603042287727034376258),(1280,499953440211329074),(1281,508967237811044429),(1282,2150187984959095415146879673450502),(1283,62126433837088),(1284,7584178224),(1285,118209647992979),(1287,25994340335139282386731012),(1288,9150553421901131186296),(1289,2287643990609495269397),(1290,32946918338680239438708780),(1291,972895727079120967),(1292,34088551628819),(1293,34088551653395),(1294,5192923329041194579903115133526178),(1295,6510305348),(1296,6510305312),(1297,5839020041),(1299,26391030824985),(1301,9150589481488032718968),(1303,8187682863),(1305,3691388975),(1306,2292174757820886732389191126466604),(1308,55530706247705),(1309,53199119357156548477517959),(1310,7584178256),(1311,9297875165764446707844),(1312,753731),(1313,6308634671),(1314,876606),(1315,6778658893),(1316,7248584796),(1317,33853944744784538091667500),(1318,15053020599040051101762),(1319,1085495069048758447),(1321,18610530701354691351287750754771795977),(1322,56631627014151),(1323,1639371844329504817),(1324,5839044630),(1325,7181475876),(1326,6308741179),(1328,30239858483222),(1329,247725470584791078),(1330,56631425687559),(1331,22542136057861),(1332,59380540940324),(1334,56631426277455),(1335,59380540940356),(1336,55531578957860),(1337,2150158270771006118223683948429316),(1338,61028264697864),(1339,67076719501344),(1340,770107),(1341,33853944681723146380099628),(1342,876638),(1344,53330877554705),(1345,15302303844),(1346,247720521641435143),(1347,1026940575633997924),(1348,454889953395154949),(1349,1482859),(1350,62128782958640),(1351,1482819),(1352,67076719501374),(1353,7181475908),(1354,7382483003),(1355,66800826171964430826479758),(1356,72845418376549429549342860),(1358,981902380337037398),(1359,262471701406026817888745537580),(1360,6174761028),(1361,1139547059999326328),(1362,55530034888709),(1363,67103352950408152362049574),(1364,7674638256168252850309),(1365,55531511775268),(1366,14942340134597927993410),(1367,14610298741271156064322),(1368,101167351906343),(1369,1080987069898653895),(1370,53332622442513),(1371,14462706768234515324934),(1372,122060220317767),(1373,1040450275608019079),(1374,1080983771162443888),(1375,6308683798),(1376,8117490733720645304465),(1377,62870636662092569238446220),(1378,72845455265533977341075596),(1379,15053002578593220976646),(1380,53331616104480),(1381,463924644199129120),(1382,56628540227631),(1383,463901001544548359),(1384,144296838723706290810476723457673614475268),(1385,56631426162767),(1386,13355319364),(1387,15053034108739421585474),(1388,88255311515560969450618884),(1389,230277703712709546330472767494),(1390,2292182188181463838263381710028846),(1391,557139212270719285252192338054),(1392,7584186385),(1393,126457663250569),(1395,123709487833241),(1396,65288783476248604302254213),(1397,972895730301067417),(1398,1035946675980648595),(1399,7969822189595405721735),(1401,1121527164670107745),(1402,6913007703),(1403,6789122479188201316485),(1404,9445818464103182475345),(1405,67077793366095),(1406,33853944744784538091667493),(1407,6913040420),(1408,62126970576913),(1409,1035925232349929606),(1410,59380406452244),(1411,6376087572),(1412,6752269527285920596103),(1413,34087612129297),(1414,110016271317446433922424869),(1415,3691397142),(1416,7969822195093433688197),(1417,53327991848980),(1418,548872),(1419,9445746397716005191833),(1420,126457663250599),(1421,3726683693040301154325),(1422,7248584771),(1423,1035949974583173326),(1424,76473450434700800018350225),(1425,968378385838825625),(1426,262470492037476332793527459884),(1427,88859848212345678522023942),(1429,5839020054),(1430,1139534415481462938),(1431,86871083065377),(1432,77379554490089510772719684),(1433,55529833930793),(1434,86871619936289),(1435,32040076413534073967386690),(1436,981897982155882520),(1437,454893802491289620),(1438,43985028849689),(1439,999917878961578119),(1440,55616823417926319323906193),(1441,34087612186641),(1442,614085967227482249434072531092),(1443,122060287959175),(1444,7969714099905612644361),(1446,8302034750497363517593),(1447,9445746397716005191839),(1448,3691421718),(1449,65287897906426777977897028),(1450,1040457421293019305),(1451,4026982448),(1452,391858251249369095),(1453,6912925718),(1454,53332488224785),(1455,126457663250575),(1456,9445854489604955504793),(1457,1153060607592603709),(1458,9445746396616225054880),(1459,53882177339442),(1460,62128648724528),(1462,15053092659383337893938),(1463,454892702778163205),(1464,6778749015),(1465,463901001544704022),(1466,14026326024),(1467,2150185511194489454754942872363014),(1468,633900261816965561004399526040),(1469,33539064520742),(1470,60480052543575),(1471,18777495623497855873748518408166719492),(1472,70124486763719268796407943),(1473,62129185767501),(1474,62129185644621),(1476,19949194593122984313012228),(1477,10773348927599706152964),(1478,65289927187903518518485139),(1479,131951059804241),(1480,13429734144349726933060),(1481,26296571794562482562048004),(1482,9445746397715199795360),(1483,9445818456959444689056),(1484,62127776063527),(1485,62128715882575),(1486,279807698028289527123580387394),(1488,6778667028),(1489,7382720599),(1490,68010268423848631332905102),(1491,60477300727830),(1492,45085144285189),(1493,32989308690457),(1494,53332622811168),(1495,8486263457566811160592),(1496,131956831281231),(1497,1116976830227726456),(1498,252559716987521837668862312452),(1499,1135008822264774680),(1500,262463237744553761983627837444),(1503,1071983720276615337),(1504,8412679160296561352741),(1505,138548129570897),(1506,262470492037476332792856092678),(1507,596758434119235748101247860910),(1509,614083548268970816258965700624),(1510,262460819745340580137078677510),(1511,62129789739056),(1512,1008926177124515936),(1513,262470492037476332790507159556),(1514,1139532215585275928),(1515,53332153065540),(1516,999917878961954963),(1517,486444290596642869),(1518,5839142991),(1519,30226798337544528532512789),(1520,454896551270432813),(1521,1044962121572753543),(1522,19949194593124084025966596),(1523,119687567288493311217205314),(1524,13503521126143398363185),(1525,262470492037444807593115566084),(1526,130857386434599),(1527,391847256133115929),(1528,1153060608667295932),(1529,1472713363241877508),(1530,130857387474983),(1531,1319612968828518444),(1532,140753260478557),(1533,117661570228361),(1534,129208186863685),(1536,454892702644117512),(1537,56631627259945),(1538,247715573369307155),(1539,968375087236694169),(1540,8670825499740041584772),(1541,463904850171043881),(1542,62129319977008),(1543,17614096576439607659654618920056406020),(1544,4503205018319401390856188218966150),(1546,15771336786),(1547,55529364168729),(1548,16980467812),(1549,623989487689429331609121882252),(1550,29138736037896),(1551,129207045922967),(1552,463901001410486280),(1553,418877101106864153),(1554,6912958551),(1555,6912983127),(1559,7896134314484615553175),(1560,8191250689517163847815),(1561,65288783476248604704972947),(1564,999917328065290399),(1566,1643872141999194156),(1569,8781690619454541864968),(1570,17613609726801645310645872814238875652),(1571,11878776864),(1572,569517707998561897618575900820),(1573,212945636025596127444004290564),(1574,727939876666328871027303718935),(1575,55531914207237),(1576,463926292795170823),(1577,123314344738327250707513410),(1578,62129655382057),(1579,62126568210473),(1580,15089828501747556081668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691754,get4 s2691754 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691754 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x306a2cbc1b51685 0x25cc360808f0ace 0x146c208840709aa 0x104605981b900ba) (w 0x23b42f88bf91829 0xf9c03983a517fa 0xc6c03183bf07da 0x116c0bc81550a06)) (q (w 0x6944ba80c10176 0x10c04f888103fa 0x9c4208807d001e 0x2c43f8858d081a) (w 0xbec09e84f90a36 0x1cb4059876b0372 0x1ea44fb82470b2e 0x273c60c40b180ba))) (q (q (w 0x9c4058835706d2 0x27dc17d87a904ee 0x13541ec85728163 0x302c1008237105e) (w 0x1f5c19d837311ea 0x16644fb82fb0162 0x25e43d4805f1016 0x20e448681548163)) (q (w 0x2c4059833501ee 0x8de44684d483fb 0x6d423884e10a55 0x22404e872d0322) (w 0x101c1388155010e 0x2ca02ec05d0166 0xdac6044247921a 0x17404383570c66)))) (q (q (q (w 0xcbc11b824702aa 0x2c402f880b0166 0x244c3048b1a80bb 0x20941d58237922a) (w 0x23c0c884e10c2e 0x9d43608c1106ae 0x210409e84f9081a 0x23d4025835712ee)) (q (w 0xdcc43680b30372 0x1f5c42688a50ed6 0x7f43e080b100ba 0xeac0f6413d80be) (w 0x344071849f112e 0x19bc34582b90006 0xe4414c86a10cb6 0x4f404088a90962))) (q (q (w 0x23d4100876b0372 0xd6c1ac88a510da 0x1f5c426837305de 0x16340fe87c100ba) (w 0x17c40580b3026e 0x202c60f80b10462 0x195a02ec0b300be 0x41c0a1405f81d6)) (q (w 0x13c11f40b180ce 0x4f60d787f48167 0x213c253804d17c9 0x1aa20fec33f091a) (w 0x197414f83430506 0xe441c9823f0482 0x91e09c813b020e 0x316433083cf0955))))) (q (q (q (q (w 0x8fc0228a5884e3 0xe3213ac20d079e 0x9de0e88349068a 0xec424d8ad70a95) (w 0x12ac21f84d70d9e 0x39c2468247109e 0x9dc307859501c2 0x1234138865d0cae)) (q (w 0x14fc13a80e101ce 0x9de1a186b884eb 0x77410383910726 0x2cac51189eb0272) (w 0x9d613a83990fde 0xc6e1d884630935 0x165413486a30c1d 0x166c1b2862e84d3))) (q (q (w 0x290458e87ff09c2 0xffc2828a7886d3 0x266c2c885c70d52 0x1c0452b8a690466) (w 0xb0c16582710cba 0x191c1b443cf98a2 0x39c1e787e30ffe 0x123429f831b01c2)) (q (w 0x101e269860e86d3 0x314a1fcc3f909cd 0x9d4174440d98b2 0xba42ed836905f6) (w 0xb4c3fb83ce86d3 0x14fc18d836904ea 0x38407382fb091a 0x19c059427585d2)))) (q (q (q (w 0x2ce62c86610956 0x99c14f835d0715 0x4ec0ee823f0436 0x133c42782678272) (w 0x19541ff86bb0d2e 0x24941e483c10cae 0xeac48a8a471526 0x12344d480b31472)) (q (w 0xd7607080e705f6 0x141c1b4cbe91529 0xf3e352838b90ca 0x1a92134c59304d1) (w 0x18ea1b4c70506d2 0x1b7423b44118c06 0x24941e483c10cc2 0x39c51c83ab148e))) (q (q (w 0xd7416885db01c2 0x29e43bf435d9352 0x3413484b1848e 0x129c08383990cba) (w 0x384073848d109e 0x1dfc169838a89ab 0x1a5c13482670717 0x1974006870d0d76)) (q (w 0x31640ee86570caa 0x29ca133c13b020e 0xf245238a93099e 0x123451c83ab122a) (w 0x12ac2b3c43f01ce 0x39c24682670b1b 0xba413a84d501c2 0xa7c13b426785f6)))))) (q (q (q (q (q (w 0x77411f83910726 0x1fdc511813905a6 0xd7413387ef1656 0x99e17482fb04ea) (w 0x149c21c84e30d9d 0x123429484a7175a 0x2934523852a84eb 0x9a413a84ff17ce)) (q (w 0x41c62c8657001a 0x6cc4b481b3091a 0x39c17d8267151e 0x1eba133c2e901c2) (w 0x99e13382778c32 0xba21aec3b10935 0x12344ab85410ace 0x99c13b8109109e))) (q (q (w 0xd261a481d084cf 0x8f412082990435 0x50462c8a4c89ab 0x123424e851f09fe) (w 0x198403381428acf 0x13c11e459998b2 0x41c03384ab0be3 0x7bc13181d08c5b)) (q (w 0x134c26a860f04c7 0xf043f686970d22 0x195432e86d100f2 0x41c081810918b2) (w 0x18ce20e84a70732 0xa6434c82cb0d49 0xb411e84d50482 0x29f453c8633004e)))) (q (q (q (w 0x18ca351c1070212 0x40c084800d04d2 0x18ce2538399020e 0x127424f83c70d45) (w 0x213c24684a705f6 0x8fc130821a8d77 0x1b0626a8b8b03de 0x1a5c32e8691184e)) (q (w 0x123425383990caa 0x197425846dd85f6 0x1b72258c103020e 0x99c35d80e70276) (w 0x213c08381030212 0x129c1e386328d77 0x244421d83fe8c67 0xe5c62c800d04d2))) (q (q (w 0x1b7625281030212 0xe1c2838a450d65 0x1c1628f84e70dbe 0xd1454a85570c1d) (w 0x9041cb87048aaf 0x1b745338027005a 0x127c58380b1083a 0x1aec246849d05f6)) (q (w 0x1b762f188368163 0x2c605880790285 0xdbc3158557071d 0x91c5c5877f047a) (w 0x1b0400682690272 0x195434b865d0d22 0xbec08481070276 0x3840738267091a))))) (q (q (q (q (w 0x2c409d8b150162 0x19845c5862c8aaf 0x18b2382c6930166 0x9a4347800d03de) (w 0x156c31d426584ca 0xffa134c23d0c56 0x2cac38282651846 0xbec13380e701c2)) (q (w 0x12342ab84ab087e 0x2c424c86bb099e 0x2c424c8c228c5b 0x1cb61b9863a8d1f) (w 0xffc3b5c5950b22 0x1c14255843f0d1e 0x39c07085571656 0x123417d82670162))) (q (q (w 0x18b631686bb099e 0x197434b86910d81 0xe941ff468f8caa 0x12ac21f85050f53) (w 0x38459582650e0a 0x1ea2132c48d01ce 0x14141b98ba70b22 0x1234255843f1656)) (q (w 0x1c1435d82650f83 0x39c07085571656 0x126c17d82670162 0x8f2058c48d0c5a) (w 0x155e1058c211716 0x8fa316c535102d 0x50a35dc23d1716 0x51a3ebc4ab07c2)))) (q (q (q (w 0x159c28f87e3804e 0x159e246849f093a 0x1f5e24687d7093d 0x2c4133861b0f45) (w 0x263c14f863c8163 0x183c17886a90efe 0x1b9427383fd09a6 0x76c32e86d30b32)) (q (w 0x195434b83c709aa 0xe64083810307c2 0x18cc084841d094e 0x1234427849f093a) (w 0x156c31f426785d2 0xe1c1c483070d46 0x127c24e884f094e 0x299c11e8241091a))) (q (q (w 0x99c1da8027005a 0x12c2133c48d093e 0x99c07480e70f7e 0x12342538399109e) (w 0x1efc20642678162 0x6b431683fe87fb 0x132c0a3845b0876 0x129462c80791222)) (q (w 0xe5c27c81370946 0x10742708b070fae 0x1874246849d093e 0x14fc1b4440d84ce) (w 0x91c18d82c305a6 0x1414283886507fa 0x4ec32e865703ba 0x1ecc070848d020e))))))) (q (q (q (q (q (q (w 0xe2a1fec0e90f7e 0x2cc381838b8596 0xffc35a86cb04e2 0x2ce28287bf0f66) (w 0x1ecc24683fd0b19 0x19740e8427181d2 0x12c62828c5287fb 0xb4c38e8b210f85)) (q (w 0x1d640de824705a2 0x1f1c27987bf0f66 0x308c24d42478f72 0x2cc13882650b1b) (w 0x13e412384ab087e 0x2ce24680e901c2 0x14143e0858d07fd 0x12344ab843f0212))) (q (q (w 0x9c438287bf0166 0x123407080e90f66 0x2ce20680b104ce 0x2c1c00287bf130d) (w 0x127c24e841d04ce 0x2cc058848d01ce 0x141c48306800b 0x299c24f802d0482)) (q (w 0x123405980e700de 0x213c1d58632800b 0x2ce246849d093e 0x2ce05981b314cd) (w 0x195c3df813904e9 0x40c08380b301ce 0x213c24684a70732 0x31641e083fe8167)))) (q (q (q (w 0xf8448d42478732 0x2cc074849f04cb 0x14280848d094e 0x79c18340058162) (w 0x134c1e640b386b6 0x1974432863d0c7e 0x134c223863c84cf 0x3fc20e87a7048e)) (q (w 0x2312123c1090f32 0xb44a08307070a 0xd041f08147048e 0x1e5c074849d093e) (w 0x2c4427848d094e 0x91e002861d026e 0x261a138c0e91741 0x127c20e87a70f36))) (q (q (w 0x91c583848d093a 0x2c4002879701d2 0x159c13284a6848f 0x1e9c074849f048e) (w 0x2c400287970f36 0x1a6436040b1891a 0x91e35986cf0d16 0x996307830f0d75)) (q (w 0x1b44345869f0d81 0x233c2b74275873a 0x183c2698246879b 0x91e34780cf04ea) (w 0x1b4434884d304c9 0xeb41e08bd284cb 0xeb41e0824684eb 0xf84026841d091a))))) (q (q (q (q (w 0x213c24684a7184e 0x198432e8264848f 0xf8424683ad04ea 0x1074026810b078e) (w 0x213c24684a7048e 0x127424f80b1067e 0x2822123c2e9091a 0x29f4123426585a6)) (q (w 0x99e3308266848f 0x22aa206c7e70d49 0x15c22b3c74d13be 0xa4120458d8456) (w 0x92c5f445998046 0x7f42cc82d30596 0x18fc4a384410546 0x1234253824f06e6))) (q (q (w 0x1f720feca7914fa 0x43a316c7530656 0x31c2cc877f0cbe 0x29e40fe8be5009a) (w 0x91c058833f14fa 0x213c24684a7009a 0x16542c9860e83fb 0x7040e58716848f)) (q (w 0x1a8e34b84d48c67 0x1c160ed835b060d 0xc1c12083831189 0x1f9e013802d060a) (w 0xcfc2f9c0eb0be5 0x10743f382668fdf 0x2d5a3f3c49f0e0a 0x1974352877f06b6)))) (q (q (q (w 0x18a41ff47f18cae 0x202e31f863d0882 0x129c026833f111d 0x202a40cc84f091a) (w 0xe0e16183830d56 0x18fc31484410d6d 0x86c11f48258c7a 0x1a9434c83e1078e)) (q (w 0x86e1c1882506ea 0x215c13a83771185 0x42c44b81e103b6 0x213c253804d05de) (w 0x123424e849f083a 0xbcc10d83028707 0xe0c53c87050fce 0x213c253804d067e))) (q (q (w 0x127424f841d14fa 0xc3f3421b891a 0x13419f849d0436 0x29f4427848d094e) (w 0x9d45ef8b668437 0x38c24683ab074a 0x236c10187f0905f 0x134058833f14f2)) (q (w 0x29f4427848d094e 0x1fbc0fe80e301d6 0x13405881fd0436 0x86e427848d094e) (w 0x1a3e01583ab0d1d 0xe0e44b81df0705 0x223a3f8c5c50c7d 0x1e1241cc04d01d6)))))) (q (q (q (q (q (w 0xddc52e47858756 0xbbc0ed88569083 0x194219484d83c2 0xc1417987e68867) (w 0x215e04f80628fcf 0x220631583430c79 0x8fc43282a30c7d 0x1b2c33a83e11486)) (q (w 0x220427284e314fa 0x206417983030782 0x129c19f81df03b6 0x1f9c246849d093e) (w 0x13453e833f093a 0x17cc427848d094e 0x1234253804d067e 0x139425a45f3909e))) (q (q (w 0x202c101844107a2 0xdcc60588f50c7e 0x17cc1c181cd0e1a 0x29f4058833f03fa) (w 0x213c24684a7009a 0xf0435941fd8436 0x86e20e84e70dbe 0xb1616682c50d49)) (q (w 0x204a166c4210b4d 0xd64477438389e6 0xf8434745f386b6 0xfc41fc468f878e) (w 0x1f9e11a83ee87f3 0x225a40cc4f30ee1 0x9d2440c0eb03be 0xfe213ac3a50792)))) (q (q (q (w 0x292c37f84ff0dc6 0x2c1c3828a710b4a 0x784246849d0e82 0x17c602485f09113) (w 0x12ac02580450479 0x185c41f45f18be2 0x127c20e86b71046 0x90c23b488d893a)) (q (w 0x1ac2f883ed05fe 0x1ad40e686d904ea 0x38c24683ff0d96 0xe3c16881b68487) (w 0x76c17f8865071a 0x224e30b88228db3 0xcfc121c3a50485 0x2c8430b8728914b))) (q (q (w 0x7f427c89cd0c66 0x18ce246849b09c2 0x47c0dc843307dd 0x187431987cf0ec6) (w 0x6f45bc44338946 0x10cc3a287350c8e 0x126c27086b70832 0x128c30e8893114a)) (q (w 0x141c44680dd09f2 0xcfc0fe85010a0a 0x90a219c48d0162 0xdf41754633906e) (w 0x30405e81ab0516 0x194397847b014e 0x106455e83ef139a 0x18cc24d86b7082a))))) (q (q (q (q (w 0x13cc0e3829102d6 0x206c3ec876d023e 0x10cc41b874f0f1e 0x141c44680dd09f2) (w 0xcfc0fe85010a0a 0xa2e02e848d0162 0xf3a121c83f0485 0x80411d82c30596)) (q (w 0x1c342ba85710db2 0x195c32e88350d02 0xefc1e386510cc2 0xcfc1f783e700d6) (w 0x1064422883f0a02 0x20ac121849b0d6e 0x3ac071828b107e 0x2c419f848d111a))) (q (q (w 0x7f428385050a02 0xffc538835c8487 0x17c407580e30cc2 0x90c0f0888914b6) (w 0xcfc24685050a0e 0x1ada121c1fd0162 0x28542f4828b8a3a 0x127c5838705083a)) (q (w 0xb4c5468265093a 0x10ce20f85e8879f 0x2a342678b690d6d 0x27fc21983fe8c67) (w 0x17a420f8a148867 0x76c17f83930a42 0x99421981cd0be2 0x12341e782d3151a)))) (q (q (q (w 0xbfc2f8443389f6 0x293428f81cd0726 0x2a3413284330936 0x10ce24683cf05a6) (w 0x107c50a835b0719 0x2a341f985e90c6e 0x1b642f844fb85a6 0xffc3658689039a)) (q (w 0x126c28284fb082e 0x2a341e784330c66 0xcfc24682d304ca 0x90e12181fd0162) (w 0x1982132c06b07d9 0xc141da8ad705e6 0x78424e849f0e82 0xbcc21f891e879f))) (q (q (w 0x127c18283cf076a 0xf3e0f0833f091a 0x29c42678be709cd 0x195c37283ab0936) (w 0xf3c07580e3039a 0x90c0f08a5b0be2 0x7f4058833f091a 0x12ac08586508487)) (q (w 0x1074273821b0dbe 0x127424f8b070a02 0xbbc5ac82471102 0x141c3d443cf891a) (w 0x123417782470a0a 0x2db2219c33f039a 0xc5c18a820b0c6a 0x13ec25283e689f7)))))))) (q (q (q (q (q (q (q (w 0x126c26784e70832 0xf3c0e686e50866 0x12341778b5903fa 0x1404058833f0486) (w 0x133c27343cf83fa 0xec4258443394e2 0xbbc12384330936 0x73437281e1091a)) (q (w 0x29341ae44b1867e 0x195c25884ff17ce 0x78444b80e3039a 0x22041238b59079e) (w 0xcfc246824305de 0xfb2121c1fd0162 0xd76255843b008a 0x10fc1e7c10f0955))) (q (q (w 0x73400683ff0ce6 0x38c075833f091a 0xf2403583ea801b 0x271c1f086c08963) (w 0x198406784fb8956 0x1a065bc874489ff 0x1b2c34e826909a9 0x1ad433783cf067e)) (q (w 0x9c0e88349067e 0x1a7427f8003005a 0xcfc36583ff0d22 0x127424f841d160e) (w 0x1a6c26a41d1891a 0x223c339802d004e 0x12ac2ae80cf021e 0xcfc0e8843f088a)))) (q (q (q (w 0x33e246849f0c16 0x9920e8c69104c5 0x744365843f0876 0x33c00380010be2) (w 0x127424f8b07083a 0x7f2067c33f091a 0x2c406741d18a02 0x1efa067c24303fa)) (q (w 0x33e06782431516 0x98e3dc86470f85 0x91c058833f130d 0x10740fe8b07019e) (w 0x33e246849d093e 0x12aa132c43f06b9 0xf2403586bb0096 0x413286cb0d22))) (q (q (w 0x7f428080ce84cb 0x1a4434e84fa819f 0x1a3c2554269818e 0xac19f848d111e) (w 0xe9413286cb04d2 0x9a619f848d0056 0x116c1a4c9cd0e39 0x126c27085391642)) (q (w 0x12343e1826304d2 0x1cec0e087bf09f2 0x126a1aec7b90eb2 0xd7416982690c66) (w 0x141419f848d0f7e 0x191c3ec42698a0e 0x185c409435d8f9e 0x9a630c8268879f))))) (q (q (q (q (w 0x9a43e3861b1055 0x33c12181fd0162 0x2862067c1fd0a02 0xe2c12042698216) (w 0x1c2c330802d004e 0x141c13286cb07fe 0xdcc1278269148a 0x127424f841d160e)) (q (w 0x2e22132c33f091a 0xe2e19f82d30b32 0x1982222c02307dd 0x9a43e083190412) (w 0xb2c35044d586e6 0xf445c487030b32 0x82410185910716 0xc5418c8ba705ea))) (q (q (w 0xe3a27dc373067e 0x9ac35c8685036e 0xda4366860f0c56 0xb2c168830f048e) (w 0xa42cc823d0586 0x4341c58b930046 0xdcc134824f09f6 0x99419f848d0a0e)) (q (w 0x2c40fe8243019e 0x91e30b87ba819f 0xd82132c05d04f1 0x1741af426b80ba) (w 0xc3e02e886884f3 0x6a00ac05d0029 0x17400f401b80ba 0xd7e02e8a1c803f)))) (q (q (q (w 0xf9a02ec05d0521 0xd8635b82918832 0x12aa0e8c23103a1 0x1bd21b4c10d0792) (w 0x54391438b822e 0x166630d881289ff 0x33a2f8c3710d51 0x33e11881fd0a02)) (q (w 0xeac549468596e2 0x5400f87088d13 0xb7c2e882be8d1f 0x1e4c0aa42bf8452) (w 0x1adc1d88a4701ee 0x1f1c31684cf067e 0x1dc40e087dd13aa 0x14121881f0ea6))) (q (q (w 0x141c34281d1019e 0x186434dc23103fa 0x1f0c59083488d77 0xec4523842118aa) (w 0x7043dc84e10d6e 0x1aec3dc873b0eb2 0x1a1426785070d36 0x13e4002833f0486)) (q (w 0x74411880cf03fa 0x1a1600f86f48693 0x5400f801b0e1d 0xec460784d48d37) (w 0x33c002833f076a 0x9a40fe85070a0a 0xed61a4823106e6 0x1adc5c9802914e1)))))) (q (q (q (q (q (w 0xed424d849f09f6 0x141c1b9824f04d2 0x12340e883490a0a 0x1419f824303fa) (w 0x33c34480cf0462 0x140588738800b 0x746074849c819f 0x13fa0fec2ef16b1)) (q (w 0x154a121c01f0036 0x160c0f983498b56 0xeec043825e876b 0x5400f86f089ab) (w 0x1ec4074873c89f7 0x1cd4074875889ff 0x1b0604780408d77 0x51433080490955))) (q (q (w 0x12340d980e118b2 0xcac19480ce8d9b 0x5400d86848db3 0x15662ac82188d0b) (w 0x1b7e1ac835b0d51 0x1d063a280e90f71 0x16a62c185a90aa5 0x1f0a3c9c53f0a9d)) (q (w 0x1d1a3d4c74f01d2 0x1c223e0c7bb01d2 0x1c22434c01d0026 0x5a40b38265012e) (w 0x21a643481910316 0x22260dc81c50e2d 0x1c22366c0e70d99 0x1c7c04780950036)))) (q (q (q (w 0x6c00a86f0911b 0x229616d80ba9127 0x1fa2461c0a50175 0x221a467c3bf16aa) (w 0x3d438948878246 0xb8c13248ef81de 0x9ac434490d85ba 0x5a413248698eee)) (q (w 0x6440c58093123f 0xb5c319494584d6 0x15662ac860e92af 0x25d61be837b04c9) (w 0x127a4bbc53f164d 0x12343668c590fc6 0x1f8e0d68b448d9b 0x123425389af0a49))) (q (q (w 0x87c054806292f3 0x129c02687ee843f 0x16662cc87b8930f 0x1c8a4cac16700b9) (w 0x174043808102ce 0x1d924d2c77502aa 0x2d5440949a7922a 0xd6c5f049ad902a)) (q (w 0x26ee2408684935f 0x1a3a27dc01b09f5 0x1b34526468f8036 0x862366c1b30a4e) (w 0x10e41ff49dd853e 0x14a45108bad18b2 0xe64280813901ce 0x27ae112832093bf))))) (q (q (q (q (w 0xc5c31a83790ab1 0x4740aa4559862a 0x45c4ca49ed8102 0x21d42c185f8932b) (w 0x8622fcc7c30f76 0x1413b48758546 0x126c167863284ef 0x1a8438683b307a2)) (q (w 0x1a5c34f86b50caa 0xa8c17a804f0432 0x2e9c18a83190ab6 0xfaa4fbc48d0956) (w 0x28361d6849f0046 0x28660e084f31329 0x126a50ec3ad17d5 0xd862468a1d06c2))) (q (q (w 0xf4424f84690889 0x1ad432a870d0766 0xa8c10c86970d3e 0x251c31484410ab6) (w 0xdcc445810b0c7e 0x1234253804d000a 0x39c33043b3909e 0x18643a9444581c2)) (q (w 0x289630c88349447 0x18643b84a298cce 0x28c613e8392945b 0xfbc0f5813f0506) (w 0xffc345841914e2 0x2a0c22286510936 0x38407383c904ea 0x141c2828005091a)))) (q (q (q (w 0x1f5c511861b0732 0x28de24684ab1446 0x1a9a520c6190fb9 0x18c4307838f068a) (w 0x21f429f86970c6e 0x4e45418a25189a 0x40c2528005091a 0x21f61cb8b368c63)) (q (w 0x288c318886f093e 0x290436c861b0cce 0x9dc2468a3701fe 0x18c628385050a02) (w 0x1414280800513ed 0xdcc13485410a0e 0x1414280836093ef 0xdcc13485410a0e))) (q (q (w 0x18c44fb810d094a 0x1d245aa874686c3 0x18c62e2863a8a83 0x2752511c01d1329) (w 0x1940aa8a410c32 0x1adc20c833507de 0x289609b833f1176 0xf24255804507d5)) (q (w 0x140424c8a248793 0xd8413b85070a0a 0xeac30d8a82946f 0x123451b849b148b) (w 0x2946239871e946f 0x123451b8a45093d 0x22e61be88b8946f 0x28de1b080f7146d))))))) (q (q (q (q (q (q (w 0x28745068b93093d 0x4341b98269091a 0x28dc134c9f7094a 0x141c1b08137067e) (w 0x17742a843618a0a 0x202c15386d307a2 0xfd42698ba30c1e 0x28941f786a70dce)) (q (w 0x19cc33b865f0936 0xeb401180290cde 0x29e413b888f021e 0x129c1e3804d0732) (w 0x12345ee884f018e 0x2932087c361026e 0x31c08789791162 0x213c253804d0732))) (q (q (w 0x12345ee813706c2 0x21c30d86f2821f 0x70419a815513da 0x19cc30d87648ce7) (w 0x4dc07f888f018a 0x166602683990b32 0x166428d87e30a51 0x127c1d683ab07be)) (q (w 0x129c30e84a3021e 0xd8442780ff091a 0x43e07b8277066a 0x22322ccca291481) (w 0x14d41ae85131386 0x116c0b581670a7a 0xd941f7818b0322 0x1d6c3ee813b037a)))) (q (q (q (w 0x166436c873d0f9e 0x187425184cb01fe 0x126c270849f01ba 0x1b643334599891a) (w 0x1662339c73d0e92 0x3fc1e386730d9a 0x2f742538399109e 0x1b445b34599891a)) (q (w 0xeac13a8c5907fa 0x19cc2cc8103075a 0x3fc53c8277078e 0x1234253804d0732) (w 0x43e0878361109e 0x43a13bc53f0635 0xd8425383990766 0x47c4d2410f891a))) (q (q (w 0xd863d88797115e 0xb3c3dd81eb0865 0xefc3f4863316aa 0x1a2c3e383e704c6) (w 0x14dc32886e508b6 0x38407384450a6a 0x6f41b0873b0996 0x1ecc30e84a30792)) (q (w 0x13e43d880050f2e 0x43c3ac85010f72 0x126c270849f01ba 0x185c3e34361891a) (w 0x43c219c92707fb 0xe7c5df436186c2 0xdac4de459996aa 0x1eec014831f0a9e))))) (q (q (q (q (w 0x1fa44678be5044a 0x43c3d887970f66 0x127c253804d01fe 0x4dc1b0884f091a) (w 0x15ca339c005115e 0x8943f68ba30b76 0x1ecc1f787e90832 0x1b941fc84a7077e)) (q (w 0x277c073813b088a 0x127c24d86730e76 0x1ec400287970f66 0x1234253804d021e) (w 0x249a339c361109e 0xd842538673119e 0x43c3cb848d0f62 0x141c1344361800a))) (q (q (w 0x1ecc1b083b30a0a 0x18cc3b6410f821e 0x96c12a857d0582 0x2d543b28a7103b2) (w 0x55408f8767044a 0x271c1f783bf00ca 0x1fbc45d84190956 0xf2424f80dd001a)) (q (w 0x1414280810f091a 0x9a609b833f065e 0x1ec32389570e9d 0x199429b875307de) (w 0x3432a81bd0832 0x38c07587410d76 0x1cfc1e4849f01d2 0x43c17d8005091a)))) (q (q (q (w 0x1384282850109f2 0xd8630e84a30996 0x1d0435d81bd0d01 0x21a2339c2fb01d2) (w 0x15ba340c221044e 0x14e42be835f0bd6 0x1f3c3bb835d0fb2 0x1f4c03d868112ae)) (q (w 0x1f741f78665077e 0x106432a84ab138e 0x37407180eb0fde 0x12341e4849f001a) (w 0x141427c810f000a 0x70409b833f09c2 0x9a43ad85010f9e 0x9a6246849b06c2))) (q (q (w 0xd7e06e88bb02a9 0x3a43a786470ce5 0x191c23c853886c3 0x11e457087aa88f3) (w 0x1ebc1f7807b1126 0x2b5c20a84190cca 0xf240e6800d0caa 0x13844ca805d02d6)) (q (w 0x126c06e80e301d6 0x1d5c08f81c1093e 0x1dcc06787990f42 0x123413480b10f36) (w 0x140427c810f000a 0x992134c5070a0a 0x1ada1e4c975123a 0x141c282841d0a02)))))) (q (q (q (q (q (w 0x1a061348673872e 0x271c1df8b550ecd 0xdac2c346a78956 0x14e432386f48b0f) (w 0x69a366c1c1132a 0x1bd41da816712ea 0xe8c36684f313ea 0x1b360e08b09023e)) (q (w 0x7543ca85a90f0d 0x1bda366c3a30d9a 0x1b34422878f1432 0x1b3604381c11612) (w 0x29943948599175d 0x1b342ed8b7f08e6 0x19425583ed08b6 0xd7c0e68b4104ea))) (q (q (w 0x123443780dd01c6 0x279409b8397021e 0xeb419781c1023e 0xe941ff83ab074a) (w 0x1a041cb850109f2 0x1b36282850704d2 0x1db2353c0ff0d4d 0x116c23985390c8e)) (q (w 0x19404483ed0e2e 0x38c1af82751032 0x1dc41cb810f10de 0x1b3445d89a70d4e) (w 0x140427c848d0d02 0x1a9e19782690a0a 0x21bc06e88bb1689 0x1a9c3b1811f0ce6)))) (q (q (q (w 0x140430e84a3065e 0x29443ec46a784d2 0xfb402085a9011e 0x1c24022808703ee) (w 0x9d449680430956 0x141c282848d143a 0x38c13483970746 0x37427c810f1432)) (q (w 0x1f3c3ee868110de 0x1a9c3bb875b0a02 0x16a62e285e483ef 0x12ac29a804516e9) (w 0x123425182750996 0x141400683970c3a 0x13cc0de80e304d2 0x1d1439a886f0ea6))) (q (q (w 0x7dc340848d03a2 0x3608784f90a02 0x16ec2de8bbf0e91 0x105c20f87c10bc6) (w 0x13cc1b0800d0762 0xbec30e84a310de 0x14043a2826909f2 0x43c34081d10ea6)) (q (w 0x742006c1f7091a 0x7dc006873d166e 0x1414280810f091a 0x3613483970a0e) (w 0x23c052826b0321 0x1eac239871b0b9a 0xfb422d85390c8e 0x10c25586f1008a))))) (q (q (q (q (w 0x13cc50c8a1d04ea 0x19cc24e80dd01c6 0x1e843ab81c10f5e 0xe5c0068773019e) (w 0x1404282850704d2 0x43c002848d09f2 0x38c0758bb8801b 0x3a40718838819f)) (q (w 0x1cfc427849f094e 0x7de006810f091a 0xd6c17986ab16d9 0xdd43148adb111e) (w 0xe5c24688250436 0xeb453c804d083a 0x2e8a134c3c70756 0x86c1ba8c590472))) (q (q (w 0x10741cb882504d2 0x17a210dc3c7075a 0xe1c11cc307050a 0x40c0a38267070a) (w 0xf8441282690436 0xe5c1d683df17ba 0x129c026841d0932 0x43c006884f091a)) (q (w 0x99e0fb851b0437 0x7fe12e81ff04ad 0xd6c17981ed0609 0x293456d888f0d26) (w 0xe5c08780050436 0xeb4427804d0932 0x12342538bdd0756 0x4dc0fb821b801a)))) (q (q (q (w 0xd864a8863e84d3 0x15021d8c0ef0de9 0xf1c4d684e30fda 0x12342538bdd077e) (w 0x10741cb83ad0756 0x340fb826704d2 0x1f3c271827487c3 0x213c08184a704ce)) (q (w 0xe5c1f082690e7a 0x40e006848d03ee 0x7440068987109d 0x43c081848d093a) (w 0x86c3f7849e8207 0x129c02680b1021e 0x34081884f091a 0x7443f7849c83a3))) (q (q (w 0x129c02680b1021e 0x34081884f091a 0x2c614181ec801b 0x183c3688bdb17c1) (w 0x18d41bb86a115ae 0xc5434b869f053e 0x12941e38559062e 0xc3400482ef091a)) (q (w 0xa441ff41038a0e 0x28340858661143a 0x7f400281030956 0x341868009091a) (w 0x40e2838505021e 0x74647a88750c7d 0x3418680090765 0x141c50e41038206))))))))) (q (q (q (q (q (q (q (q (w 0x240fe849b0a0a 0x40c24e80e3061a 0x7de087800d091a 0x12740fb882f1201) (w 0x7f417781030936 0x43c1868009091a 0xdac4f5400d801a 0x16545be863b105a)) (q (w 0x1e9c36c85930b22 0x32081c005001a 0x40c3ea410f8ed6 0x40e00687bf021e) (w 0x804112855f1059 0x152a087c5930b22 0x20b45aa88230756 0x164c2c8858f16fa))) (q (q (w 0x7de002800d0f4e 0x7dc1df82f70955 0x183c17787d5021e 0x40c2c9848d0b2a) (w 0xdac00680050f4e 0x342ca85910c76 0x364ba8322800b 0x1f12081c39f0ad9)) (q (w 0x28b43ac41f79142 0x1ee430c881e83fb 0x71c26381588437 0x1854002887684cf) (w 0x7de00281f704d3 0x213a13ac2bb073d 0x13845b842f78a02 0xf862e8856c8767)))) (q (q (q (w 0x107e23d84810fc1 0x14f2255c1b516b9 0xbda2a0c647090a 0x21c3fe41098212) (w 0x28ea2acc9ed02aa 0xd944e045d180fe 0x19ce15681aa8c6b 0x1a062c286490c4d)) (q (w 0x1a9e04380810de9 0x1b3637981170ec9 0x157a2e8c2e10ba1 0x1c72108c5c10422) (w 0x13c400f46d38396 0x9a43e346d989d6 0x1b9e151863a84d3 0x2d3a3b5cb991769))) (q (q (w 0x131c34047e389e6 0x206603a871c8fd3 0x209627484ef0485 0x1f6a417c11f0ccd) (w 0xb242d4483996a2 0x21a603481428b53 0x57413380ef0d4d 0xe2a133c1c7098e)) (q (w 0x99c3b8838b823a 0x99e26381c71622 0x127a437c5bb0add 0x26542ac487593ea) (w 0x14b44ca48778f22 0x1e440ac85590a5e 0x3740748751037a 0x156601688c88a5f))))) (q (q (q (q (w 0x14a2446c99d0741 0x2d045e18733036a 0x1404246849f01ba 0x223e1d582f701fe) (w 0x15861f580470ac1 0x97c12d82ab045d 0x97e0e38b10845f 0xe4a155c547093d)) (q (w 0xc9a449c1af05ae 0x8942cc88b186fa 0x233e00288468b33 0x1fa2480c47f0a79) (w 0x184c43a47e98672 0xce41334875891a 0x21d2133c8cf0ea6 0x233c0fb826701d2))) (q (q (w 0x21d61ed81f684cf 0x207c3b88339111d 0x2534467875304ce 0x25340fb83db119e) (w 0x8545dc4267919e 0x47c297849e911f 0x247600283ab091a 0x1dba4abc3bf10dd)) (q (w 0x140fb881d123a 0x2bd44178832923b 0x2474002876f000a 0xc52417c0050ea2) (w 0xdcc48ec2ef01fe 0x14bc4c3c1f712f3 0x1440e81f70ede 0x14be1d5848d093e)))) (q (q (q (w 0x2f2c4cac1b51569 0x140400282f701fe 0x1f6c297851b0992 0x14be00284a3105e) (w 0x99c417c6171051 0x1fd2297c0050a5e 0x261c45947f5836a 0x29c0604987800a)) (q (w 0xe3416082d70e62 0xbfc298816b0fc2 0x1054538815700ba 0x245424f86b701ba) (w 0x20740e087910ff6 0x141c28289a58756 0xdcc0fb848d09f2 0x210c4c388b30ede))) (q (q (w 0x13cc3a8852f0c8e 0x1416002881d04ce 0x18a44d283f91229 0x55c372852d1116) (w 0x43417480dd039a 0x1fec2468505109e 0x1dbc0e0837303ee 0x191c42189871166)) (q (w 0x99c27987510a5e 0x20ca282c005103a 0x276c31f8bfb10de 0x286416b84f90a26) (w 0x22412487fd0e62 0x94c043814d0102 0x210c3c884a30a0a 0x20743b783730c8e)))))) (q (q (q (q (q (w 0x14bc3a888b304ce 0x2cdc24e4253800a 0xdcc0e84505893e 0x8c407586550d2e) (w 0x7dc427810b021a 0x20ba0e8c48d1092 0x94e133800504a6 0x2d4c04489950e61)) (q (w 0x12343b781b90756 0xbdc07f8501000a 0x146c2648267105e 0x143a882530946) (w 0xc141ad81ec84a7 0xb6c13245078606 0xf6c129452d85c2 0x14133882f03ee))) (q (q (w 0x1dbc08f887684a7 0x71c27984f9065e 0x99c0fb80dd1072 0xba4002881d0ea2) (w 0x71c1d58b3083ef 0x7dc25284f909e6 0x1d441298267103a 0x20ca0fbc501000a)) (q (w 0x213a129c6671092 0xcbc12943db83ee 0x94c0e887da84a7 0x3fc0fb87fb091a) (w 0xba4002875107b6 0x7de1b685f083a3 0x1413381d1105d 0x94e1ab819083a3)))) (q (q (q (w 0xc9a0e8c87503a1 0x74441743db92ea 0x99a0e8c267000a 0x1902252c1d10c22) (w 0x11a435b452f92a2 0x20e630b892c8be3 0x2132122c2450431 0x11c44e6484d83be)) (q (w 0x15360f0854c90df 0x9921cbc3971439 0x278c462487586aa 0x12a608684a890ef) (w 0x15c2459c5c50ce9 0x8a443a41038206 0x2c442d4875864e 0x25d443a49879266))) (q (q (w 0x264e16f899290eb 0x255a4d2c17109bd 0x25d40d549578402 0x2f5c2588b76934f) (w 0x1fec41d83ab091a 0xeac1ab879c935b 0x18bc2cd8904937b 0x13cc32383ab137a)) (q (w 0x1eb441789ad103a 0x1b7a4d6c6110f8a 0x80c49e49bd8cba 0x271e10188da9383) (w 0x5124e6c65d0dbe 0xbc433a406780ce 0x9942db862e93b7 0x8a445849df84d6))))) (q (q (q (q (w 0x15ac115895e9163 0x2f124f1c5d70ada 0x139427184b117ae 0x185c41349e58932) (w 0xcfc4f284b493db 0x12d62808a7d01d2 0xbb24f2c2c90dbd 0xbfc2f942ed8b7e)) (q (w 0x17ce07a89428b7f 0x18442468ba1105d 0x27de035823e9287 0x1ff411583d70ae1) (w 0x22c443a89e3012e 0x1dbc3c8811f02ce 0x62c0c884a30b16 0xd5c0748751038e))) (q (q (w 0x210c25a881d09e6 0xf5e30b80dd0f5a 0x12d624683691399 0x1f6c1eb85bf1065) (w 0xb4c3fd883b096a 0x3ac4d688430f5a 0x18443e2894301c6 0x12d60ed86a887af)) (q (w 0x2e022dfc32f110d 0x191c2d64875865e 0xe6e1cd88ec8b5b 0x1fba443c28114f5) (w 0x163c56e47ef81d2 0xbb62c882ec91db 0x202a02ec1b900b9 0x29f4494480b8732)))) (q (q (q (w 0x18ce50486329253 0x288a2e8c1bb0ba1 0x29f4405494381de 0x26b62338a4a9017) (w 0x273652680730cc1 0x15de28085770c7d 0x6bc4f1c075028d 0x283619c8b609413)) (q (w 0xf2250cc2870bc9 0x2fd24ebc97513ae 0x5ac0d34a1d8b76 0x28960ef83049447) (w 0x273a514c08302ad 0x18443e287ad07ae 0xf5e30c86111052 0xf5a339c67306a5))) (q (q (w 0x146443043d78c2e 0xb3c16486aa945b 0x20ec0e883d6946f 0xe1449a41d18c22) (w 0x251c4ab863e87af 0x742470c50111c2 0x5cc26f41d1800a 0x24d600f875e82e7)) (q (w 0x1ed24abc2f30609 0x28ee059830703d2 0xc92520c3590efd 0x27941c84a4583ae) (w 0x324f2c865071e 0x29c0d5400d948a 0x17a252bc51314a3 0x99252cc28504fa))))))) (q (q (q (q (q (q (w 0x22c41354a5b855a 0x297616788649163 0x28ea52fc3a10fc9 0x29741c94a3b8dbe) (w 0xebc4534a5d871e 0x34a453c1e916de 0x98436f4a6b85e6 0x1974130c9e514ba)) (q (w 0x2976178830293cb 0x28c61ad8a31060d 0x2386280885511c1 0x90253dc1c91641) (w 0x14044834a7f85a2 0x6cc1c74a838366 0x2a3e2eb85729517 0x19a351c6550d45))) (q (q (w 0x84c1204067820e 0xe3c1b7877e820f 0x233400f42138726 0xc040ed86a49537) (w 0x25160dd8944956b 0x199e19781190ccd 0x237255ec09f0179 0x8b418f4ad785de)) (q (w 0x2b761778b7295b7 0x17f2572c609094d 0xb0c1c845d98bb2 0x29fe03b8a7e95e3) (w 0x992578c37515e1 0x181c57d4af585be 0x1cc1d789a295f7 0x2c260378c58875f)))) (q (q (q (w 0xf42037c06f12d5 0x21541e8c639054e 0x164436e4b118c0a 0x37c33046dd8b1e) (w 0xf1c4924b1581ca 0x2c760e585349637 0xe32552c0711549 0x196c3564b2186ea)) (q (w 0xafc4a246ad85b2 0x268a593c76f057f 0x152623782d30a92 0x208a594c3730f31) (w 0x11bc36e454d8a9a 0x131425e46dd906e 0x2cae0f084489047 0x16442ca892f1645))) (q (q (w 0x541e984be925f 0x25c07a819109ea 0x9ac1e4822d0dda 0x49c3c582b500b2) (w 0x59c19381b911e6 0x1da40dc81a70356 0x29f431d84f906d6 0x165441f892f065e)) (q (w 0x8b63ea81270b22 0xdac15ac4f90c7d 0x157a18fc31f0976 0x1da21e4c5930b22) (w 0x173c2b547698262 0x8c41a08322925f 0x43c1934b238c3a 0x18ec1b58b230f4e))))) (q (q (q (q (w 0x16442ca86190ed2 0x20fc3ea8809045a 0x43c308883a821f 0x16442ae410f907e) (w 0x238c24e47698b26 0x2c8e1018c4491c7 0x2cc640f86491089 0x2b9259bc127064d)) (q (w 0xf7221dcad30876 0x2b9625d84bd0a2e 0x173c259899d12bd 0x12ce2b68571064a) (w 0x2d3a4afc3ad093d 0x13a458b499d89d2 0x1edc03a894e962f 0x9925a0c7250e86))) (q (q (w 0xf742b68a4f03ae 0x12ec25b8b47026a 0x18bc2d785ef0bd6 0x102c596817102ee) (w 0x23344ce85330a6e 0x7445a0417189d2 0x14dc0d6861902e2 0x13a42998485162e)) (q (w 0x5c40e4848a82e3 0x14dc29984050816 0xbbc625417189d2 0x51c181804500e2) (w 0x2c143dd448b8282 0xaec1bf4533924e 0x17ae0d7871686ff 0x203a2f7c1d10f6d)))) (q (q (q (w 0x7443c0499d83a2 0x258c14c8240949f 0x29ba582c1e100f2 0x16ec2c44b178756) (w 0x14443b74589877e 0x2d062888538965b 0x6340c580370139 0x2760e88a9c806f)) (q (w 0x2d0e225801b07b9 0x18fa0b8c50b02e1 0x5025a2c5030b86 0x18ba5a5c1450046) (w 0x9c1cd4b4f8c9e 0x51c250849d008a 0x4b406d4b538282 0x2986530839096ab))) (q (q (w 0x51417a80471771 0x298418a83191696 0xe8425b4a619436 0x15f432686009697) (w 0x2d660e887cc8c03 0x169e35587010b4d 0xc92235c46b1405 0x24fc1924a038452)) (q (w 0x108c5e348239046 0x21c52f4b5d8802 0xcbc112825b10ea 0x2cf43cb46678cce) (w 0x18245d04875924e 0x180c2244a5f9656 0x2cdc1b5856d10be 0x13ac2094b6183ae)))))) (q (q (q (q (q (w 0x2da60eb857296cf 0x2dae3c886110f29 0x1e045b6c1d10f29 0x2dc63018c4e96df) (w 0x217c54a80c71646 0x236c5a88897135e 0x2d8438482ef06e6 0x64009801d03c2)) (q (w 0x15b42dd878b0ef6 0x18643ba4b6183ae 0x1bcc3788b6116eb 0x740e887070c2e) (w 0x234a5b0c0190026 0x106c14548d3865e 0xeac48a831b07ce 0x217c26b86030c0a))) (q (q (w 0x234c38483730c7e 0x1dec30b86f316c2 0x16ec2b883bf0f16 0x1e540e887070ada) (w 0x75c00c801d0026 0x2cdc1b987088517 0x4c00e8b3786d6 0x2d9a5b0c1d70032)) (q (w 0xa2c3c44b6789e2 0xa4620e82908517 0x2cda5bbc0050f01 0x640098b7703ae) (w 0x9fc54f4b37803a 0x14741c7839115e2 0x1bc45c889150a46 0x1bdc365857d0dfe)))) (q (q (q (w 0xf9c237845d148e 0x27f430b86f30756 0x1dec00c8013003a 0x1e0a5bec7950f16) (w 0x2df61df8b7d15ce 0x1d5243fc87f0a11 0x2ddc3c48b6916fa 0x2e9a59bcb370516)) (q (w 0x21cc25f4b6986e6 0x2cdc14585650946 0x18fc27c80190026 0x2dbc59b85bb16c2) (w 0x2b4c1e183e68517 0x2b4e30c87948acb 0x185c3ca4b378eea 0xa2c601878716c3))) (q (q (w 0x4c38388d30de2 0xea2378c01d0032 0xea617780e301d6 0x2ab440589fd0a5d) (w 0x22dc323878306e6 0x14be20a878b0ef6 0x18a42ae843f0ce9 0x21842de88ab0c06)) (q (w 0x1e3c3c5877b06e6 0x1e5436f86ab0a5e 0x235c1ab835906b6 0xbbc56684150f16) (w 0x7400c80130e12 0x236c10a83a88a5f 0x14bc3bd837311a7 0x2cdc37887090516))))) (q (q (q (q (w 0x4c39b8b6b16da 0x235a297c01d0032 0x1c241b9877b11a6 0xa2c5b68b370de2) (w 0x64009801d16d6 0x3fc25d48d38e6e 0x130c209850b062a 0x64009870906e6)) (q (w 0x247425c4b6f803a 0x71c5b7850f1312 0xbbc261837309e6 0x7400c80130e12) (w 0x262624882b8923b 0x19d430b86f304ee 0xd6c3bd837313fa 0x2b3436f865f06b2))) (q (q (w 0xa2c3ca891d0f06 0x1e2c378870905de 0x2db4383852f11a6 0x4c00e873716d6) (w 0x17a145cb370032 0x10dc145405f81c6 0x104c479875e8517 0x2db4383852f0f2a)) (q (w 0xa2c00c8013003a 0x104e248849c8517 0x112c1ee452f81c6 0x1cde00288728de3) (w 0x10843c5877b10d5 0x18dc5e785e3059e 0x242c0d9890708de 0x1b7c5ba47838516)))) (q (q (q (w 0x13943c5877b0d96 0x12b416487950a06 0xe3c483890b099e 0x1d52435c28b0366) (w 0x741b98709133e 0xdac0eb80190026 0x1e0e3c1886a91a7 0x297a435c3771529)) (q (w 0x3a45ba491d81d2 0x2dae2128536966f 0x2dbe35586ef0a11 0x1ada45ec8bd0a95) (w 0x123c5c288550836 0x3a41d58ba10942 0x1dec5b086f311a6 0x2db438387830f16))) (q (q (w 0x740098ad30e46 0x275a3bdc28b0032 0x130425b47838262 0x8042b9870e8f17) (w 0x2e9c18c85bb0b7a 0x12fc07f81310e12 0x1d7c288877b0742 0x130c09088c095a7)) (q (w 0x1c8c36f838c9183 0x28d430c86cb059e 0x18fc29285c509ca 0x11bc37a89fd168a) (w 0xe5437684bf09f2 0x100c2048bd10742 0x2ce4439877b081e 0x103c5698bd10366)))))))) (q (q (q (q (q (q (w 0x128c3bd84030812 0x22c6458862e8e47 0x16f42cd86f50e1e 0x14945e785e909c2) (w 0x2ce4262864f08de 0x13e42888bd10366 0x1d7c09884bf097a 0x103c2ed83730e12)) (q (w 0x1dec20184090742 0x241a391c723070e 0x1dec1d084bf09f2 0x2b4e4838bd0946b) (w 0x144431f896517a1 0x3fc3af84bf09f2 0xdcc1c882cf14c2 0xe8420783950dda))) (q (q (w 0x1c8c3bd84030812 0x144451a8bd092cb 0x103c3af8131097e 0x1dec20184090742) (w 0x25964b287090e46 0x2ce439184c315a5 0x103c204840312ca 0x12f425f84f90ef6)) (q (w 0x103c4b28b3910e6 0x1dec20184090742 0x117c43f47238946 0x39c32e496588d2) (w 0xadc2eb4a3581c2 0x2e8215bc5710ad6 0x1e460e4ad38c0a 0x2a740e886f496c3)))) (q (q (q (w 0x103c20184090e46 0x8942c54a9d8ef6 0x2d1a5b6c5730ad6 0x1fc43544b478a1e) (w 0x48c3834b7590ca 0xd1c35c41198232 0x26160da89848247 0x2f3a497c3d3125d)) (q (w 0x113c05d4b7785a6 0x115c25b444f8186 0x12c0a244578ad6 0xf4c4cb4b7d80d2) (w 0xa1c1408392932f 0x256e034895a96ff 0x36606a80d9030d 0x6424a1c1b91285))) (q (q (w 0x189a1a8c18906a2 0x22f22c0c6490b02 0x1e3424f83570c12 0x17c622f85f08c93) (w 0x8ba45ec50b0975 0xc1a030c25b00c2 0x20ba12dc27f04fa 0x46c25e4b818c22)) (q (w 0x120423d8242970f 0x101427888629713 0x218e2888758880b 0xd4a5c5c4831589) (w 0x185c4934b93814e 0x2e8e0988758973f 0x12ec097812b1695 0x1f0c3f98b769697))))) (q (q (q (q (w 0x2eb61b987b096ef 0x24e44d1806b05f1 0x24041214baf88de 0x2eee0b889b3104a) (w 0x2d1c3c586f10a75 0x2d7a3c5c4c10a1e 0x9f4534445588aa 0xfba534c59f1356)) (q (w 0x108c29c4b4780e2 0xd40614b5f89e2 0xef61dc83bd085e 0x178a490c3bf1241) (w 0x9b40ff4bbd88de 0x2f160b4818683ff 0x2f1e03880690cad 0x130c5e4c0050f6d))) (q (q (w 0x12ce11284b29797 0x24ea338c4c50ce1 0x172c61e493b8b7a 0x23b25e8ca4b0b4a) (w 0xa145e88b450b8a 0x2eea5e8c54b0a9e 0x1f142f78bcb0382 0x2b3a5ddc7c71142)) (q (w 0x145c1214acf94ca 0x2e8c25c4bd38a2a 0xdec4cf4ba389f2 0xb7c17282650eb2) (w 0xa424f42df8eea 0xd820f7c1ef075a 0xe944a44bd794f2 0x24be2ba892e9293)))) (q (q (q (w 0x18e431583750d55 0x1c041f384410c7e 0x292c2d2850308ba 0x2f6e2ed87bf0f66) (w 0xbe40f5811116e5 0x1b24348866f0f62 0x198432e86551872 0x13e402483bf0eb2)) (q (w 0x14941f783e70052 0x291c30684910942 0x2f6c1f8831b09ca 0x1ecc224854b050a) (w 0xc6e50f85ef0946 0x14741e8c3d10c79 0x3b400382f907ce 0x1ad433486c50e06))) (q (q (w 0xf9a076c6b30d9e 0x140c22e86390882 0x8c17c83ea87e3 0x1b3c07686c50002) (w 0x252448a8ba107e2 0xc6c30186090a7e 0x1efc3d98927143e 0x1eec2ed85ef0946)) (q (w 0xc6e03e8abc81db 0x1d62334c13701d9 0x19a43dc82631776 0x148c0a246698bb6) (w 0x12417c4b73809a 0x1e0a5ddc3e707de 0x117429247838376 0xe6c24d4bdb8a06)))))) (q (q (q (q (q (w 0x21ac33a4bdf81ce 0x14fc534821108d6 0x6cc46a42118b7a 0x29a6096832488d7) (w 0x15422fdc5830bf5 0x247c0d24be18506 0x4bc04f85d1043e 0x3fc25f421f8376)) (q (w 0x2f9e13f839097cb 0x6cc1b98a6108d6 0x2d141088b9c97d7 0x1ecc3e187f308de) (w 0x8464fe87bd0f7e 0x10c621484310a69 0x175a5fcc3730b2d 0x3d420245d78576))) (q (q (w 0xeea202c1c70022 0x1d4a01cc039085e 0x10ea1ddc7af0672 0xa2452d442f8872) (w 0xd3e12a8289869e 0x10ee2288ae30979 0x25ac0728025112d 0x17841df8c4294b7)) (q (w 0x178603c8b3d07d6 0xb4c1f98a1d047d 0x2b8e09884ba943b 0x15b259ec0051021) (w 0x2a7437b45d78bae 0x16361ec858c8def 0x1bda3bdc77b0f1d 0x4cc4e9478f81f6)))) (q (q (q (w 0x1e3e079878e93a7 0x8fa5fdc1d10e85 0x1f12475c8eb13c2 0x2f243e24bcb9796) (w 0x2ff609c838e9793 0x277618a89dd062d 0x194451a84911741 0x1a4038868b0d22)) (q (w 0xefc14883fe97ff 0x2db420d84cf088a 0x182431c849b093e 0x1eec5ff8ad90c06) (w 0x1a43cb8bbf124e 0x1ecc3df807900e2 0x156c50e87bc96db 0x1e41f683f3077e))) (q (q (w 0x1ef250ec2d3131e 0x17862dd85e10ab6 0x30843d88c390eb1 0x30261fe87ba977f) (w 0x1782607c0791232 0x17862f285e907be 0x127a50ec5dd1439 0x1b2435a8445091e)) (q (w 0x218c5df4c118d86 0x117c1ef8c1105f2 0x2f3c2f387b908d2 0xefc02785e1143a) (w 0x1efc169898f181e 0x18745e480050f66 0x12821efc73b00f2 0x28cc12545e197be))))) (q (q (q (q (w 0x5a40d4424b97d2 0x2676308899c943b 0x17ca08cc1270231 0x70c52b45f3838a) (w 0x29ee2798a7a94af 0x277a44fc89f1795 0x163c2d349df89ea 0x115e1e984568b4f)) (q (w 0x2d724ebc1bb13ad 0xeac555442d885a 0x255e06f89569557 0x257a5aec4511891) (w 0xcfc1d4495f81d6 0x192607486488753 0xed25dfcb570f99 0x1f1a26ac1f309aa))) (q (q (w 0x1aea5e5c75301d2 0x5437b46bb837a 0xe84575870897bf 0x30460e8880495d7) (w 0x51c0a281050889 0x1af623386bc9827 0x1a44fc8a731625 0x1b3c1ff8c1300e2)) (q (w 0x29ce27284e30366 0x1a433084451809 0x10d2602cc1300e2 0x10260ac09b0b62) (w 0x108c1a88191051e 0xd940c8428f884a 0x298c11d4c1989e6 0xd141a1831494c7)))) (q (q (w 0x14445b589b0868b 0x306e240869a96d7 0x201c60fc8f30ecd 0x11ec60d4c2383a2) (w 0x16ce2d984349837 0x245424d88210746 0x21543148bb10d6e 0x20b43f5863d0c7e)) (q (w 0x14443b34c27882a 0x308c60d85351853 0x74440381c909e6 0x74461488069847) (w 0x1857 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,991319),(4,1491011),(5,100616455241791),(6,828762948294140054),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(23,66498889919009148279898245),(27,66498447197157976790220944),(28,1613965),(31,15302434981),(46,549711874340248883555130851476),(47,1787965339506745350),(48,4706088545755186001186284773867656),(51,391835709717291015),(55,238713322386694149),(78,1139530566855147724),(88,10773348932546904498180),(89,55528894341140),(103,262463237744585288282276012038),(108,846764701010518156),(118,76473450448188500901003288),(129,1080991469421314214),(131,1955571067137462280200),(132,53332152868889),(135,7181353014),(140,824242854582845526),(145,4538376457231645655084),(158,62126567923729),(184,9445872500154771898583),(185,999920078253678751),(191,4503242154706674709499879797932168),(199,8228238752157246062732),(201,454892702778335252),(230,1842008535035191302),(231,8412530502476195242009),(232,2072663),(233,262474118076930293647676858374),(238,55528357437448),(242,43985163067409),(245,10773132750418941878276),(246,10773348923201055662084),(247,10773348944092581953573),(251,1819512527802261548),(253,8707908163811694452869),(254,1294388),(255,574473093789347045242962256038),(264,594280738732875130614021808180),(265,1819512527600820256),(267,10846928735012546469894),(268,10847144907794660253702),(269,15033172020),(271,4503227306075627347726114925641863),(278,118207768518710),(279,574473698252265855907775185030),(283,454914144463200309),(284,34155106153410185635667988),(289,981897982156111924),(290,2150187976193350061137708989063174),(291,139100301328436),(293,2271904730338006148794490091348012),(295,56630687752233),(296,7010586999661312336025),(297,990879888884990013),(301,29140346839060),(302,8560118009301034123397),(303,8302007711855222661253),(304,1819516378978623520),(305,9482765963555997745204),(306,102266259734690),(307,16912818263),(308,16912146484),(309,139100905914530),(312,55530840563737),(314,131957435982015),(315,56631627497549),(316,103915996954786),(324,105016045478050),(325,1335320),(327,5111684741020732039563209436364933),(328,6241755206),(329,633901773527669423098173849748),(336,30239925592079),(341,454917993693224980),(343,557135889458790364289495687303),(344,131957436039345),(346,14966177854),(347,1080991469421576390),(348,84023517582450822507331602),(351,5132046386646391644936225917403281),(354,14610330271413866733609),(358,1639370194458222636),(367,596752085450676655048061231156),(372,6778707988),(374,279808000370424893023302664236),(379,6510272534),(380,12027736550504854511622),(391,8301953676907440758934),(397,62870046294220767264604295),(399,65289927187904618432741486),(415,548888),(418,33539064520726),(420,8892375604548789969060),(421,67623992123440),(423,472950223541155074972583215240),(424,76170444013856571874508940),(425,67102098387169056237207694),(426,104466222637215),(430,9482765964655509372982),(431,6789090952340602355733),(432,255044061170305523542269575212),(436,47834259185671),(447,131404458836150),(448,279256165937225769),(449,1139536064882180192),(453,1134994527540666500),(458,80273342496835),(459,3911115110478472429574),(461,3911083585281550499844),(462,213861857525859),(463,131957435981998),(464,896305396087570564),(467,901179),(468,25994192765706785414881286),(471,508962289739964421),(472,1134991228737208452),(473,14831886423),(474,1085493417432424617),(476,15302492357),(477,1135044007710490648),(478,8412652154647756406929),(484,7181492262),(486,8560329690577946525758),(487,139103254118496),(488,13503566162689428013134),(491,553977392339886100),(493,6752283041383941660822),(494,126457663250566),(495,6641512480206836105257),(496,1085495069048692902),(500,90719708946482),(504,67076719501380),(505,62129789599785),(507,77380587521266241387331744),(508,191321466445903),(509,56628540252201),(510,15369404468),(511,15053020595190753755202),(513,923326993851793540),(514,1013422626704662661),(515,441403896880578610),(516,932334193106534532),(518,262474118076966323544475885574),(519,986377388634980484),(520,7382786110),(521,6174179347),(525,6375989316),(527,9150598490336890331256),(533,66800715437450194964250757),(534,72846340956972236466946222),(535,56630687965263),(536,8302034751047588905101),(537,12080160820),(541,1035946675980648585),(545,7584014415),(546,1842008533156143110),(547,101167351906367),(548,6778798116),(551,7637744768020833730696),(552,118761685901462),(554,15436669071),(555,1044962121640239311),(561,454917444675936324),(565,53330340929561),(570,7969822201690503454870),(572,76473450434700800018735264),(580,62126568210477),(581,25994340362177373765050388),(586,2287666511357753499685),(594,11342266455),(596,423386199232012295),(597,6510313489),(598,53330475089945),(599,8302034751047790600351),(600,47833319546887),(601,72846340961482432291725481),(602,122105418752059091603234853),(618,4888635187876811261897534573191321),(637,981897982156013608),(639,819754098428919829),(642,32040076400018877038739476),(643,88255274419400942389723140),(652,67627347927078),(662,837766848812695697),(663,6174449683),(665,1026919678335156244),(672,76473450434699700238286993),(676,508962289739964424),(678,8412201745201760739369),(683,722988116472113698553806782468),(684,270245117183557637),(688,463924642387099655),(690,56631426146372),(691,6789226060327880024158),(699,9187519006121870942270),(704,9187564042126735638712),(707,55617339886204343890264127),(708,74962256302693472711598151),(710,1044962121572868231),(715,53330475032593),(716,72544072604064735619702934),(720,1639371844329701452),(721,1639371844329701420),(722,1639371844329504812),(723,4021840609816753848364),(724,7584186415),(726,9335137996365679403184),(729,76473007690317335264526476),(732,62870599741582824055120008),(735,855784545856987271),(742,936832844864536709),(744,779215654939140231),(746,131957436235950),(747,8855482117501553729702),(748,633898146602645627224366383278),(751,62128917299225),(752,32039928772019792627572742),(757,86871082541081),(759,139102583685172),(760,34156065546253598169112642),(761,990895282383364229),(762,11878760503),(763,8486430124841710526607),(764,633897237842002364170351968308),(765,72846562344935913623519401),(768,5111781311226195030889929159082153),(790,1135008823070081048),(792,67077793103919),(793,4169396558455630217264),(794,1139511872942538905),(800,495452590168391742),(804,77380587498685012136861721),(808,1751936540138848260),(809,463901000940683289),(810,1769950938648330244),(811,1787965337157812228),(812,50581091942420),(813,1751958533056086060),(814,1823994134176776196),(815,3318039),(816,1842008532686258180),(817,59380406575172),(819,70126220757662197494333593),(820,9335137994163635822644),(821,7584202769),(822,3186967),(824,1121518367435645081),(825,67102098400679855119319182),(826,262470492037476332793191841836),(827,3350807),(828,216060074876946),(830,3318043),(831,3350811),(832,9187564039927108141225),(834,138553096519884),(835,3318049),(836,876645),(838,3252517),(839,981897982156128310),(841,3350821),(842,3186983),(844,3252519),(845,1035947774888738918),(847,3350823),(848,1769972931565568044),(849,2068969203979667413389927084244996),(850,1783483730447679532),(851,1135000025098764425),(852,1819512527466643500),(853,1842030525603495980),(854,277330607474187983474303238160),(857,14352044320389790793794),(858,14499618272979467206722),(859,32040076413534073967444034),(860,3910984495093021786156),(861,1013408883010633749),(862,6510190624),(863,508962289739964441),(864,7231862348606625349765),(866,3252551),(867,3318087),(869,14942340130748496445506),(870,8412404431376664789092),(871,14610298737421724516418),(872,224307217989731),(873,8301845569623179034640),(874,8892253978219376681096),(875,2271892347914856037619194541916176),(876,123709890871443),(877,3318097),(878,16107004001),(879,1819512527668027438),(880,508950742452011053),(881,3318109),(883,67074370428967),(885,3318111),(886,80273342496875),(888,126457864577158),(889,1026900988382969956),(890,138548264091780),(891,131951194325124),(894,2990429),(898,29140078370836),(899,963850593599782998),(900,819735405523927094),(903,1035908187637710950),(904,684627416702812184),(905,1008886589873487968),(908,6778675236),(912,11207630898),(913,968354193227153521),(918,8188182583),(923,84122774044793),(927,548917),(928,1008905282778824725),(934,62129319952422),(942,7969961814377993674887),(943,86871217586308),(948,7181492294),(949,2292164849161604518157858751168516),(956,8302007711854148894868),(957,1966243),(958,454900949786730532),(959,1819512527466668073),(961,67103315912816914985115793),(962,9445872431975855726633),(965,77380439969836598321340576),(966,37387422310425),(967,131953543258246),(969,56631627382820),(974,454900949786730537),(980,1080962876816883733),(986,2150098844208105591415719610859524),(992,1026919681288339477),(996,8302025743848535490655),(997,2150098844208105591415721020260358),(1003,47830433710100),(1008,1117012568181407864),(1009,9445872500154973225119),(1010,1044962120432017577),(1011,360325356336767013),(1012,1121528813467279513),(1014,2150168177918503742550628370685956),(1015,243223518479818758),(1016,62128715710511),(1017,1080990366486618164),(1018,62128917037073),(1020,77380144799411771899838671),(1022,1116972980930379896),(1024,1071984270166646953),(1029,1837520330114523198),(1036,810727101253754889),(1041,616563962963130836376729337953),(1042,9335065932723052249140),(1047,139104864895076),(1052,139100435292214),(1054,532369834232716843631435153543),(1056,6308716599),(1060,56631157776466),(1061,101167217877125),(1062,2150098843603716500108249126813702),(1063,6308945942),(1064,8255144004),(1065,7248584740),(1066,6308913214),(1067,59847953106111429574983815),(1068,32988906012697),(1069,32989040255001),(1070,29139205824534),(1071,16040017982),(1072,67077793439806),(1073,1013432526134738996),(1074,222108462866476),(1075,8302007728900203028615),(1076,13745371906055),(1077,7382458423),(1078,34088551882774),(1079,53330877685777),(1080,6936791011218947203212),(1081,84122774044758),(1082,8412526037908828094489),(1083,828762947890954291),(1084,1482872),(1085,68010047175512486482985096),(1086,3911142140323983638597),(1087,262472306053458114634320543810),(1088,30240126869509),(1089,1121520016703086742),(1090,8523364128893101547655),(1091,4132561606655657517102),(1092,10805780496),(1093,8188051511),(1094,7342632904284024488068),(1095,17614360195764928077432756408097587204),(1096,7010478905023045746830),(1097,62126433706001),(1098,6789217058628868161672),(1099,30240126828564),(1100,30240126607365),(1101,3691380768),(1102,8191070525740457050254),(1103,1013429225250824244),(1104,2039860),(1105,9335137994716412084412),(1106,52896740328292604724740232),(1107,55528894136325),(1108,7969709596305850957959),(1109,62129319952446),(1110,136350247624824),(1111,833250047327371304),(1112,5192923327529852774867304614977686),(1113,2292187139941215097370564656316460),(1114,9445872508950931939516),(1115,1153060609002676412),(1116,6789226074075533926550),(1117,10805780576),(1118,1013430327178879126),(1119,8302007711854148894856),(1120,1013428126947205273),(1121,53199193144132843315757192),(1122,6308741171),(1123,1013432526134640680),(1124,37387422310420),(1125,131407076188334),(1126,122060556427411),(1127,16913465431),(1128,118207768879236),(1129,14429741119),(1130,4026982432),(1131,32989040254996),(1132,3691397158),(1133,3691421734),(1134,454896551270432809),(1135,7969822190145161461893),(1136,8560329635047307460663),(1137,50581561843732),(1138,2271904730338006202848682145497134),(1139,6308683814),(1140,463924093772029993),(1141,1080947483116642342),(1142,279807395833728110513388732462),(1143,1008890439170834528),(1144,32989040255012),(1145,139102919516319),(1146,34088551882790),(1147,130299711848496),(1148,454917442998018089),(1149,59380406648900),(1150,968374535400382488),(1151,454892702644117542),(1152,77380144799410672119685280),(1153,90713266470932),(1154,486444289657053225),(1155,62128917299232),(1156,16711352344),(1157,62128917282841),(1158,1085469776657326242),(1159,986407080079646870),(1160,43985163067417),(1161,6778748948),(1162,6778749010),(1163,1026920776773058580),(1164,6778568712),(1165,53327991832584),(1166,55528894308377),(1167,783720904035393691),(1168,8412611612896938762265),(1169,118761685434463),(1170,38487470710809),(1171,125356405727284),(1172,4501510013224797978668),(1173,1842030525804879918),(1174,125356539945014),(1175,1085494519158989007),(1176,8117414171977224282252),(1177,30240126828569),(1178,8043708269821393158276),(1179,7584096323),(1180,6778650694),(1181,62129319755838),(1182,508962286787174438),(1183,1121523314164293729),(1184,29140413874201),(1185,999920074226868371),(1186,76472675441733133778714769),(1187,51681207705638),(1188,6510231629),(1189,16912752793),(1190,16913473636),(1191,29139205824520),(1192,33551491928950896100589612),(1193,22542136057876),(1194,6510272582),(1195,29139474259987),(1196,1153060608667254845),(1197,30238717452295),(1198,8254947348),(1199,5503361029),(1200,30240126844950),(1201,454892702174330888),(1202,279806488954918483400961171522),(1203,76473450268042321884119185),(1204,22542136057878),(1205,238708374114467845),(1206,7674638263316085088398),(1207,72845455256526777146785932),(1208,454892702174330905),(1209,87421241950355),(1210,860288145685758111),(1211,88859848225856477404135430),(1212,10133889077),(1213,11207630901),(1214,8191075032088595030158),(1215,138552894759063),(1216,8191210140077684605070),(1217,16106971203),(1218,53330340814865),(1219,88255274428409790911946756),(1220,84023517677030263308566552),(1221,1121500773102117017),(1222,118761685827607),(1223,26391030841369),(1224,2150190453584401461496005454520324),(1225,72845455265533977341075592),(1226,6510329873),(1227,1040455223477985487),(1228,972895730301067411),(1229,60480052568102),(1230,16980295800),(1231,968378385771577503),(1232,7047444454062500708488),(1233,62128917086216),(1234,122060556427451),(1235,549700692145365843807275499662),(1236,67),(1237,62129655570480),(1238,277331515607583399023986884652),(1239,55528894382125),(1240,77379554463065167451390111),(1241,77380144799408473029337248),(1242,9445746396066469306528),(1243,130857387212871),(1244,127004733988935),(1245,9298172442926567243921),(1246,262463237855265752722788368388),(1247,7969822190145161576581),(1248,4169419054460850004009),(1249,62126970511368),(1250,127558852329543),(1251,30240126918697),(1252,548905),(1253,1085494519158849702),(1254,2150175606465101724087482671243270),(1255,55529364168745),(1256,828762946817564807),(1257,1040449723772100743),(1258,138550747275415),(1259,67102135271651103913197713),(1260,8117490718327079862417),(1261,2150158270771006118239079124811820),(1262,88859811125191751070040070),(1263,9445872489157440684194),(1264,131951059410985),(1265,17593863929873),(1266,279806487847924655903637291012),(1267,62129655119889),(1268,72846082459336082153635976),(1269,1040435979876753577),(1270,139104327958628),(1271,1135039057156775977),(1272,62128917159968),(1273,1080947483116970008),(1274,16913301573),(1275,26391030841351),(1276,14647012062339038109700),(1277,9334975842585475760268),(1278,6510305342),(1279,123314603042287727034376258),(1280,499953440211329074),(1281,1040432681274695830),(1282,2150187984959095415146879673450502),(1283,62126433837088),(1284,1677885457),(1285,118209647992979),(1286,9445854489604955381913),(1287,25994340335139282386731012),(1288,9150553421901131186296),(1289,2287643990609495269397),(1290,32946918338680239438708780),(1291,972895727079120967),(1292,508967235126427693),(1293,34088551653395),(1294,8191210155471317229710),(1295,6510305348),(1296,6510305312),(1297,8191340761509778415766),(1298,238718270792957957),(1299,26391030824985),(1300,65287897906426778783719557),(1301,9150589481488032718968),(1302,508967237945114662),(1303,8187682863),(1304,29140078297108),(1305,3691388975),(1306,1823994134646661126),(1307,1842034377115516977),(1308,55530706247705),(1309,1000287592003346619396503273478),(1310,7584178256),(1311,9297875165764446707844),(1312,14905446626656480796713),(1313,6308634671),(1314,101167352012950),(1315,6778658893),(1316,7248584796),(1317,33853944744784538091667500),(1318,15053020599040051101762),(1319,16980295843),(1320,67103020796430335752716433),(1321,18610530701354691351287750754771795977),(1322,56631627014151),(1323,8301967182756440096913),(1324,62127776047141),(1325,247727118711201797),(1326,32989308690452),(1327,55528894308372),(1328,262463237892168246970890264598),(1329,2029367053930694230052),(1330,56631425687559),(1331,22542136057861),(1332,968375087236694163),(1333,3025504733163744821267),(1334,56631426277455),(1335,59380540940356),(1336,55531578957860),(1337,32040113307015623511302169),(1338,61028264697864),(1339,67076719501344),(1340,770107),(1341,1139543211977195665),(1342,876638),(1343,2751758353),(1344,53330877554705),(1345,62128917241881),(1346,247720521641435143),(1347,1026940575633997924),(1348,454889953395154949),(1349,53330475188249),(1350,62128782958640),(1351,8855477600157494001830),(1352,67076719501374),(1353,7181475908),(1354,7382483003),(1355,66800826171964430826479758),(1356,72845418376549429549342860),(1357,999920077381402771),(1358,80273342496881),(1359,262471701406026817888745537580),(1360,6174761028),(1361,1139547059999326328),(1362,55530035027973),(1363,67103352950408152362049574),(1364,7674638256168252850309),(1365,6778748964),(1366,14942340134597927993410),(1367,14610298741271156064322),(1368,101167351906343),(1369,1080987069898653895),(1370,980480549862111492157183737897),(1371,14462706768234515324934),(1372,122060220317767),(1373,1040450275608019079),(1374,62870046294216368882516103),(1375,6308683798),(1376,8117490733720645304465),(1377,62870636662092569238446220),(1378,72845455265533977341075596),(1379,15053002578593220976646),(1380,53331616104480),(1381,463924644199129120),(1382,56628540227631),(1383,463924641380319239),(1384,144296838723706290810476723457673614475268),(1385,8255217684),(1386,13355319364),(1387,454896551404675113),(1388,88255311515560969450618884),(1389,569509848836932694865106616454),(1390,463901001746030614),(1391,557139212270719285252192338054),(1392,7584186385),(1393,999917878961954975),(1394,8486475169634077294726),(1395,123709487833241),(1396,65288783476248604302254213),(1397,534855082711522775972787028022),(1398,1035946675980648595),(1399,7969822189595405721735),(1400,3154452512),(1401,1121527164670107745),(1402,8892168410377017901201),(1403,6789122479188201316485),(1404,9445818464103182475345),(1405,62128715849779),(1406,33853944744784538091667493),(1407,6913040420),(1408,62126970576913),(1409,1035925232349929606),(1410,454892702577008665),(1411,6376087572),(1412,123615875086324775648419849),(1413,34087612129297),(1414,110016271317446433922424869),(1415,3691397142),(1416,13503521121195059208270),(1417,53327991848980),(1418,15089733919008555704326),(1419,7248601189),(1420,126457663250599),(1421,463918594938707993),(1422,68010268698602297355346065),(1423,1035949974583173326),(1424,4026925103),(1425,2150098843603716459575852614696964),(1426,262470492037476332793527459884),(1427,42041866001036592613875714770288648312),(1428,100066832932904),(1429,55531914305577),(1430,1117016417613045880),(1431,86871083065377),(1432,1157563659410341984),(1433,55529833930793),(1434,86871619936289),(1435,139099159863317),(1436,981897982155882520),(1437,454893802491289620),(1438,16913186937),(1439,999917878961578119),(1440,77379554481079565960872095),(1441,1035947775090065607),(1442,62128917176382),(1443,43985028718597),(1444,7969714099905612644361),(1445,8191327264454925869188),(1446,8302034750497363517593),(1447,76473708756679523212951740),(1448,3691421718),(1449,32039928772019790211653652),(1450,968374535534575763),(1451,4026982448),(1452,139102583701558),(1453,6912925718),(1454,69521204589642911155667092),(1455,9445746397714998403232),(1456,29139809804310),(1457,1153060607592603709),(1458,9445746396616225054880),(1459,123709890871459),(1460,7382425622),(1461,77379554463065167250063519),(1462,41210936236966549379162561283073712137),(1463,2150173131189928875084352686768172),(1464,67626743439365),(1465,29319882584883071620808711),(1466,14905478176595635552300),(1467,8855473082257436475433),(1468,633900261816965561004399526040),(1469,33539064520742),(1470,21442624430087),(1471,7315234848),(1472,16979525732),(1473,62129185767501),(1474,62129185644621),(1475,972895730300821651),(1476,8302016732799110881332),(1477,72845344585069535083765900),(1478,65289927187903518518485139),(1479,131951059804241),(1480,13429734144349726933060),(1481,549707946069272456252043214993),(1482,9445746397715199795360),(1483,9445818456959444689056),(1484,62127776063527),(1485,62128715882575),(1486,279807698028289527123580387394),(1487,139100301074484),(1488,6778667028),(1489,65289927250955014155001908),(1490,68010268423848631332905102),(1491,60477300727830),(1492,45085144285189),(1493,32989308690457),(1494,100067638239284),(1495,6612345336070658133521312495730729),(1496,131956831281231),(1497,1116976830227726456),(1498,252559716987521837668862312452),(1499,1135008822264774680),(1500,262463237744553761983627837444),(1501,12027736550504988786756),(1502,62129789829217),(1503,963870381587267632),(1504,8412679160296561352741),(1505,138548129570897),(1506,6936818032816711434380),(1507,1787965337627672585),(1508,136353804615732),(1509,138550545940501),(1510,262460819745340580137078677510),(1511,62129789739056),(1512,151102985232606863449344830394791119798330),(1513,8228216242956611608628),(1514,1139532215585275928),(1515,31133308248328310979280940),(1516,999917878961954963),(1517,6510313551),(1518,5839142991),(1519,8855419053362740609158),(1520,486444289657118765),(1521,1044962121572753543),(1522,122060220710935),(1523,34088954470432),(1524,13503521126143398363185),(1525,3911146629077854789654),(1526,130857386434599),(1527,391847256133115929),(1528,1153060608667295932),(1529,1472713363241877508),(1530,130857387474983),(1531,1319612968828518444),(1532,53330005270545),(1533,139102583455768),(1534,279256163923714069),(1535,1319610220586147849),(1536,454892702644117512),(1537,56631627259945),(1538,1842008535169499161),(1539,968375087236694169),(1540,12080414772),(1541,463904850171043881),(1542,62129319977008),(1543,810686419323658265),(1544,139103523487844),(1545,15089733920108537126920),(1546,8892321549808993599661),(1547,55529364168729),(1548,9335065910729732423820),(1549,8486515703683346473062),(1550,29138736037896),(1551,1139537164260532326),(1552,463901001410486280),(1553,9335088452920883159142),(1554,6912958551),(1555,344405636829362237829998397352548619763774),(1556,1035951624320376934),(1557,1139537164663251046),(1559,7896134314484615553175),(1560,8191250689517163847815),(1561,65288783476248604704972947),(1564,999917328065290399),(1571,11878776864),(1575,55531914207237),(1578,62129655382057),(1579,62126568210473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2691754 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35c04f803d0e1d 0x69c0d58945086a 0x1e0c098826d0b6e 0x1d9c1b583730fa6) (w 0x7444038789184e 0x169c2f1403d812a 0xeac16482cf074e 0x106c22f8a8d1762)) (q (w 0x3a460c87bc81af 0x2c1c43f443581ba 0x30ac01e80d70b6f 0x146c41687eb1062) (w 0x25421a841509e6 0x308c26187490392 0x29ea01ec1d1100e 0x744403803d1852))) (q (q (w 0x116415d85d4807b 0x35e09783d50356 0x1bdc3c7808f1831 0x6aa15dc1c91416) (w 0x30740c880ff0512 0x2aa405e80650062 0x59c5d245d5811e 0x1754387812b0f1f)) (q (w 0x29c06b82bb0f7a 0x1a6c2878a7b0ece 0x13cc3c48c1b007a 0x308c26187490392) (w 0x201c60f81d1100e 0x143c29a403d83a2 0x74440342bb88f6 0x1e260de87668bab)))) (q (q (q (w 0x1f8e61587e30ecd 0x4c409e83730fa5 0x112c46084b90e92 0x6f447985350d36) (w 0xf439584f30ece 0x1f8c32388310baa 0x143c285869a8fc7 0x20823f1c5d50fc6)) (q (w 0x23041df89390c2e 0x1d9c2ea84af08b6 0x51a257c7e31856 0x1d240d78075086a) (w 0x1d9c0de8431095e 0xf439587e31856 0x20c41ab88928863 0x13cc213847f0c5e))) (q (q (w 0x1d24298803d0e56 0x10d62ea84310986 0xe4c0a380e90d71 0x12be5bf836f06ea) (w 0x20c416b89e70722 0x6bc21a869b08f2 0x1d2403a84f3105a 0x1cac2ea84310986)) (q (w 0x10d62ea88f3007a 0x4f40d784af13cd 0x20b4323883105ae 0x10d43b3413d80ea) (w 0x1d2409e84f30a72 0x1cac21885d50986 0x17543c48c29007a 0x61c14481a8807b))))) (q (q (q (q (w 0x288a09ec97d02ce 0x12e440844318372 0x3d437a8c31000a 0x10d60d3816702ae) (w 0x1384257c1b50a55 0x2941a887331786 0x14b41de453184da 0x100414783b7015e)) (q (w 0x25c0f88041001e 0x138412940af84ca 0x6d4295838f051f 0x1a1405387331786) (w 0x1e541328097015e 0x2be2618b3c812f 0x6ac1b98097103e 0x4dc5db81690862))) (q (q (w 0xcd419c884702ae 0x69c0b386a702aa 0x13c4298881e812f 0x2b4342809906a2) (w 0x10c40d5809704da 0x59c3538155066a 0x2e5440f4097834e 0x266422864b0fea)) (q (w 0x243432686010bb1 0x1e5413280990b62 0x1094129838e8133 0x4dc5db83730132) (w 0x10c4055801b0136 0x5a43ca80a904ca 0x211c057881f036a 0x1a9c0aa81570672)))) (q (q (q (w 0x25c37a809f0e66 0x25e0d581a702ce 0x7641b98c4704a9 0x10d40a88305036a) (w 0x1ccc02c80dd0d4e 0x1f7417781ab013e 0x59c07a86f50b7e 0x25c07b87c7034e)) (q (w 0x266252881080b3 0x211c1dd815d098a 0x8c409b883f00b2 0x1660d381670d4e) (w 0x211c1dd84c710f5 0x207c4608811000a 0x3d437a8c3100b2 0x4dc11886a7012e))) (q (q (w 0x1dc202cc1a702ce 0x72439940978a22 0x142c4dd409b9602 0x204429b8b650a7a) (w 0x2e84250848d09c2 0x3a4415861f0c46 0x27d42c288450136 0x1cca056c8a10c26)) (q (w 0x184c4fa80ad1602 0x1dc2056c585108a 0x54607f80af9106 0x22fa129c83f0131) (w 0x15fc31182530876 0x94e05687530c4a 0x46c092825f0e45 0x161442286250c46)))))) (q (q (q (q (q (w 0x26412980ad0ea6 0x45c3b840ad907e 0x71c129c15f0d4e 0x3a45e583bb098e) (w 0x228430e887901ba 0xce4129425f8f5e 0x1940a14253898e 0xbbc481806086a3)) (q (w 0x1dc21dbc555061a 0xedc3ee83bd8262 0x204426080ad06a2 0x2284129875316b6) (w 0x1e2c04b8b1e84a7 0x13042aa82530c42 0x2042129cb5b1022 0xede260835196b6))) (q (q (w 0x2cc404d81c70ea5 0x21743a9409b8a36 0x94c0d6809b141a 0x2b430988a113ea) (w 0x18204dc25f0f5e 0x49c09287230076 0x1fa40a4884506a2 0x2b43a983bb098e)) (q (w 0x26c06a85550f5e 0x15541de822e80c3 0x1e2c4da86848293 0xcc409a81bd16d6) (w 0xedc1a881490c42 0xec09b8555015a 0x4dc07e800f0062 0x21e404d80d500c2)))) (q (q (q (w 0x2282018c7af0c3a 0x1a042eb403b96a2 0x1f74198822513d6 0x2b426089970076) (w 0xec17488108077 0xc441a86131056 0xc605787af04be 0xc440882670f5d)) (q (w 0xc40a880988063 0x226a018c7af107e 0x129a01dc1af05ae 0x1a1420a83731016) (w 0x19843b8850d0a26 0x1ffc27c84a90216 0x213c24688a112be 0x27d41f7406189f2))) (q (q (w 0x1dc23986130133 0x14dc1d9882a8137 0x26c4228b310b02 0xc428d87710382) (w 0x1bd2030c4c700c2 0x2ba43b88aef1866 0xcdc03087330396 0x2fbc4504061898e)) (q (w 0x1b7c3ce409b86e6 0x127c071865d138e 0xda44af894d0756 0x26c3a980610f8e) (w 0xc43ff883f091a 0xbd40ee8b2280c3 0x220a04dc3150632 0x2042056c7710242))))) (q (q (q (q (w 0x27543ee806180c2 0x2b403040af92fe 0xccc4e8815c80c3 0xccc0ac89bf0762) (w 0x131c03087dd038e 0x24744504061815e 0x20ac03087530062 0x21c451f40318c26)) (q (w 0x45c06d40618176 0x27c13286f502d2 0x24c07b8795014a 0x137439b889c815b) (w 0x11f4342816b0316 0x18404a80ad0182 0x92a030c0f70ee2 0x1454408824f17ba))) (q (q (w 0x20fc2ed847d0d0a 0x264c27c88410596 0x215431f82d3108a 0x1741b584f9071a) (w 0x5f40c280951122 0x2941ab81bf0f2a 0x1742fa80ba80bb 0x1e541ab8279014a)) (q (w 0x1dc40df80f70716 0x174184804080bb 0x6fc21284230322 0x113433940418ee2) (w 0x2be0df8685015b 0x5ac0c382891121 0x55419d8041015e 0xc343d7861d0f2a)))) (q (q (q (w 0x1dc40df80bd0176 0x69426e84f68083 0x5ac34240af831a 0x271c2d34135815e) (w 0x1054241884518aa 0xd6c59d80ad026a 0x1f1c46b835706b2 0xc343d780dd01ee)) (q (w 0x2f422d80bb0a36 0x1063b88041037e 0x99434281f90855 0x64437a816902d6) (w 0x1e5413c8871030e 0x65c0cc8058815b 0x10942fa80c2826b 0x6fc0c383570312))) (q (q (w 0x141d441498ee2 0xdac43688f50096 0x52434284dd00b2 0x61c0c4835711ae) (w 0x2b43e3833b026a 0x2940df813702aa 0x18743b8809f014e 0xdcc24a4059861a)) (q (w 0xd5c13c87c711e2 0x1bd43d78167030e 0x1e5402c80830112 0x1dc404f80a5037e) (w 0x2b601888ce80b3 0x3c607c80f10de9 0x245207cc613119d 0x19844aa83c1149a))))))) (q (q (q (q (q (q (w 0x42c086848d03c6 0x2934555413585ee 0x8f410085708293 0xf040a4866100e6) (w 0xbdc085810d077e 0x3e44158955026a 0x2b440f87ff107e 0x20d4467857b0f5e)) (q (w 0x14944e6824080e7 0x15dc221882b026a 0xdcc086810b08de 0x20fc169850105ee) (w 0x1ebc056881f0ffe 0x1cc4228835119e 0x2b4474881e80e7 0x207a039c7af00e6))) (q (q (w 0x1fba056c0ad05ee 0x184c4fa849f0962 0x9a403988cf091a 0x254a039c0ad0f5e) (w 0x1c1450a40ad8366 0x1ce133807281f3 0x42e041807d0de9 0x1bd2086cbcf1089)) (q (w 0x10209ac1250236 0x26b4295404180b2 0x5dc06d40599492 0xcd4185815b0d4e) (w 0x526039881112fe 0x5240af8b8d0d4d 0x52619a80731022 0x2245e1861b0131)))) (q (q (q (w 0x25fc0aa409980ca 0xcd403988110132 0x130c40f80999296 0x52603988110292) (w 0x26440f84c30ef1 0x20440a481f5026a 0xe5a04cc33500e6 0x26209ac48f0922)) (q (w 0x4d424e409981ee 0x2f0c25741358942 0x3740aa810b0e66 0x5c41f8bdb026a) (w 0x1cc40881250086 0x57404b8b3e8293 0x4940a4881f0986 0x43204bc0731022))) (q (q (w 0x110441a89cb13de 0x155c17c410d8786 0x293436786930d8a 0x27d41d583ad021a) (w 0x13945e1886f07da 0x1cc3ff883f09c6 0x130c23a410d8e66 0xc943ee810d103e)) (q (w 0x194085805700aa 0x1ebc17d8097112a 0x49402180170132 0x2d2a02ac0731022) (w 0x207c3b884c30a22 0x55a04bc7950b2e 0x1dc2086c4c301ee 0x82c41a83d910ae))))) (q (q (q (q (w 0x1cc40889470402 0x184559414986e6 0xacc214885700ba 0xd4c0d580c10176) (w 0x13e43b8809f0ce6 0x42c19581250292 0x3c1b980970e66 0x1cc40880990f5e)) (q (w 0x15409b862d002e 0x25c399810b021a 0x49400780170f5e 0x18b41b980731022) (w 0x3e02a8099026e 0x5e03984bb1021 0x211408584730e65 0x20ac1cb8575018a))) (q (q (w 0xfb448c83eb087a 0x16ec2b6883f00ca 0x16ec41a8157136e 0x18a402582010416) (w 0x18f455f89470c7e 0x3c078801709f2 0x5e1b980990f5e 0x1bd4085808f0081)) (q (w 0x2fe439987711416 0x204400b84c3103e 0x1ebc00780f100e6 0x1cc408897f0132) (w 0x180c3158bd0802f 0x12fc27c863d0c7e 0x24641f783bf08ce 0x207c41589f5143e)))) (q (q (q (w 0xdac26180650c36 0x49c191815902aa 0x3c400b87dd0c5a 0x4dc3ff883f001e) (w 0x11d2007c0731022 0x3c42384c5066e 0x20444bf80731022 0x26f2007c94b00e6)) (q (w 0x5e186800914b6 0x2fa44ff82910a55 0x1ad4363870d05f2 0x86434b869d0d3e) (w 0xd1c5bd83a71522 0x9fc4fe81090d72 0x245f58105002e 0x286c44d8a33061a))) (q (q (w 0x5e0d9846b06e6 0x12845d084210735 0x123c35b40418756 0x111456340558832) (w 0x2c9433b82b880bb 0x1834247849107fe 0x504584814680c3 0x183c091834a812f)) (q (w 0x2ebc29f85c105da 0xe6c33086c50196 0x110402083ff0d9e 0x167c1d58939143e) (w 0x31541f9806b0b3a 0x1efc2378549075e 0x1f1c2f784a30f66 0x2b9c3ac409985a6)))))) (q (q (q (q (q (w 0x2641ef87b90bde 0x26645087c50f8e 0x32e0f18bf50479 0x2bd2078c401061d) (w 0x2643e1410b85ca 0x48e049896e821b 0x52645080050f89 0x3020a8c1310b31)) (q (w 0x11bc03287b90386 0x246415882bd08b6 0xefc1e9839f1272 0x2e8c2ef41778f86) (w 0x228409b87b9099a 0x72e06e89448333 0x5dc0cc85111871 0x5243db8b010e3a))) (q (q (w 0x72c29941778f86 0x1945b685b90bba 0x24e448c882508b6 0x70c2b983bf07a6) (w 0x1eec3e382250eea 0x1f0c4938b010e3a 0x11bc56a41cb9142 0x5dc0e587b90332)) (q (w 0x1d640a887bb124e 0x5460a487b70f86 0x24620bbc57d1001 0x28d44324199938a) (w 0x180c304863b1742 0x72c4938ad88397 0x664038806917fe 0x1d6409883db04f6)))) (q (q (q (w 0x1dd42a181770b76 0x89411887b30f7e 0x1edc0a88c090afa 0x2dcc48a41518292) (w 0x1bfc3628b9105f2 0x10e450f86cb0d9e 0x133c4944177948e 0x292a0ccc6b70c52)) (q (w 0x7740cc8a491542 0x249421c8a4702ee 0x264493887500f2 0x5443cb8c090a86) (w 0x15543d987bf0292 0xf4c2878b4c8133 0x1eec334810c82a3 0x26439d810d8c2e))) (q (q (w 0x5260a487b682ef 0x301a0bbc1770f8d 0x1e5c112830d115e 0x2f2404c873b02ee) (w 0xd40fd40999142 0x1b2421c82f8806b 0x4ec22283eb07de 0xe601c829482ef)) (q (w 0x1eec2cd892714dd 0x98c27988a30c5e 0x2b8a0e5c51b0bb6 0x1e5a0f1c4c30a22) (w 0x158c100825116ee 0x2642ed87f30f7a 0x22bc08687c683f3 0x47c18684f90ace))))) (q (q (q (q (w 0x4363ac80990f7a 0x22843ac8c391791 0xdac0fc410d821a 0x1ee408683bf1276) (w 0x2643de8bc903c6 0x2be2086c7591142 0x3b458b83e70c9a 0x22843dc87bb124e)) (q (w 0xed421684d483c7 0x25d448681e30b06 0x4dc3de877506f6 0xcbc45c88cb077e) (w 0xcbc1918099023e 0x22845e48c39023e 0x1f402d80ba83c7 0x24c1728a9907ba))) (q (q (w 0x7e60dc811f13ae 0x7e438e847103c9 0x78c3cb84bf077e 0x47c04c87750f72) (w 0x2f2408687c30eb2 0x2f243ac8ae71142 0x3d451441e39142 0xb9c58182de83cb)) (q (w 0x22456d41f98132 0x2fc06181a102a6 0x2b1418d8ae503f2 0x265438e8483012a) (w 0x14445e987b90372 0x2645e481e309f2 0x1f0c3ac811f1142 0x282438e410d821a)))) (q (q (q (w 0x16c0d581c30d76 0x26425f80f107ba 0x1444098810d0e76 0x16e3ac88a11792) (w 0xe8c49383b50f2d 0x1d41c883eb05a2 0x16ac2fd40f1835e 0x24645ff8ad882a7)) (q (w 0x1eec493853f154a 0x54e3d9823102a6 0xb940a98c0f0f2d 0x232c078871d090a) (w 0x2f243de84bf077e 0x25d41b587b91142 0x1ee4288805b06fa 0x43439d80990eea))) (q (q (w 0x1d644508bc90262 0x12ec27c8bd680b7 0x146c3d984cd0d7a 0x228439d81b31442) (w 0x1dd41b5897504f6 0x16c3ac8bc90262 0x228408680990f7a 0x114458c832681e3)) (q (w 0x13340988099097a 0x146c3ac88a11792 0x16e078810d00b6 0x6cc2668923120d) (w 0x1f0c086873b0a36 0x228402d8bc90262 0x295c2fb40f18eb2 0xefc49d836b0356)))))))) (q (q (q (q (q (q (q (w 0x19ac38e8c390386 0x3c43dc88630fe6 0x2f2409887c30f7a 0x1d64450809900b6) (w 0x266306898880b7 0x3c6013802d0481 0x167c4d1813f00c1 0x249c489859d122a)) (q (w 0x1ec43d987bf0f76 0x14ac5ed84a300b6 0x1ee41fe87c308de 0x1834509805880c3) (w 0x244c5558915050a 0x1ec43d987bb01da 0x1662ed87c700b6 0x1be409c866d0131))) (q (q (w 0xc5450a85a30d7a 0xa1c5ab40998c1a 0x12c09a80990502 0x1efc3068313062a) (w 0x150c2ed84a30f66 0x1ec44fe806100b2 0x2663dc8bdb00b6 0x252435986f90b41)) (q (w 0x176c02c85430132 0x2f6c3d987bf00c2 0x91a02cc7b913fa 0x1663e380591492) (w 0x164030c05b1759 0x6cc5648a7280b3 0x1efc1fe80ed124e 0x1ee402c87c70f66)))) (q (q (q (w 0x281204cc05b0f62 0x1efc1088b450aaa 0x1f0c02d87b10f66 0x24e44d1804906e6) (w 0x11bc1fe87bb124e 0x139427180990f86 0x16c3d884a300b2 0x24e202cc1490f72)) (q (w 0x227c02c40999572 0x1d64573805881db 0x22843e280050f6e 0x10f40cc85e0821b) (w 0x16ec065809b020a 0x26e03c83731436 0x10e40cc88510c75 0x246452381dd0136))) (q (q (w 0x1eec493892110ea 0x1efc3de87c70c2e 0xdcc2ed851b0f66 0x1e402d80590f62) (w 0x26e3cb810d0e76 0x1a2c4fc8c4f03dd 0x183417a865b0d4a 0xc6413e82c30c16)) (q (w 0x82c3298c2111b2 0x1ecc3df80790136 0x1cec3cb87b106e6 0xfba04dc05b021a) (w 0x32e22d84851032 0x249c58b859b0bfa 0x17e209fc0590f76 0x26c2ed813f0a86))))) (q (q (q (q (w 0x4fe086873b0f7a 0xb9c44d81af0e39 0x1cec02d87b10582 0x1f1a0a4c09b021a) (w 0x52402c813f0c8e 0xe3c09c849e827f 0x2da431d83570c0a 0x16ec3e38b9f0396)) (q (w 0x1ec43de8373027e 0x43439d805b00b2 0x4140bb895c827f 0x54e1b98b690c76) (w 0x54c2dd80cb0bfd 0x7443238b9f0292 0x16c02c87b10f66 0x15f42aa810d0e76))) (q (q (w 0x26e3e3809b027e 0x1ec2065c10510d1 0xc62086c05b16d2 0x16ec3f9837317ea) (w 0x26c02d87b1021a 0x3fc43184be821b 0x1f1c2f78059021a 0xe8c2d98926821b)) (q (w 0x25443f84cf1542 0x23cc1218b89082a 0x146c5d38abf0b86 0x4341e988250946) (w 0xec38e806100b2 0x1f0c3e385ef0eb2 0x1ecc02d87b10136 0xe6c24f40618f7e)))) (q (q (q (w 0x170c2348071027f 0x54c1f383eb02ee 0x1efc03081050866 0x155408683bf0f66) (w 0x26c3e185ef0946 0x1863e3805b0f62 0x116c23986d30a69 0x3b408683d3104a)) (q (w 0x1f0c030873b10c6 0x1643e385ef0136 0x1645cf83e680b3 0x16608683bf0f8e) (w 0x1fcc2ae86030e59 0x4341df80590f7a 0x16602d87b10136 0x2b4202dc20314c5))) (q (q (w 0xddc1a640618202 0x1b3204dc62b05ea 0x144c54340ed823a 0x1454543410d8a1a) (w 0x2e422c41498a2e 0x11ec15780c08173 0x2e602b80b882a7 0x5de40281d11055)) (q (w 0xd520ccc0950292 0x99437988cd030a 0x29c052809f150e 0x23c04a80930f0e) (w 0xbdc40941858332 0x4bc029880502a6 0x99407f8a870de6 0x28740d5816b02ce)))))) (q (q (q (q (q (w 0x6ec3c381850352 0x66404780950126 0x1d1c084880480a7 0x18c40980ed025e) (w 0x2e4060844b08f6 0x9941bf82b3055a 0x2e63c389750fa2 0x9cc1a9812f02ed)) (q (w 0x2e63c389750172 0x13ac0b5819909bd 0x25d43e881091026 0x2a1c3c3809300a6) (w 0x4bc3a38805012a 0x2a1c0b581a501da 0x23c04a81bb0172 0x2e604980530332))) (q (q (w 0x1441486150f81 0x1d1c40287d7100a 0x69407f80ed0256 0x6ec05c86f302ce) (w 0x137a05cc199011e 0x2a1c37980db0302 0x674053809f032e 0x23c0cc80530172)) (q (w 0x13b44154053812a 0x6840538a871536 0x20ac13589fa8173 0x14c0dd87870172) (w 0x20aa05cc0a502ce 0x113454340db84d6 0xa2426e80bf084a 0x4263c381870312)))) (q (q (q (w 0x4340a48c11015d 0x2be0dd81a500a6 0x2bc095c4f51055 0x14c0d281090306) (w 0x120408640af8376 0x2fc032891b1026 0x2bc0c682890176 0x42406e80ef0e8e)) (q (w 0x6ec3c380b9034a 0x1b62057c16700a6 0x2a2c40940b988f6 0x6241ab80bf0172) (w 0x35406c8747027a 0x2bc076819d033e 0x14c0dd878706d6 0xd5c54540af82ce))) (q (q (w 0x144c0d440b986e6 0x2e440986d9014e 0x3543a387d10312 0x14c0dd80ed0252) (w 0x36a05cc0af02ce 0x1e1c05c81a3014a 0x2e605781670376 0x1374053812b150d)) (q (w 0x3640c681a70346 0x6ec0b380af0172 0x26e42f3405380a6 0x2aec37b40af87ce) (w 0x3560928aba8173 0x8f206cc0731021 0x41442688970276 0x23d456e83770202))))) (q (q (q (q (w 0x296c4fc40db8416 0x42651982a881db 0x436107837911e9 0x21b418b829f111d) (w 0x4b437b412b85de 0x15f4333413b8266 0x5260078752827b 0x17f20a9c1d10ec1)) (q (w 0x744401418190be 0x61600288048307 0x253a0c3c3591755 0x84a0cbc0790366) (w 0x207a0cccaf10dbe 0x9d42b6419d8062 0xcc42bf83210fca 0x9820cfc7dd044a))) (q (q (w 0x69e27281a1955a 0x14a40d983ab0942 0x67a0e5c1b308de 0x24b424f419f8c22) (w 0x1f44496866309fe 0x78e240853c83bb 0x1ca0f7c6110fb9 0x1844018407383a2)) (q (w 0x7ee573876c83f3 0x211205cc13b0171 0x1afc415413b8c22 0x80e309813b0c22) (w 0x1d0c107c1d10ea5 0x8460f783330406 0x84e3cf81d10f5d 0x18fa108c19f0422)))) (q (q (q (w 0x167443285c5155e 0xd6c36f8853067e 0xcfc32e8657139e 0x8be07580e303c2) (w 0xb4c0f0806b0481 0x128c087822f0e8e 0x1d1c19680590422 0xccc39c813b0c26)) (q (w 0x12fa117c19f03de 0x297c3a3423d8a2e 0x67c3098739045e 0x7bc19680590666) (w 0x1e8a121c0ad045f 0x184c121879b0396 0xcb402c813b033e 0x844251810f03de))) (q (q (w 0xcb402c80e9045e 0x20aa0e5c22f03de 0x18443d74211923a 0x29a2121c19f045f) (w 0x162123cb87127e 0x1dc444424b8c32 0x1d9416981e10482 0x49c26284ba849f)) (q (w 0x9440ca898a84a3 0x91c05c89bf049e 0x16412184c5024e 0x7bc09d81cb0c2a) (w 0x1620cac9090c26 0x65c02c4247839e 0x128c309824f839e 0x23720cac1950486))))))) (q (q (q (q (q (q (w 0x1d82121c2f106b2 0x7140aa8251823e 0x1dc52f872501ba 0x2fec169824100ca) (w 0x5dc0f080d903a2 0x4ec0e581950406 0x67c109861303de 0x207a09dc8a1032a)) (q (w 0x4ec0bbc1f90c22 0x13c427580148277 0xcc42598626832b 0x67e09d857b03de) (w 0x189a0e5c61101b1 0x24743a98333098a 0x18440e5882b0f5e 0x7bc30a80590c26))) (q (q (w 0x67e0cf813b0af6 0x1e44b18b7d0d45 0x173c1e9856e8407 0x17b412e83a084a7) (w 0x15ec57987e50b1a 0x29a40cf81770276 0x208a12fc1ef0662 0x7bc1998177024e)) (q (w 0x394599820284c7 0x6cc0f0814701be 0x247402c420380f2 0x1d4c309882b039e) (w 0x67c321881104c6 0x97a0e7c1770276 0x20440e787af044a 0x67c32181ef0f2a)))) (q (q (q (w 0x190c06c41cf8276 0x73c251813b033e 0x67e02583a88277 0xdcc5a888db060a) (w 0xad425b41cf85de 0x67c18941ef86e6 0x1d4a0cfc2ef062a 0x2f945a8425f8c2e)) (q (w 0xac42b481fe84c7 0x25ec2b641ff873e 0x16415b81ff04cf 0x7fe09d857f0c26) (w 0x99e09d857f04cd 0xe8408d82b50975 0x17b40f7856904ba 0xdcc0ff82670b76))) (q (q (w 0x13143138be308ae 0x185402c89090672 0xa2c0e5857f0276 0x7fe1b9813a83df) (w 0x27040c98209019d 0xbbc1ac835b11fe 0x33e169830d0012 0x1fd212ec1bf0635)) (q (w 0x3dc02c426786e6 0x184c308882a81ef 0x16ec2088b2a84d3 0x9a40ff857b15e6) (w 0x7fe0bb81ef0f5e 0x162139c0dd14bd 0x7fe30e887903fe 0x1ccc0e2897f02ad))))) (q (q (q (q (w 0xeac120886f00ca 0x2114169827301b2 0x21e402c81e103fe 0x7bc0bb861d0f5e) (w 0x72a0f7c61104d2 0x7be48481ef098a 0x7fe0ca86d90741 0x13ac134c01b17bd)) (q (w 0x9a2139c4f10db2 0x7240f14269803e 0x9d6314887e83c7 0x9e627684f504d1) (w 0x2772140c07112d5 0xc34004869913f2 0xa7e2e5863e8523 0xaa655786cf0d4a))) (q (q (w 0x2174080810513c9 0x1282156c30d0012 0xc3400483ab0c66 0x27e45a842af81d2) (w 0x18fa158c30d0012 0xe2435285c5055e 0x79c156837306b2 0xbbc074830503d2)) (q (w 0x74c14b8102855f 0xaa215ac5550402 0x27f4272835906b6 0xdcc158891310b2) (w 0xa04074830d0012 0x20fc09d82ef0366 0x20ac45081ef0c22 0x4ee0bb86130c22)))) (q (q (q (w 0x20120f7c26d0205 0x2bda140c7650a22 0x5ca154c1bb023e 0xaac4a041738a2a) (w 0xaae074860b0c12 0x25b405d80570de1 0xf42158c4550126 0x117428e86b50e06)) (q (w 0x13ec2778900856f 0x27c33942bd9366 0x28c44ed830285bf 0xa6e1c783930536) (w 0xa260bd82890345 0xba62e28a2f0bcd 0x162176c2851355 0xd8c02c42f18c36))) (q (q (w 0xbde425805885eb 0x3f217cc32d00b1 0x3ec02c40fd85f6 0x3ce079805881f7) (w 0x1620fac1f500b1 0xbec1a043098652 0xc3e17d833c8617 0x16218bc2fb0675)) (q (w 0x21e402c431986ca 0xc9e50580588637 0x1ea2194c2fb0e81 0x18d402c432b85f6) (w 0xcd617d8bca865b 0x162007c00f00b1 0xbec0ee40598292 0x127c30689408293)))))) (q (q (q (q (q (w 0x552013c027004a 0x9020eec32f0232 0x156418342fb85aa 0x16242a9433781d6) (w 0x166c2f383ed0402 0x11cc11f83a303b2 0x1dc4e182fb13ce 0x8c42ed861d05aa)) (q (w 0x8fc5f683ec85ab 0xcee0728a2485f7 0xcf600d80151269 0xd0659189f70cb9) (w 0xd2e1458aeb0e21 0x2aaa1a6c1bd172d 0x3bc201435183c2 0xb4c606435581ea))) (q (q (w 0xd5c5f8881086c7 0xda64ce881086cb 0x23d21bbc2d7179d 0x9c2153c2a3054e) (w 0x19c58a42718736 0x142c58f4067812e 0xdfe0248660812f 0x1d5c1b5899f1651)) (q (w 0x16f43a6863f0402 0xa142f2438b8f3e 0xe7e1ad82cf0602 0x29721d7c04f1799) (w 0x185c3d743b186b2 0xed60748a088767 0x1fc21dbcbc7028d 0x39c24f43bd86ea)))) (q (q (q (w 0x12c2e18bb5072e 0x18fc42a8a1b0c52 0x2ca444588e7157e 0x1e643cd87a7077a) (w 0x23c07d81908783 0xf7e13e88f087bb 0xff603e812502a9 0x2eea200c0e9033d)) (q (w 0x130c58e44118d86 0x25e26080968847 0x16f41748b990a31 0xe9423383e685d3) (w 0x10a65f3838e884b 0x10ae51782990a31 0x25e09d840b012d 0x12fa205c0430269))) (q (q (w 0x12c436412d825a 0x3ac5f9442d91ea 0x268c5dd84910092 0xe944a484250942) (w 0x17c09a443188de 0x10d612587ae8867 0x10ee250841716a5 0x15221ec4f30f5d)) (q (w 0x128424f809907f2 0x25145ba80dd0dc6 0x4c43c1826d04f6 0x29e41e087570a22) (w 0x1c6c3cd87730f4e 0x10f428d83ab1602 0x2e8202ac3b30f46 0x182415581eb0052))))) (q (q (q (q (w 0x152014c54b0aa2 0x287c26787a10716 0x1ebc1d584a31542 0x21fa04cc3b30f46) (w 0xdd416483bd095a 0xa20f5c59d11da 0x7ae0f585a917ee 0x2ffc2b583bf1231)) (q (w 0x1ad420840298052 0xa42ce85dd0783 0xdbc43085bb0f4a 0x1e9c0f5862b074e) (w 0xecc3d184a30f36 0x7ae23785f08053 0x167c1678a490bd2 0xe1c56487a0859f))) (q (q (w 0x18fc2f3838b00aa 0xa42e1845f0836 0xeac2518099059e 0x1ebc2ed861d0b16) (w 0x1e9c3cd83b30f46 0x2e8402f824a8053 0xef45cd80490d4a 0x106c1d383ef07ce)) (q (w 0x1ebc1d585c308be 0x1e9c3cd83b30f46 0x2a84267863880ab 0x179c16488ed0c52) (w 0x1e9204cc3a70bc6 0x2642dd85bd0ad6 0x1e8c3cd83e7077e 0x231c21140998766)))) (q (q (q (w 0x11cc3d0871b087a 0x15404c845b08de 0x176c30e858b0756 0xa439c83b30f46) (w 0x222c457832c80ab 0x18a426781d903ce 0x167c1678a490aa2 0x1ebc014873900aa)) (q (w 0x1e8c1d5879b0f4e 0x265403d40298766 0x195436786650836 0x229a02ac0e300be) (w 0x12402a407b81d6 0x287c4d184e507ce 0x8bc3d6405588de 0xa1c5f040298052))) (q (q (w 0x292c30183f08133 0x152a117c5510a9e 0x181430483f11496 0x139411782ff093e) (w 0x287c04c824b046e 0x180c15b8bba8593 0x1ad458b854b0d86 0x1bea167c4e51496)) (q (w 0x152c1e285a500be 0xfc422e860307ce 0x4aa167c4e5059e 0x2eec08887990136) (w 0x1b243378c3902c6 0x73432a87570cf6 0xefc02484f900be 0x291c21283ef0a4a))))))))) (q (q (q (q (q (q (q (q (w 0xb3c47d8bdb1496 0x2324071877d03ce 0x1e6c3d3807b0f1a 0xecc3d18a1f0946) (w 0xfc415b83c08257 0x152c524860309ca 0x92a0b1ca1f162e 0xeac3cd82c90256)) (q (w 0x1ebc01483b30f46 0x130c0b882bc8257 0x292a15bc739038e 0xcb624f82bd891e) (w 0x126c30784d31495 0xa1419682fd057a 0xfbc21c8918857b 0x13cc32482b685fb))) (q (q (w 0xeac21a87af0c8e 0xa43d583b30f46 0xa6109812b0f42 0x22d2095c41b1735) (w 0x135c284421389de 0x2a4c2318270856f 0xeac15581e9046e 0xe2e230839a865b)) (q (w 0xc3400483410d51 0xe6e1d586488683 0x159419643b389e6 0x2b3c1d58c171266) (w 0x2ff2196c2ef0a7e 0x286c32e8a3b0dbe 0x2024186800910da 0x104640480408783)))) (q (q (q (w 0x17c352836d033d 0x1e4c2b281e90822 0x2b3c19683ab14de 0xc34004853f159a) (w 0x61412582ef135e 0x24620f4c99d1012 0x67a027c047009e 0x236c0278bb506e2)) (q (w 0xc34004807b01c6 0x2dd4406404f8462 0x139c323841b0dc6 0x166c21083650d6e) (w 0x1284304848f0a96 0x13c18183591742 0x146c18680090756 0x61412582ef135e))) (q (q (w 0x13e0f48809133a 0x191c14882af1019 0x3a403d86490196 0x2024177851b0756) (w 0x10b41e0429189e6 0x236c5df83730532 0x13c148830301ca 0xbbc118830d03d2)) (q (w 0x744125899d030a 0x29c44438340809f 0x16c07180cf06b2 0x2b5c11b807b120a) (w 0xbbc5e08a5f135e 0x92c1d588090052 0x2674027818503a2 0x12fa02dc617009f))))) (q (q (q (q (w 0x23d2067c4b70296 0x6620a5c3790dce 0xc82037c06f0cba 0x16f45164199869e) (w 0xf9c011837e83d3 0x414328402387de 0x11c4ee42378202 0x1a5411b8961183a)) (q (w 0x1f3211bc9870d16 0x142c4d24291800a 0xabe17782368533 0x283a190c1d10e49) (w 0x2240ee432d809a 0xd0605288a483bb 0x4621a7c04f0f99 0x8740cc8325010e))) (q (q (w 0x9ac0ec8bc1065e 0x1e041b2862f0efa 0x4f20ccc4f3100a 0x15442ea802903b2) (w 0x6642cd8b17120a 0x1f3432387810496 0x185c40283ab009e 0x4f60df8a50809f)) (q (w 0x1ff20ccc9a104c9 0x12f20dfc11b024a 0x204014405780ae 0x4ec08d8aec8103) (w 0xd0c54a411b898a 0xd0e52f8028843b 0xe4c1b782cb0d55 0xd96578892b071e)))) (q (q (q (w 0xaa21b6c3750c61 0x7760e281dd065e 0x4c4154cb350ec5 0x2cbc3b14371824e) (w 0x3e125800e86ff 0x3621e0c0050e85 0x223461c44118496 0x2914191897505ee)) (q (w 0x10440988511064e 0x6cc393441b83fa 0x6d43a244238e2a 0x92c02c4435835e) (w 0xb940f4881a8873 0x1c4c4e9883d102a 0xbdc04984390366 0xc8c100836b12ea))) (q (q (w 0x4c41938a45064a 0x10d421182a9035a 0x200a0f4c00f0836 0x7a41e081b3000a) (w 0x7a618d841b001e 0x29ea18dc3f50a11 0x24c0c443c18a22 0x103c56f80fb0f06)) (q (w 0xc9c09884eb02d6 0x6541ee441b8a22 0x30c54c809f011a 0x121417282f50246) (w 0x1ccc28887830126 0x6bc007824b0f2a 0x10e40f48309035a 0x6a418e81a4832b)))))) (q (q (q (q (q (w 0x6560ca84108353 0x2de40d4809f0835 0x6a617c816b0a1a 0x78c2408b410995) (w 0xbe413981a904d2 0x27d449241a98ef6 0xbc461c83bf0052 0x144c23d853b0996)) (q (w 0xc2400781ad0352 0x92c0ca864b0872 0x92c39981e905f2 0x6cc10d8439035e) (w 0x22dc19e400f8872 0x29ec323850b0a1e 0x3e00781fc832b 0x14a20d4c6470425))) (q (q (w 0x78e23781b30342 0x13943ea81e98012 0x84e48587dd0496 0x994085828d169d) (w 0x5ec0b489a10176 0x22740d581790986 0x1f404f83fd15de 0x71418b8af70e12)) (q (w 0x42e09087771286 0x1a3c15983d510ad 0x29404a807d1302 0xf744a281910e12) (w 0x19c4085831901ee 0x23cc0e287771286 0x1f44d040f78242 0x6340c4826b06aa)))) (q (q (q (w 0x42e04a81c50336 0xa2431786110c9d 0x120c04f80bb0eee 0x2540e28abd084e) (w 0x131418b417b80fa 0x63c1fe88a90632 0x68c0b4852d02f6 0x71403e809f0176)) (q (w 0x42c04a85110242 0x1ddc47985170d1e 0xc641a083168177 0x7942f98083098a) (w 0x42e09081c515ee 0x62408581670e11 0x1ddc05d8355128a 0x145c3478095038a))) (q (q (w 0x5e40cc40bb91e6 0x22740d585d102d2 0x1ddc5ac80bb01ee 0x27c03e811d038a) (w 0x16e404a8b428217 0x3dc442821f0682 0x1f40e288f30176 0x2d643bb810b128a)) (q (w 0x23c1a089448217 0x3dc384808901ea 0x42c5ac80bb1286 0x1a3a05dc1c50eee) (w 0x1d6a07bc4f509da 0x4d207bc0f70176 0xb3a085c19f085a 0x2aac3ce8a1f0132))))) (q (q (q (q (w 0x2a740f083430756 0x26601486ed072a 0x2c2c01083c10ea9 0x1c4c14586f711a6) (w 0x185c379891d048e 0xa403987070516 0x166c0c0411d8dea 0x842a5848505ce)) (q (w 0x2e8450486050c12 0x191c4698b370756 0x5e630b86f30dee 0x2b2c020c041162d) (w 0x9642be870f0a7e 0x114032807105ce 0x28240a081470042 0x6cc0eb81d50dee))) (q (q (w 0x47437681790e26 0xa2c37a86170de6 0x293c37a828b166e 0x6cc42e40458dea) (w 0xe8425e80ff023b 0x100c37a840f013a 0x4dc26680450812 0x1bd20bcc61d0a36)) (q (w 0x1cc04c417b8c2e 0xea204cc17b0de6 0xfbc024870906e6 0x84523842503ba) (w 0xb3c5ed84ab057a 0x1d7c2a2828501ba 0x1cc0b1877d1192 0x100c20781791672)))) (q (q (q (w 0xb2450f80450812 0x1bcc1d58a9d0dda 0x1bd41ca809902f6 0x185c1cd86f28043) (w 0x1c4c37b864709e6 0x2d4204cc6f50042 0x2ce42618aeb131a 0xe8401087130132)) (q (w 0x100c37a840f013a 0x1f82010c0450812 0x1bd420780210c22 0x8602284090806) (w 0x792022c4350845 0x71457b4099838a 0x4a60948972813b 0x7fa008c01100a5))) (q (q (w 0xd9c4b3405396ce 0x1761cc805c82c7 0x10aa0bcc59111c9 0x2ac06b417b853a) (w 0x9e073802681af 0xa2073c0e90751 0x62631381818672 0xa20c7c5850051)) (q (w 0xb8c014419185c2 0x66e0f880288333 0xa20cfc5790051 0xcc401441d58afa) (w 0x776173802883af 0xa20f2c2dd0051 0x22401441f185b6 0x21e04380288113))))))) (q (q (q (q (q (q (w 0xa2042c0850051 0x7d4014407f80fe 0x7fe197802883eb 0xa210dc3090051) (w 0x89c014421f8442 0x89611280288443 0xa20f9c1f30051 0x93401442278492)) (q (w 0x88e1118028848f 0xa2124c2570051 0x964014424d84aa 0x95611882ea8053) (w 0x232045c2310115 0x8c4185408d8462 0x8c6118831684af 0xe441c7827f14c1))) (q (q (w 0x1bd4010824a84b3 0x9ce51786ac8043 0x463b280110e51 0x27a2142c3f31089) (w 0x23c0ee82898392 0x8940ea80288517 0x82146c1dd0053 0xcc123829d94d2)) (q (w 0x7fc043829c8067 0xa760ff8c06848f 0x30a159c3c30081 0x2460488191010a) (w 0x14ac29485031499 0x6640f282648593 0xb3e169824083cb 0xeac555828f0f39)))) (q (q (q (w 0x5bc00f809503c2 0xd6c525818b086e 0x241427084e506ae 0x84555879d143e) (w 0x194041807d059e 0xda4261881d067e 0x71406e81e10756 0x210a041c13714be)) (q (w 0x5be4238791164e 0x8c40b785db169d 0x7142f981bf02aa 0x20cc2cd886f0e62) (w 0x24142708357108e 0x2074555879d1806 0x297c06e81e10756 0x20c437873082df))) (q (q (w 0x130c40e83ab02de 0xc0f6408386d2 0x197c32d81110d16 0xc1436f835906b6) (w 0x100418a82150606 0x2b0a0c5c2ef0626 0x14405f41bf83e2 0x5b401040518186)) (q (w 0x2fe114822b04ca 0x12220b6c0ef0041 0x1d740b6421586b6 0x8a6093815d02b2) (w 0x12c351422b937e 0x229c0a182f31322 0x25c403c81e10326 0x12402681428327))))) (q (q (q (q (w 0x136094837e8093 0x206a147c2250539 0x80455342db940e 0x16f42b3831f09f2) (w 0x12e422a81aa85bb 0x22ac50b893a8357 0x190c0c7818885c3 0x91e11282468313)) (q (w 0xb8e2de85871275 0x225a173c183103d 0x15c2015c02d0056 0x2bf2016c225033e) (w 0x14fc58b87930aca 0x78438c878485d7 0x75410f83e085eb 0x6c00f8020843f))) (q (q (w 0x13bc2748015802a 0xbe628787f8803f 0x1f442cd8959182d 0x52639e86170292) (w 0x1fb2108c2110ea5 0x212430684930676 0x24c0c882948613 0x21c010430b83e6)) (q (w 0x84c39e43138102 0xc92109c7cf0fb2 0x4ce10d82230266 0xffa18bc60b0a0d) (w 0x126402a431d946e 0x1ec2b2804080ab 0x1060c5853f0756 0xc7e20082ef159a)))) (q (q (q (w 0x38e07184990045 0xfba197c27f0dc1 0x127c012848f03d6 0x3ac01588970942) (w 0x2f2012c30d0012 0x1c7a075c08f010a 0x28c403040f781ee 0xcc6268840680c3)) (q (w 0x224189814f0099 0xce601e8834809b 0x30404a80a304d1 0x29c00a40a380a2) (w 0xac44c89a284d3 0x240768140867b 0x16d418540ed861a 0xa5421384868617))) (q (q (w 0xa5604980c3089e 0x2e84250848f03d5 0xcf4237876a83d7 0xc4a19ec30d0012) (w 0xe4208bc15f022e 0x1b2c60981f7016a 0xc34004846507fe 0x64406140b58366)) (q (w 0x2d21a0c1bb0126 0x4bc42b40b588da 0xd0e1ec822100fe 0xda61c88a41071d) (w 0x2b021bfc20d13ed 0x12643f34395838a 0x47439e43998602 0x2c8a08ec0ff0262)))))) (q (q (q (q (q (w 0xe864c78b610202 0xfca162c9f90589 0x1e422f83ed0882 0xf0603583968753) (w 0xbbc56680611625 0x1d452940618366 0x1fc04286f680eb 0x235c1ac806087c3)) (q (w 0x82030c1b314b6 0x4e00e80130032 0x254a00cc9f912c1 0xda200ec079020e) (w 0xb2c080865d03ee 0x6cc00e8969150a 0x682083c2ef0676 0x1db20fbc90713e2))) (q (q (w 0x1b740fb884511e6 0xf5425f41f7867e 0x14ac36e81a686d3 0x6820d3c90708de) (w 0x69a1eacbbd0842 0x5ec49541a7867e 0x28c4432838f0722 0x1b2c29580e307fb)) (q (w 0x10dc51086bd07fe 0x302201c831106e 0xd0405389d70ce6 0x100c22d8b8f0112) (w 0x13e43b681b90242 0x173401044038026 0x145c4a180d7014e 0x116c5c7876d038a)))) (q (q (q (w 0x100c293852909c2 0x2e841d680b08807 0x38c5dd889711ae 0x3fc11e44078a56) (w 0x1f641e98b510eda 0x69c3a78403051e 0x69e0fb8015067e 0x2f1c13881ed12ad)) (q (w 0x1a4c0138069065e 0xb240a3848b155e 0x24dc23780e913e2 0x1b7425189070a06) (w 0x2c44ab41f7834e 0x2abc138868d178e 0x2c603480270a06 0x117409fc3e5027d))) (q (q (w 0x1a4058823d8a52 0x9e0a3848b004e 0x7dc3fb832b0d7a 0x69c36e81370946) (w 0x241c36e81a0834f 0x7de19f81a7082a 0x1f62201c83707f9 0x2eec24b8407051e)) (q (w 0x14ac07184031062 0xffc556874f0946 0x1b143468a210a06 0x105441b833f155e) (w 0x1e0c44d87d88807 0x25406183410582 0x100c22d8b8f0112 0x1d3c27c876d0372))))) (q (q (q (q (w 0x5a43b642c18026 0x6441358265031a 0x714061884503e2 0x2e3c2708089012a) (w 0xb04294852708b6 0x4c0d381f70e9e 0x24dc0d089068187 0x71636e81a7082a)) (q (w 0x7143fb832b004d 0x128c06181370dba 0x9ca013c1a7082a 0xe4416385070c0e) (w 0xd6436f83ad0756 0x28c414d8bbb10ca 0x28841ff80e307fa 0x1b14061c52b0d7a))) (q (q (w 0x128c5578aad0d1a 0x140c35e833f0bb6 0x1644396822c834f 0x69e0d381c58b2a) (w 0x244c51881ed0cb1 0x7fc093815483ef 0x264c5c980f6845b 0x1d6c3ee871f0242)) (q (w 0xdcc08542739112 0x222411682728217 0x1c5c094871e84e7 0x42c13980890626) (w 0x13e425181f701ba 0x4346847108b6 0x140c35e8aaf0866 0x71419f81a70a3a)))) (q (q (q (w 0x2f640488020834f 0x6ec021873d0f06 0x147438a84330216 0x128c061845b08e2) (w 0x2ab439a850309f2 0x1d2c55786c50d1a 0x133400986bd067e 0x176c28d861d034e)) (q (w 0x290c1c840c3804e 0x69e3658a9f10ca 0x182c1e883cb0ac1 0x126413e83010c0e) (w 0xd6c5188393039a 0x1c2c1ff8527034e 0x2884294845d0d96 0x30c53e81a78d7a))) (q (q (w 0x9e19f80270bb6 0x30e32b80c70a0d 0xaba0e2c2690181 0x2c43b4810f0d12) (w 0x13e425c848b077e 0x3fc35e873f0946 0x3a40a3807110ba 0x2c453e823c8163)) (q (w 0x1af40a3807100d2 0x1b540e240b181d2 0x133405841c58376 0x146c30e8027026e) (w 0x2240ee81c4804f 0x71423e80148163 0x18ba0e2c1dd0daa 0x7361ab838911ee)))))))) (q (q (q (q (q (q (w 0x15411288770605 0x159c19b876703ef 0x1d6c0e681ff024e 0x138419f876d0ee2) (w 0x1c7a11ec51f0a46 0x2dd205dc7dd0176 0x1b2c0e6831d0472 0x9a6111829c8473)) (q (w 0x22404e816d0459 0x7dc395409d83fe 0x1cbc0e68567066e 0xcfc0d68269013a) (w 0x2ec0ff81210a46 0x146c30e864f047a 0x6d4270851f14fa 0x2741a1883482db))) (q (q (w 0x5b442287330ace 0x8f409080bb03fe 0x29f427081b5035a 0x146c30e864f0a3e) (w 0xa9c12288d682db 0x12c31f8401063e 0x2c3c0e788db06e6 0x2720fbca7905de)) (q (w 0x1c5c3ad812704d2 0x9160ff8322847b 0x894111809d0e55 0x8b41f4824c8447) (w 0x25441118a690626 0x231431f81e504f6 0x9141b5837b12ea 0x8f409080bb03fe)))) (q (q (q (w 0x29f453c81f702da 0x138428f84e309ca 0x6d419f81ad0946 0x374205416d8026) (w 0x224093822d013a 0x5fa04ec7170eb6 0x2ec04480a70ce6 0x5fe3ee871f01ee)) (q (w 0x3d409a80430041 0x5fa111c0dd01de 0x4843ee80f70a2e 0x8b4026815882ff) (w 0x484111817f03fe 0x146c251810b013a 0x43a026c1b5035a 0x2762ca85910e5a))) (q (q (w 0x2740b68bdb0099 0x2bec11c404d8946 0x73419b80550606 0x146c30e874f0c9e) (w 0x148c2708753067e 0x147c53c84e509c6 0x841df899880ab 0x19403f808507da)) (q (w 0x7dc39e8055038a 0x2740d685230a3e 0x1d4c47980450946 0x15628d804d0552) (w 0x9bc1a089df1565 0x1e0c25c83e104da 0x11bc29284f917b2 0x146c30e874f0c9e))))) (q (q (q (q (w 0xe8c60a416d8026 0x8941f5848307b6 0x2b941df8bd5002a 0x214010899908a2) (w 0x5b40e2806500fe 0x2f6c085873d023a 0x1143a988f300aa 0x27402682a9099a)) (q (w 0x6b428d84a30c3a 0x18fa026c013004e 0x195202ac379054e 0x100433784a10056) (w 0xbbc19f842d0572 0x6cc013411d8a5e 0x151c5dd4027809a 0x183c18286c70da2))) (q (q (w 0x344063869d0d3e 0x21ac2de833d0432 0x1365cc82ef0c56 0x31e31c83d70c7d) (w 0x21142de846f0509 0x5b60138617106a 0xd8c410864f05e9 0x20aa0bfc51b0c3a)) (q (w 0x209a0e6c8351806 0x7340bf88311806 0xbea0b6c02702da 0x10cc2dd806b05a6) (w 0x10c427e8aaf173a 0x150c2aa8bdb0a4a 0x38c07c417f88de 0x5fc52684e309ca)))) (q (q (q (w 0x150c1428c550b86 0x9c4e4861708de 0x3e60b684a3021e 0x3e40e6c6171089) (w 0x180c1f88a4c81f3 0x297c47c8aab01c6 0x1f4449681f783c2 0x8e600988b08447)) (q (w 0x13f431b82151429 0x8e427084310a4a 0xfcc3b2859b0b86 0x187432782f518aa) (w 0x11bc2aa851b0946 0x49c5b08746847b 0x193c11e82f501fe 0x11bc111851b0c3a))) (q (q (w 0x3e44e484a3021e 0x7da0b6c02702da 0x11bc0b6882b13ea 0x128c08780271392) (w 0xa1c117416d81f2 0x29c42a88a1f0f3a 0x209c0f083ab1556 0x3e401389c902da)) (q (w 0x5b6071870481f3 0x2c1c21f82a50ce9 0xbfc1ac835b07da 0x11c44ca86bd016e) (w 0x26142cb8a7f00ee 0x5203bc1b505a2 0x68c28b817d1716 0xd9c1be80a50f06)))))) (q (q (q (w 0x23cc0dd813104d6 0x145c4d340b78026 0x4c423e80a70246 0x2a5a091c0130376) (w 0x11f405381a50ce6 0x2ec09080f70a2e 0x1d6c44487dd0e3e 0x2724251810f00ee)) (q (w 0x1cf205dc0f9004e 0x2ee01380bb032e 0x140c28f83651499 0x25440b68a4c81ef) (w 0x5b627284e30b8e 0xe1430383990a31 0x5b431f8639018e 0x3dc0d38a790a46))) (q (q (w 0x4d41c4837e82db 0xf2c1cb417d91c6 0x55403283ef07da 0x14bc295817d01ba) (w 0x14841b283fe82fb 0xfb20d1c4fd08ce 0x33a0fbc3e70782 0x68c0be81f7077e)) (w 0x2f6c29784f909fa 0x2fb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,991319),(4,1491011),(5,100616455241791),(6,828762948294140054),(7,12281348129),(8,125354191388688),(9,163),(10,14631420108),(11,3911169164118421995545),(12,119988322814696794364256260),(13,119860593524871),(14,238717171281428505),(15,139103322218702),(16,9798992004),(17,15089796977652427563026),(18,508965035700559877),(19,968340446848131112),(20,72846303851798961427906600),(21,37936842579973),(22,1040457421293019176),(23,66498889919009148279898245),(24,16913473761),(25,64986515060305552884154408),(26,8707908163810150654085),(27,66498447197157976790220944),(28,8707750515283405938852),(29,62126098161681),(30,139103657795686),(31,15302434981),(32,144296839129364386403935095441061000151046),(34,123155504037921),(36,39034340671495),(38,1260124147566169272213209452841357175012122630),(39,9335137992516650082390),(40,7674638256168252833927),(41,1013431426019287174),(42,51680737927215),(43,972895727079465095),(44,16911859736),(45,139103322161207),(46,30830781591473527273463814),(47,1787965339506745350),(48,262474421747321313095049224212),(51,123615875086331373792002073),(55,262463237560063796651795562502),(57,87),(58,2271793298505211346592743012057097),(59,3911146629077720702993),(61,6778429445),(63,79723788034088),(64,84121834545192),(65,614083849356506884024209678377),(66,79723788017704),(67,84121834528808),(68,84122371432488),(69,648593671881523241),(70,684622468900487209),(72,7674624745369370665000),(75,136904298946775),(76,972861642219069573),(77,32989308706842),(78,876630),(81,594277112988789785409853915271),(86,53329065615380),(87,8523143421719732584496),(88,72845824349033689076867112),(89,55528894341140),(90,262472608100405028113160019985),(91,76473450389646659319750801),(92,72544072545535533589348484),(93,7932919673354252107829),(95,69822218365786768536723588),(97,65968862002038673569294988111352217604),(99,495447639614300180),(101,30238247649287),(103,999917328065306777),(106,1040450275608043655),(107,4868347824397788202099940894433415),(108,2064598),(109,32040334546334672830668825),(113,15089855531044653408277),(115,3173119234095066554374),(117,7674566190327676313640),(118,14646962521644095184916),(120,37936372719621),(121,10000425012),(123,32040113316031069103235113),(124,8855405495827432914997),(125,10000310324),(126,684629066775560245),(129,1080991469421314214),(131,32040113185405788316049433),(132,4058562949632722518030),(133,32039928808049688285978648),(134,30240126918663),(135,7181353014),(139,534845713462660811749040750632),(140,824242854582845526),(141,136903627317395),(142,3394588253219063242776),(145,8892299031259624235153),(148,100615985463443),(149,62127977652292),(150,999917328065290387),(153,968374534258720808),(154,477432143270805510),(157,2040039),(158,67103020796429785594249361),(159,262467771954382174585492652036),(164,77380587498729547994939445),(165,67073900716079),(168,8523409190181364228249),(169,16980295838),(177,9335137965575863828625),(182,277330609134611148730276421673),(183,5030592243828622236030473188319273),(184,9445872500154771898583),(185,990912328974688415),(187,2039904),(188,277332120254960645426268094510),(189,6912614447),(190,2397547914981399431633191841359295135183446057),(191,38386103329895171054422971335271948329),(192,136901614051368),(193,139103255052384),(194,125358687854692),(195,3959857177),(196,9335174030109896286248),(197,17614360279953313487870871882313302040),(199,136905372803112),(200,97318390079528),(201,2150185501824281222470252531752980),(202,76473450434696949580152977),(203,53329871052825),(204,132503030833192),(205,95118829854760),(206,16913473632),(207,128108608659496),(208,279806488991811963850456473632),(209,262472608284872481496115879977),(211,33853834095854088647778336),(212,1139543211977056444),(213,569519521424225356599547650198),(223,62870599701049876713406504),(226,72845824132860906426138664),(229,2040022),(230,16108003440),(231,387339808080691224),(232,2072663),(233,262474118076930293647676858374),(234,132506789404712),(235,136901614297128),(238,132503030603816),(241,34156065550747850336804889),(242,1085469776657268776),(244,55010294234061177723723801),(245,34156065568764997759680532),(246,10773348923201055662084),(247,1080991469421306022),(248,97318524297256),(249,125905692565544),(250,90718635196456),(251,32039854994051796690083858),(252,2040033),(253,1080987620056703088),(254,1294388),(255,101717107744808),(257,30831335079354787510427673),(263,10201260056),(264,1135032460623913001),(265,1080987068086288438),(266,62126568153133),(267,10846928735012546469894),(268,10847144907794660253702),(269,101717106917416),(270,7382474811),(271,132506654728232),(272,127004801294376),(274,127005875298344),(275,101716033871912),(276,65289927187904618030112900),(277,65289927187904618030112918),(278,64986515033277358788378664),(280,1116994424627699753),(283,2069053387529632863505359615238148),(284,633901773380108981307043995798),(289,55529297059881),(290,855784544783220776),(291,69823399006939383589814312),(292,8560118009300832780328),(293,2072628),(295,1026874047126118425),(296,963870935840120918),(297,8892375605649576943782),(298,1080961229026328617),(299,1116994422614433833),(300,32038969469258818404950038),(301,29140346839060),(302,7674561691126296838279),(303,15369175064),(304,1819516378978623520),(305,999917328064241717),(306,102266259734690),(307,62128916979729),(308,968374535467360296),(309,139100905914530),(312,262473816583480265874381783044),(314,304565289740626086699383488578),(315,56631627497549),(316,139104328851662),(320,1026944425064693846),(324,8892344050210917417096),(325,8892344033167883149352),(326,72846303851792363083071528),(327,1040449723704746024),(328,117659958976566),(329,633901773527669423098173849748),(330,4868332958840008307124918316834952),(332,1013430877136019643),(335,51682348613679),(336,30239925592079),(339,61026586763311),(341,55531981414425),(342,34156065361584019321593860),(344,8486398587000874860689),(345,32040334703969453666779140),(346,4868352778874006371916325094481926),(347,12913274847133786882126),(349,68010194893611054184792209),(350,2271899776159111915326893128589349),(351,5132046386646391644936225917403281),(354,18777495539305540421248368576271933444),(356,15053020599039178588192),(358,1639370194458222636),(359,62125158727688),(362,1031390842704961553),(365,8855446014477700767776),(366,65289927187904617358696551),(367,549700390098369373137462763655),(368,7969961796233367183422),(369,6789226060327880024134),(371,15034138720),(372,62129319837743),(373,33853723433401846547906626),(374,508963385963290661),(376,1876020),(378,1153060599606190121),(379,101166680678452),(380,77380144799410672119767247),(382,55530639360008),(388,17614360265098335838291605338993270809),(389,9335083928977404993576),(391,1116994424628510773),(393,84122438541352),(395,88255274626568174516207620),(396,16980090932),(397,12913153249393488019533),(398,279806488733480985624857493553),(400,139102583390224),(403,118208171499572),(404,1008889885857587221),(406,25994524856640257776566276),(407,62127776178221),(408,53882311630898),(410,138548666081301),(412,15436882022),(413,238718270792998917),(415,548888),(416,7674624744819614875688),(417,8523364123394603802664),(418,33539064520726),(420,8892375604548789969060),(421,65289927016740892275294232),(422,9445818456959444689055),(423,9335079445721494503510),(424,55531511652393),(425,67102098387169056237207694),(426,923326994321678470),(430,9482765964655509372982),(431,6789090952340602355733),(432,255044061170305523542269575212),(433,62129319977001),(436,999917328668999815),(438,8188207151),(440,1008924526313136161),(443,62129789739025),(447,56628070391815),(448,279256165937225769),(449,1139536064882180192),(453,32039596744137261315047428),(458,8117490733720175542417),(459,3911115110478472429574),(461,9445872497398072647705),(462,213861857525859),(463,508967234589573165),(464,17613609726801645568918305894083796996),(467,901179),(468,62127708905497),(471,262464748901864310168371920935),(472,3959857172),(473,9445872500146851717145),(474,3556974609),(475,14647012049694654365714),(476,15302492357),(477,1135044007710490648),(478,7584071727),(484,7181492262),(486,8560329690577946525758),(487,139103254118496),(488,13503566162689428013134),(490,2292184664061394857597586305884192),(493,6752283041383941660822),(494,8117414157132810461236),(495,270246217769164845),(496,1080944184649654312),(504,67076719501380),(505,62129789599785),(507,77380587521266241387331744),(508,191321466445903),(509,56628540252201),(511,15053020595190753755202),(512,387343656505745429),(514,1013422626704662661),(518,262474118076966323544475885574),(521,6174179347),(527,9150598490336890331256),(532,4161118240),(534,34088551882759),(535,56630687965263),(537,119989798720869623115718662),(541,32039928785531688605392916),(546,1842008533156143110),(547,101167351906367),(548,6778798116),(554,15436669071),(572,76473450434700800018735264),(581,25994340362177373765050388),(597,6510313489),(598,53330475089945),(602,122105418752059091603234853),(642,32040076400018877038739476),(643,88255274419400942389723140),(663,6174449683),(672,76473450434699700238286993),(678,8412201745201760739369),(690,56631426146372),(691,6789226060327880024158),(710,1044962121572868231),(722,1639371844329504812),(726,9335137996365679403184),(731,262472306053440095837630251028),(746,139103657705574),(757,86871082541081),(762,11878760503),(793,4169396558455630217264),(800,495452590168391742),(810,1769950938648330244),(811,1787965337157812228),(814,1823994134176776196),(815,3318039),(821,7584202769),(825,67102098400679855119319182),(826,262470492037476332793191841836),(827,3350807),(828,216060074876946),(830,3318043),(831,3350811),(835,3318049),(838,3252517),(844,3252519),(848,1769972931565568044),(850,1783483730447679532),(852,1819512527466643500),(853,1842030525603495980),(858,14499618272979467206722),(859,32040076413534073967444034),(860,3910984495093021786156),(862,6510190624),(864,7231862348606625349765),(867,3318087),(869,14942340130748496445506),(871,14610298737421724516418),(872,224307217989731),(875,2271892347914856037619194541916176),(877,3318097),(878,16107004001),(879,1819512527668027438),(881,3318109),(885,3318111),(894,2990429),(898,29140078370836),(912,11207630898),(918,8188182583),(927,548917),(948,7181492294),(959,1819512527466668073),(961,67103315912816914985115793),(966,37387422310425),(967,68010268423846432108322958),(974,454900949786730537),(986,2150098844208105591415719610859524),(996,8302025743848535490655),(997,2150098844208105591415721020260358),(1008,1117012568181407864),(1018,62128917037073),(1022,1116972980930379896),(1029,1837520330114523198),(1047,139104864895076),(1052,139100435292214),(1056,6308716599),(1066,6308913214),(1067,59847953106111429574983815),(1068,32988906012697),(1069,32989040255001),(1070,29139205824534),(1072,67077793439806),(1075,8302007728900203028615),(1077,7382458423),(1079,53330877685777),(1081,84122774044758),(1086,3911142140323983638597),(1087,262472306053458114634320543810),(1088,30240126869509),(1092,10805780496),(1099,30240126828564),(1101,3691380768),(1102,8191070525740457050254),(1104,2039860),(1109,62129319952446),(1110,136350247624824),(1113,2292187139941215097370564656316460),(1117,10805780576),(1118,1013430327178879126),(1120,1013428126947205273),(1121,53199193144132843315757192),(1124,37387422310420),(1128,118207768879236),(1130,4026982432),(1131,32989040254996),(1132,3691397158),(1133,3691421734),(1135,7969822190145161461893),(1136,8560329635047307460663),(1137,50581561843732),(1141,1080947483116642342),(1143,1008890439170834528),(1145,139102919516319),(1146,34088551882790),(1150,968374535400382488),(1155,62128917299232),(1156,16711352344),(1157,62128917282841),(1159,986407080079646870),(1160,43985163067417),(1161,6778748948),(1163,1026920776773058580),(1164,6778568712),(1166,55528894308377),(1167,783720904035393691),(1170,38487470710809),(1172,4501510013224797978668),(1173,1842030525804879918),(1174,125356539945014),(1175,1085494519158989007),(1176,8117414171977224282252),(1179,7584096323),(1181,62129319755838),(1182,508962286787174438),(1186,76472675441733133778714769),(1189,16912752793),(1192,33551491928950896100589612),(1193,22542136057876),(1195,29139474259987),(1197,30238717452295),(1202,279806488954918483400961171522),(1208,454892702174330905),(1210,860288145685758111),(1211,88859848225856477404135430),(1212,10133889077),(1217,16106971203),(1223,26391030841369),(1229,60480052568102),(1231,968378385771577503),(1232,7047444454062500708488),(1236,67),(1237,62129655570480),(1240,77379554463065167451390111),(1246,262463237855265752722788368388),(1251,30240126918697),(1252,548905),(1260,8117490718327079862417),(1263,9445872489157440684194),(1264,131951059410985),(1265,17593863929873),(1270,139104327958628),(1273,1080947483116970008),(1274,16913301573),(1275,26391030841351),(1278,6510305342),(1279,123314603042287727034376258),(1280,499953440211329074),(1281,1040432681274695830),(1283,62126433837088),(1284,1677885457),(1287,25994340335139282386731012),(1288,9150553421901131186296),(1292,508967235126427693),(1293,34088551653395),(1295,6510305348),(1296,6510305312),(1299,26391030824985),(1301,9150589481488032718968),(1304,29140078297108),(1305,3691388975),(1306,1823994134646661126),(1308,55530706247705),(1309,1000287592003346619396503273478),(1310,7584178256),(1315,6778658893),(1317,33853944744784538091667500),(1318,15053020599040051101762),(1322,56631627014151),(1324,62127776047141),(1325,247727118711201797),(1327,55528894308372),(1330,56631425687559),(1331,22542136057861),(1332,968375087236694163),(1333,3025504733163744821267),(1334,56631426277455),(1338,61028264697864),(1339,67076719501344),(1340,770107),(1341,1139543211977195665),(1343,2751758353),(1344,53330877554705),(1345,62128917241881),(1348,454889953395154949),(1350,62128782958640),(1351,8855477600157494001830),(1359,262471701406026817888745537580),(1360,6174761028),(1361,1139547059999326328),(1366,14942340134597927993410),(1367,14610298741271156064322),(1368,101167351906343),(1370,980480549862111492157183737897),(1371,14462706768234515324934),(1372,122060220317767),(1382,56628540227631),(1384,144296838723706290810476723457673614475268),(1385,8255217684),(1387,454896551404675113),(1392,7584186385),(1395,123709487833241),(1400,3154452512),(1407,6913040420),(1408,62126970576913),(1410,454892702577008665),(1411,6376087572),(1414,110016271317446433922424869),(1416,13503521121195059208270),(1419,7248601189),(1421,463918594938707993),(1423,1035949974583173326),(1424,4026925103),(1430,1117016417613045880),(1437,454893802491289620),(1439,999917878961578119),(1441,1035947775090065607),(1442,62128917176382),(1443,43985028718597),(1444,7969714099905612644361),(1448,3691421718),(1450,968374535534575763),(1451,4026982448),(1452,139102583701558),(1454,69521204589642911155667092),(1455,9445746397714998403232),(1456,29139809804310),(1457,1153060607592603709),(1461,77379554463065167250063519),(1463,2150173131189928875084352686768172),(1464,67626743439365),(1469,33539064520742),(1470,21442624430087),(1472,16979525732),(1473,62129185767501),(1474,62129185644621),(1484,62127776063527),(1488,6778667028),(1491,60477300727830),(1492,45085144285189),(1497,1116976830227726456),(1500,262463237744553761983627837444),(1501,12027736550504988786756),(1506,6936818032816711434380),(1507,1787965337627672585),(1510,262460819745340580137078677510),(1511,62129789739056),(1514,1139532215585275928),(1517,6510313551),(1536,454892702644117512),(1537,56631627259945),(1538,1842008535169499161),(1541,463904850171043881),(1545,15089733920108537126920),(1546,8892321549808993599661),(1550,29138736037896),(1554,6912958551),(1559,7896134314484615553175),(1578,62129655382057),(1579,62126568210473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2691754 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b3c3bf837f0865 0x10cc33d42238d96 0x136c1c3816106fe 0x88c247862913fa) (w 0x69c53c852508ce 0x5b42978bdb02fa 0xd520b0c0771112 0x254241839504ba)) (q (w 0xe5c08980d282fb 0x19d4151860713ee 0x31c1e88b111776 0x1dfc36181650e0a) (w 0x19fc33b80e30e16 0x138c52686cb0d6a 0x69c2918a7909ca 0x29aa069c10f01ee))) (q (q (w 0x19f432b811302ca 0xeb424b806b0cbe 0xf9c1f686a90d4a 0x1c1406384410b96) (w 0x17c55a4113821e 0xf143038375070a 0x38c1f383f11016 0x148c06981130932)) (q (w 0x139407b81a714f2 0x7da069c10f09c6 0x13e427e81a31572 0x76c54f40e3824e) (w 0x27dc03582050482 0x1b2c367877f0866 0x76c120411394f2 0x287c494838707ca)))) (q (q (q (w 0x119c089862913fa 0x2f6c07181a70a4a 0x27240b080d30a5e 0x176c251810f004e) (w 0x2ec093813701f2 0x38e2ed816c8177 0x43c071819701a5 0x185c3a340d38bb6)) (q (w 0x65c089c75301c7 0x272405d80d306a2 0x2ee07c84a3004e 0x48c05b817d0029) (w 0x5205bc01311e6 0x23cc09180b709ea 0x202c29183ec816f 0x8d4119892b0722))) (q (q (w 0x236c07b81cf0702 0x128c36e89c706e6 0x34e0cb84e51392 0x69c0bc852314e9) (w 0x73c0b6863f046a 0x2741b988db01ee 0x65c06985db138e 0x2ec01389c90946)) (q (w 0x42a069c4e509c6 0x128c0cb809d17b6 0x2ee05d802701a6 0xdcc1c0842d1379) (w 0x3de04e80d3938e 0x3e60eb81ff0ea1 0x345e7827b1165 0x111c1d88b45063a))))) (q (q (q (q (w 0x18443fd876f0262 0x128c186810f01d2 0xe342e2892a8217 0x2d14526831d0c7e) (w 0x58628f84e509c6 0x2eca0b2c12711f9 0xa4c51587e106d2 0xdec135861713be)) (q (w 0x23cc0dc824506fa 0x1d443b7864f02db 0x138408581650c22 0x4c27284e30a36) (w 0x2d1436582608217 0x3e43fd81e282f3 0x43c272810b03ae 0xd8207cc30d0946))) (q (q (w 0x6cc1d8838f06b6 0x3e430888428217 0x4c093816c81f3 0x6e4090815c82db) (w 0x46c189875b02fb 0x65e39e84c50302 0x5e627284e302f1 0x5e428f884102c1)) (q (w 0x5e60cb87da82c3 0x13940f4800902c2 0x46c189817c82c3 0x5841b98178832f) (w 0x3e427286dd03d2 0x5e66028a4c82c3 0x3a40d9810b0a06 0x42e1b984e509c6)))) (q (q (q (w 0x46c189817d0ed9 0x42c3a784c50302 0x1f64421813b1062 0x3e40048161106e) (w 0x42e0dd81c481f3 0xedc352416180ca 0xa7a0d3c35b0366 0x69c0bc81e98a06)) (q (w 0x3a41d882ef10b2 0x6cc1b9885d0202 0x7a61b981e8834f 0x18443fd883b034d) (w 0x19d422e82c8834f 0x235c1ad83b11256 0x1cc4163839083ef 0x31418981c5040b))) (q (q (w 0x1dbc3a881b90222 0x314479876e818b 0xc541b984a3021a 0x293433b837305de) (w 0x1fec41d81f703d2 0x138c27280f90c22 0xbfc0e740c5834e 0x69c25180c511aa)) (q (w 0x22447981c4818b 0x6b40da87310ede 0x69c3a880c5021b 0x18443ed80f90c22) (w 0x51c0b08730818b 0x4463b788f31412 0x58607c861101d2 0x69e093836b0489)))))) (q (q (q (q (q (w 0x1dbc0d380b70409 0x20ec495838e836b 0x140c2e3863e838b 0x29340da81c4839f) (w 0x69c1478833039e 0x18443fd883b018a 0x18440b0875101f2 0x6cc0868750818b)) (q (w 0x3e430880c5021b 0x11c40588730818b 0x4843b740b188b6 0x586062884681f3) (w 0xeec3a984c5032d 0x1ffc3b881e3032f 0x5842728845107e 0xe42a941a7818a))) (q (q (w 0xe60cc85ab03e6 0x20aa0dac1d7088d 0x292c0068039162e 0xe3c0e7835706b6) (w 0x1f740eb8131036a 0x20d43ff818f0bb6 0x5e201cc1b30276 0x1dc401c8373039e)) (q (w 0x1ffc0d984e309ca 0xe609d8835107e 0x69c01c81970ee1 0x2e0201cc0c502c2) (w 0x31601c8847123a 0x784167806502dd 0x2dc11841618a36 0x20c43781590e62)))) (q (q (q (w 0x4840dc80dd0946 0x1264423876f1702 0x20e06287510072 0x211c01c8a5f1701) (w 0x5845c040838106 0xe40628751108e 0x8aa041c0831086 0x20d2062c4c50666)) (q (w 0x586041813b0c22 0x312037cb7d00dd 0x5be0dc80c5824e 0x18443a983350159) (w 0x1f744a580c482f3 0x5840bc861107f6 0x139a01cc0390106 0x25e417040838662))) (q (q (w 0xd9c185416186e6 0x1f3c45d80c482f3 0x120400a418f87f6 0xe40bb419788f6) (w 0xd3423c8014834f 0x6d63238511037a 0x7163a8891d105d 0xed43988b2d14f5)) (q (w 0x69c0e241cf8ea2 0xac409683e083af 0x4c3c181910682 0x28443c78020825b) (w 0x29c06b80eb81d6 0x24413240d78392 0x6340b3816901fa 0x2540df826b128a))))) (q (q (q (q (w 0x23cc20f80d7002a 0x1dbc048c0130392 0x1d441da8731165a 0x20740eb84e1039e) (w 0x3aa06bc1a70072 0x992075c1bd0a22 0x59c0b483e10682 0x9ac00a8095031a)) (q (w 0x107c07580a5014e 0x4c47981bd0686 0x3ae1da8730814b 0x35c3b780a5814a) (w 0x207427081cf03ae 0x35e0d387510072 0x211a01ac0350119 0x1dba046c1a701ae))) (q (q (w 0xe440e808d15ce 0x6c44f14039834e 0x35e0f888c2811b 0x142207ec3ad168d) (w 0x3545d941698786 0xa845cc810881ab 0x247c01b410986f2 0xe448540378026)) (q (w 0x69e3a8881d1086 0x211c07481b30221 0x4463a881a7103a 0x149c295845d0345) (w 0x6cc3fd883b0072 0x446088881d0ea2 0x48e091890f0029 0x9aa0d1c01304c9)))) (q (q (q (w 0x4c4ba41a78026 0x6f600983da8363 0x25120dfc01313bd 0x4c15f41d78026) (w 0x7a6009878283c7 0x7920f8c01306a9 0x4c05f41e58026 0x2fe28881e88027)) (q (w 0x1444052809101d5 0x1dbc08884f30ea2 0x73c0884091908e 0x211c0e28091108e) (w 0x12fc22a889c8123 0x1ff2052c12102ce 0x304047844b10ae 0xd4c33981671342))) (q (q (w 0x145c053813d034a 0x6fa053c1210372 0x25406b81a71262 0x2240538aa30fc2) (w 0x211c100873111e6 0x1f6c1b988db0fea 0x8b2053c0910372 0xda40528bb30626)) (q (w 0x5b40df8aa31456 0x484122837d06f6 0x29c42380910372 0xd8c327881d1086) (w 0x207442188330ede 0x5640778312814b 0x2c429540a782ba 0x24401c810d11e6))))))) (q (q (q (q (q (q (w 0x2dc3ed40b1908e 0x1cc43b7809107f6 0x2c442380390956 0x207405288330ede) (w 0x3065738090814b 0x130c43340a5814a 0x296052876e81d7 0x18c05580a9151d)) (q (w 0x53c5d983d90442 0x69c5e281a280c7 0x66c14a40a981ae 0x35c05481a70322) (w 0x27643f0408f811e 0x145c06740a984f2 0x1ff40b380a907a6 0x1fd43988343011e))) (q (q (w 0x8b40aa87db06e6 0x23e4798843103a 0x91c39882670fb5 0x29404880810112) (w 0x18e031876e8103 0x294031808f0edd 0x210c0408091115a 0x55a031c847103a)) (q (w 0x18c456808101aa 0x207442180a50122 0x2072031c09101f2 0x18e3b780630162) (w 0x123c1d28b450ce9 0x238c24e84a106b2 0xe41a840818e0a 0x18e4238b8100c6)))) (q (q (q (w 0x18e03180c10edd 0x8fa047c3730801 0x18a048c20702f6 0x242c42240a58c22) (w 0x1d4a054c039014a 0x244a054c0a9014a 0x2940ce40ab8652 0x1d9a052c0630152)) (q (w 0x604262813b02fa 0x57407a88d08153 0x16f41bb888902be 0xc4c0c084c50152) (w 0x2a603180a50236 0x4840ad80dd1225 0xe405488270eda 0xc4c0c08613098a))) (q (q (w 0x2a603180a50236 0x5843e7812705b9 0x4ec05488151036 0x18c0528181098a) (w 0x202054c06303f2 0x22240908b5d01ba 0x271c1b987f50ece 0xcfc262813b105a)) (q (w 0x1d9a040c3fb026e 0xd8c09d87d302de 0x63c40a40818102 0x2d0a040c13b0102) (w 0x70446089b116d6 0x2a40fc80808163 0x20601c8063014a 0x30609d83fb1061))))) (q (q (q (q (w 0x31625588890189 0x30640d80c10fb2 0x131432280b10ed9 0x294018813b012e) (w 0xe404080c100c6 0xc60548063014a 0x184407489131055 0x18c01c89090c26)) (q (w 0xc4c0be87708103 0x46c26281810312 0xdcc6058834812f 0x25c09d86110fba) (w 0xc40408177018a 0x203a018c03900c6 0x15b201cc03100e6 0x82031c225033e))) (q (q (w 0x8940de4081810a 0x7fc1128324812f 0xc4c0a78128814b 0x6e408b80a68153) (w 0xc40e580388183 0xe62ea88348063 0x2435281d30031 0xa9c0844019861a)) (q (w 0x10b40e940c585de 0x35613f8a18819f 0x126034804907d9 0x140c363841d1775) (w 0x2a0c48382610342 0x6cc49b846f1216 0x744013880c81af 0x1b7406b80f9908a)))) (q (q (q (w 0xf5448340d78062 0x3e40d985bd1216 0x35c01886dd1306 0x2ac270839a81af) (w 0x193c40f86171026 0x2ae01880d70c3a 0xc40e880270e85 0x2ae05587530e8a)) (q (w 0x203405dc0bb0061 0x74169884503a2 0x254a00ec0ab0366 0x30041e740d781d2) (w 0x2ac03c82d301f3 0x7600e881f1036 0x1d4c0e880bb0e85 0xab200ec01d0e8a))) (q (q (w 0x296418340ab94b6 0x11a409f4109865e 0x1b8c041410d88be 0x7b43458691073a) (w 0x14bc24f8ba1083a 0x283c17989570922 0x12607480fd0092 0x12403480710219)) (q (w 0x3a40a081471462 0x7428d80838156 0x2e6422f82708157 0x8dc47a82ab1706) (w 0x32c1c2835b0032 0x3a4177885b004a 0x18cc42a4019830e 0x127c25083850712)))))) (q (q (q (q (q (w 0x20e4012c0e90f1a 0xd0207ec0190a36 0x185c39481e9032e 0x1d92086c51111e6) (w 0xeac08681118c2e 0x12460e8065004a 0x3a40d7851b0212 0xf82024c0fd0032)) (q (w 0x43430b87290022 0x31c2dd80628023 0x3a40d780110eca 0xeac0f54011807a) (w 0x117c23485b70022 0x146c07480fd0092 0x8940f781e88023 0x14444fa87dd033e))) (q (q (w 0x1dc439980250032 0x6bc28d8011106a 0x4639f801d0156 0x31402a862912c9) (w 0x185c0c2401986da 0x20c01283ab007b 0x146c00887df1022 0xef2008c031003a)) (q (w 0xe8409a840d0c66 0x3a45b081870096 0xea44e4809d0a36 0x289c0ef81db131e) (w 0x404069402585a6 0x94008404996a2 0x30a008c01d013a 0x2f1c10b82f31336)))) (q (q (q (w 0x1a94346869901da 0x122c0348071043a 0x962de81470282 0x117c23482751155) (w 0x12e174837506da 0x3a424580d50049 0x962de851b0096 0x51c03480710f69)) (q (w 0x96c176830680ab 0x260c012801c8107 0x18a40b440258022 0x16f41b9872d1276) (w 0x15741d7855e8157 0xc0c1c288608187 0x2ac061860b0c06 0xe9c06386a90dd6))) (q (q (w 0x3a428d804b0b7a 0x35407480828187 0x260c00e85bd0186 0x20a012c0250022) (w 0x8342b1408381aa 0x16f404140c38796 0x26ac2348b0c8107 0x4544ab82d307e6)) (q (w 0x1aa4355865f0e02 0x50c04187cb043a 0x16f406180db00f2 0x35628d89c90096) (w 0xb4c1d384b5144d 0x35407280df0cba 0x30c4e4851b0096 0x94008801d0b7a))))) (q (q (q (q (w 0xf8c1888c1c804b 0x28f43b4863b0abe 0x16542c88593021e 0xc2008c011004a) (w 0x460088025800a 0x32c1ad83590569 0x67c17788d911ae 0x1f6405f876c8187)) (q (w 0x1cbc41b81790186 0x1bf42d240c39412 0x12842a5842109ce 0x2e841d582ab091e) (w 0x146c06188270166 0x4400e88451062 0x73441340c381d2 0x30e00880c3123a))) (q (q (w 0x4406180051019 0x16dc42a40c38062 0x127c25083c30832 0x2f1c01583eb07de) (w 0xd6450d86a515a2 0x2b3446b837306b6 0x1fdc41b851b05de 0x44061801d01d2)) (q (w 0x4b447981968197 0x1db406ac1c90a22 0x282439780cb0fb2 0x74406855501d2) (w 0x4442280110186 0x27b2061c031000a 0x32c07487050326 0x4441b87f703a2)))) (q (q (q (w 0x4600888450186 0x235c06484d90cf1 0xd6404d8a790d2e 0x10b400c81d30432) (w 0xbbc46c8373042a 0x26e008825e8033 0x123c250812b0d6d 0x1d1c5d083ab170a)) (q (w 0x1d2c19f851b0136 0x26e008801d0e9e 0x13cc0eb826d017d 0x1c5416b80ae8187) (w 0x1cd43a780c313e6 0x37430b87470756 0x6439e82250136 0xcfc00e851b0ea6))) (q (q (w 0x1d0c3a787490e96 0x26e008820f0022 0x1aa445586eb0155 0xbbc5668373073e) (w 0x741d3874b0a36 0x26c008874f0b7a 0x155406a87348157 0x1c54055873d0ea6)) (q (w 0x1d0c2de801d0cd6 0x94008874f0136 0x6dc1668ae08137 0x17c0698b3b0a5e) (w 0x1a9434387011102 0xe441ac86df1256 0xdcc5ab8215085a 0x1d2c19f851b138e)))))))) (q (q (q (q (q (q (q (w 0x1d3c04d801d05a6 0x297c07140ab8022 0x23aa057c0110136 0x2bc06e80c31562) (w 0x26c12b873502ca 0x4400e80310c3a 0x443a980ab0e7a 0xc400280110e86)) (q (w 0x5e00b87268023 0x5c0ee87210491 0xbbc44b81d91412 0x9c403401783aa) (w 0x1c9200ec031102a 0x26e0188727004e 0x74074830f002d 0x5e01880110c3a))) (q (q (w 0x5c3e780270f99 0x16c40840178062 0x7740b9871680b7 0x92400f801503ca) (w 0x2364504820104a6 0xd5c0ea82ef0352 0x2ae44b81d911ae 0x1ccc10081dd0491)) (q (w 0x76405583b511b2 0x2ae0ea82ef112e 0x13cc057c8f30369 0xc3c07480aa8187) (w 0x4430e805b0672 0x245a02dc0170062 0x3a40a484e10c2e 0x146c02d87dd06ba)))) (q (q (q (w 0x5e00885db002e 0xa340cc80970e2d 0x283c4ab81d90052 0x194034807101fe) (w 0xc3404681470282 0x51419683ea8053 0x120c01f8c1480b7 0x48c0bc816309ea)) (q (w 0x1d8c0ee8131012e 0x3a440f8a090136 0x1874266801d004e 0x7601880170022) (w 0xe407481b30051 0x4400e88030fbe 0x29ec394401d802e 0xa6323839b0502))) (q (q (w 0x7c07486171412 0x440ea822504a6 0x20ac1d183488073 0xcc1df891907d6) (w 0xd0c1a084bf00ca 0x754288813103d2 0x1ccc3b88485044a 0xce40088039076a)) (q (w 0x201200bc017003a 0x204430b86470766 0x274008801d002e 0x6cc037401780e6) (w 0x764b881e112ae 0x41a019c3391029 0x164c2a640399392 0x743e8403f8b1e))))) (q (q (q (q (w 0x7601f89c90072 0x4e41a2827f1771 0x3004104895701ca 0x78459d8b0515ae) (w 0x35c40987cf12e2 0xfc03c89c9003a 0xdc4192401d802e 0x204c4b8820104ae)) (q (w 0x185c00e80bb01ae 0x7601880170c3a 0x201410188090071 0x5c00e81830c2e) (w 0xe0c1da8028803b 0x7430b891d0a36 0x207a00ec0170022 0xe600e88110176))) (q (q (w 0x1f74177833b0091 0xd4144403f907e 0x3417285ab0126 0xed412b87710e66) (w 0x15d42c68b6101fe 0x2724408803f0c3a 0xe410880110062 0x1cc00b801d106a)) (q (w 0x11dc18d80c6801b 0xfbc1f583c30ab6 0x1bac0768bc70056 0x1843528ad10db6) (w 0x286c14183590dbe 0x225c46b88db0012 0xc341778acd06e6 0x12b200bca09013a)))) (q (q (q (w 0xb6429f899b1402 0x2f3434686af0a0e 0x12b200ec6a50d42 0x72015c17b06ea) (w 0x283c1ac82f301a2 0x5c504809d00aa 0x1c40348a310282 0x26a401581b3028e)) (q (w 0x295418b8a64803b 0x2f1c0a181150002 0xacc4bb40018d1a 0xc00382f30a0e) (w 0x197c34686990002 0x600686a90d4a 0x18143148a6d0a09 0xdd431f863b0c06))) (q (q (w 0x442ed801d0b92 0x274000800d013a 0xec400885db002e 0x89c0854001801a) (w 0xdc44cf88f30646 0x207c39387cf0ec6 0x1e30b80288007 0x1ccc3b880bf0fb9)) (q (w 0xc24e84e1000e 0xc0c3068a090022 0xc01e88108007 0x28c412d838d06d6) (w 0x413d835b0166 0x3400e80170062 0x3a439f80110bb6 0xe5ac87dc8003)))))) (q (q (q (q (q (w 0x36a000c0250001 0x289a003c20b0792 0x18ea00bc1db04b6 0x263c2ad80c7056e) (w 0x1b7c1c283890dd6 0x254c1e583c30f96 0x2724003810f002e 0x7605680790122)) (q (w 0x1f2c181860b14c9 0x11dc1fc852e8053 0x1b8c1bf80f10cae 0x1b7c1c486a50db6) (w 0x249420b8a090762 0x2b44a9801d1222 0x1c08780910052 0x272403c8143002e))) (q (q (w 0x400680110bb6 0x6bc033400781d2 0x309428083ff0dae 0x2c6c20b83090bb6) (w 0x1da4488842f1392 0x340008007078e 0xdc39a40018022 0xe440d680450352)) (q (w 0x28cc5ea819903ba 0x74c1298249052e 0xd5c1ac820103b2 0x225c1878753085a) (w 0xc341b988d711b6 0x1d240ea874b0c3a 0x1e01880010022 0x18244648b630a95)))) (q (q (q (w 0x185c3a38ba10756 0x94c0008647003e 0x3600881d5044a 0x3400bc0bb0e89) (w 0x1c39e87530002 0x43a180010e92 0x40598112800f 0xa6400a4007800e)) (q (w 0x23c39e822504a6 0x6a431785af0346 0x191c279821f034e 0x440ea80270652) (w 0x43a180070e92 0x1e00087530062 0x361ad83df16ad 0x1e0188005000d))) (q (q (w 0x10cc352850914f1 0xf9c01183cb0dde 0x10844648297019a 0x69c1fa8277148e) (w 0x159431782bd06ae 0x2c5c1d584490b36 0x185c27987470a7e 0x1d4c01387450c8e)) (q (w 0x1d2c19f80110bb6 0xc400380010e86 0x1d1c0f38afe803b 0x1c00e80010c2e) (w 0xc400280010ea6 0x185c17a8746800f 0x1c00080110c8e 0x43a18753002e))))) (q (q (q (q (w 0x236a000c031000a 0xf32003c373019e 0x236c131820109f2 0x6c44cf401186e6) (w 0x760398808802f 0x69c17c81a90029 0x7e323817109e6 0xa3c2298c2f0149)) (q (w 0x8e0008063005a 0xa6173804f1021 0x5431f847f0f91 0x22f40e380530b76) (w 0x2d4410080ff0ada 0xdcc00883d911b6 0x130c49786170fba 0x16ec435402b8002))) (q (q (w 0x10b410082b50ada 0xd61b9800d11b6 0xae01588370fb2 0xde00082510149) (w 0xe600080291019 0x130c3ee821f003d 0x17d200fc001051e 0xfe0d485ad06ae)) (q (w 0x24640e381f11691 0x22f400a803f1056 0x3fc1df83d307b2 0x130c00f8b510022) (w 0x200fc00103aa 0x101400a403f83f6 0x2b9c53488bd0172 0x7fc0a88225024e)))) (q (q (q (w 0xfa022c0010986 0x7e0198039003e 0x42c24f838b0e4d 0x205c3b1840111e6) (w 0x1ec0328a47085a 0xefc1d583eb07ce 0x7541b98011103e 0x440a828f0f9e)) (q (w 0xe400f881b1026 0x46404388de8023 0x7e00081ff014e 0xd3a01fc11f0649) (w 0x201c1738811006e 0x1d6c5738000806f 0xcc00885db008a 0xcfc00c4049806e))) (q (q (w 0x274000804f826e 0x2024c0110092 0x643e74053851e 0x409b833f00a6) (w 0x205440b80370022 0x8c01540118092 0xcc01c8011033e 0x174c6178a028033)) (q (w 0x894031802d0206 0x8e0cf800103fe 0x1f340008809009d 0x642ed88070046) (w 0x185c3ee40238022 0x67c04e8035008a 0x4400c85db0046 0x185c40f40198066))))))) (q (q (q (q (q (q (w 0x4600c80110047 0x2b4c4024019804a 0xec400386170296 0x34470842d01ce) (w 0x75406c801d06e6 0x19d2003c5550032 0x2d1402684e5018a 0x744406811d08de)) (q (w 0x2d4446c842d13fa 0x36400e8373001a 0x409b833f000e 0x9c2aa801905de) (w 0x1e01885550032 0x29c06080f510e5 0xfc0a9401d8002 0x36400181ff044a))) (q (q (w 0x6401380070002 0x1902003c0310aaa 0x24ac4a88aad1016 0x235c1d88a3b09ca) (w 0x27f4200818b023a 0x20240008137067e 0x201c1778acd001a 0x1c0128373085a)) (q (w 0x1a9402f85048033 0x180c302862914da 0x16f443088ab074e 0xcfc00c8029101a) (w 0x344048001026e 0x10b440382ef159a 0x66012800706e6 0x54c0dc84c90039)))) (q (q (q (w 0x364012861d0a36 0x400c800303fe 0x20c5b7401d8062 0x159c1af843f160e) (w 0x54c025811f05c6 0x3644048137067e 0xa440685bd074e 0x19ac19080890002)) (q (w 0x6400181ff01b2 0x74014880d0b7a 0x1c01288070002 0x6601880270007) (w 0x409b84010081 0x2b34001842d0946 0x6400882ef06e6 0x7600184a3013a))) (q (q (w 0xb841ae81710161 0x70428881ab06d6 0x1f3c261875b0242 0x1c000801d0fba) (w 0xc25180190022 0x8b413488ee800f 0x1c45d801f0986 0x4600080030946)) (q (w 0x4400380a90001 0x22ec00f84c30ec6 0x128c00c8001000e 0x2d443ad40038006) (w 0x21f2003c0ff0242 0x1b4424f83f90662 0x3dc59d84910826 0x1a94372888100be))))) (q (q (q (q (w 0x8241c083591256 0x236c4e383fb06e6 0x1f3c40b82ef001a 0x128c0008137067e) (w 0x2c82008c0bb0006 0x204a00cc0030586 0x760018a5f0046 0xb4439380b7103d)) (q (w 0xf3a00fc2db0726 0x1c9c05b864f05ea 0x187417f881f14fe 0x2ec01880030022) (w 0x7c00040238002 0xb4407c401f8006 0x17c341806b036e 0x4dc19f86a50d42))) (q (q (w 0x128c186810f0006 0x2dc39340258002 0xe3462b82d11036 0x440f802506de) (w 0x1d8c00f80030032 0x8ec1008016803f 0x7c13d81db0596 0x443b1801d0046)) (q (w 0x1f2a008c0bb0006 0x409b833f0032 0x56200bc0030e0a 0xc30e8231000e) (w 0x440e384c30062 0xe5400a40078002 0x40e384c30576 0x5402b808a802b)))) (q (q (q (w 0xd5c3b884f3005e 0x49c0ab88bd0006 0x6600081c70986 0xc1688c010221) (w 0x4c0058c56803b 0xd2c1b3876d16aa 0x2d7403e80150a82 0x13cc00e87170132)) (q (w 0xc3409b80190ee2 0x49c0ab8065117a 0x440e384c3000e 0x4457380030002) (w 0x185c14040078002 0x191c4f0824103c2 0x142c00d877107ee 0x574032807d167e))) (q (q (w 0x71c261861d0462 0x5c1ab812501d6 0x8402184a3013a 0x3bc07a80310006) (w 0x4400380dd0002 0x297c16a87648017 0xfdc32387170eda 0x130c09288bd0036)) (q (w 0x5c1ab81c701d6 0x10c06e84a3013a 0x407780f50042 0x952009c0310006) (w 0x634050817504de 0x65c04a80bd00a2 0x1dc41fb86470026 0x22f40a6801b09e2)))))) (q (q (q (q (q (w 0x5c1ab800b0452 0x130c2518003013a 0x3ac02180dd038e 0x3d401081250022) (w 0x2e000800701de 0x230428883d9163d 0x3d401080eb0016 0x44261800701de)) (q (w 0x2e01c80078002 0x1a9402f8b3b0079 0x364104838106b2 0x202400688db06e6) (w 0x271c0008137067e 0xc400180070522 0x1da006c031000a 0xb9c0018137067e))) (q (q (w 0x1752008c0070002 0x300c27080dd03c6 0xc840c2835114be 0x34008861702a6) (w 0x204401880031012 0x138411c4011800e 0x31542ea859b02fe 0x4dc19f846f06c6)) (q (w 0x47c30e864f101a 0xb9c018800302a6 0x1c40888090022 0x612006c001001a) (w 0x1874327800d05ea 0x4401880031022 0x185c408400d800e 0xef43524011800e)))) (q (q (q (w 0x1e74319805f06b6 0x11c1d5835114be 0x78449e82430482 0x4dc19f8011030a) (w 0x1c16988090002 0x146c00580030062 0x60188005001a 0x4450400385e2)) (q (w 0x1e000824a800b 0x86403685bd05b1 0x1a6432b86b11826 0x29dc5578aad149a) (w 0xd1c420886b16f6 0x413f84e50d72 0x27fc35882d88017 0x10ec05a8445146a))) (q (q (w 0x2c293852b0a06 0x286c519827f020a 0x226c5108259071e 0x2e0d98373013a) (w 0xc62006c00105ed 0x419340118002 0x5600086b88027 0x3ca00bc00100b1)) (q (w 0x407d40198002 0x7600083dc8037 0x7d200fc00103f9 0x400740238002) (w 0x96000821a801f 0x18f2000c0010265 0x82013c629099e 0x214145401b8036))))) (q (q (q (q (w 0xae14180148053 0x1bbc32a84451751 0x10fc43f85090dd2 0x180c30286290aba) (w 0x18ec50d88ab020a 0x28a016c5bd174e 0x74010812f05be 0x23cc00884f3032e)) (q (w 0x70c288801307c2 0xae015823a803b 0x1fc0d2816b0215 0xbe0dd812f013e) (w 0x207a00bc007002d 0x2040854031800e 0x1f743e988f30686 0x2a0435e871f05d6))) (q (q (w 0x1f643ad8013125a 0x6cc0058a210fa2 0xce0018009049e 0x2dec435855b00b9) (w 0x5448c814705fa 0x10a44ad8a3300ea 0xdcc50d889b071e 0xc200ac3ab013a)) (q (w 0x84a019c0170066 0x4dc004824f0016 0xcc01880030bb6 0x340d8400b802e) (w 0x4c400983230042 0x7c000c001004a 0x2c00b824f001b 0x362005c0310006)))) (q (q (q (w 0x6a005c00b000e 0xb1454640198032 0x170c435863f174e 0x6c5b8863a8037) (w 0x1cc005401b8b86 0xc0c288288017 0x146c1c180ae804b 0x201400587650006)) (q (w 0xc4158003104e 0x128c30880248063 0x96001882b0062 0x4400a81950bd5) (w 0x9418680090ee2 0x82008c00b002e 0x6bc3998029005e 0xc3400480150026))) (q (q (w 0x442888017004a 0x2c00880c30016 0x6bc168889a8023 0x1b5c0138aa0802b) (w 0x28e41d582fd148e 0x4404e801500f2 0x9400b800b0a36 0x46186800906e6)) (q (w 0x1c3ee80010ee1 0x38402d40018022 0x27d4533807912a6 0xc3ff87dd001e) (w 0x54061801e802b 0x4400b800b0002 0x4600388108003 0x1c42240018002))))))))) (q (q (q (w 0x82c55b40018002 0x24544823f0caa 0x1cc0004015861a 0x1b045af83b88003) (w 0xd0c00c80210046 0x1444009883507c2 0x1ccc0e48771005a 0x176c005851b0c96)) (q (w 0x5c000803b06e6 0x27400480070006 0x1c7c00e875a8027 0x4c3ee892d1602) (w 0x5c00085db0016 0x82400a400b8006 0x27d403c898f124a 0x20fc4158a1b0036))) (q (q (w 0x2c1698009002e 0x1c00183730002 0xc00387dc8007 0x267c100802a8007) (w 0xe4400f836b06de 0x341698af1140e 0xc34087800f0002 0x1cc00880050006)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h14 h15 h28 h32 h36 h42 h44 h52 h58 h59 h62 h63 h64 h78 h96 h100 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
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
  have good : Claims4 f s2691754 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4100 u62 62),(R u1 Z3 1),(R u1 Z3 1)⟩,Z936,(R u101 Z1889 101),Z2911⟩,⟨Z175,(R u21 Z1080 21),Z2052,Z3469⟩,⟨Z515,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u63 Z2388 63),Z3817⟩,⟨(R u78 Z715 78),(R (R Z1603 u96 96) u127 127),Z2684,Z3998⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4141,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z969,(R u37 Z1913 37),(R u122 Z3091 122)⟩,⟨Z332,(R u21 Z1141 21),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3517⟩,⟨Z545,(R (R Z1389 u89 89) u123 123),Z2444,Z3904⟩,⟨Z770,(R u101 (R u65 Z1698 65) 101),(R Z2774 u62 62),Z4025⟩⟩,⟨⟨⟨Z87,(R Z4159 u62 62),Z87,Z87⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1970 37),(R (R u63 (R Z3237 u59 59) 63) u191 191)⟩,⟨Z404,Z1182,Z2255,Z3613⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1446 u96 96),Z2511,Z3927⟩,⟨Z810,(R u36 Z1770 36),Z2813,Z4045⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1044 21),(R u36 Z2018 36),Z3327⟩,⟨(R u42 Z463 42),Z1220,Z2329,Z3746⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u78 Z1536 78),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3971 u15 15)⟩,⟨Z898,(R u36 Z1822 36),Z2869,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4127,(R u1 Z11 1),(R u1 Z11 1)⟩,Z944,(R u101 Z1894 101),(R u57 Z2926 57)⟩,⟨Z184,(R u85 Z1104 85),(R Z2059 u100 100),Z3475⟩,⟨Z522,Z1325,(R Z2404 u15 15),Z3823⟩,⟨(R u78 Z719 78),(R u32 Z1620 32),(R Z2698 u100 100),Z4004⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4145,(R u1 Z43 1),(R u1 Z43 1)⟩,Z980,(R u101 Z1935 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z343,(R Z1154 u151 151),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3524⟩,⟨Z550,Z1422,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3910⟩,⟨Z774,(R u36 Z1725 36),Z2790,Z4029⟩⟩,⟨⟨(R u1 Z92 1),Z1023,(R Z1983 u167 167),Z3307⟩,⟨(R u1 Z411 1),(R u32 Z1191 32),(R (R Z2270 u100 100) u106 106),Z3651⟩,⟨Z593,(R u21 Z1458 21),Z2560,Z3933⟩,⟨(R u78 Z818 78),(R u36 Z1774 36),(R u63 Z2824 63),Z4051⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1057 21),(R u36 Z2023 36),Z3412⟩,⟨(R u42 Z475 42),(R Z1229 u96 96),Z2358,Z3752⟩,⟨(R u78 Z647 78),(R Z1548 u96 96),Z2639,(R Z3975 u15 15)⟩,⟨Z903,(R (R (R u36 Z1840 36) u44 44) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4131 u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,Z954,(R u101 Z1901 101),(R u122 (R u121 Z2973 121) 122)⟩,⟨Z285,(R u85 Z1110 85),(R u57 (R u42 Z2074 42) 57),Z3495⟩,⟨(R Z534 u15 15),Z1358,Z2415,Z3866⟩,⟨(R u78 Z723 78),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u37 (R u21 Z2716 21) 37),Z4012⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4150,(R u65 Z63 65),(R u65 Z63 65)⟩,Z989,(R u101 Z1940 101),(R u63 Z3225 63)⟩,⟨(R Z352 u69 69),(R u85 Z1159 85),Z2201,Z3550⟩,⟨Z557,Z1429,Z2478,Z3915⟩,⟨Z795,(R u42 Z1729 42),Z2795,Z4034⟩⟩,⟨⟨(R u65 Z115 65),Z1034,(R u101 Z1995 101),Z3317⟩,⟨(R u1 Z421 1),(R u32 Z1199 32),(R u37 Z2281 37),Z3666⟩,⟨Z607,(R u85 Z1481 85),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3937⟩,⟨(R u21 (R u1 Z847 1) 21),Z1791,Z2839,Z4057⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1064 85),(R u36 Z2029 36),Z3425⟩,⟨Z488,(R u57 Z1242 57),(R u78 Z2370 78),Z3765⟩,⟨(R u78 Z654 78),(R u32 Z1558 32),(R (R Z2644 u113 113) u123 123),(R (R Z3979 u15 15) u62 62)⟩,⟨Z921,(R u37 Z1873 37),Z2902,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4136,(R u65 Z26 65),(R u65 Z26 65)⟩,Z959,(R u37 Z1907 37),(R u122 (R u121 Z2979 121) 122)⟩,⟨(R u78 Z291 78),(R u21 Z1130 21),(R u42 Z2135 42),Z3501⟩,⟨Z541,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2429 u127 127),Z3899⟩,⟨Z765,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2742 85) 101),Z4018⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4155,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1001,(R u37 Z1959 37),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z392,(R u85 Z1169 85),(R Z2218 u105 105),Z3598⟩,⟨Z566,Z1440,Z2485,Z3922⟩,⟨(R u78 Z804 78),(R (R Z1759 u100 100) u106 106),Z2802,Z4041⟩⟩,⟨⟨(R u65 Z126 65),Z1038,Z2009,Z3322⟩,⟨(R u65 Z443 65),Z1205,(R u37 Z2291 37),Z3690⟩,⟨Z614,(R u32 Z1501 32),Z2610,(R Z3964 u15 15)⟩,⟨Z883,Z1811,(R Z2858 u127 127),Z4061⟩⟩,⟨⟨(R u36 Z161 36),(R u85 (R Z1075 u69 69) 85),Z2045,Z3443⟩,⟨Z499,Z1256,Z2382,Z3810⟩,⟨(R u78 Z702 78),(R u63 Z1571 63),Z2677,Z3989⟩,⟨Z926,(R u37 Z1879 37),Z2907,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4124,(R u1 Z5 1),(R u1 Z5 1)⟩,Z941,(R u101 Z1890 101),(R u57 Z2923 57)⟩,⟨Z178,(R u21 Z1081 21),Z2053,Z3470⟩,⟨Z516,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u63 Z2390 63),Z3820⟩,⟨(R u78 Z716 78),(R u32 Z1608 32),Z2686,Z4000⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4142,(R u1 Z37 1),(R u1 Z37 1)⟩,Z970,(R u101 Z1932 101),(R u122 Z3092 122)⟩,⟨Z333,(R u21 Z1142 21),Z2170,Z3519⟩,⟨Z546,(R (R Z1390 u89 89) u123 123),Z2450,Z3905⟩,⟨Z771,Z1712,(R Z2775 u62 62),Z4026⟩⟩,⟨⟨⟨Z88,Z4162,Z88,Z88⟩,Z1016,(R u37 Z1971 37),Z3301⟩,⟨Z405,(R u32 Z1187 32),Z2256,Z3644⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u21 Z1449 21),Z2541,Z3930⟩,⟨Z812,(R u36 Z1771 36),(R u63 Z2814 63),Z4046⟩⟩,⟨⟨Z139,(R u21 Z1046 21),Z2019,Z3328⟩,⟨(R u42 Z469 42),Z1221,(R u42 Z2330 42),Z3747⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u78 Z1543 78),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3972 u15 15)⟩,⟨Z899,(R u36 Z1825 36),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4128,(R u1 Z16 1),(R u1 Z16 1)⟩,Z945,(R u101 Z1895 101),(R u57 Z2927 57)⟩,⟨(R Z190 u100 100),(R u85 Z1105 85),(R Z2060 u100 100),Z3488⟩,⟨Z528,(R Z1335 u89 89),Z2409,Z3824⟩,⟨(R u78 Z720 78),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R Z2699 u100 100),Z4007⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4146 u62 62),(R u1 Z44 1),(R u1 Z44 1)⟩,Z982,(R u101 Z1936 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z344,(R u85 Z1156 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3525⟩,⟨Z551,Z1423,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3911⟩,⟨Z775,(R u42 (R u36 Z1726 36) 42),Z2792,Z4030⟩⟩,⟨⟨(R u1 Z102 1),Z1028,(R u101 Z1985 101),(R (R Z3312 u96 96) u127 127)⟩,⟨(R u1 Z414 1),(R u32 Z1193 32),(R (R Z2273 u100 100) u106 106),Z3661⟩,⟨Z601,(R u21 Z1462 21),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3934⟩,⟨Z821,(R u36 Z1775 36),(R u63 Z2826 63),Z4052⟩⟩,⟨⟨(R u36 Z151 36),(R u21 (R Z1059 u5 5) 21),Z2025,Z3420⟩,⟨(R u42 Z479 42),(R Z1230 u96 96),(R u78 Z2359 78),Z3755⟩,⟨(R u78 Z648 78),Z1553,(R (R Z2641 u113 113) u123 123),(R Z3976 u15 15)⟩,⟨Z904,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2888,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4133,(R u65 Z22 65),(R u65 Z22 65)⟩,Z955,(R u101 (R Z1904 u69 69) 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨(R u78 Z287 78),(R u85 Z1112 85),(R u57 Z2076 57),Z3496⟩,⟨(R Z537 u15 15),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2417,Z3868⟩,⟨Z754,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u37 (R u21 Z2719 21) 37),(R Z4013 u62 62)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4151,(R u65 Z64 65),(R u65 Z64 65)⟩,Z990,(R u101 Z1941 101),(R u63 Z3226 63)⟩,⟨Z353,(R u85 Z1166 85),Z2205,Z3555⟩,⟨Z558,Z1430,Z2482,(R Z3916 u62 62)⟩,⟨(R u32 Z796 32),(R u42 Z1730 42),Z2796,Z4036⟩⟩,⟨⟨(R u65 Z116 65),Z1035,(R u101 Z1996 101),Z3318⟩,⟨(R Z429 u137 137),(R u32 Z1200 32),(R u37 Z2284 37),Z3668⟩,⟨Z611,(R u85 Z1487 85),(R Z2590 u113 113),(R Z3938 u62 62)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1808,Z2851,Z4058⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1066 85),(R u36 Z2030 36),Z3427⟩,⟨(R u78 Z491 78),(R u57 Z1245 57),(R u78 Z2371 78),Z3769⟩,⟨Z660,(R u63 (R u32 Z1560 32) 63),(R (R Z2646 u113 113) u123 123),Z3982⟩,⟨Z922,(R u37 Z1874 37),Z2903,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4137,(R u65 Z27 65),(R u65 Z27 65)⟩,Z962,(R u37 Z1908 37),(R u122 (R u121 Z2981 121) 122)⟩,⟨(R u78 Z293 78),(R u21 Z1131 21),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3503⟩,⟨Z542,Z1372,Z2435,Z3900⟩,⟨Z766,(R u37 (R u1 Z1677 1) 37),Z2753,Z4020⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4156,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1960 37),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z400,(R u85 Z1170 85),(R (R Z2219 u105 105) u123 123),Z3601⟩,⟨Z567,(R Z1442 u96 96),Z2486,Z3923⟩,⟨(R u78 Z805 78),(R (R Z1760 u100 100) u106 106),Z2806,Z4042⟩⟩,⟨⟨(R u65 Z127 65),Z1039,Z2011,Z3323⟩,⟨(R (R Z455 u89 89) u105 105),Z1214,(R Z2299 u173 173),Z3694⟩,⟨Z615,(R u32 Z1511 32),Z2613,(R Z3965 u15 15)⟩,⟨Z894,(R Z1813 u100 100),Z2859,Z4062⟩⟩,⟨⟨Z162,Z1076,Z2046,Z3445⟩,⟨(R u78 Z502 78),Z1288,Z2383,Z3813⟩,⟨(R u78 Z703 78),Z1591,Z2678,Z3991⟩,⟨Z928,(R u37 Z1882 37),Z2908,Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4125,(R u1 Z7 1),(R u1 Z7 1)⟩,Z942,(R u101 Z1891 101),(R u57 Z2924 57)⟩,⟨Z179,(R u21 Z1083 21),Z2057,Z3472⟩,⟨Z520,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u63 Z2394 63),Z3821⟩,⟨(R u78 Z717 78),(R u32 Z1609 32),Z2691,Z4001⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4143,(R u1 Z38 1),(R u1 Z38 1)⟩,Z971,(R u101 Z1933 101),(R u122 Z3093 122)⟩,⟨Z334,(R u21 Z1143 21),Z2188,Z3521⟩,⟨Z547,(R (R Z1391 u89 89) u123 123),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3908⟩,⟨Z772,(R u42 (R u36 Z1723 36) 42),(R Z2777 u62 62),Z4027⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4163 u62 62),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1020,(R u37 Z1972 37),Z3302⟩,⟨Z406,Z1189,Z2259,Z3645⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u21 Z1452 21),Z2548,Z3931⟩,⟨(R u78 Z814 78),(R u36 Z1772 36),(R u63 Z2815 63),Z4047⟩⟩,⟨⟨Z141,(R u21 Z1048 21),Z2020,Z3352⟩,⟨Z473,Z1224,(R u42 Z2340 42),Z3749⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u78 Z1545 78),Z2626,(R Z3973 u15 15)⟩,⟨Z900,(R u36 Z1831 36),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4086⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4129,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z946,(R u101 Z1896 101),(R u57 Z2928 57)⟩,⟨(R Z191 u100 100),(R u85 Z1106 85),(R u57 (R u42 Z2067 42) 57),Z3491⟩,⟨Z532,Z1341,Z2412,Z3825⟩,⟨(R u78 Z721 78),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2700,Z4008⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4148,(R u1 Z45 1),(R u1 Z45 1)⟩,Z985,(R u101 Z1937 101),(R u122 Z3196 122)⟩,⟨Z346,(R u85 Z1157 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3545⟩,⟨Z554,Z1424,Z2467,Z3913⟩,⟨Z777,(R u42 (R u36 Z1727 36) 42),Z2793,Z4031⟩⟩,⟨⟨(R u1 Z103 1),Z1029,(R u101 Z1986 101),(R (R Z3313 u96 96) u127 127)⟩,⟨(R u1 Z415 1),Z1195,(R (R Z2275 u100 100) u106 106),Z3663⟩,⟨Z605,(R Z1470 u157 157),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3935⟩,⟨(R u21 (R u1 Z836 1) 21),Z1782,Z2829,Z4055⟩⟩,⟨⟨Z152,(R u85 Z1060 85),Z2026,Z3422⟩,⟨(R Z480 u14 14),(R Z1232 u96 96),(R u78 Z2365 78),Z3756⟩,⟨(R u78 Z650 78),(R u32 Z1554 32),(R (R Z2642 u113 113) u123 123),(R Z3977 u15 15)⟩,⟨Z906,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2894,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4134,(R u65 Z23 65),(R u65 Z23 65)⟩,Z956,Z1905,(R u122 (R u121 Z2976 121) 122)⟩,⟨(R u78 Z288 78),Z1128,(R u57 Z2080 57),Z3498⟩,⟨(R Z538 u15 15),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2421,Z3895⟩,⟨Z760,Z1659,(R u37 (R u21 Z2720 21) 37),(R Z4014 u62 62)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4152 u62 62),(R u65 Z65 65),(R u65 Z65 65)⟩,Z992,Z1957,(R u63 Z3227 63)⟩,⟨Z372,(R u85 Z1167 85),Z2214,Z3559⟩,⟨Z559,Z1434,Z2483,(R Z3919 u15 15)⟩,⟨(R u32 Z797 32),(R u42 Z1732 42),Z2797,Z4037⟩⟩,⟨⟨(R u65 Z117 65),Z1036,(R u101 Z1997 101),Z3319⟩,⟨(R u65 Z434 65),Z1201,(R u37 Z2287 37),Z3670⟩,⟨Z612,(R (R Z1496 u89 89) u125 125),Z2594,(R Z3962 u15 15)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1809,(R Z2854 u127 127),Z4059⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1068 85),Z2031,Z3428⟩,⟨(R u78 Z496 78),(R u57 Z1248 57),(R u78 Z2375 78),Z3773⟩,⟨(R Z670 u69 69),(R u63 (R u32 Z1562 32) 63),Z2674,Z3984⟩,⟨Z923,(R u37 Z1875 37),Z2904,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4138,(R u65 Z31 65),(R u65 Z31 65)⟩,Z967,(R u37 Z1910 37),Z3052⟩,⟨(R Z296 u69 69),(R u21 Z1133 21),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3505⟩,⟨Z543,Z1373,Z2437,Z3901⟩,⟨Z767,(R u37 (R u1 Z1678 1) 37),Z2765,Z4021⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4157,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1961 37),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z401,(R u85 Z1171 85),(R (R Z2220 u105 105) u123 123),Z3602⟩,⟨Z570,(R Z1443 u96 96),Z2487,Z3924⟩,⟨(R u78 Z807 78),(R (R Z1762 u100 100) u106 106),(R u63 Z2811 63),Z4043⟩⟩,⟨⟨(R u65 Z128 65),Z1040,(R u36 Z2016 36),Z3325⟩,⟨Z459,Z1215,(R u101 Z2304 101),Z3696⟩,⟨Z616,(R (R Z1525 u14 14) u62 62),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3967 u15 15)⟩,⟨Z896,(R Z1814 u100 100),Z2862,(R Z4063 u62 62)⟩⟩,⟨⟨Z172,(R u21 Z1077 21),Z2047,Z3447⟩,⟨(R Z509 u106 106),Z1296,(R u63 Z2385 63),Z3814⟩,⟨(R u78 Z705 78),Z1596,Z2680,Z3992⟩,⟨Z930,(R u37 Z1885 37),Z2909,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4126,(R u1 Z9 1),(R u1 Z9 1)⟩,Z943,(R u101 Z1892 101),(R u57 Z2925 57)⟩,⟨Z181,(R u21 Z1085 21),(R Z2058 u100 100),Z3473⟩,⟨Z521,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u63 Z2399 63),Z3822⟩,⟨(R u78 Z718 78),(R u32 Z1614 32),(R Z2697 u100 100),Z4002⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4144,(R u1 Z39 1),(R u1 Z39 1)⟩,Z972,(R u101 Z1934 101),(R Z3103 u123 123)⟩,⟨Z335,(R u21 Z1144 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3522⟩,⟨Z548,(R (R Z1393 u89 89) u123 123),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3909⟩,⟨Z773,(R u36 Z1724 36),(R Z2778 u62 62),Z4028⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4165 u62 62),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1022,(R u37 Z1974 37),Z3304⟩,⟨(R u1 Z408 1),(R u32 Z1190 32),Z2268,Z3649⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u21 Z1456 21),Z2551,Z3932⟩,⟨(R u78 Z816 78),(R u36 Z1773 36),(R u63 Z2823 63),(R Z4048 u62 62)⟩⟩,⟨⟨Z149,(R u21 Z1050 21),(R u36 Z2022 36),Z3355⟩,⟨(R u42 Z474 42),Z1227,(R (R Z2353 u14 14) u62 62),Z3750⟩,⟨(R u78 Z645 78),(R u78 Z1546 78),Z2630,(R Z3974 u15 15)⟩,⟨Z901,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4130,(R u65 Z19 65),(R u65 Z19 65)⟩,Z953,(R u101 Z1898 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u78 Z284 78),(R u85 Z1107 85),(R u57 (R u42 Z2070 42) 57),Z3493⟩,⟨(R Z533 u15 15),Z1355,Z2413,Z3854⟩,⟨(R u78 Z722 78),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u37 (R u21 Z2710 21) 37),Z4010⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4149,(R u65 Z62 65),(R u65 Z62 65)⟩,Z988,(R u101 Z1938 101),(R Z3208 u125 125)⟩,⟨(R Z349 u69 69),(R u85 Z1158 85),(R (R Z2196 u59 59) u171 171),Z3546⟩,⟨Z556,Z1428,Z2473,Z3914⟩,⟨(R u32 Z794 32),(R u36 Z1728 36),Z2794,(R Z4032 u62 62)⟩⟩,⟨⟨(R u1 Z104 1),Z1033,(R u101 Z1988 101),(R (R Z3315 u96 96) u127 127)⟩,⟨(R u1 Z420 1),(R u32 Z1197 32),(R u37 Z2278 37),Z3665⟩,⟨Z606,(R u85 Z1475 85),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3936⟩,⟨(R u21 (R u1 Z842 1) 21),Z1785,Z2838,Z4056⟩⟩,⟨⟨Z155,(R u85 Z1062 85),(R u36 Z2028 36),Z3424⟩,⟨(R u78 Z486 78),(R u57 Z1239 57),Z2369,Z3757⟩,⟨(R u78 Z651 78),(R u63 (R u32 Z1557 32) 63),(R Z2643 u113 113),(R Z3978 u15 15)⟩,⟨Z908,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2897,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4135,(R u65 Z25 65),(R u65 Z25 65)⟩,Z957,(R u37 Z1906 37),(R u122 (R u121 Z2977 121) 122)⟩,⟨(R u78 Z290 78),Z1129,(R u42 Z2122 42),Z3500⟩,⟨Z539,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2426,(R Z3897 u15 15)⟩,⟨Z764,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2736 85) 101),Z4017⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4154,(R u65 Z66 65),(R u65 Z66 65)⟩,Z995,Z1958,(R u63 Z3231 63)⟩,⟨(R Z378 u136 136),(R u85 Z1168 85),(R (R Z2217 u105 105) u123 123),Z3560⟩,⟨Z565,Z1436,Z2484,Z3921⟩,⟨(R (R Z799 u14 14) u15 15),Z1757,Z2799,Z4040⟩⟩,⟨⟨(R u65 Z118 65),Z1037,(R u101 Z1998 101),Z3321⟩,⟨(R u65 Z437 65),(R u32 Z1202 32),(R u37 Z2290 37),Z3689⟩,⟨Z613,Z1500,Z2607,(R Z3963 u15 15)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1810,(R Z2856 u127 127),Z4060⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1073 85),Z2035,Z3430⟩,⟨(R u78 Z497 78),(R u57 Z1251 57),(R Z2376 u106 106),Z3774⟩,⟨(R u78 Z700 78),(R u63 Z1566 63),Z2675,Z3986⟩,⟨Z925,(R u37 Z1878 37),Z2906,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4139 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,Z968,(R u37 Z1911 37),(R u122 Z3089 122)⟩,⟨Z331,(R u21 Z1140 21),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3506⟩,⟨Z544,(R Z1388 u89 89),Z2439,Z3902⟩,⟨Z769,(R u101 (R u65 Z1692 65) 101),Z2766,Z4024⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4158 u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1969 37),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z403,Z1180,(R (R Z2222 u105 105) u123 123),Z3604⟩,⟨Z576,(R Z1445 u96 96),(R u57 Z2490 57),Z3926⟩,⟨Z808,Z1765,Z2812,Z4044⟩⟩,⟨⟨(R u65 Z129 65),Z1041,(R u36 Z2017 36),Z3326⟩,⟨Z462,Z1218,(R (R Z2325 u105 105) u125 125),Z3742⟩,⟨Z617,(R u78 Z1532 78),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3968 u15 15)⟩,⟨Z897,(R u36 Z1819 36),Z2863,Z4083⟩⟩,⟨⟨Z173,(R u21 Z1078 21),Z2051,Z3449⟩,⟨Z512,Z1305,Z2387,Z3816⟩,⟨(R u78 Z706 78),(R (R Z1601 u96 96) u127 127),Z2682,Z3997⟩,⟨Z934,(R u37 (R Z1888 u5 5) 37),Z2910,(R Z4099 u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
