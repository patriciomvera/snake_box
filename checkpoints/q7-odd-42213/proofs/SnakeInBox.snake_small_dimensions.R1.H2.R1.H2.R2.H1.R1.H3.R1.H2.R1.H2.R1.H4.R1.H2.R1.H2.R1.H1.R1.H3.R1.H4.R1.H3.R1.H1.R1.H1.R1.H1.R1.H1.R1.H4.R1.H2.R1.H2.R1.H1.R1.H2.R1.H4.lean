import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2752871 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 57349) (lf 57349)) (lf 26940786663433) (lf 5436448781) (lf 1925227)) (node (node (lf 11342520453) (lf 15301640227) (lf 11342520453) (lf 11342520453)) (lf 3288719399) (lf 8043744303020015894674) (lf 25233924200)) (node (node (lf 46732801187861) (lf 136354475212896) (lf 46732801187861) (lf 46732801187861)) (lf 170428463464486) (lf 6241869909) (lf 3293453)) (node (lf 12819030159) (lf 11953868503918561476612) (lf 106993846205060452603936802) (lf 3195205))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (lf 101716168319113) (lf 8707854109071898083468) (lf 7315693613)) (node (node (lf 1216014783430656015) (lf 125355600674856) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 1450033) (lf 990909030104334484) (lf 1007675)) (node (lf 18790645768) (lf 12819325083) (lf 123709890928797) (lf 3522841)) (node (lf 319523) (lf 12027664488512300269574) (lf 1062977070778040484) (lf 3293521))) (node (node (node (lf 13221666949) (lf 123154966773776) (lf 13221666949) (lf 13221666949)) (lf 10994736881380318609442) (lf 16040845519) (lf 7315529777)) (node (node (lf 114908697043081) (lf 14228676692) (lf 114908697043081) (lf 114908697043081)) (lf 97318390276241) (lf 9076798001593970114710) (lf 1153058960071049438)) (node (lf 1286173) (lf 4094074925) (lf 123710025162959) (lf 3375401)) (node (lf 88255274378863047984037892) (lf 14564253833) (lf 131407143526567) (lf 3211615))) (node (node (node (lf 11208417415) (lf 10469859356) (lf 11208417415) (lf 11208417415)) (lf 3020201997) (lf 14027432081) (lf 2023635)) (node (node (lf 14161191059) (lf 123159530176596) (lf 14161191059) (lf 14161191059)) (lf 1387141674136125460) (lf 8255168603) (lf 3326211)) (node (lf 103914386137229) (lf 21475344444) (lf 193520556818524) (lf 3522869)) (node (lf 2751782919) (lf 745549) (lf 66527500754985) (lf 3457381)))) (node (node (node (node (lf 548883) (lf 3359091) (lf 548883) (lf 548883)) (lf 10920940892388331929636) (lf 7315628109) (lf 1007723)) (node (node (lf 9887797121270329483268) (lf 876579) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228243471) (lf 1531274456545771540) (lf 25233924200)) (node (node (lf 117110136283283) (lf 136354743648356) (lf 117110136283283) (lf 117110136283283)) (lf 16644513960) (lf 53332555767837) (lf 3457297)) (node (lf 855771900466610318) (lf 13758931077) (lf 59930162520133) (lf 3211591))) (node (node (node (lf 4630618117) (lf 3473789) (lf 4630618117) (lf 4630618117)) (lf 128105521160329) (lf 7449747535) (lf 1957999)) (node (node (lf 11745239183) (lf 136350717116456) (lf 11745239183) (lf 11745239183)) (lf 401455) (lf 188022797295698) (lf 8255283261)) (node (lf 2293768) (lf 1548349) (lf 1008927827197329564) (lf 3391773)) (node (lf 1368227) (lf 13893165191) (lf 1892455) (lf 3424597))) (node (node (node (lf 2617319431) (lf 15771762704) (lf 2617319431) (lf 2617319431)) (lf 1925293) (lf 6510223439) (lf 1657385143260282928)) (node (node (lf 6493974569610265067656) (lf 15033983072) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 434227) (lf 15101272279) (lf 1153056760510791870)) (node (lf 51131384569869) (lf 103915996946589) (lf 15101321423) (lf 3506473)) (node (lf 99517145063557) (lf 14564237449) (lf 9076870068535266394310) (lf 3342687))) (node (node (node (lf 1122313) (lf 11275624488) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 1728595) (lf 2056371)) (node (node (lf 14161240211) (lf 15772319828) (lf 14161240211) (lf 14161240211)) (lf 101716973740181) (lf 14832853203) (lf 3514795)) (node (lf 6936696433977169445004) (lf 1597507) (lf 123710025212113) (lf 3473719)) (node (lf 6912598055) (lf 1695949) (lf 8121032745) (lf 3408231)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (lf 97318121824421) (lf 15906513101) (lf 2056427)) (node (node (lf 95118293082253) (lf 16643981347) (lf 95118293082253) (lf 95118293082253)) (lf 11879702671) (lf 119311307530389) (lf 141303956054201)) (node (node (lf 117110136283269) (lf 16643981419) (lf 117110136283269) (lf 117110136283269)) (lf 8254890043) (lf 6241820749) (lf 3227925)) (node (lf 999903581619536014) (lf 125908377247941) (lf 13134568226422340206660) (lf 3162443))) (node (node (node (lf 9463472261) (lf 85771570872336) (lf 9463472261) (lf 9463472261)) (lf 8560118005452542083208) (lf 6375989263) (lf 16040911055)) (node (node (lf 927837190414786694) (lf 117659824472116) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288702993) (lf 122610110881991) (lf 208915397443644)) (node (lf 1270064576834273307) (lf 4094124085) (lf 1826911) (lf 3178789)) (node (lf 29140078370853) (lf 127008023109831) (lf 61029808136231) (lf 3359063))) (node (node (node (lf 9666409167489381498887) (lf 98966515908636) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 1532067) (lf 53331750395921) (lf 1007699)) (node (node (lf 7674638256168252850312) (lf 15436636262) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 417811) (lf 136904298930389) (lf 3162371)) (node (lf 88521223397525) (lf 103915929829532) (lf 1827035) (lf 3244331)) (node (lf 125906229502117) (lf 1044953874766020804) (lf 9076870068535266164902) (lf 3473761))) (node (node (node (lf 2751537157) (lf 1335363) (lf 2751537157) (lf 2751537157)) (lf 12684992677) (lf 6107619411) (lf 1126035161941164210)) (node (node (lf 3556941843) (lf 126458199326806) (lf 3556941843) (lf 3556941843)) (lf 846777897163571348) (lf 14967070875) (lf 3408135)) (node (lf 8117414155484147122316) (lf 811075) (lf 9445746397716005191888) (lf 3375425)) (node (lf 127005338443943) (lf 1695939) (lf 16712016103) (lf 3539303)))) (node (node (node (node (lf 1597575) (lf 3506553) (lf 1597575) (lf 1597575)) (lf 128104984289447) (lf 13758931085) (lf 7315693613)) (node (node (lf 112711552966797) (lf 13087604776) (lf 112711552966797) (lf 112711552966797)) (lf 16040452263) (lf 121510330671253) (lf 1121531562716496056)) (node (lf 954862087519248516) (lf 12685107379) (lf 123709890978005) (lf 3408153)) (node (lf 15100813457) (lf 1630279) (lf 13134568226422339960868) (lf 3293515))) (node (node (node (lf 10000375941) (lf 9664225296) (lf 10000375941) (lf 10000375941)) (lf 483373) (lf 14027448463) (lf 7449976913)) (node (node (lf 10035244958226898321416) (lf 12080472116) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 401449) (lf 8191327264458147414166) (lf 17249034479)) (node (lf 102814874558611) (lf 499765) (lf 1576312102422495310) (lf 3162407)) (node (lf 55528088969221) (lf 14564253893) (lf 13208364209916567142438) (lf 3490135))) (node (node (node (lf 13355786375) (lf 117658213859356) (lf 13355786375) (lf 13355786375)) (lf 3288703013) (lf 15101206735) (lf 679987)) (node (node (lf 10109185075051814354963) (lf 1925315) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 837768498751226002) (lf 6376104027) (lf 3252619)) (node (lf 121506572230797) (lf 1564859) (lf 1827023) (lf 3391797)) (node (lf 8412526037914533249156) (lf 1044953874766020744) (lf 66527500755045) (lf 3342691))) (node (node (node (lf 9731907719) (lf 14362001443) (lf 9731907719) (lf 9731907719)) (lf 15906349229) (lf 14295916691) (lf 2023655)) (node (node (lf 5704491029) (lf 125359358771296) (lf 5704491029) (lf 5704491029)) (lf 170428463464486) (lf 1810525) (lf 3260681)) (node (lf 14966595739) (lf 1859779) (lf 9445746397715736690848) (lf 3506497)) (node (lf 1035923583015338118) (lf 1679437) (lf 136904835899561) (lf 3342703))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (lf 57727112241161) (lf 6241755205) (lf 893035)) (node (node (lf 11342585993) (lf 15302156388) (lf 11342585993) (lf 11342585993)) (lf 4228259887) (lf 1744981) (lf 25233924200)) (node (node (lf 83418980840616371454885892) (lf 126459138850916) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 136901614280873) (lf 6241869853) (lf 3211535)) (node (lf 14966513807) (lf 11953940561512599404548) (lf 15504023779) (lf 3227973))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (lf 128105521160357) (lf 1695823) (lf 130307497500845)) (node (node (lf 1216014783430647814) (lf 126455112319016) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 3288719401) (lf 990910679573102740) (lf 2056411)) (node (lf 18790645768) (lf 12550824091) (lf 123709890863261) (lf 3244315)) (node (lf 417827) (lf 12027736546106338197510) (lf 1044961022799544484) (lf 3342673))) (node (node (node (lf 13221798021) (lf 125353990062096) (lf 13221798021) (lf 13221798021)) (lf 1433773) (lf 16040714383) (lf 7047094321)) (node (node (lf 114909770817677) (lf 14362001475) (lf 114909770817677) (lf 114909770817677)) (lf 97318457409704) (lf 123709622509781) (lf 1153058960071049406)) (node (lf 33537050976269) (lf 4094074909) (lf 15101321431) (lf 3408169)) (node (lf 88255274414894044026257412) (lf 15637995657) (lf 127008828350631) (lf 3277151))) (node (node (node (lf 13355901063) (lf 15771861020) (lf 13355901063) (lf 13355901063)) (lf 7315234853) (lf 123709085556881) (lf 2023603)) (node (node (lf 10403111059) (lf 125358553464916) (lf 10403111059) (lf 10403111059)) (lf 1387137825643986964) (lf 6376087579) (lf 3350935)) (node (lf 121506572181645) (lf 175926021685296) (lf 1585320401457348688) (lf 3359031)) (node (lf 6912548903) (lf 745551) (lf 8121032805) (lf 3506533)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391859) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940888539839889416) (lf 7315496973) (lf 1941739)) (node (node (lf 9887797121271134789636) (lf 1925155) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7449600047) (lf 1531270608053633044) (lf 141303956300009)) (node (node (lf 99516339626117) (lf 15435915366) (lf 99516339626117) (lf 99516339626117)) (lf 1531963) (lf 6510321741) (lf 3522833)) (node (lf 999887088542466190) (lf 15369674949) (lf 59930430971973) (lf 3227975))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (lf 6789194545579406164104) (lf 6375989319) (lf 7449927759)) (node (node (lf 13892722831) (lf 12080144436) (lf 13892722831) (lf 13892722831)) (lf 3288719377) (lf 188022327492678) (lf 8255152189)) (node (lf 18790645768) (lf 4094124085) (lf 1008927827197264028) (lf 3440925)) (node (lf 1466531) (lf 15503909063) (lf 61029942616103) (lf 3473749))) (node (node (node (lf 4764803079) (lf 136349106503696) (lf 4764803079) (lf 4764803079)) (lf 1433763) (lf 53331750412305) (lf 1657385142991847472)) (node (node (lf 7674566190327676371080) (lf 15301640259) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3959857203) (lf 136904298930391) (lf 1126035162746568894)) (node (lf 10478164998020038606868) (lf 103916332548268) (lf 1843423) (lf 3522857)) (node (lf 125906229469349) (lf 15638143185) (lf 9076870068535266394278) (lf 3375457))) (node (node (node (lf 1140924423) (lf 12080021539) (lf 1140924423) (lf 1140924423)) (lf 12685025453) (lf 5839167571) (lf 1859795)) (node (node (lf 7748434236364146507923) (lf 136353669906516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103916265447589) (lf 16846135515) (lf 3547567)) (node (lf 8117288054694580748428) (lf 565315) (lf 141302345474265) (lf 3506487)) (node (lf 6912532487) (lf 1679555) (lf 136904835916005) (lf 3424615)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (lf 101716168335525) (lf 14027432077) (lf 1941613)) (node (node (lf 112710479126669) (lf 16644333688) (lf 112710479126669) (lf 112710479126669)) (lf 16040468655) (lf 121510330785989) (lf 1153058410315186392)) (node (node (lf 810733704834072708) (lf 16644923512) (lf 810733704834072708) (lf 810733704834072708)) (lf 4228341787) (lf 6241820701) (lf 3277077)) (node (lf 999903581216882830) (lf 117111747289221) (lf 13134568226422340206628) (lf 3195211))) (node (node (node (lf 10000343173) (lf 10939924496) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034123400) (lf 14027448519) (lf 16040911023)) (node (node (lf 1187857) (lf 123157382692916) (lf 1187857) (lf 1187857)) (lf 401453) (lf 122609976631447) (lf 208915397312572)) (node (lf 10537361555) (lf 4094124061) (lf 53332690034775) (lf 3227941)) (node (lf 55528357437477) (lf 127008023044231) (lf 13208364209916567371846) (lf 3408215))) (node (node (node (lf 9597689991) (lf 10469531676) (lf 9597689991) (lf 9597689991)) (lf 1925307) (lf 5436448785) (lf 1007667)) (node (node (lf 7674638256168252833928) (lf 876611) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550840499) (lf 16711885013) (lf 3187075)) (node (lf 86322065875085) (lf 1564735) (lf 14967038159) (lf 3309867)) (node (lf 125906229436549) (lf 972891882010476680) (lf 9076870067985174806694) (lf 3490145))) (node (node (node (lf 2751602697) (lf 1597603) (lf 2751602697) (lf 2751602697)) (lf 11611185293) (lf 5839151123) (lf 2040055)) (node (node (lf 5704425491) (lf 14362173526) (lf 5704425491) (lf 5704425491)) (lf 828761849185206420) (lf 14698569883) (lf 3457287)) (node (lf 8117414157133615890572) (lf 1614019) (lf 8302034753247350751392) (lf 3408193)) (node (lf 127004935774343) (lf 1794255) (lf 136904835915945) (lf 3211631)))) (node (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (lf 101716168335497) (lf 15906611405) (lf 893005)) (node (node (lf 918828891648401540) (lf 116559507521576) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040583343) (lf 990910679573217476) (lf 1153058409375531192)) (node (lf 14429642899) (lf 12685107355) (lf 123709890977949) (lf 3424537)) (node (lf 123705863938193) (lf 56630687948871) (lf 130307497681061) (lf 3342667))) (node (node (node (lf 11074117765) (lf 13087408144) (lf 11074117765) (lf 11074117765)) (lf 876589) (lf 14966972615) (lf 7449976881)) (node (node (lf 10035389090457605750796) (lf 15772057652) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 3288670225) (lf 9076798002144061571222) (lf 17249001711)) (node (lf 120407060603027) (lf 4094009373) (lf 123710025195735) (lf 3211559)) (node (lf 55528894341157) (lf 13356277897) (lf 13208364209366475784230) (lf 3539287))) (node (node (node (lf 10134610055) (lf 123155772080156) (lf 10134610055) (lf 10134610055)) (lf 4094042157) (lf 14027448465) (lf 1666398938913718322)) (node (node (lf 10134659219) (lf 16643981379) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 6241869907) (lf 3260675)) (node (lf 121508719730843) (lf 1564847) (lf 1843297) (lf 3424565)) (node (lf 1368103) (lf 1044953874766004360) (lf 57731273498665) (lf 3375461))) (node (node (node (lf 11342520455) (lf 14362632278) (lf 11342520455) (lf 11342520455)) (lf 15906218125) (lf 14698602707) (lf 2023639)) (node (node (lf 3556941829) (lf 126458870415456) (lf 3556941829) (lf 3556941829)) (lf 20804255794) (lf 53332555817045) (lf 3293449)) (node (lf 12819112087) (lf 1613893) (lf 9445746396616225063072) (lf 3522881)) (node (lf 1384489) (lf 5436448837) (lf 15638241449) (lf 3375473))))) (node (node (node (node (node (lf 548869) (lf 3506545) (lf 548869) (lf 548869)) (lf 26940786647049) (lf 7315497029) (lf 909419)) (node (node (lf 756683911430455428) (lf 15435874339) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449485359) (lf 51132995510293) (lf 3080313)) (node (node (lf 99516339626131) (lf 15301697636) (lf 99516339626131) (lf 99516339626131)) (lf 12416614568) (lf 53332555767885) (lf 3293455)) (node (lf 14966841495) (lf 14295867589) (lf 8634112179769926238370) (lf 3293509))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (lf 101716705222793) (lf 5436465223) (lf 130307833233612)) (node (node (lf 9731956871) (lf 11275165736) (lf 9731956871) (lf 9731956871)) (lf 3288719401) (lf 1761367) (lf 2056379)) (node (lf 2293780) (lf 16845856923) (lf 121510330736797) (lf 3277083)) (node (lf 811043) (lf 14430101703) (lf 1062975421309026468) (lf 3375445))) (node (node (node (lf 7231862348606289805445) (lf 126453501706256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417379) (lf 8781650092566125265038) (lf 1657385143260479568)) (node (node (lf 114910844559501) (lf 14362894422) (lf 114910844559501) (lf 114910844559501)) (lf 97318457409680) (lf 14564384981) (lf 1153058960070918334)) (node (lf 51129237020685) (lf 4094009373) (lf 15101321431) (lf 3424553)) (node (lf 99517413531813) (lf 14564335813) (lf 131407143297191) (lf 3293535))) (node (node (node (lf 13356032135) (lf 136349911810076) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 15101206673) (lf 2056419)) (node (node (lf 12013723795) (lf 126458065109076) (lf 12013723795) (lf 12013723795)) (lf 1387141674136010772) (lf 104576584825608357357961242) (lf 3416479)) (node (lf 121508719730837) (lf 21475344432) (lf 193520556818512) (lf 3408183)) (node (lf 56627600613383) (lf 876635) (lf 7047258153) (lf 3539301)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (lf 10920940892388331929608) (lf 14027432133) (lf 1958123)) (node (node (lf 86321394720901) (lf 1335403) (lf 86321394720901) (lf 86321394720901)) (lf 11879702695) (lf 12544200348022960848916) (lf 141303956299961)) (node (node (lf 117108525670533) (lf 15772467302) (lf 117108525670533) (lf 117108525670533)) (lf 4228358203) (lf 53332555702301) (lf 3391763)) (node (lf 999903581619568790) (lf 14295801989) (lf 57731139018789) (lf 3293511))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034123428) (lf 7449731143) (lf 7449927727)) (node (node (lf 11745222791) (lf 13087703092) (lf 11745222791) (lf 11745222791)) (lf 3288703017) (lf 188022797295686) (lf 7315628093)) (node (lf 1269787) (lf 4094124061) (lf 995415378645057692) (lf 3490077)) (node (lf 1859747) (lf 14430036103) (lf 57731273252903) (lf 3490133))) (node (node (node (lf 2617368583) (lf 10940022812) (lf 2617368583) (lf 2617368583)) (lf 1532079) (lf 5436465169) (lf 1657384043480219696)) (node (node (lf 7674638247921714299016) (lf 15302418532) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3557187603) (lf 16711885015) (lf 17249018081)) (node (lf 10478164998020038606860) (lf 103916332548252) (lf 14967070935) (lf 3162411)) (node (lf 125905424130181) (lf 15638077577) (lf 8781695141208057757862) (lf 3408225))) (node (node (node (lf 2751537159) (lf 12080930868) (lf 2751537159) (lf 2751537159)) (lf 11879686285) (lf 6107603027) (lf 1859763)) (node (node (lf 1220629) (lf 123159664394326) (lf 1220629) (lf 1220629)) (lf 101716973625493) (lf 14832853147) (lf 3358983)) (node (lf 8117414157133615939732) (lf 581699) (lf 141302345474257) (lf 3522871)) (node (lf 88859811084653856798556166) (lf 1794253) (lf 15638257893) (lf 3457383)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (lf 101716705222823) (lf 14832738501) (lf 893029)) (node (node (lf 95118293049477) (lf 98967321215016) (lf 95118293049477) (lf 95118293049477)) (lf 12819226791) (lf 121510330785941) (lf 1153058410315186360)) (node (lf 954848892909928580) (lf 8254906427) (lf 6241755165) (lf 3326229)) (node (lf 10805813393) (lf 125908377182341) (lf 13134550210374361710628) (lf 3244363))) (node (node (node (lf 11074084997) (lf 92368640737296) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034107016) (lf 14966989007) (lf 16040714415)) (node (node (lf 44533509398541) (lf 125356405981236) (lf 44533509398541) (lf 44533509398541)) (lf 3288702993) (lf 118211661586583) (lf 1711434935858593852)) (node (lf 12550643867) (lf 4094074925) (lf 53332690001999) (lf 3309861)) (node (lf 29139809902597) (lf 8486466157489704943750) (lf 13208364209916567371814) (lf 3424599))) (node (node (node (lf 10134560903) (lf 13087506460) (lf 10134560903) (lf 10134560903)) (lf 1053944579064430754) (lf 6510223377) (lf 811091)) (node (node (lf 1204243) (lf 1925187) (lf 1204243) (lf 1204243)) (lf 12148170899) (lf 16711950553) (lf 3195139)) (node (lf 103914386186389) (lf 516155) (lf 14967038159) (lf 3326251)) (node (lf 6641602578041397330052) (lf 1044949476048404616) (lf 1908841) (lf 3514795))) (node (node (node (lf 9740061023700435124228) (lf 14227767331) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 15906218149) (lf 14430150867) (lf 16712130791)) (node (node (lf 1946329093) (lf 15772336214) (lf 1946329093) (lf 1946329093)) (lf 846776247694688404) (lf 16846119067) (lf 3178761)) (node (lf 10805797015) (lf 1630403) (lf 9445746397716005191840) (lf 3440961)) (node (lf 783718705347707014) (lf 1794243) (lf 15638257833) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (lf 101716705222821) (lf 14832738445) (lf 892973)) (node (node (lf 918828892453707908) (lf 117659019165736) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452239) (lf 990910679573217428) (lf 2056315)) (node (lf 14429642887) (lf 16845873339) (lf 121510733455517) (lf 3473689)) (node (lf 123156108116112) (lf 56630151012359) (lf 128108474179749) (lf 3211601))) (node (node (node (lf 13221601413) (lf 116557896908816) (lf 13221601413) (lf 13221601413)) (lf 876591) (lf 16040714439) (lf 7315726417)) (node (node (lf 10035389090457605734408) (lf 136351522422836) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 401425) (lf 9076770979996205891734) (lf 17248936159)) (node (lf 14698111123) (lf 499757) (lf 15101321435) (lf 3227943)) (node (lf 55528894275589) (lf 14564335815) (lf 128108608413863) (lf 3391835))) (node (node (node (lf 11208351879) (lf 125354795368476) (lf 11208351879) (lf 11208351879)) (lf 7315267629) (lf 123709085573265) (lf 2056439)) (node (node (lf 10403094675) (lf 16644595832) (lf 10403094675) (lf 10403094675)) (lf 33538661720085) (lf 8255152219) (lf 3293443)) (node (lf 88521223348365) (lf 4228358193) (lf 53332690051153) (lf 3473717)) (node (lf 3154452519) (lf 647245) (lf 8121032807) (lf 3391845))) (node (node (node (lf 92918464454789) (lf 15033172003) (lf 92918464454789) (lf 92918464454789)) (lf 8707709976289488437388) (lf 14430134419) (lf 16577781975)) (node (node (lf 5704425477) (lf 15033262176) (lf 5704425477) (lf 5704425477)) (lf 20804157478) (lf 6510321755) (lf 3326217)) (node (lf 10403111055) (lf 55531042086981) (lf 1859683) (lf 3547567)) (node (lf 26940786663461) (lf 6241787981) (lf 16712016041) (lf 3408241))))) (node (node (node (node (node (lf 155655) (lf 3539313) (lf 155655) (lf 155655)) (lf 10920688686960707141640) (lf 5167947789) (lf 876643)) (node (node (lf 1155085) (lf 15436374118) (lf 1155085) (lf 1155085)) (lf 4228243495) (lf 1531274456545771588) (lf 25233924200)) (node (node (lf 117108525670547) (lf 15772450916) (lf 117108525670547) (lf 117108525670547)) (lf 16644513972) (lf 6510321749) (lf 3326223)) (node (lf 14966841487) (lf 15369609413) (lf 1876069) (lf 3342661))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (lf 128105521225897) (lf 6376005711) (lf 130307833036972)) (node (node (lf 113809185431687) (lf 15771959336) (lf 113809185431687) (lf 113809185431687)) (lf 3288719377) (lf 1540282755446358086) (lf 16846119099)) (node (lf 18790645768) (lf 9224227824150620029082) (lf 1008927827197329612) (lf 3293467)) (node (lf 1351843) (lf 15503843527) (lf 1062977070777794724) (lf 3391829))) (node (node (node (lf 1105927) (lf 9664552976) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 1712209) (lf 1657385143260479536)) (node (node (lf 114910844690577) (lf 15033172035) (lf 114910844690577) (lf 114910844690577)) (lf 1466419) (lf 136903762043093) (lf 1153058959534047422)) (node (lf 51131384569877) (lf 103916399665309) (lf 15101321423) (lf 3457321)) (node (lf 125905692598437) (lf 14027366537) (lf 135805189808295) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 11274616867) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234829) (lf 1008921229322190992) (lf 2056403)) (node (node (lf 12013756563) (lf 14227955796) (lf 12013756563) (lf 12013756563)) (lf 101716973740197) (lf 14967087323) (lf 3449251)) (node (lf 121508719730829) (lf 21475328048) (lf 193520556802128) (lf 3424567)) (node (lf 3154436103) (lf 12175328519692063703106) (lf 66527500738601) (lf 3359079)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (lf 10920940892388331913224) (lf 14832771277) (lf 1925347)) (node (node (lf 95117487743109) (lf 1925283) (lf 95117487743109) (lf 95117487743109)) (lf 12819243183) (lf 1531274456545656852) (lf 141303956185273)) (node (node (lf 117110136348821) (lf 136354877866086) (lf 117110136348821) (lf 117110136348821)) (lf 4094124059) (lf 6510321693) (lf 3490067)) (node (lf 999903581619568782) (lf 15369543813) (lf 59930162274341) (lf 3342663))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (lf 8560081976655523119240) (lf 7449862223) (lf 13503516619794991923246)) (node (node (lf 13892968591) (lf 116560312827956) (lf 13892968591) (lf 13892968591)) (lf 3288703017) (lf 119311441748119) (lf 208915397443676)) (node (lf 1270046982634954770) (lf 499771) (lf 1008927826794610844) (lf 3522845)) (node (lf 1351717) (lf 15503777927) (lf 56631493189671) (lf 3539285))) (node (node (node (lf 4765048839) (lf 92369446043676) (lf 4765048839) (lf 4765048839)) (lf 1925295) (lf 6510223437) (lf 1007715)) (node (node (lf 7674638256168252850316) (lf 15435874371) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 483379) (lf 15101272277) (lf 17249009888)) (node (lf 10478164998020038557708) (lf 103916332482716) (lf 14967070935) (lf 3195179)) (node (lf 99517413499013) (lf 15638143113) (lf 9076843046387410583718) (lf 3440993))) (node (node (node (lf 1140924421) (lf 548899) (lf 1140924421) (lf 1140924421)) (lf 15906250925) (lf 5704933395) (lf 1728691)) (node (node (lf 1946329107) (lf 125358687682646) (lf 1946329107) (lf 1946329107)) (lf 846777897163571364) (lf 16846151899) (lf 3383707)) (node (lf 8117414157133615939724) (lf 680003) (lf 141302345474209) (lf 3350935)) (node (lf 96218610196615) (lf 1925325) (lf 128108608659625) (lf 3506535)))) (node (node (node (node (lf 1335431) (lf 3473785) (lf 1335431) (lf 1335431)) (lf 97318121824393) (lf 15906480325) (lf 7315693645)) (node (node (lf 112710479093893) (lf 11274838056) (lf 112710479093893) (lf 112710479093893)) (lf 11745419407) (lf 121510599237781) (lf 1153058410315055288)) (node (lf 954862087519248530) (lf 12819341499) (lf 105180088500219139439820828) (lf 3375385)) (node (lf 15100813469) (lf 8412670172895966150788) (lf 13134568224772871192612) (lf 3260747))) (node (node (node (lf 13221568645) (lf 98965710602256) (lf 13221568645) (lf 13221568645)) (lf 385069) (lf 16040730831) (lf 1076488969238724782)) (node (node (lf 44533509398537) (lf 126455917625396) (lf 44533509398537) (lf 44533509398537)) (lf 3288670225) (lf 9076798002144061571270) (lf 208914457788476)) (node (lf 14698127515) (lf 4094074909) (lf 1576312652513886286) (lf 3326245)) (node (lf 55528894308389) (lf 14027382981) (lf 13208337187768711561254) (lf 3473751))) (node (node (node (lf 11208302727) (lf 116558702215196) (lf 11208302727) (lf 11208302727)) (lf 1417261) (lf 12396644407632502292496) (lf 811059)) (node (node (lf 3422724115) (lf 1597547) (lf 3422724115) (lf 3422724115)) (lf 12550824083) (lf 1794139) (lf 3227907)) (node (lf 103914386186381) (lf 516143) (lf 1827031) (lf 3375413)) (node (lf 8412490009117514285188) (lf 1044953874094915720) (lf 7047274597) (lf 3539297))) (node (node (node (lf 92918464454791) (lf 14228414548) (lf 92918464454791) (lf 92918464454791)) (lf 12684992653) (lf 14698586323) (lf 16712130775)) (node (node (lf 3557007381) (lf 136353804124246) (lf 3557007381) (lf 3557007381)) (lf 846777897163456660) (lf 9224371956933029675162) (lf 3227913)) (node (lf 12819112091) (lf 1728707) (lf 9445746397716005126304) (lf 3473729)) (node (lf 8486285992611741450374) (lf 1053962173398220994) (lf 16712016101) (lf 3309935)))) (node (node (node (node (lf 873787397950718084) (lf 3219847) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104984289445) (lf 15906480269) (lf 7315693645)) (node (node (lf 43431850270727) (lf 123156577386536) (lf 43431850270727) (lf 43431850270727)) (lf 8781505959783715618958) (lf 972894631594852500) (lf 1007707)) (node (lf 117657878806662) (lf 12819325107) (lf 123709890928845) (lf 3490073)) (node (lf 303139) (lf 56630687883271) (lf 1062977070778040516) (lf 3244369))) (node (node (node (lf 11074183301) (lf 117657408552976) (lf 11074183301) (lf 11074183301)) (lf 876603) (lf 13893165199) (lf 7315726385)) (node (node (lf 114908697059469) (lf 14227767363) (lf 114908697059469) (lf 114908697059469)) (lf 97318524493969) (lf 9076798002144061472918) (lf 17248936127)) (node (lf 981886983818403986) (lf 499741) (lf 15101321435) (lf 3309863)) (node (lf 88253503491431971867082756) (lf 15638143175) (lf 131407143526599) (lf 3178845))) (node (node (node (lf 13355835527) (lf 126454307012636) (lf 13355835527) (lf 13355835527)) (lf 4094009381) (lf 15101206733) (lf 2023651)) (node (node (lf 12013707411) (lf 117661971955796) (lf 12013707411) (lf 12013707411)) (lf 1387141674136125476) (lf 6376087635) (lf 3318163)) (node (lf 121506840682645) (lf 175926021685296) (lf 1585320401457348688) (lf 3506485)) (node (lf 56628003282983) (lf 630851) (lf 7047274537) (lf 3424613))) (node (node (node (lf 9731907717) (lf 15033720928) (lf 9731907717) (lf 9731907717)) (lf 1433647) (lf 14698569875) (lf 2039929)) (node (node (lf 5704687637) (lf 15772418144) (lf 5704687637) (lf 5704687637)) (lf 20804255782) (lf 53332555816989) (lf 3178765)) (node (lf 12819062935) (lf 55531042021381) (lf 6913040483) (lf 3178821)) (node (lf 22542605918217) (lf 7315529805) (lf 1117020816129425576) (lf 3441009))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24561cd8535094d 0x1584227853307cd 0x20543e749178ace 0xbda48dc71b1233) (w 0x247608581cf0692 0x247e08581c905ed 0x5a2490c46b0951 0x121a491c27104e6)) (q (w 0xf52492c6af0ca2 0x20943ee49278bea 0x12b2495c7fd1253 0x24b638b86ef0f62) (w 0x106404d492f8252 0xb2407f82e08137 0x24c62a984b68833 0x20bc3d849338cf6))) (q (q (w 0x16dc32b82fc926b 0x24e64178762926f 0x49417d893b8e2e 0x24fe07f893d8592) (w 0x1f344a0c8251045 0x25162b086af1287 0x251e03680710015 0x172a4a4c29d0161)) (q (w 0x1b024a5c6630cda 0x1c5a4a6c6610cce 0x194c17d494f926a 0x254e32c84a892a3) (w 0x12740208107003d 0x199c24e49558936 0x256616482fa92af 0x12ea4adc46b0911)))) (q (q (q (w 0x884178495d8cf6 0x4140b4495f85ea 0x198425f49618266 0x15041d284b98972) (w 0x25961c6849e92c7 0x25043fe49678222 0xcdc07b82e092d3 0x25b6181869892d7)) (q (w 0x22ba4b7c57f0b65 0x1ca24b8c8bd09a6 0x17f434d4729904a 0x1ec441787a492e7) (w 0x1d6c40a872a92eb 0x25de41287728e57 0x1f2a4bcc81f0f25 0x25d4245497b905e))) (q (q (w 0x1bbc404865a92fb 0x25fe40a875a9013 0x22bc23a855712b9 0x177432549819162) (w 0x1fb440187b69307 0x261e41287a6930b 0x204c34249898f9a 0x25ec3d8498b8dce)) (q (w 0x263e1d585ce931b 0x1de44c8c7d50fa5 0x1d624cac5651327 0x1d64171499792ee) (w 0xeac25e49998dca 0x267640a87a89337 0x12fa4cfc3850935 0x12fe33d8557075a))))) (q (q (q (q (w 0x7140e5890704a9 0xeb425c49a1834e 0x269618189729347 0x1dc24d3c5431345) (w 0x20bc41049a9905e 0x26b649c87709357 0x26c61b289af85f2 0x128a4d9c66305e1)) (q (w 0xb2417149b5870a 0x1f9c41787fa936f 0x1cb6374872c9373 0x20624ddc8250ff9) (w 0x1f4e3e986850dd2 0xf9c3a987c70f31 0x19dc34b49bd8482 0x270616a82f0937f))) (q (q (w 0x42400f49c38212 0x271e1d6801e938b 0x1d5612086e30ea9 0x27263ac88251021) (w 0x27364db89cb8d0a 0xd924e7c4750939 0x14941fb49d186a6 0x10341ec49d38a3a)) (q (w 0x20943ac49d587ae 0x224c46e801e93af 0x27663ea875e91bb 0x276e24582e30f5a) (w 0x27763f088030f55 0x12f24efc9890acd 0x41c25149e1875a 0xd9a4f1c3850a4a)))) (q (q (q (w 0x277c24749e5932e 0x27a63ea87ac93cf 0x271a4f5c3030d29 0x205440949c786ea) (w 0x1a0c4f7c77513db 0x20424f9c36513e3 0x1a1424589f5930e 0x6424fcc46b13ef)) (q (w 0x20bc3f349fb8a96 0x122a4ffc7db13fb 0x1d4c1204a018cb2 0x1a5e33986969407) (w 0x28162fa81f30465 0x4ee23f813b09ed 0x53a503c9f50d01 0x26b41b04a098a1e))) (q (q (w 0x1bbc3b182fc935b 0x283617087571417 0xb844bfc97f104d 0x143c1a186b3141f) (w 0x274c4aa4a1181ee 0x284e40a882693a7 0x271250ac97f0d65 0x185435b49c58222)) (q (w 0xf6c01a82f4942f 0xe14251840f069e 0x11dc23c83f7003e 0x13ac3384a198cde) (w 0x7c1fb82d51437 0x127c24e838d070a 0x128a4e2c9c51432 0x7c2928385021a)))))) (q (q (q (q (q (w 0x274c23b847907ee 0x287629289b49433 0xd9a50fc47707ee 0x1a41ed4a218572) (w 0x238a512c4471447 0x25dc4114a278b42 0x1adc514c36112ef 0x28b641287429457)) (q (w 0x28be3a288150ee9 0x189a518c20906ce 0x20743a64a33882e 0x28de1c585a2946b) (w 0x2241208a350dfd 0x28d635386708dff 0x27144e9810f143d 0xc0c0fa8243049a))) (q (q (w 0x271626986990352 0x12ec02080db003d 0x13ac277849b093a 0x20543da49d388ea) (w 0x1d9e40a87668f6b 0x1d4450fc80d0dad 0x9d43134a398016 0x8d251dc59f0b46)) (q (w 0x28f6313826f04ea 0x1d1209cc13902e1 0x29063ff8a3f902a 0xf9c0058a1f0f29) (w 0x290e4a186b2943f 0xb7a4bdc97b0ec5 0x20343ca4a458592 0x29263278592948f)))) (q (q (q (w 0x1652525c0930195 0x1b8c3704a4d836e 0x1b8e16a80ea8dc3 0x8d42d1826f1465) (w 0x28ce18181cb0b42 0x1642527c6a30ce1 0x1e9c3ee84870caa 0xdec2cf47dd8dca)) (q (w 0x1f342b04a51890e 0x29563ea87b894a7 0x4144e04a578ed6 0x296648f801f1383) (w 0x1ec437787cb0ac1 0x250c2b34a5b894e 0x29762ab86c09287 0x297e2b0899306c1))) (q (q (w 0x129a530c3390831 0x28a43594a6388d6 0x265e4cb83609453 0x1d8c17f4a6585c2) (w 0x290c2b04a678dde 0x1a4a534c3391487 0x1a4a535c6c90962 0x134c3494a6d898e)) (q (w 0xa3410a81f494df 0x29ce352825494e3 0x1ac253ac4d311bd 0xce41b38a7792ee) (w 0x29ee52b82fc94f3 0x1ac253ec2c9095a 0x2a0619c8a7f8c3a 0x12ea390c6eb0e41))))) (q (q (q (q (w 0x185453c4a838a9e 0x11542b24a858572 0x2a2630a86ae950f 0x209a545c0f910a1) (w 0x19442444a8d933a 0x209c3d68a8f8d66 0x1d6c3af86e70dd2 0x141c19c84190f5b)) (q (w 0x1b5c0054a9181fe 0x1ea42444a938db2 0xb8441386590dce 0x23ba3d4c7ad0d66) (w 0x2a5630986150b3e 0x6323d4c3390f51 0xca43594a97826a 0x1abc32982fc9533))) (q (q (w 0x2a7603981289537 0x1fe23d4c0ff0f51 0x2a7e19e832f0eaa 0x123a550c4050d5d) (w 0x24643a24aa381da 0x246610685670e8b 0x1db23a5c6eb0e95 0xb5400f476d8dd6)) (q (w 0x952552c2f1123e 0x3fc4db4aa783e2 0x1d8637587609553 0x1aba51cca390481) (w 0x1eb41704aab8c26 0x1ea419c80ff0ca6 0x9023d6c8950f53 0xd4c3654aad8ea2)))) (q (q (q (w 0x1abc5468488955f 0x122432886ae9563 0x2ac2559c7a51042 0x164255ac6530cb2) (w 0x1e541f34ab78c9e 0xd241a382548f2b 0x2a961818aa51573 0x28aa55dc9770d6d)) (q (w 0x241c36583530c2a 0x2af632886b29457 0x1b943d38823090e 0x20064018800957f) (w 0x159c3268ac18fa2 0xd4c29886ca9587 0x2b1e09b84f6958b 0x4aa564c6a30aa2))) (q (q (w 0x188c2d04acb80d2 0x1a9410983f704aa 0xa5436081f50d46 0x1a4c34a8a6b0962) (w 0x12c603281a906ea 0x1a963ac88250e31 0x34a500ca0105c5 0x1bac4034acd832a)) (q (w 0xbc2375c77b0c9a 0x3fc5454acf84e2 0x39e07382d89517 0x251a568c135064d) (w 0x4a2569c6d90dae 0x1c6249dc2ff1276 0x1b440054ad5930e 0xc0c52c46d18da6))))))) (q (q (q (q (q (q (w 0x296649a87568da7 0x1c743a3c8030e8d 0x12aa56cc20715af 0x11ac56dc125129e) (w 0x2b7e53d84aa95bb 0x9944de4ae18592 0xd5c35786b30c06 0xfec0d18653059e)) (q (w 0xbfc1b585350a66 0x121c2b0856705fa 0x1e943e588210ed6 0x1ec43dc86ef0dd2) (w 0x1ba623585070956 0x1ba2539c61114e5 0x492374c1db0732 0x2b962448ae395aa))) (q (q (w 0x2b9e35185510d95 0x2a54574ca0b1565 0x2a5455a4aeb8a0e 0xc0c34c83b915d6) (w 0x170c2de81db0cea 0x1ba454888b10a0e 0xdec54a4aeb8756 0x1e9c411848f0d5e)) (q (w 0x141c09287190dca 0x1b942988a5295db 0x1a7424487a70d96 0xa542838aed0ca2) (w 0x6a433a8aeb03ea 0x170c2e285bd00ca 0x1aca529c3ab0dd2 0x2a940fa4aeb867e)))) (q (q (q (w 0xdec2434aa58352 0x184c3288a5095db 0x285c35b86b311de 0x2bb2528c8230f4e) (w 0xffc1f38a9508da 0x10c454d88f31186 0x1f3c02885610ace 0x1bbc37386ed0ec6)) (q (w 0x2c09487170e36 0x1b7c36b8799128e 0x9043a887530db2 0x208c528833d065e) (w 0x21e446185070f4e 0x251c094443191e6 0x9043a886d90dae 0x1dcc510833d065e))) (q (q (w 0x227421886e50e32 0x2164552827f03e2 0x3b407980fd01f2 0x23d454888b114a6) (w 0x1ba4461887911e6 0x1940ed839906ea 0x10c61d585c30b7a 0x1c6a36bc13707ed)) (q (w 0x1b9e3ba86d9902a 0x3b409246e9824a 0x1c6e03481288ddb 0x2b723a8c46b15c9) (w 0x299c3b847a781f2 0x29460d48a70928f 0x29d2529c35305fd 0x26a43d84a678756))))) (q (q (q (q (w 0xb2417e49a986ce 0x2a561d588de94e3 0x159c07684f90939 0x2a6e38b87cb024a) (w 0xb82552c44707b5 0x2712576c6e50eb2 0x19433a8375074e 0x1a624e2c5c30b7a)) (q (w 0x2bc61818aef89a6 0xbf2579c5bd0cea 0x2bde2558af58cb2 0x2bda57cc3950b45) (w 0x27123b1c7630f62 0x1b9c09447b1849e 0x7d257ec36715f7 0x1940d48af30f62))) (q (q (w 0x1dc437787628f63 0x2a5415c833f06ce 0x10c43d881db0732 0x1bbc3b18a6695ff) (w 0x10c40ed83990ee2 0x158421389169603 0x1d8c37787cb0ace 0x1b7c3cc8a67122f)) (q (w 0xaa41aa82410ea6 0x2c041b383610566 0x2bfc44d83030d32 0x19d41cc850f067e) (w 0x22fc43a85bd03b6 0x299e21887b111ce 0x6a40f88ab90da5 0xcf419782408da7)))) (q (q (q (w 0x1b7c3b8875306ce 0x245c3b187990dde 0xe6415c83ab11be 0x76c47388bf10ea) (w 0x24c36b46df8862 0x20f40ca817302da 0xd9c03980ed0652 0x1c5c3b88129024a)) (q (w 0xe9c46f87630dde 0x1b7c27c82b90756 0x1b4c44d81f504fe 0xe641ba8a6710ae) (w 0x23a403281db0352 0x1aba36bc4310f62 0x289a36fc6e51046 0xb7c3098615035e))) (q (q (w 0xce43ab88210d62 0x2b8432887630dde 0x11fc52747538592 0x245e19c86b08f63) (w 0x76c2de85c30ea5 0x10c436b88af0732 0x289e07d812a8ea7 0x1d4e21887531529)) (q (w 0x6a41ba8a751431 0x5b2527c8f500ca 0x134c50c4a678266 0x286603281a906ea) (w 0xb8453ac6530d65 0x1b943ac8823152b 0x1d662b387cd0dcb 0x16844aa84f91455)))))) (q (q (q (q (q (w 0x29f410984690a62 0x134c527869915c2 0x182c30881f50756 0xe641ba8a19049e) (w 0x1940ed81a90cea 0xce42e185c50b7a 0x10c63a98431074e 0x208454d855d0d65)) (q (w 0x19443b184d30dde 0xe645708a7d08d2 0x1bbc1d588588ddf 0x10c419c875303b6) (w 0x10c407b8a0c8863 0x10c616481db0672 0x49438f89d905c1 0x12b44c685648ddf))) (q (q (w 0x27661ca84a292ab 0x22d430a833f0d6d 0x1a422383db0716 0x1c5c3e581290ace) (w 0x2144417850f1042 0x22c445d8a190ec6 0x1b5c1cc81db0862 0x16f426983ab074e)) (q (w 0x1d7c54a44318ea6 0x264c2b346d79056 0x28ae41787408ea7 0x62a527c13702d9) (w 0x265c16f4a9b81ba 0xf9c4bc87c0932f 0xc6c1a549798a72 0x2c614b80b08637)))) (q (q (q (w 0x12aa57fc2b706cd 0xc061808a5794ae 0xd42580c82b1511 0x4921a6c34d048e) (w 0x16443578351890a 0x2102581c5e50c2a 0x6bc066820700e6 0x2c162cf85a3083e)) (q (w 0x1f6c15c8b0311f2 0x195c41087170e82 0x11ac3b18adf105e 0xf0444f88e111da) (w 0x29bc26a83bd0772 0x1a8c21d869307ee 0x29ac36186c90d3a 0x7d41278297052a))) (q (q (w 0xdd41cc81a903b6 0x23e221dc06514a2 0x1ac430986150b42 0xce43b1882f1042) (w 0xe6426a88ed1166 0x29460ed869d0d26 0x1b024a3c94706c9 0x84c5288a6b8a96)) (q (w 0x170c218843b13d6 0x29be2e286750b7a 0x29bc4768a7d1165 0x76c52886c10a62) (w 0x10ec10989eb0732 0x16f42e185c50862 0x283c3584a518cea 0x185416480ff0672))))) (q (q (q (q (w 0x132c45988e111f2 0x184434e84b10d26 0xec453685570d82 0x19d421d89eb14a2) (w 0x10c42e285c30b7a 0xec62de86750d2a 0x81a21dc4d50d25 0x15142b944b19446)) (q (w 0x283e20b85a093d7 0x1d2c1044a238b46 0x216c50c88e094a3 0x10c447f80f701fe) (w 0x29b637483669433 0xb2450c89e505c1 0x1b341d382b90672 0x2c1451d4a6f8762))) (q (q (w 0x194c32b8b0311f2 0x1d043ed846b15be 0x20bc47088210e2e 0x27141e083bd0772) (w 0xe641d588ed0ec6 0xae447f85c30b7a 0x76c0fa8297051a 0x22cc03281a903f6)) (q (w 0x10c41d886cd14de 0x6bc20884b0852f 0xef651d85a30b3e 0xe3c1fb87b1003d) (w 0x2c0c47c83bd070e 0x2b7c16386530cae 0x1c5c3a087db08d6 0x271441788e11042)))) (q (q (q (w 0x19d40d488ed0ec6 0x16f403283750732 0xe9c15c88ff0b86 0x1b3453788b303b6) (w 0xeac14b84310762 0xef619f8366852f 0xce41648a191419 0x12c61d886cd03b6)) (q (w 0x1b4c47087a710b5 0xe6425888b315e6 0x227c47f806506ea 0xec43668431052e) (w 0xec436688ed074e 0x155c25d42978862 0xa5e1d582968763 0x12c63ad8a130d6d))) (q (q (w 0xb8c2dec6570b25 0x1b4e26386988b87 0x12ac3adc6550b65 0x3e4289895a8ec7) (w 0x1ec626589be8f4f 0x342057c0af031d 0x144c244482f8152 0x17ac2c185ce937f)) (q (w 0x2440b949c58cea 0x28663198254941b 0x12da537ca130fbd 0x122253ec47b0a76) (w 0xbc24bac92112ea 0x1c840914af381da 0x1ac44d587e68247 0x26ae2bf86150b6a)))))))) (q (q (q (q (q (q (q (w 0x1a623c0c81f0f01 0x2c1626a8b038bee 0x208a583c9850955 0x14b42b84a2d945a) (w 0x2c2e32a85b69613 0x26e632389b90b65 0x191c3ffc8150ffd 0x191a3f5c5b50fd6)) (q (w 0x2c3e2c98b0d9256 0x195c3ea87ef0b6d 0x193c2d947b98f72 0x12ac3dc83009623) (w 0x1ee622f857a8603 0x16423efc8150fbd 0x200c3f6481593ba 0x2776291857a8fdb))) (q (q (w 0x1ac23f3ca2b0fcd 0x18a43604a2b8c2a 0x1f8640187e09627 0x2c5633a85eb0d31) (w 0x2c5e0ed83990b9d 0x284e3598a131025 0x2c2c2554b198d02 0x2c6e49a880e9617)) (q (w 0x11ac58ec6810952 0xcc01a82f6963f 0x1a044fa84889643 0xa5403081f493eb) (w 0x239423588f09647 0x2c9e02c85ce964b 0x25a635789690c99 0x2a362438a8d0d5d)))) (q (q (q (w 0x173a594c66d05dd 0x19b41794b2b8cf2 0x1b86370800a965b 0x1912597c5430971) (w 0x2940684b318ffa 0x2cd628986b29667 0xbca59bc5130d6d 0x18a43614b3983a6)) (q (w 0x2cf62bf85b49677 0xf6259fca07137d 0x2b3c1794b41875e 0x1ffe3ff8812959f) (w 0x191a409c54312b9 0x1b2a411c8231376 0x29da4ddc3530c52 0x1df43bd4b438c2a))) (q (q (w 0x2d162bf85b68ef7 0x210a5a3c0ab0889 0x3408a4b498576 0x11ac4ba4b4b802a) (w 0x2d3613785a092eb 0x2d3e30a8abb06c5 0x2d4634289ef06c9 0x1b125a9c33f10bd)) (q (w 0x194c34e82fb06a6 0xf9c523878296ab 0x185430d8a478706 0x2d6633285a496af) (w 0x29cc12a83590d89 0x1b1c32e86c896b7 0xec13981d68d8f 0x252622189488d93))))) (q (q (q (q (w 0x2c204dc03d0135 0x6a459140b180ba 0x1b260d386c89647 0xed216cc1ab05b1) (w 0x183431b43b586ea 0x16161bc85848c6f 0xe5a240c3770901 0x13244b1439786e6)) (q (w 0x7d60d481f492c7 0x7da0fcc1a903f1 0x182c31241f78352 0x189e30586268c4b) (w 0x7520ebc1a703ad 0x69c0ec41d5834e 0x39e19180e683b3 0x7b2191c6770da5))) (q (q (w 0xdac1c141ed8342 0xe861b683a08707 0x6fa1d1c36d0745 0xdac1c041bf833e) (w 0x18be302862e8703 0x7022c0c6070b01 0x67c0e141c1833e 0x1b4e26489a68387)) (q (w 0x281225fc11d097d 0x182c51e49a780f6 0x274e1fa89d2940b 0x26aa51ec60316ad) (w 0x1b7400549ab8bae 0x1b5636a800a8dbb 0x142005c6db0015 0x1bc402846db8de6)))) (q (q (q (w 0x1bc638680d880a3 0x90206cc70f01b1 0x1d3c12046f38e9a 0x1c363c883e68483) (w 0xf9a387c79307cd 0x1e641f3474d8f2e 0xf9e3cd83e68e9f 0x1602272c7bd09c9)) (q (w 0x202c32d45818fb2 0x1bc641286f08cb7 0x196a272c82509c9 0x200c384465b904a) (w 0x1b6e40186da8e13 0x36238fc7d50e3d 0x1df439740d98faa 0x1c2e3be870a8e5f))) (q (q (w 0x1bca39cc81d0e71 0x207438646f3903a 0x1b5640f86d48e1b 0x1c3a120c81f0481) (w 0x203437b470f903e 0x1c4640687108def 0x1cf2399c80d0e65 0x20343c1473d901a)) (q (w 0x1e0e406878a8efb 0x2a37cc7f50df1 0x1fd43a6400b8fea 0x1bee3e386fa8e9b) (w 0x1c12380c7c70e01 0x1f1c39347058f8e 0x1e163e387848e4f 0x1e823c5c7c70f19)))))) (q (q (q (q (q (w 0x1f1c3e2478d8f8e 0x1b763e386dc8f23 0x1c1a3a7c7c70e9d 0x1dbc39b47078ede) (w 0x1bf63b786fc8e6f 0x7a38ac76f0e29 0xfc400f476f91b2 0xdde1bb801e87e3)) (q (w 0x7a1b9c373003d 0xda400f479391ae 0xdd61ba801e86d3 0x7a1bcc379003d) (w 0xfd400f43eb87d6 0x1e5e44c801e87eb 0x7a3ccc8cd003d 0x231400f479b9182))) (q (q (w 0x1ef6468801e8f43 0x7a3e2c8c9003d 0x20ec00f47c7915a 0x7e42a801e8fab) (w 0xfda00ec01d07ed 0x4c1fb47d990e6 0x6600c83f68027 0x1dba1fbc88f0fb1)) (q (w 0x6b42c2476f911e 0x39e0d580e68b0b 0xda23c9c88d0f25 0x6b41bc436990e2) (w 0x16060d2858086f3 0x1e623cbc8690f2d 0x21dc3cd47999106 0x1e8643d87a08f37)))) (q (q (q (w 0x1f123dec8870f79 0x21b43e347c590fe 0x1f5641987d48f8f 0x274a00fc84d003d) (w 0xdac51e47d98cba 0x200e2fc8a328feb 0x16922e1c1b70b85 0x203635b880b8c26)) (q (w 0x237240ec9f106cd 0x244c0098019003a 0x20964948592903f 0x2a141b3864f0ee6) (w 0x20ce2f281b70c2a 0xd9c41dc6e50ee5 0x215608083370a26 0x1d843ef85bd05bd))) (q (q (w 0x1854358882d104e 0xbea2dec1b70bca 0x151c00c48738eda 0x272417048998a7a) (w 0x230616488ad8d06 0x23160e582d505e5 0xd82464c37b093d 0x26f2466c68313de)) (q (w 0x1654301825d080a 0xaf44f948d18b26 0x23662f188b491af 0x21424e9c5e311c5) (w 0x1a124f8c339067e 0x290432649ef93de 0xaec0398455041e 0x28f63f085929467))))) (q (q (q (q (w 0x16f416f864f0eba 0x290630a81b70bca 0x20ca4f2c9e505bd 0x2902419c2b90672) (w 0xbea2dec5bd0ca6 0x131424f4a41858e 0x2d5e01f82ee950b 0x6e45aec77f0701)) (q (w 0x2d7e2c985910e1a 0x1a7c283850b0892 0x28ac35b864d0c9e 0x1ddc49489411002) (w 0x18542f283670ee6 0x1b240b94b618572 0x208c3574b6385ee 0x1b14363869d0c52))) (q (q (w 0x164c32786ae9047 0x208a5b2c9291282 0x1dcc1b283530aae 0x18542f2867b16ca) (w 0x11b450f48238572 0xa2c3aa4a1f88de 0x20041f383650c8e 0x1ebc3d5869f0ef6)) (q (w 0x2da656a848e96cf 0x2dae30b844f1585 0x6cc143830d1379 0x8341b3836508da) (w 0x1d1c3ba8489041e 0x1c6438e86d9130e 0x2d9c4044b6d8256 0x1c40368a1f0912)))) (q (q (q (w 0x17945598ab516da 0x191a5b3c6150572 0x1a40694b6d8c52 0x7ec0d786c9041e) (w 0x112422783e696df 0x185e30b864496e3 0x2cf25b9c0f50255 0x7ec1844b7583c6)) (q (w 0x2de61698ad096ef 0x191a5bdc2cf1471 0x8225bec6030c0a 0x3aa5bfc1a1033e) (w 0xb545c0c47d0236 0x2e1608281331707 0x4925c3c7210251 0x3cc0924b898e42))) (q (q (w 0x1c403686e09717 0xbea5c6cb8b0252 0x1d1c40b4b8f85a2 0x2e4e3ff86889723) (w 0x2e562f485e51211 0xbea5cbc4fb090d 0x155c3654b998cb2 0x2e762828b6a9737)) (q (w 0x1c4a5cfc11b06f1 0x4741b9400b8016 0x1c4e33182d50976 0xbd45b7826903ad) (w 0xe342b085310e26 0x7ec24e849f09f2 0x264440d874b08ea 0xe02389c4c51032))))))) (q (q (q (q (q (q (w 0x2dbe2c885930372 0x2e8608784c50939 0x4925d1c557096d 0x2b4c5564ba581de) (w 0x16da569c357170e 0x2ea62bf8ba783c6 0x2eae084811106d1 0x24ca5d6c3a907a5)) (q (w 0x44424e4933874a 0x2ec607786dc975f 0xbf25d9c77b06cd 0x1fc0694bb583c2) (w 0x1e45994bb7811a 0x2ee622785669667 0x19125ddc2050255 0x164c4404bbd8c0a))) (q (q (w 0xbf25dfc19f034a 0x268a5e0c1a10346 0x18542c849a3823a 0x2f0e1b583711196) (w 0x1ac25e2c5070acd 0x2dc25e3c6030c12 0x159c34f83110eaa 0x2d925e4c6b70d5e)) (q (w 0x2dc25e5c6150a0e 0x52c2b0856709c6 0x285a271c50901f2 0x10bc2b24a178a0e) (w 0x2df45b883e70c96 0x193c34f8b5e979b 0xd941458bc896bf 0x2f2c30a81b30c8e)))) (q (q (q (w 0x2f3e2838b7d1282 0xcbc19e8b8b15a5 0x1c843bd836706ca 0x2dfc40889291786) (w 0x20045be881b0e96 0x2f32569c689102e 0xa2c3aa8bc909fa 0x191c197833d089e)) (q (w 0x18541b383650c9a 0x2dfc5be8ad311c6 0x206c3a5877b0572 0x200440c89911282) (w 0x20444948bc3102e 0x1aba569cb950d12 0x2f265e48bd18c12 0x21725e9c6410acd))) (q (q (w 0x13e4287849d021e 0x278608e89e097ab 0x83c2cc80710701 0x18bc145836497af) (w 0x1dfc3f98b6f0afe 0x1abc27e870d0e1e 0x191c224844f16be 0x24a43bd86150c9a)) (q (w 0x2df440d88111282 0x2d7e34488171002 0x1c4a5b7c5550971 0x1dec1b38329032a) (w 0x210c223881b1106 0x20644c8856708aa 0x1c4e42e810f0d12 0xccc5ecc6a10d65))))) (q (q (q (q (w 0x2f3434f8aea8667 0x206c3a58b7f0eaa 0x113c40b880116fa 0x20644c885670c3a) (w 0x1a2440889410666 0x70c36e873495d7 0x824106807100da 0x2e965bf8ba503ba)) (q (w 0x25045e48aeb0e25 0x206c3a58b7f1022 0x2d7c34488191322 0x19ec3654aeb8906) (w 0x187419e86b6979b 0x1c4c5d28aea97b7 0x1c843a5894117b6 0x120c15c8b5f1036))) (q (q (w 0x20444948bc315a6 0x2f5416d8b950d12 0x11d415c8b5f098a 0x24a45e18ad30906) (w 0x1c4e5ca86891022 0x23bc15c8bcf16bd 0x20045e1871310f2 0x205c3bd89291322)) (q (w 0x1a2440d88111032 0x2ccc46e4713972a 0x23242c84ad3976e 0x243c46e857f0212) (w 0x11d44b383ab075a 0xf4c0768aca9193 0x153440f8385093e 0x2bae33d8933096e)))) (q (q (q (w 0x3b45afc30905ed 0x208c19e8b67035e 0xca432783110d9e 0x7ec2ad86b70d5e) (w 0x2e7446d89111122 0x185447b8ac30892 0xd941a986c69047 0x158431485310d9e)) (q (w 0x1dec40089910c8e 0x208c41688291056 0x207a411c6150ab6 0x1274499851d0a4a) (w 0x2e960878475098a 0x2f3e31681df0fd5 0x1adc5d2833f10c9 0x2e96475861511ee))) (q (q (w 0x2f5608d811d11b9 0x2324326844715d5 0x20a439087df1002 0x13145d2882d104e) (w 0x2e5441188eb08ea 0x1c4c484861511ee 0x11d45d048238572 0x143c47588651193)) (q (w 0x23dc41184f90a0e 0xdac24347138e26 0x1b4094482386de 0x12da5d0c72115d7) (w 0x1e1a5d2c67d0756 0xdac01683810dc2 0x11d426284ba97b7 0x2f7e303859297bb)))))) (q (q (q (q (q (w 0x2f86141828105fd 0x1ada5e8c60317a1 0xdf43ee4be384b6 0xcbc5ec4be58c3e) (w 0x2f9e55b86ae97b3 0x40a5f4c61f07f6 0xa0459e400b8016 0x3f40954281850a)) (q (w 0x1f8440b4beb80e2 0x15fc343859317db 0x10ac21785b297df 0x2fce3c3838097e3) (w 0x4a45fac7211035 0xfec1c04bf78d0e 0x2fee1a982f897f3 0x2f6a5fec57f0b21))) (q (q (w 0x10242c84bff890a 0x300e5fa86889803 0x2f7a602c3ab0b91 0x96c3584bdf8c06) (w 0x2adc358425b8c42 0x301e0218372956f 0x96e3108a4904b5 0x1e62604c0ed05e9)) (q (w 0x302e009801d0032 0x1b125f1c25d17c5 0x1c41074c0d8d9e 0x13144cd4c0f8372) (w 0x7fc17e4c1188ea 0x1dfc36e8bd705a2 0x303c5bf86f31406 0x304e38f812497af)))) (q (q (q (w 0x305638e87470419 0x305e0958ad7041d 0x306623a810f0941 0x1642603c1a7180d) (w 0x22fa60dc6030c0e 0x10542954c1d97ba 0x1fb440b4c1f893e 0x22c05c4c218d0e)) (q (w 0x2e600e83748117 0x308e1fd83ff1249 0x28e2612c44707b1 0x246c0944a39867a) (w 0xa8c1568a02984f 0x4c00c87a09853 0x2b4a615c8f5003a 0x28bc1064ad3832a))) (q (q (w 0x1f2429c4a2f86ca 0x7741ab8a2e8a73 0x30be33286ca985b 0xd82618c46d090d) (w 0x4aa619c6d90eea 0x1f9c10646e78dce 0x30d653785908fcf 0x30de30f83fb0d5e)) (q (w 0x176c5ba842d0b6d 0x2e9261cc1e30afe 0xe825d2c4c508ea 0x30e42db8c3b8f1e) (w 0x1f2c39089fd171a 0x2e840f1857f0fae 0x2b5c1054ba18fae 0x4a456a84869873))))) (q (q (q (q (w 0x30f600c8c0695ab 0x172261fc6650b95 0x1fc2620c6c10cca 0xcfc5144c438eda) (w 0x29dc1b04a298a1e 0x30b61518c2c94ef 0x4a25cbc46d172d 0x30e639981c31872)) (q (w 0x311623a84c70939 0x16da623c9930ac1 0x176c2bf81e30fce 0x2b5e56b81288fcf) (w 0x18543264c49841a 0x313628385609897 0x1582627c4510acd 0x69c1774c518a1e))) (q (q (w 0x19a41794c538356 0x4ac48d856498ab 0x141c30a87dc98af 0x43c088801e98b3) (w 0x164262ec11d18b7 0xeb405c4c5f9252 0xcfc5b040b9874a 0x112454f862e98c3)) (q (w 0x191c0f181dd16c2 0x2f0c5df8b7d0c9a 0x24e4494880105fe 0xd943b887730eee) (w 0x2a7e2f282b90c2a 0x1dc45dfc93905f5 0x31961b0865318c7 0x1742633c33f1452)))) (q (q (q (w 0x31a61d58ba50d7a 0x158a635c10906e9 0x259a636c64d1582 0xe241ed4c6f88ea) (w 0xbd2639c46118e3 0x6ac0d3832918ba 0x1e641ba8b6118c2 0x12dc08d83690f26)) (q (w 0x317623a8bdd18de 0x15fc0f1862b0fd5 0x142c27e88e507ce 0x31d630a85e50a0e) (w 0x2504365869d0d5d 0x16dc3f587e90c52 0x18542f2857f03c6 0x5f422380ca98ef))) (q (q (w 0x42c04681691586 0x1ef4422819500fe 0x18542f28c7710be 0x31d443a875482fb) (w 0xca419e817d0a0e 0x31da0bec2b916c2 0x31e645f88cf0a0e 0x181c48581e30fd5)) (q (w 0xd5c63c817d0c0a 0x185454f835306aa 0xeac0bec5e50572 0x12ec25b811b0732) (w 0x7d263cc4bf0aae 0x31ee1d585cf0c66 0x1d5463d8c751791 0xd9c5bf8bc3067a))))))))) (q (q (q (q (q (q (q (q (w 0x1d2c49489411322 0x201c3fe88050ef6 0xd5c36586290c8e 0xae40fd835306aa) (w 0x1aba63ac6150bca 0x31d454f4c7d8d3e 0x25044c88bc898eb 0x239c3fe88050a0e)) (q (w 0x8ec11e88d316fa 0xae430a8c751112 0xdec552423d8bca 0x8f2444c4870ace) (w 0x31e411ec6670cd6 0x2e2a552c4bf0aae 0x82436e87490e3e 0x1ccc61c81c300da))) (q (q (w 0xd9a3a4caad1406 0xcf430e8b8b9576 0xd541ab87489873 0x177c0f189470e93) (w 0xae425b83ab1206 0x31d64658881120a 0x240c2ef81e30e91 0x7ec1a986cb18f6)) (q (w 0x232c44089050572 0x261c4c8888898f7 0x31ec1b287730ef2 0x31d433384690cd6) (w 0x1e64010807f1872 0x21744218507170a 0xb6c15c8aa511c6 0x12fc2ab868f0cee)))) (q (q (q (w 0x155c25f8c5d099a 0x2a963898677099a 0x143c63dc33f1715 0x320615c8c7f8c2a) (w 0x1b644c88b8d09c5 0x1dcc3ba87790e52 0x232c471833f06ce 0xae464089051102)) (q (w 0x12fc62e8aa509c7 0x1c4c26686770aae 0x24c61d28930954b 0xf625c6c07907b1) (w 0xe5c1eb4c8188b6 0x42462d4c8393aa 0x172414c81f498b7 0x1fc6394c858b9e))) (q (q (w 0x321e4c4848e98e7 0x32261ec89d508cd 0x320a645c60f0b09 0xdc1e84c8d810a) (w 0xe5c1e84c8f87b2 0x18542838ac29923 0x3172649c5e508aa 0x19dc23a89e10aae)) (q (w 0x1f3c5e249e1899a 0x8f262ec1290db2 0x3174471423d8cee 0x19dc11e84b698bb) (w 0x3234647844718ba 0x1cc26681fb0166 0x1f9c64988e4847b 0x78c48c47e780e6))))) (q (q (q (q (w 0x240c22a85070bbe 0x1f9e03987e711c6 0x12fc11e83990756 0x8f615b84cd0aae) (w 0x8f248ccafb06c9 0x1c4c3478aa513c2 0x1a3e4f08712847b 0x127a552c1e3128d)) (q (w 0x78c5174c5d8212 0x314c1948b60991b 0x324e1bb83690f26 0x122264ac3290d6d) (w 0x1e624c4c5611312 0x2d5c1784c939926 0x6bc0f1820896af 0x32665e18b60992f))) (q (q (w 0x20045be87731252 0x326e15c83670eee 0x30e40f1874905fd 0x232c47189030a0e) (w 0x20045bf8b7d1936 0x1dd43bb8939147e 0xca415c83670ee2 0x11f4649802116ae)) (q (w 0x175416d84b70cde 0x155c33b86990be2 0x1d2638984cd097e 0xae463f87e702f9) (w 0x1f9c63c417d8f32 0x19dc271c4e30fcf 0x1a642f882b9099a 0x31d263cc677099a)))) (q (q (q (w 0x31d647185071872 0x5f401082b918f2 0x17c416d895d0236 0x1d241cc84bf0aae) (w 0x19dc11e86990d1e 0x16e20bec713099a 0x1adc0f185670c72 0x326447189030a0e)) (q (w 0x2504400899116fa 0x1ddc3bc89fd1252 0xae41b387710ee6 0x11f46498b570652) (w 0x1d241cc817d0cde 0x8f434c85f10baa 0x133425f868f0cee 0xa6c31b417d8e26))) (q (q (w 0x1a3e02a83d2847b 0x1e4c3cc8c610fcd 0x12dc08d839906d2 0xae42ab84bf12ba) (w 0x1c4c2f884cd0cee 0x278426686770d26 0x138a3a4c71302fa 0x155c25b83990572)) (q (w 0xb6c15c855718ea 0x133433b86930be2 0x84389817d13c2 0x2a7c48144e38e92) (w 0x1dc449c82ff03c6 0x155c362835306ca 0x17c427186670572 0x5f426686770d26)))))) (q (q (q (q (q (w 0x7f432344e38e26 0x7f64008593167a 0x3223a4c47d06ed 0x19bc17a47e7814a) (w 0x43c0b9849d0d92 0xe9c31884448d93 0x31dc1ad82c293c3 0x32c47883990122)) (q (w 0x2ac4f083d901a2 0x2b0c61584470ab2 0x1b2427c85250a3a 0x1a4039883f032a) (w 0x185415c85e503f6 0x108c61546c991de 0x128c1f38477070a 0x13e428584fd093a))) (q (q (w 0x20b24f0c8f31186 0x2d5e34f86af170e 0x1d544f08ac316e2 0x134c08786c9185a) (w 0x1794389867310f2 0x318442c86150572 0x2d8419e832f0652 0x138c46188f311de)) (q (w 0x2ac43278b668d93 0xd5c5564b678c2a 0x2d9c0798a93153e 0xcbc038806d143e) (w 0x11245ce8b61067a 0xae430a85071586 0x2d5c4de4a9f8bca 0x2b0c2248a9f185a)))) (q (q (q (w 0x1b2446f8507173a 0x18545b0832f067a 0x230c43c85e50572 0x1b2627188ef11e6) (w 0x2e1c3ef8aeb17ad 0x209c3b687210e96 0xf9c34f86af105a 0x134c08789e116d6)) (q (w 0x216430a88c311be 0x278647988790eaa 0x2e841068a2d1791 0x18b44f08507153e) (w 0xcbc19e87eb0c56 0x31845b0857f03c6 0x17c447882b90c2a 0x21e438986c90baa))) (q (q (w 0x138c47788f31186 0x1c4e07c89be8d93 0x159a4f0c7d30ac1 0x28b622387d38fa6) (w 0xd9a54fc28106c9 0x208c45f4b57867a 0x2dae39981be96cf 0x2fc42b24b9d8056)) (q (w 0x1f8c4f484869743 0x30dc2c886511793 0x24925ebc3fb0c3e 0x25044c3861f06fa) (w 0x2dae5b58592924b 0x2fc61ab81e905f1 0x1b74616c1eb05f9 0x10942d94c379406))))) (q (q (q (q (w 0x2e865d08c618852 0xc60688031019d 0x207263ac2b106cd 0x7ac2db4c778562) (w 0x153425b439d873a 0x31fe408868498f3 0x3f42474c93930e 0x194458c4c9986fe)) (q (w 0x27b64f686809633 0x172a64dc5610f9e 0x19cc2e48c9d852e 0x14bc1f68528993f) (w 0x14be4c888188a53 0x15e2650c38b03ad 0x1a5a651c54908b2 0x58c04e46978d9a))) (q (q (w 0x3441368039083a 0x11ac4fa40398196 0x1edc400864482c7 0x329630a8ab693eb) (w 0x2c9a35ac61f0d69 0x30d435b4b2780ae 0x12a261ac3390c2a 0x22824c6c561131a)) (q (w 0x11543264ca78bc6 0xaf422a8ac29953 0x192c56085669957 0x32b629889a29583) (w 0x2632537ca6f0d6d 0x3282657ca430ca2 0x2cb42d14ca1871a 0x32ce22383d49963)))) (q (q (q (w 0x32d6368877f0705 0x24824a1c9430d6d 0x10c42e54cb7926a 0x203c34044318b92) (w 0x17ac2c1859e9973 0x12f265ec6131977 0x4143cb4cbf88ea 0x134c65084a29983)) (q (w 0x44408487969987 0x17ac2c18430998b 0x26142db4cc78cea 0x13341d583d09993) (w 0x333623a849a9997 0x17dc667c4cd0d31 0x334e0d78b6499a3 0xe2c24d4cd585ee))) (q (q (w 0x130c4e74cd7899e 0x24d44fe8762939f 0x336640a848a8ec7 0x2ce266dc9350955) (w 0x175c2c94b398216 0x42c6604cdd8afe 0x337e238898c9983 0xd9a670c4fd0a66)) (q (w 0x339619e8ce397c6 0xbec5c781e916f5 0x1a3c4b14b7b85fe 0x126428f801908b2) (w 0x1222347c3ad0a32 0x1a1226fc4d909be 0xdb4673c4ab1636 0x2fb43404ce986de))))))) (q (q (q (q (q (q (w 0x232c2f18bc319d7 0xdbc07f89f699db 0x24e44074cef86d6 0x33ce17d8cf18d0a) (w 0xb8267ac5830ce1 0x304c3af4cf78592 0x1bbe07b86ee99f3 0x10424e4cfb866e)) (q (w 0x2da40924cfd8936 0x33fe07c850916d3 0x33fc46386cd0ae9 0xdac0ba813710a6) (w 0x38c1b48cfd117e 0x13b433b84f10976 0x261c243417589e6 0x5d6266817489e3))) (q (q (w 0x1dc267fc5071045 0x134c67e4d0199b6 0x127406e83689a07 0x13b427984d31a06) (w 0xdbc1b684aa9a07 0x1c8407c81249a0b 0x214c68287bb1a0f 0x340c45f4d09826e)) (q (w 0x144c4114d039a12 0x5d468188c29a13 0x340e6498cfe82eb 0x32e2685c80f0d09) (w 0x1040894cb9926a 0x13cc24e849b01ba 0x12ac4614d0d89da 0x130c67488c29a1f)))) (q (q (q (w 0x4341c684a29a23 0x343609b8d0c9a27 0x343a54cca9905e9 0xdb44078935098a) (w 0x2fb42c84d0f86de 0x72c17a4bed8d06 0x345e0cc85729a2b 0x343268cc4650ae5)) (q (w 0x342445f8d11175e 0x13cc3428811130e 0x214c0ba88db09da 0x4f609e8369026e) (w 0xd5c05ac0b50dfd 0x2f64672836106ce 0x143c19f8567029a 0x25044c8813710a6))) (q (q (w 0x204440c877b0e5e 0x4f446386851036 0x234c437817511b6 0x4f609683df000a) (w 0x53467280b506cd 0x21bc287833f0ace 0x161ef800511a6 0x19e431883a70b91)) (q (w 0x5d640d8684816b 0x4a1efc0ed13ed 0x15ca37fc57308be 0x3012437c54108b2) (w 0x4c1b449f78cfa 0x179c3414d0d803a 0x1a1427888109a37 0x34761c5849e89e3))))) (q (q (q (q (w 0x75268fc10105c1 0x19f44cd4d2184ea 0xdc41b68ba69337 0x32e665c84aa9a47) (w 0x1b1a692c5ed1909 0xeac1eb4d278a96 0x32466478c909a53 0x34ae06e810d06d1)) (q (w 0xb2407b89cb05c1 0x26fa696c853067e 0x3b45d588bf1926 0xda2649c85306de) (w 0x204c24f80e3072a 0x1423a88c71a22 0x34241ab8355117e 0x261c4a0899106c2))) (q (q (w 0x204440c877b0e5e 0x22ac64986851036 0x4b4429833f1a5a 0x2a12002cce91186) (w 0x324e23a8a85872a 0x65c264886f0dfd 0x340c27c88c70a8a 0xda464988bf16ce)) (q (w 0x1a144088133130e 0x1467488c311aa 0x37408583688dff 0xda237fc0050dfe) (w 0x11d46958133150a 0x1bfc4558cef117e 0x1667488c3000a 0x1bfe67484c91185)))) (q (q (q (w 0x1609e800519d9 0x28da437c8730f75 0xe2c2d34a858b06 0x34262f888ce9927) (w 0x29361b8836b1499 0x24c2688ca510fc9 0x1d843f24931899a 0xe9425e4d2d85c6)) (q (w 0x19dc26384ba9a5f 0xb84395814a9a63 0x34ce18188968e57 0x17c469ac6750d25) (w 0xd0c07b872a9a6f 0x105424f472b8592 0x31142638c1e9a73 0x34e424e4d3b88ea))) (q (q (w 0x307e60f849c9a73 0x225c46582030b29 0x1140d781c903a6 0x307c0748377071a) (w 0xdc41b5887109a6 0x4a403487b31252 0x1cbc0a680870e42 0xdb41b784ab0f76)) (q (w 0x22ac5d58d3b1186 0x231c287812d0e56 0x29d456f414d90a6 0x12ac3d98941029a) (w 0x34ec461836d06de 0x143c39588ab1756 0xcfc0968853118e 0x34ac4b2412d90a6)))))) (q (q (q (q (q (w 0x1446d812d06d2 0xa84117414d827a 0xb7c1b381db035e 0x1cae164833915c2) (w 0x17f44678d23112d 0xf4c1ed83a70baa 0x14942b38013088e 0x1a41c684a309f2)) (q (w 0x1c843f687cb0252 0x12ac3dd87b7126a 0xdb40a684751186 0xda4695836f11aa) (w 0x4f400288db025a 0x1dec395414d918e 0x1c8409480690ec2 0xdb41b784ab0f76))) (q (q (w 0x134c0a6472b9156 0x4b4099800511b6 0x4b600288db027a 0x1446d86771261) (w 0x16cc2ea8c8e829b 0x18c421b89fd119e 0x33fc36587a50c52 0x22fc1b8836d02fe)) (q (w 0xd82498c8c7025a 0x2b8619c8a7598c6 0x12bc25984b51261 0x199c00288db0cee) (w 0x21c40a6847d06ee 0xe9426684b8829b 0x261c67f44af8aa6 0x236c0a684ae8967)))) (q (q (q (w 0x25720a6c8c3000a 0x2f0a257c0e9099a 0x133463985d50bee 0x24c62b384551072) (w 0x1f343d587e10a0e 0x22fc4638cff130e 0x235425783690026 0xda44988012895f)) (q (w 0x141c46a84af01c6 0x1f343d587e11186 0x22fc4638cff130e 0x2752257c8c30aae) (w 0x12ba498c3ab0be2 0x1446d813d029a 0x18a42d9413d825a 0x1e9449a8d04829b))) (q (q (w 0x22fc09e84af99fe 0x1b12096c8c7025a 0x1a4a09ec3250642 0xc9633983218d9a) (w 0x34d2695c5f70d25 0x1dec1b24d3b8bd6 0x4b269ecbc30fca 0x34fe00288db064a)) (q (w 0x22fc68280ff12f9 0xdbc26584d11186 0x17ac5e1497d86d6 0x1b0c31485b3119e) (w 0x1fb417d869d06a6 0x1edc3b689290cb6 0xdbc1b687bb0f66 0x35062ea867306e2))))) (q (q (q (q (w 0x350e5e189ff1a45 0x35042554d45912e 0x2c4a6a0c36f06da 0x27f440485b30d3a) (w 0x2c4e1b8836f06da 0x2f0c2fc83050d2d 0x25f43398b130fb6 0x350446185430baa)) (q (w 0x2c4e36688ab0592 0x22fc42985211889 0x351e07680ff01ee 0x17ac589cb13119d) (w 0x29340db8d2c9a93 0x225c2f98b12949b 0x351c6a488cb149a 0x34fc2ea8d411186))) (q (q (w 0x1b3445582c912fa 0x25f600288db025a 0x225c2f88d43119d 0x161c36687b10606) (w 0x336c3ed47b18baa 0xdbc1b68bc3149b 0x1ec446185d50b0e 0x1ec636686730876)) (q (w 0x2c4e36686730875 0x225c4678b071a45 0x2c4c2ea85f90bd6 0x34aa66dc36f06da) (w 0x232c66d88c30996 0x19cc366897d0f62 0x1600288db025a 0x12ea096c1990af1)))) (q (q (q (w 0x35123d8c4b700c6 0x34242ea897d8bfa 0x13344d14cdb8bee 0x34ae26686929a13) (w 0x19dc23a84c70f61 0x34262ab8d089a5b 0x1269fc6a90b21 0x11ec00c4d099a12)) (q (w 0x275425e84b9086a 0x18433b84cd07b2 0x4742604d4180ae 0x35066a085ce9a87) (w 0x34f225ec0610979 0xaf434985d50bd6 0x1174363883906a6 0x15e429180190c62))) (q (q (w 0x235409f81970aea 0x19d4366813d002a 0x1b140bb8574827b 0x19d409e84f509da) (w 0x4f62a580050d9a 0x225c09fc3030e55 0x1ecc4948bc30bca 0xdbc1b688cb0956)) (q (w 0x13d667f88be82ef 0xebc1eb89870716 0xdbc1b684ab0f66 0x5dc33a8583164e) (w 0x342446180050d32 0x17c409e88c70cea 0x1cae0cb8574827b 0x134c45f84af1185)))))))) (q (q (q (q (q (q (q (w 0x327a5e1c4d5118e 0x2f0c09e4d3d8cca 0x1354463413d9a12 0x1b0411e86c49787) (w 0x34126a2c673047b 0x328c6a24d4794aa 0x17542fb897c9a93 0x2f0c36686730d26)) (q (w 0x25f609e88cf118e 0x2bba5e1c38b0b3d 0x22fa09fc5fd027e 0x4fe09f84af895e) (w 0x351c3f74d4b8ce6 0x352c44b85df1a46 0x4f4467897d0fdf 0x236a09ecd091186))) (q (q (w 0x15824bec13d19d2 0x11d424e84f9195a 0x340c45f4cad898a 0x1a1440c8991195a) (w 0x3b44be88c3000a 0x4f446d8721024a 0x5d609e88db02ea 0x12724bec65319e5)) (q (w 0xbd2656c4f309da 0x2caa111c2f10446 0x2cae1d7858303e6 0x33ce32e86670f61) (w 0x268a684c2c90cb5 0x13244d14d478a8a 0x33a44618d4b8a8a 0x4f40ba88c711b6)))) (q (q (q (w 0x117c2b94005800a 0x5d607689f8827b 0x128a6a6c8190d09 0x65c4294d4f8716) (w 0x20444c3848b01f2 0x348a6a8c36b06de 0x308646788971842 0x3432691c4790939)) (q (w 0x27bc1b34d0d8032 0x343646a8d0c9aa7 0x17542f685fb1841 0x355613d86269843) (w 0x355e6aa8c210b4d 0x2e0a6acc4791a39 0x2e0e67488c3000a 0x355a6adc5830b45))) (q (q (w 0xda420981d3071e 0x5ac2a28d470ae6 0x122c27c80f910a6 0x20446a8898716ce) (w 0x33a44618b830d0a 0x1bfc002836b06de 0xdac1b783df0906 0x11d4347849a87bf)) (q (w 0x1a3c56d88c28d1f 0x23541b680ed1756 0x308451d468f86de 0x128c68e851f0cd6) (w 0xf7c45f838b0d1e 0x15ca1efc6ff11aa 0xf7c676468f8a92 0x22fc67788aa87bf))))) (q (q (q (q (w 0x9dc04d4b6787be 0x1194251816d02d6 0x152c170857301da 0x1a1440d87610672) (w 0x22ac16486ff000a 0x65c5b3852107be 0x26e164896a800b 0x206c3b0800510a6)) (q (w 0x161ef88ab0d0a 0x29fa13bc54b0ae1 0x65c2b943df867a 0x288253fc5230dff) (w 0x152c0964b67867e 0x2e0e0fd8304825b 0x1ec2677c2790c4d 0x336c1904d4788f6))) (q (q (w 0x236a190c00511b6 0xc8619080050ce6 0xc826a8c5f30d31 0x1600288db09aa) (w 0x19cc34984d309e9 0x261c66d8005118e 0x34aa190cd050f66 0x336c19088c30cee)) (q (w 0x1454888c68643 0x34ae19c86b689eb 0xda26abc8010c91 0xf6c01f80e1164e) (w 0x106c2088cc30936 0x28dc65d8a3b04ea 0x33fc09f88bf0716 0x1a640bb858311aa)))) (q (q (q (w 0x4fe3398005118e 0x4fa0bbc33905bd 0x128a09fc7b3130e 0x2bbc2574cc38836) (w 0x231a257c005118e 0x34123f7c0050fde 0x1a443f788cf027e 0x19cc1908cdb095e)) (q (w 0x230c33b8698827f 0xb6c18244af827e 0x3b427c87588fdf 0x11d41c58d1d0936) (w 0x231c19c84f5117e 0x4fc46184cd000a 0x106c2a68d0c8eb3 0xbb45d585a70f62))) (q (q (w 0xe2c4998d1d0936 0x277c67f4bab88ea 0x19dc5d588bf0a0e 0x1d6445549df899a) (w 0x133425788c713be 0x1d66002813f1186 0x34341b4854d1a8d 0x33f44298385020e)) (q (w 0x13e42878c450936 0x22fc23a89331286 0x232c30a833909ea 0x1446386770eb2) (w 0x277e09f88c3099a 0x277c455817d1a65 0x1446384af0eb2 0x4fc46184cd0642)))))) (q (q (q (q (q (w 0x12cc3f4417d99b6 0x177c5d585b7117e 0xc0c44b84e303c6 0x12bc33b837106da) (w 0x4fc46184cd19b6 0x3072190c005118e 0x1f642a6867101ca 0xeb4686858506d2)) (q (w 0x24cc1c2838b071a 0x20c23a83db07b2 0x21c427a8305117e 0x20e4223867711aa) (w 0x133466d84af08aa 0x231c0be813f1186 0x233c19088ab000a 0x32142c184e28643))) (q (q (w 0x20c03c8897060a 0x12bc19083ab07b2 0x115441c84cd19b6 0x14463817d088e) (w 0x4fe09f88c30cee 0xeac33b8d411909 0xc862c1817d8be2 0x159a257cc5f0f65)) (q (w 0x3b427c812b144a 0x1c844c88d1d0936 0x2064687838b08ea 0x308445f88c31036) (w 0x231c6818ce90d0a 0x1609f88db000a 0x206c259c7210dd9 0x33b227ac68509c7)))) (q (q (q (w 0x1609f88db000a 0xf6209fc38b07a1 0x7cc1184585874e 0x1f661d785c88eb3) (w 0x2a0a41cc38b1999 0x76c10648cf88f6 0x289623d84ba93bf 0x19ac2d18d210b3d)) (q (w 0x2eae15c8bb29507 0x32e25d9c2b906bd 0x75260ec36f06da 0xce41b04c2184e6) (w 0x333603f83d298bf 0xbf266dc0ff0249 0x743cd4ced92a6 0x33fe47480190026))) (q (q (w 0x1d225bcc35916f1 0x19f425c84bb0766 0x339e2358ce68e93 0xf9a681c6790b91) (w 0x3042204c40909b2 0x13443494c118cfa 0x343e02181d49a1b 0x2d1a5f6c61517d9)) (q (w 0x141c55f4b4788b6 0x11e408486e29a43 0x2a6e06d8a9a9a67 0x350622c845f0031) (w 0x24d449c895305f5 0x37c17482d892a7 0xbec3b687ae85d3 0x31e26aec46b0912))))) (q (q (q (q (w 0x169263cc67b08f6 0x147c4cf4d5f8c46 0x358613186b6933f 0xa7614e84430c6d) (w 0x275c1a08d6105bd 0x13c25544439282 0x203c3b6893505fa 0x17942c94d619036)) (q (w 0xbf43b289290c2a 0x6940cf81a30342 0x1d026b1c30310ce 0xae45bf8d659416) (w 0x68c0d085d51acf 0x67c0d181769ad3 0x300e60181249ad7 0x1d2c5bfc2b916fd))) (q (q (w 0x143c19f8a429adb 0x35c626a86969adf 0x16da619cc330249 0x13146374b07960e) (w 0x1a145fa812a98df 0x353638f8d4c97eb 0x133c24e4d73824a 0x35de29884a89aeb)) (q (w 0xbca6bcc0730255 0x33c45e04d7b8cde 0x35f6339869499e3 0x35fe23a84c51a39) (w 0x22426c0c66b146d 0x160c602489199e2 0x33c633b8cce980b 0x282a6c1c76d05f9)))) (q (q (q (w 0x2dfa6c2c1a30342 0x1a4a6c2cd850e82 0x19dc26586cd1ad2 0x219a349c30310ce) (w 0x177c1818d699b0a 0x22126c2c30310ce 0x21f43648d850642 0x222c18188670d26)) (q (w 0x17546674693894a 0x33c2667c6930cee 0x219a349c5fd0d26 0x68c0d086931ace) (w 0x132c34b4693999e 0x1a5636686948d2f 0x11ac32d4ccf8ce6 0x2dfa678c1a50346))) (q (q (w 0x1da43a38b130baa 0x35c4181886705fa 0x1f925bfc1a30342 0x220430a85931ada) (w 0x67c2fe85f710ce 0x1d0a6b3c5d5034a 0x360c3f24825904a 0x68c0d086150b26)) (q (w 0x200a0cfc1a5033e 0x4a40768069165a 0x2f043b5871f024a 0x22040e583031116) (w 0x330a0cfcd69033e 0x160c51b8a3b05da 0x177c1c588851976 0xc0c6b188671102))))))) (q (q (q (q (q (q (w 0x359c4458aef09a6 0x2f020cfc673033e 0x21d467881a58eca 0x219e3498879033e) (w 0x159c1bd80691965 0x26441cc84870252 0x1dac56f89870e3e 0x68c0d08bc10eca)) (q (w 0x219c43a86510a0e 0x21f43498879033e 0x256a0cfcd6716fe 0x67c44841a18a0e) (w 0x21ac4eb8d6a833f 0xe2c250419f833e 0x7cc1d785ce8347 0x219e3b98a208d27))) (q (q (w 0x1a0a0cfc19f0349 0x10441ed41a58bd2 0x21d6208859e90d7 0xf4243cc5051771) (w 0x21f61bd8399088e 0xb7a440c54b0ae9 0xafc41748859396 0x224621a857a9117)) (q (w 0x2eda4adc41b0c4d 0x16024e5c19b08ca 0x107c6aa437186e2 0x2dfe23a8d308b03) (w 0x2d1241cc4c51071 0x19d42184b458bb2 0x24c626689308863 0x10225e0c67519e9)))) (q (q (q (w 0x17645f744098c06 0x2496288892497df 0x2fb2634c67d18d1 0x96412d4bed8bc6) (w 0x30e61598c3884b7 0x30325ebc51117ad 0x3c08c4cb38cf2 0x197c2e84117822e)) (q (w 0x176c5ba41198b9a 0x17462888be48b9b 0x308a5bac3fd17d1 0x20c4254be98a22) (w 0x1ec46e4c239152 0x14141f34cc39152 0x3d45d84cf189f6 0x7461e4bb1833e))) (q (q (w 0x33d61648d82987b 0xb246b24d3183c6 0x18ec2c94d5583c6 0x35541048d310fca) (w 0x6dc2bf81e30bb6 0x18645564d318b9a 0x82a30cc19f0c0a 0x32d26aac1e500da)) (q (w 0x24d46764cb5833e 0x11942bd4d639272 0x35a623984aa9acf 0x35ae092894f1241) (w 0x302a6b6c6151285 0x11c42544c0b920e 0x1dfc3868d838a66 0x14bc2b34d858702))))) (q (q (q (q (w 0x1f0429b452f8d02 0x31aa6c4c70f1b0f 0xee424e4c6b8222 0x121a6c5cc6b0942) (w 0x1b8465a83e70a02 0xb4417e4d8d833e 0x144455084869b1f 0x28e2550c941130e)) (q (w 0x122424386b3005a 0x28e60cf8941130e 0x4626c8c2590385 0x1ae43384d938c66) (w 0x18cc36546bb8d76 0x29265248a2a9b2b 0x2862537ca6f19b9 0x19e42e98a198c1a))) (q (q (w 0x224644885749b2f 0x20443b089290b85 0x1a122e1c6871036 0xcf43594a139426) (w 0x2be1ad80ae9b33 0x12e2631cc6306bd 0x29f26cdc05500b2 0x333253ec67d0756)) (q (w 0x1e3c1d14d9d871a 0x118c22e80129b3f 0x368e33584a09b43 0x36962b283fd0ac1) (w 0x1b42468c19f11a1 0x67c36a46d1833e 0x287e0cf8a1e8dab 0x2a4a370c19f0dc1)))) (q (q (q (w 0x67c36e4a93833e 0x280e0cf8a028dbb 0x2ab23aac19f0ea9 0x67c3794aad833e) (w 0x9060cf82408de7 0x30a24dec19f1379 0x67c5ff4c29833e 0x2e0cf800a97ff)) (q (w 0x30da5edc19f17b5 0x67c5bd4c37833e 0x2dee0838796833f 0x369e36e873f03d9) (w 0x2a164778a8511e1 0x280a602c5ed1809 0x1b4437a4da98dba 0x13ec4c446f580ea))) (q (q (w 0x643e249898a66 0x36ae47f801d0026 0x30a26d6c6e107cd 0x36be1b0836706aa) (w 0x27f417e86570b69 0x203c6d9c76d1b63 0x5e40b94db59036 0x6dc171417982e2)) (q (w 0x9ec13c81729b6f 0x2a9e0d48aa69b73 0x1efc28b4dbb8232 0x14cc3ca45178e1a) (w 0x40454a47bf8a6a 0x2a564a089d70a26 0x2f0a68fc3371a3d 0x36f6307860b0bda)))))) (q (q (q (q (q (w 0x1f62520ca4105dd 0xe8a6dfc60f0c1a 0x206a6e0c7950f06 0x832528cd1b14a2) (w 0x2f0a5c8c6871722 0x16825e1c60f0c16 0x182c10481af0bee 0x3fc0934d1b8c1e)) (q (w 0x1b843158c3a9b87 0x195423785b50b6e 0x23544fc806d0916 0x203c4fe8811130e) (w 0x22ea61dc5df0d06 0x30ec07680ff05ee 0xdec453838b11d2 0x30ec2fb89129877))) (q (q (w 0x6bc01285a10b4a 0x183c3058209041a 0x334261dc8a70bbe 0xe2c2d24cd18cee) (w 0x26f26e2c60f0c16 0x19cc3614dc78c3a 0x6dc17788ba9b93 0x198c0f18a51035e)) (q (w 0x78c1064a518bb6 0x1d044fe8d309b97 0x344668885929b9b 0x2f0a6e6cdcd0411) (w 0x2c7c4748dcf8bf6 0x374e33c86c29ba3 0x367a6eac0730419 0x24d457b4d9f8dc2)))) (q (q (q (w 0x1a1440d880f0eda 0x172c2e481db0732 0x183430789f711ea 0x1684687859e9baf) (w 0x376603081f49a1f 0x93c12485f50585 0x377619482f49bb7 0x10602080dd06e9)) (q (w 0xb0a6efc3291aa5 0x378e1278de18492 0x93c48389a10b41 0x3796307860b04a6) (w 0x12aa6f3c2c705dd 0x206c3b68b999732 0x172a6f4c80f126a 0x19e43654deb8cf2))) (q (q (w 0x37b6306861106a6 0x94c44782491b2d 0x8646814def8c1e 0x378c307860d1bde) (w 0xa5c6eb89129bdf 0x37ac6f78ddb0b8e 0x171e307860d1bb6 0xbd26edc2a106cd)) (q (w 0x49407682f1043a 0xa841b3821d8652 0x206c390877b0cc6 0xce46ed4deb8d0a) (w 0x22ec6f7c81b0ef6 0x1b2a6f5c6851bd6 0x37c630686110a86 0x1b2a6f9cdef0d09))))) (q (q (q (q (w 0x1dec6ed4df58a96 0x24342ec86811036 0x1c8410e4df78b8e 0x37942ec86811036) (w 0x6fa10ec5c7121a 0x2e746014df98056 0x97c17d8355155a 0x23fa5cec1fb0c02)) (q (w 0x1b2c298854b0aca 0x37ee306861106a6 0x87416388731035 0x171c48685d90d02) (w 0x37cc45d8de51bee 0xe6423884a690e7 0x1b2c1ea874f0a62 0x37ec501844718c2))) (q (q (w 0x994439835306aa 0x16542c9837b080a 0x18043068611173a 0x2044494857f11aa) (w 0x2fc440c899113fa 0x206c3b6821d058e 0x1a0440789351bee 0x171c4868de50bb2)) (q (w 0x23d46f58df31176 0x2c8403d876e90e7 0x87416a8873044a 0x22ec6f28df70652) (w 0xd4c5cd421d9be6 0x164a112c60d0c22 0x2d42439c25f04ca 0x8746f582a1044a)))) (q (q (q (w 0x89633d8224843b 0x206c3bd82a106ca 0x2f0c4834b218d06 0x32925cec5d91737) (w 0xf6c483837b0bae 0x25045e1808309a6 0xd9c22387731252 0x171c48682a10aca)) (q (w 0x329615083671326 0x19cc19c8af11175 0x2d3c2ae864c95e3 0xd4c5cd85d70c2a) (w 0x1ddc29888010d96 0x18445788367194a 0x171c48682a10c1a 0x92412782c50ce6))) (q (q (w 0x14cc14589bc95e3 0xd942b0864717b2 0x1dcc3e687fd1052 0x6bc2c98bcb0fc2) (w 0x133404188f50462 0x18545618bd70892 0x379434c857f0bae 0x1ea445d8c390606)) (q (w 0x243415088d50c02 0x93c16286730b8e 0x2bc447485070492 0x29aa5cdc21d1226) (w 0x2e6c47f8ca58d9a 0x244c339860d0c22 0x1844652421d843a 0x23d25cdc6730c1a)))))))))) (q (w 0x6dc6e64ca5899a 0xe5a6e6c5db03c6 0x183c30583ef0b42 0xcbc19e89bc9bd7) (w 0x2c2e1cf8b0a9bef 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(5,207993875794555023565875363844),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(24,7674638256168252850309),(28,66800826099900788803485832),(32,7342691439533838475398),(40,15348006342191923396615),(69,45199187730642313031055823870435065860),(77,20669964317),(87,999912928475087002),(88,113260906021007),(90,127558852821199),(92,70730204196258027511496836),(108,15827675737901775355923),(115,12081062043),(139,116560313417877),(140,1071984270166769830),(145,29058301960),(150,1153045214162190481),(156,66497856896835771314626700),(157,9224371956933029240979),(158,8302034753247350726816),(159,8560320693277451485382),(166,13208945174268498165830),(177,4464580490782332067860),(186,671102870770851908),(187,169328347856932),(188,8228238752157111845004),(190,9187532518028922773672),(207,767554864691482108957974118404),(208,1531277205459083284),(209,1031445275242807444),(210,25233924137),(223,10773132750418941878276),(224,10773348923201055662084),(225,10773348927599370608644),(234,810742502202318980),(235,1026915284316102788),(236,1026919682362613892),(246,10847144907794660253702),(250,95668787273862),(251,1035923583082487942),(252,126455515504774),(254,70622499260158320462221832137971875881),(270,1058473467660542118),(273,8597029514596345782420),(274,15772344383),(286,9445859000901500125390),(288,1769972931565568044),(301,14021128834667986165805),(315,1153045214430691536),(320,13208337187768912715823),(331,136904701436071),(334,16040902799),(364,102266662445202),(372,102266997989525),(384,31435871731117794966093862),(397,103915929829531),(400,9187532518029124100264),(401,1121523864994226360),(402,136904768757976),(409,208913383776285),(422,12685050012),(424,153937869709381),(436,80273342496835),(440,224307217989731),(441,887298196832829572),(442,896305396087570564),(443,950348591616016516),(444,124804368744580),(448,1459212463857246212),(449,1459221259950268420),(459,1026937276964839556),(462,13208337187768711634951),(464,1468220762757849094),(465,1468229558850871302),(472,1108004270019068054),(474,1035945575865442438),(478,21475229725),(495,25502367789),(499,15053020595190753755202),(501,923326993851793540),(504,932334193106534532),(506,986377388634980484),(507,119860593524899),(516,15053034108739421585474),(524,169330495422517),(536,9187550532977523703905),(541,1153058410315186401),(545,1878051625705553965),(576,981902380739747986),(599,12654952880505891864644),(600,169881795002428),(601,3547285),(604,999917878962077846),(606,74356907868128918665224327),(607,14497276039),(623,1531276106215890964),(625,3088533),(626,126035018123768025208995866),(632,544986138151632964),(634,1220729),(651,2150173130585465956269840052797468),(660,123160135106716),(663,544992736026787920),(668,1837520880809984078),(704,1941645),(706,8560329700476370673800),(734,55529364168745),(737,36573991008492343938850836),(739,15772475569),(742,1612349146651205673),(744,1878058225996832845),(779,13577299091390624038989),(780,14610321265866765189166),(786,15906668748),(787,15906472108),(791,1648378493358686254),(795,131407076245678),(813,1878068121400131634),(839,8302025743848535875744),(841,9076843046387410346119),(842,1121531562716569784),(843,136904298913976),(850,2531609),(858,14020074990705310277692),(861,1157556511042060466),(867,140753462083774),(868,1026920227353051177),(872,1751936540138848260),(873,123709487759495),(874,1769950938648330244),(875,1927591222076416020),(876,3449113),(877,15680047735518695325703),(878,1823994134176776196),(879,229256362557532),(880,1842008532686258180),(881,7748447747163028619411),(882,1878051626175340564),(883,21542109192),(884,2629652),(885,1445714860993806384),(886,2293909),(887,32988906012701),(888,15384953880132746117139),(889,1751958533056086060),(890,19948751844240868136501252),(891,3252489),(892,3285257),(893,3318025),(894,3350793),(895,8302034753247350751389),(896,3318029),(898,3318031),(899,3350799),(900,3481873),(901,3547409),(902,14352044320389790793794),(903,14499618272979467206722),(904,3252501),(905,186922681647133),(906,3350805),(909,2293897),(911,3514649),(912,3547417),(915,3318043),(916,3416349),(917,9445746397716005191837),(918,3514653),(919,3547421),(921,3252517),(923,3350821),(924,3186983),(926,3252519),(930,2892073),(931,3481897),(932,69823657410009289765077124),(933,3547433),(934,14794766178158820032578),(935,14942340130748496445506),(936,50583374045204),(937,176478126571600),(938,1842030525603495980),(940,70126220762165797121491079),(941,13208364209916567248966),(944,3547445),(945,15237506058024617959494),(947,3449143),(950,3547447),(951,129202415255684),(957,3547457),(958,3252549),(960,3219781),(961,3252551),(962,3318085),(965,3318087),(966,3318097),(968,3318111),(969,80273342496875),(970,14610298737421724516418),(971,756685010740740136),(972,1026900988382969956),(973,954843394345042004),(976,963850593599782998),(979,186922815889437),(980,6174711861),(982,810740298078134312),(984,9076798002144061571207),(986,3449175),(988,9445746396616225038496),(990,1035908187637710950),(991,119687567288493311217205314),(994,1008886589873487968),(995,810728206269186100),(1001,66526963794000),(1002,657604719426961424),(1004,9076870068535266394247),(1006,126034501659974905484714052),(1007,3449189),(1008,3481957),(1011,6493974569610130817159),(1013,33249445004553216239992870),(1014,3481959),(1015,12416516149),(1018,490941842641690628),(1023,3088753),(1024,3481969),(1025,75264266378685733825486984),(1028,1860053722890649650),(1029,1031448572636463213),(1030,114856402490096809503588412),(1033,1013428677844287638),(1034,12581165904211053658180),(1038,66527433293872),(1039,1117012568181407864),(1041,186923151433795),(1042,10957852425724613115940),(1047,7674638264415596716168),(1049,6778429481),(1052,125908847091925),(1053,1445706061947772948),(1066,46732801343517),(1075,27917778985),(1077,8744801644812892143752),(1079,23018848306),(1081,13134550210374361653293),(1082,8560320698774741164228),(1084,193520556744781),(1086,1044953866242154565),(1088,1153045214430691488),(1090,544968543817842724),(1092,7140250049837769191447580327452754),(1093,7674633757517434462344),(1096,9445746396616225054880),(1100,1053966022829768839),(1110,4464580473187864035348),(1120,544992733543440404),(1122,8449437547607555735699),(1124,990910129817165981),(1126,66527433310268),(1127,1108005919353659542),(1128,484579372508127609298420768501293839138852),(1131,66527433310225),(1132,1026919679208005684),(1134,1116972980930379896),(1162,12618036870511105556559),(1163,208915397443637),(1164,4161142792),(1165,2892057),(1166,828761848849604741),(1167,6936804533563372576901),(1168,188022797295701),(1169,6383316631413488566420),(1170,229254953082957),(1171,8523332619641111781512),(1172,3416421),(1173,3023205),(1174,154487692648518),(1175,51682885550088),(1176,1121523315238346888),(1177,118761685926095),(1178,3383639),(1179,13209264929842041241638),(1180,3383607),(1181,4161060872),(1182,4161183764),(1183,5704761397),(1184,3416445),(1185,486442092244631612),(1186,549498534677430364),(1187,4161142822),(1188,131401304367238),(1189,1071984270166614182),(1190,140753462083795),(1191,2810137),(1192,20804755518),(1193,227055460081726),(1194,436900846740570182),(1195,1130524467246309524),(1196,20804255797),(1197,15906611372),(1198,999917878962176150),(1199,6936791021115222950025),(1200,6936791011218812985484),(1201,123709488226454),(1202,972894631594459269),(1203,972894631594729605),(1204,4501491999925665923120),(1205,169328347856925),(1206,9187586561773535666345),(1207,13208364209916567396422),(1208,977380083239649332),(1209,1153058408301527209),(1210,423388948346871828),(1211,3121473),(1212,32040039506532928642973762),(1213,2892087),(1214,8255381566),(1215,3121461),(1216,7969804170244597121076),(1217,13577348634285194215472),(1218,2941271),(1219,3416405),(1220,3579078225700204462100),(1221,3448953),(1222,436900847076171858),(1223,9076843046387410722982),(1224,3514721),(1225,2892097),(1226,176478126587984),(1227,279256165802983460),(1228,1878030185027371028),(1229,1040450275608510614),(1230,3449173),(1231,1013428677710069965),(1232,6863004042621361627236),(1233,122060287959175),(1234,1153058408301502633),(1235,1040432680804884615),(1236,23018831920),(1237,4501501006575768666150),(1238,20871364668),(1239,176475777417254),(1240,34088216297510),(1241,1112492474403037332),(1242,990910679573176468),(1243,169328347742228),(1244,33249445004553216240173104),(1245,1126035161671917631),(1246,262470492037476332793191841836),(1247,1531270608053313556),(1248,846777897163399315),(1249,959370087072440467),(1250,1121523316177813670),(1251,968383332164452484),(1252,3088693),(1253,1013406683718885509),(1254,66524010545172),(1255,1013430876867567764),(1256,21476401200),(1257,1026937271394050132),(1258,1044953874564694152),(1259,3416373),(1260,8449599696438547349637),(1261,25692699239112873404039188),(1262,77379554463061318959366301),(1263,10921224649951651635208),(1264,66526963810396),(1265,972894631258988691),(1266,270245118056202276),(1267,3579082728199984545812),(1268,3514709),(1269,8302025743849005645984),(1270,28253823080),(1271,2629753),(1272,12080873533),(1273,66527433310256),(1274,1544795152576217168),(1275,1071984270166999255),(1276,544983389372448788),(1277,1013414380501647502),(1278,3383655),(1279,2941285),(1280,102770058244436240212721684),(1281,1819512527466643500),(1282,8744801638214412869768),(1283,22885113960),(1284,10478187516018175410188),(1285,27716370470),(1286,66497856833787026402869393),(1287,8560320698774472663204),(1288,549492484410327069),(1289,67078330220604),(1290,169882734526524),(1291,1711423390248247356),(1292,1076487317018214562),(1293,9076816019291618558130),(1294,972894631258988692),(1295,262468981064678267941168398340),(1296,21475328041),(1297,1044961022799618212),(1298,9076798003793396162710),(1299,153935184723973),(1300,67076719362077),(1301,208915397386300),(1302,114907086069852),(1303,3837202016899514548232),(1304,3837193009700259807268),(1305,3984965147611575386129),(1306,9076816018191502762162),(1307,1044961022799683748),(1308,567611260901224301670975433271271386923014),(1309,8634121187518869766340),(1310,15680218908594258329636),(1311,3449129),(1312,11437828103597085458494),(1313,549492487162134588),(1314,169328817643556),(1315,262473514794756239832709087236),(1316,114861087431616193936982052),(1317,62871706505693199774892168),(1318,196268664700998),(1319,8117553784115428565140),(1320,5010337060746729192143056521265193),(1321,20805312550),(1322,3514711),(1323,170979897262150),(1324,2810165),(1325,3579091739247999860806),(1326,1153058960071049431),(1327,436900847075967036),(1328,20670226485),(1329,1540282755446382662),(1330,279256165802983444),(1331,8117414157133615890579),(1332,549492487162134581),(1333,1153058960071049441),(1334,4026925076),(1335,3984960646214394019876),(1336,20804182054),(1337,138000387637410),(1338,4161241138),(1339,67077457559612),(1340,67077457485872),(1341,23018749990),(1342,1040455223679320279),(1343,8302034751047790600349),(1344,208915396993069),(1345,70126147096801536703266948),(1346,70125593703468927250366550),(1347,193520556818449),(1348,208915397386332),(1349,98966516178965),(1350,4501491993328126410820),(1351,14021056770475804819476),(1352,6510256181),(1353,1787965337157812228),(1354,1878047777884643357),(1355,8191210155471317213334),(1356,114854631386475358013309020),(1357,999887088206897294),(1358,18790817809),(1359,108210667240147478123102255),(1360,1878068120527716429),(1361,1531305793096949828),(1362,56629009973289),(1363,8634116660276118233255),(1364,169330495365156),(1365,208923115077724),(1366,1783483730447679532),(1367,1126035162746568767),(1368,4501491993328126410772),(1369,1855542426279256084),(1370,486439342995562516),(1371,114861087431616193937047612),(1372,8633927506343123763357),(1373,176478864769084),(1374,208913383972924),(1375,1878051627853185084),(1376,4058752123909836505136),(1377,3984965147614998298672),(1378,1126035162745528383),(1379,9224371956933029675165),(1380,120960977617053),(1381,18791604244),(1382,7674638254518985392264),(1383,828761849185280148),(1384,9224227824150620029085),(1385,74961075454361527884324984),(1386,414377900465750024),(1387,2433032),(1388,10367286364749420593160),(1389,47834259308564),(1390,47834460635156),(1391,391858252256002086),(1392,4161183794),(1393,2793492),(1394,50583239802900),(1395,135255903920318),(1396,3984911097819581169684),(1397,18790817799),(1398,1878034033519509524),(1399,1121531562716471480),(1400,75264303285677533032685665),(1401,846777897163571221),(1402,20804427814),(1403,1540401502702059558),(1404,8560320698775009263749),(1405,2629640),(1406,4026925064),(1407,175925887311889),(1408,235303676452956),(1409,1121531562515169464),(1410,1121531562515243192),(1411,31435871780660140451610662),(1412,5192853998655932791576339200704668),(1413,108211478896886720403652615),(1414,1607845547359404080),(1415,33249445004552116728365092),(1416,13208422760010325221446),(1417,16712007905),(1418,1121523316177961144),(1419,9076843046387409543207),(1420,544992735691169852),(1421,3088727),(1422,544992735825420370),(1423,544992735825420373),(1424,1058464121811312744),(1425,105014636109975),(1426,1035945576267300947),(1427,9076843046387410083975),(1428,1022420481855627428),(1429,1044962122512277639),(1430,1022418282630906004),(1431,1013428677844189334),(1432,1873557925374263376),(1433,936845490254913671),(1434,1711434934314827805),(1435,1711427237733433373),(1436,8449437547608159789189),(1437,1153058960070656111),(1438,13208364209916567396390),(1439,4464580486933705367572),(1440,8560329700476370092167),(1441,176479804366908),(1442,13208413748962578186278),(1443,1071978770998018193),(1444,1026899886588960809),(1445,116558702747783),(1446,8560320698772593418404),(1447,454914144060538928),(1448,8120680496),(1449,126454307012669),(1450,1396256638483808379),(1451,21475229741),(1452,1130533264211607716),(1453,77380329307384902554321058),(1454,1747442840008957956),(1455,9150431836806961201300),(1456,3911164660519532986409),(1457,4624934140076169162931527503552660),(1458,15385071003414905454628),(1459,21475172381),(1460,50583239688212),(1461,65970160096071834471158154567690289156),(1462,1657456061760471088),(1463,972895730905170070),(1464,15053020599039849799746),(1465,153933574111237),(1466,14021128834667986427981),(1467,16644513833),(1468,1126003273486475421),(1469,64381498707634834069553192),(1470,202317321011248),(1471,1121518367436087446),(1472,968371786755506323),(1473,12416614441),(1474,118209647976595),(1475,3547144),(1476,3547156),(1477,59379802406960),(1478,8560262142083242008711),(1479,20804255763),(1480,4464580466589988864008),(1481,24764162152),(1482,136354743525417),(1483,1531277205727518788),(1484,1540401502702059582),(1485,16712032481),(1486,8671014666863148605543),(1487,1022435323047624836),(1488,108211847831768195333365839),(1489,1108004270019068102),(1490,127008492937429),(1491,13208337187768711561257),(1492,13208337187768912887849),(1493,29058629673),(1494,7969930302377627287687),(1495,8117540287063797440645),(1496,1823994134915096582),(1497,175926021685289),(1498,170427658084359),(1499,7674638256169058181253),(1500,193520556802125),(1501,1261034836450385940),(1502,1657384043681742928),(1503,27716468786),(1504,9224493560170953719986),(1505,129208187396309),(1506,193520556744784),(1507,25502244924),(1508,1607835650211070020),(1509,15385052987366860038180),(1510,1126030763626258622),(1511,32644834516286960214335529),(1512,25502244956),(1513,1585326998728441905),(1514,1117010915222388856),(1515,3837377684775725834317),(1516,25502122043),(1517,3099395315889445421062),(1518,1108007568553975958),(1519,1603340298196131876),(1520,20804149295),(1521,208913383694381),(1522,15385052987366524493901),(1523,114861087431616193937244228),(1524,1711554781082427469),(1525,153937332477957),(1526,66527232278596),(1527,544994935452770340),(1528,170431214927919),(1529,1837514832556367876),(1530,8120336392),(1531,8121024520),(1532,1459212464192790532),(1533,170437120507942),(1534,13134568226422474448964),(1535,3431436709216217350150),(1536,107598235323386772811522116),(1537,8121024532),(1538,1108016365720871127),(1539,108312969494662),(1540,846776247694688277),(1541,1026940575633997924),(1542,9224489064817328111806),(1543,10920940921525859852293),(1544,127008023158934),(1545,3514388),(1546,10367538570177045381128),(1547,3837138962656104972296),(1548,8117535783463230546077),(1549,1603340298196131908),(1550,66527433515075),(1551,67707889651730002742575252),(1552,810740302977540228),(1553,1116968032187777040),(1554,1044953874094424145),(1555,2891784),(1556,1819512527466668073),(1557,981902380337037398),(1558,170431214927879),(1559,1108016365452378302),(1560,1531274456948449348),(1561,4161241108),(1562,3837377684776195489845),(1563,51509735027119074660946957828498800644),(1564,753709),(1565,6004175143717298551681521337892902),(1566,8634058124478226407589),(1567,9261373541367982907558),(1568,77380329325404802447556806),(1569,2941239),(1570,1121517267924459668),(1571,176478126587996),(1572,468400752277372936),(1573,1657381844255637552),(1574,193520556818517),(1575,1585320401323008017),(1576,193520556818461),(1577,103366442524835),(1578,1130504673687797908),(1579,436900846270316552),(1580,15385052987366860038212),(1581,959366236432547868),(1582,7969952822025031950483),(1583,21475344437),(1584,13208337187768711651407),(1585,34088887402544),(1586,8254898236),(1587,6510067741),(1588,9482671416008282644646),(1589,7859209291242790887558),(1590,32644834489263166379917360),(1591,118211795656837),(1592,8560262142083711697029),(1593,1044953874564259973),(1594,175925887344657),(1595,544992733543374865),(1596,120411020517574),(1597,59379802308637),(1598,208914457788507),(1599,3407993),(1600,8560262141533486194824),(1601,70126110225840184721735812),(1602,74357498236005667501834374),(1603,1589821251701473300),(1604,70125962651884296510505096),(1605,15436906723),(1606,3837386672181287919624),(1607,1044953874766020741),(1608,70126110225840185393381574),(1609,1062977070777933988),(1610,208919893737564),(1611,10921215642756087939113),(1612,1531279404817883141),(1613,544992736026804316),(1614,75264709141079201391853767),(1615,1121527164670107874),(1616,959375034069352613),(1617,1153045214162182304),(1618,136904970018902),(1619,1026913082138239016),(1620,13577290084191100600337),(1621,486445940870971409),(1622,986407079945396372),(1623,436900847076171836),(1624,70126147029240945290018964),(1625,9224489056570990903486),(1626,30225949706249592599789572),(1627,227055460081749),(1628,544992735355617350),(1629,1121526065091354820),(1630,1121523316177797229),(1631,9076770979996407218326),(1632,6678478045741919027240),(1633,9150242661430939549736),(1634,7859128219301800099880),(1635,1121527164602982497),(1636,12654934865557425012774),(1637,9187523510828929777860),(1638,7969930297429825036421),(1639,136904768757944),(1640,136904567349432),(1641,15385327710792890228828),(1642,8458230325794783959989116210028636),(1643,1031448024491663570),(1644,267426484283635822124312592404),(1645,18791178293),(1646,1603340847884836900),(1647,436900847076204631),(1648,6510305367),(1649,1711543786435739693),(1650,208928684867629),(1651,66526292648006),(1652,8120885315),(1653,23958855784),(1654,1540401503171960870),(1655,15906472125),(1656,123314344747336099095494722),(1657,1130525566757953671),(1658,29058572326),(1659,169328817643540),(1660,2531348),(1661,3557179421),(1662,990910679573217413),(1663,981901280825409620),(1664,176477455401030),(1665,1071984270166999238),(1666,22951944259),(1667,29058834461),(1668,1878068121400131637),(1669,3375225),(1670,9445854497302006997205),(1671,71335183677961894102401192),(1672,267426484283635801780595769380),(1673,990910679572783237),(1674,8449455562006669369492),(1675,8302034753247350751377),(1676,8302034753247350358161),(1677,732935767560217229542390308902),(1678,1031443076219551892),(1679,1387155418031472669),(1680,1878054376632254524),(1681,990910679572709523),(1682,74357461333510320827990150),(1683,140753462108350),(1684,8560329700476840345736),(1685,208914457788469),(1686,1121518367436087431),(1687,9076770979996205965462),(1688,1612345298225897513),(1689,959366236768223379),(1690,1153058409375654104),(1691,140754200355032),(1692,972894631594926228),(1693,1153058409308528856),(1694,1130540411641463015),(1695,107598936313174022259507261),(1696,1053966022494265479),(1697,9076798001593970114695),(1698,9445859002550767567054),(1699,9076798003793396162695),(1700,633900867165355115403380719776),(1701,15101255815),(1702,2302073),(1703,1031445275444158612),(1704,9187586561223779877033),(1705,8120664112),(1706,10920940922624901677063),(1707,1914090322020401200),(1708,1031443076219043987),(1709,1044962122512498852),(1710,3394592769463544070164),(1711,8449626711987856973988),(1712,1697904893777821703),(1713,227055460081702),(1714,19931742246),(1715,9445746396616224669841),(1716,188022327394323),(1717,51682885672980),(1718,454916894853038140),(1719,67076719624221),(1720,16711950520),(1721,991252),(1722,1013430876733325460),(1723,188031454339154),(1724,153934379515921),(1725,950360688592978068),(1726,140754200363192),(1727,125908511531156),(1728,1044961021927252132),(1729,188022998655063),(1730,56826646995409805501047408690813485060),(1731,1765463836863447118),(1732,32040076422541273222185026),(1733,66498779337645340180627590),(1734,462801633311871895403208335077465005277188),(1735,20804059155),(1736,10773348927599706152964),(1737,1044962120431952038),(1738,9224480049371601682607),(1739,69823804902881143901438114),(1740,208915397312557),(1741,999917878961578119),(1742,7969952820925654245509),(1743,30830486412040401280090116),(1744,8634089656273022886021),(1745,1022438075987951764),(1746,193520556818509),(1747,252559716987521837668862312452),(1748,262463237744553761983627837444),(1749,1008926177124515936),(1750,262470492037476332790507159556),(1751,1819630178432155689),(1752,15238406781248694181926),(1753,15976740414958695407654),(1754,1697917539638370342),(1755,11363649242107862130708),(1756,8744747577974843482260),(1757,589330189420618157237992784041),(1758,129208120287445),(1759,1108014716520554631),(1760,262474119257666047147430658054),(1761,153937332576264),(1762,129207985938596),(1763,269902968419197943425664499758),(1764,1153058960272375998),(1765,10920940922625371480072),(1766,463926290513526825),(1767,129207985938601),(1768,71032841272320087447814231),(1769,1153058959534121150),(1770,10920940892388331929617),(1771,1108014716520554617),(1772,95668787273879),(1773,21476286524),(1774,815249400095998013),(1775,12684566576),(1776,129204495958184),(1777,15772033192),(1778,1058473467928977508),(1779,846777897163456563),(1780,207263780880446),(1781,8671014666318493548676),(1782,129208120229951),(1783,25301491765),(1784,1108014716050661566),(1785,11879260213),(1786,1126035162746593470),(1787,32039854985043497655443502),(1788,10773132750418941878293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752871,get4 s2752871 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752871 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0a6fdc25f1039 0x8761278249043a 0x93c12481fb0585 0x175415089f29bfb) (w 0x376a6ffc353043a 0x37bc45d82ef0652 0x206c361877b0cc6 0x183430886831bfe)) (q (w 0x229c113821f0baa 0x244a6edc21d1bfa 0x37f44538ddb0bfa 0x17f43674ddb843a) (w 0x93c12482c30ab6 0x2ab26edc21d1bb6 0x37f60df8def8e66 0x37fe34f85010d5d))) (q (q (w 0x1e043878e0197f2 0xfec63084570f3a 0x164c2c8864d005e 0x24a44a089fd1002) (w 0x1804408880f102e 0x24342bf82a111aa 0x241c34186150b8e 0xb0c05985d50bf6)) (q (w 0x9243668913058a 0x376c47f821d049e 0x18341a98d268f3b 0x1db40f182fe9a4f) (w 0x290445d4e039036 0xa841af83290672 0x1dec113821f1a4e 0x378c343881b0eda)))) (q (q (q (w 0x23fc3ce821d0baa 0x19cc535421d9bb6 0x23fc3ce821d1226 0x87630686111bb6) (w 0x7da10fc66305dd 0x12f20fbc057042e 0x1d543fc421780ca 0xbbc16382fc897b)) (q (w 0x207419483391176 0x84410a81db0542 0x2e74344881b0eda 0x243410e8de30432) (w 0x8442d3479d8b8e 0xe3c6f547f98432 0x87430582110ff2 0x93c12482c30f3a))) (q (q (w 0x92410c82c28ff3 0x1fe4520c21d049e 0xe5c00681f88ff3 0x2904162846507aa) (w 0x203c4fe8b450732 0x1fe448385d90d0e 0x7dc0ed83ef0492 0x171c486824f043a)) (q (w 0xb7a1f7c8ff0f3a 0xa843264a41835e 0x176434488171002 0x171c48687f9120e) (w 0x18b44de4a6b888e 0x13ec46a8601173b 0xd942978873061a 0xdec1ea8447103a))))) (q (q (q (q (w 0xa845f78595080a 0x1e74474824f03ee 0x24a440d877b0afe 0xe6459e842d1022) (w 0x1a2440789fd168a 0x1fe448383ef0bb2 0x8640ed85c7121a 0x29ac1ea43ef843a)) (q (w 0x93c0fb837b0b1e 0x203c4fe8b450732 0x1fe448385d90d12 0x8640ed85c7121a) (w 0x2c8447a41f7843a 0x1e7447481f713f2 0x24343fc89070bb2 0xbdc07683ef0b8e))) (q (q (w 0x8541088df31176 0xb0c1508ddf043a 0x29b20fbc24f0492 0xfbe19480ed0542) (w 0x7dc4898215199d 0x26c2216c21d0432 0xbbc16381db0542 0x87410a821107de)) (q (w 0x2bc46b588e88b8f 0x89447a86cb0a62 0xfbc10f85c706a6 0x23fc306861101da) (w 0x86410a8211085a 0xfbe0fb8913043a 0x2bc44a08a1711d1 0x379415083670ee6)))) (q (q (q (w 0xbdc194842d11fe 0x864108821507de 0x8460fb8913043a 0x141c10887a91175) (w 0x84426988e88423 0x23fa108c1f71226 0x7dc4898211199e 0x84610e82150432)) (q (w 0x7dc48986730d31 0x84410e82150432 0x16820fbc24f1bc2 0x7d2108c60f0c16) (w 0x86633a85cb1b7e 0x6dc66e89ff1a61 0x93c3068218843b 0x185410e42198c1e))) (q (q (w 0xfbe4d68958843b 0x183430883531b91 0x22ec19c83ef085b 0xae44a345c78606) (w 0x24343fcc1e30f3b 0x10b42e388a70432 0xa1c4de42199afa 0x171e0178d84885b)) (q (w 0x8d24d6c67315dd 0x212466e8083035e 0x250c41384550fbe 0x26b447485070d6e) (w 0x180430a8b61114e 0x327c48681f711aa 0x1b3447f860f0c1a 0x177c51848498432)))))) (q (q (q (q (q (w 0x229c0d782b903c6 0x21244838de50422 0x183c3068c9f121a 0x3b466a87649093) (w 0x2ad24d6cd5d05f6 0x26324d8c2c715e6 0x184423589ad158a 0x26c465285070c1a)) (q (w 0x23fc33986990a0e 0x185442483290d9a 0x327c48682190bae 0x23a2424c60f0c1a) (w 0x19cc42489ad95de 0xd945628c4c9093 0x1ebc4c3877b0f9a 0x133447a846b090e))) (q (q (w 0xae457788e90a0e 0x37942cf88a706f6 0x182c3088849120e 0x19cc34c860f0c1a) (w 0x212610c86cd11fe 0x212445d8a911359 0x19cc10c86cd11fe 0x2dc42858c6c9093)) (q (w 0x1b2c3aa89bd0a62 0x33841a983570c56 0xcf4197879d0fd6 0x2d8415c89ad83c6) (w 0x184418188a70d92 0x212434688d50c02 0x15fc2c386cd11fe 0x183464f890d0bae)))) (q (q (q (w 0x26c610c86150c1e 0x16440f580f117fd 0x1c8449482fd024a 0x1eec3d9850b0eda) (w 0xb242bf84a9131a 0x13e4174849c93ff 0x194423489450ce2 0x27fc30782530c22)) (q (w 0xfbc1a986cb0a62 0x18542eb860d0c22 0x27fe54888e90672 0x3c449c8bf1186d) (w 0x1a843b881bd0376 0x29dc1b0899714ca 0xb244ff88f5044a 0x18544d888bb0672))) (q (q (w 0x1a4434688d50c02 0x183464f890d1092 0x86436688ff0c1e 0x23d449a8d768d23) (w 0xd4c11287410d96 0x78c234879d1a36 0x229c33882b90bbe 0x1a34308830305ce)) (q (w 0x183464f890d1092 0x241c10882190c1e 0x2f0c47442118d22 0x241c10888bb1522) (w 0x86436688ff0d22 0x27f43ef81fc8423 0x15fc41088271052 0x866235848683fb))))) (q (q (q (q (w 0x229a173c4af1241 0xd9a257c2110bfa 0xd4c3fc468d988e 0x183430886730d86) (w 0x8442f8890d095e 0x1e762988c6c8d23 0x183430889ad16c1 0xae42ea88d50c02)) (q (w 0x243447a857f095e 0x1a4430a868b0be2 0x1a2e10885f7120e 0x241c3648dcd1175) (w 0x12bc15c868b094a 0x8442f8890d0bee 0x12be37383668423 0x8461088b9b11fd))) (q (q (w 0x30da345c1b705bd 0x1b9e07d869181e2 0x752424c1af0b49 0xb2c16f4997807e) (w 0x15142618572935b 0x1cd40df49b18a42 0x285e2808c3093ff 0x28c60d982ad041d)) (q (w 0x29ae0f2839f1689 0x30124f5c4c913d5 0x7845494ac58cfa 0xae43264af1955a) (w 0x19ec49088f495e7 0x229c0f18c3a9643 0x23d44e88df0967b 0x206c3bd8b211242)))) (q (q (q (w 0x17a4344880f126a 0xae41088913114e 0x363c6c64b21914e 0x372c0f1839f00e2) (w 0x180433c890d0956 0x1b2a5a2c46b11aa 0x2d165a289d193a2 0x1834308864b085e)) (q (w 0x1db43bd861b0c2a 0x20444c3881b0e96 0x205c400880f126a 0x244c45385e90d12) (w 0x2d125cdc5310422 0x18343088b9b084e 0x1db43bd861b0c2a 0x20444c3881b0e96))) (q (q (w 0x17a4344880f126a 0x14c41088913114e 0x30144864b219642 0xd7c1948309167a) (w 0x23d433d8df106a6 0x1d2c3bd860d1642 0x229c2f486891036 0x185448382111226)) (q (w 0x37d2590c8a70572 0x2cf61a9860d0c22 0x19e448681e319d9 0x24d440d876d167a) (w 0x19ec6f84b3d901e 0x2cf61a98b3d11ea 0x206c3bd88a706ca 0x243464b8dc4968b))))))) (q (q (q (q (q (q (w 0x27445cdc8a70cf2 0x18343088b450a62 0x1a2440d874b0ef6 0x18544838b2111d2) (w 0x84448988a70bd2 0x1a224e8c8a70572 0x244c45385e9167a 0x1dec1b288ff0422)) (q (w 0x244c2f486891036 0x229c15c88a70422 0x194c1ef8aac9643 0x1b46c782fd1526) (w 0xd546e581e300e2 0xa2c3658679121a 0x1804306861106a6 0x1db4590853111aa))) (q (q (w 0x20444a0881b0e96 0x1a2440b88010c8e 0x23fc4e888a70bd2 0x1aba4e8c2111226) (w 0x27ca590c69f09b2 0x84448988a70bd2 0x274645382b913a2 0x2e6c1848a51120d)) (q (w 0x374c4748329121a 0x1b3c62683670d86 0x1dec2ad860d0c22 0x20644c8881b0e96) (w 0x274445385e90d12 0x27ce1a982111226 0x15842b284fd16e1 0x1dec4f9836494a3)))) (q (q (q (w 0x229c2f486891036 0x280a4f9c2111226 0x16d4326828b04c6 0x1b8432b82cf16e2) (w 0x8246c782fd0dba 0x372c0f1807100da 0x19e447a890d0a66 0x18441a986cb0cf6)) (q (w 0x1db446a86010c1a 0x203c4fe881b0e96 0x17a434488171002 0x84448989d1114e) (w 0x1dec1b289f30a62 0x229c2f486891036 0x1ac24e8c2111226 0x26f24f9c6a10662))) (q (q (w 0xae44e84b3d8892 0x186c4de48a7914e 0x17742d8839b0c8e 0x11c46f683df121a) (w 0x12b4254854b0ca2 0x18041aa8ced06ae 0x206c3b688ff11aa 0x203c49a88111282)) (q (w 0x244c34288171002 0x8c54949d18422 0x494556804f08e6 0x33b425684a90252) (w 0x274415982a906aa 0x1c843b688d50c02 0x1a1440789351036 0x203c4a982111226))))) (q (q (q (q (w 0x274610889130d0a 0x27445a2c22511e9 0x244c2fa8dd69737 0x19c25ffc8a70422) (w 0x184423a82fb058e 0x17ec6f24c058c1e 0x106451588bb120e 0x1b4261dc8e9114e)) (q (w 0x1404398870d073a 0x2fbc2bf86af037e 0x17ec48386150ba2 0x8404081c9045e) (w 0x132425f81f90ede 0x7ec0fb88d50c02 0x93c40789fd114e 0x20444a083df121a))) (q (q (w 0x22ec10889130d0a 0x241c4d085a4873b 0x218c5c2839c8edf 0x30ec19c833f1176) (w 0x2e3c40889410ec2 0x1db460288e917fe 0x84448986851036 0xacc1af439d8cf6)) (q (w 0x72c2d249a1867a 0xdfc55489071176 0x3f4245837b005e 0x19443508bf1186e) (w 0x183c30586010ca6 0x1d843b688a711aa 0x1a1440889871036 0xe7261dc2111226)))) (q (q (q (w 0x24344d08c3b0bba 0x19ec60288e917fe 0x206c3bd876d171e 0x274447a88ff0d0a) (w 0x27465cd82111226 0x17542ee89f71219 0x844489860f0c1a 0x2e6e5b8856493ef)) (q (w 0x1642623c37b13f1 0x18045f7857f0b8e 0x171e108891311aa 0x23a40d780ff1399) (w 0x37945e185a11176 0x2f0e2ea85e3120e 0x22ea361c6cf0d85 0x142c2e34c6d98be))) (q (q (w 0xe6c48386150d5e 0x19446cb890d1ba2 0x12b425481db0732 0x223c1248c4d1ac6) (w 0x24a4453860f04a6 0x203c49a88111282 0x274434488191322 0x2d142e3c2111226)) (q (w 0x218c4648c6c968b 0x158447484f90a1e 0x171c47a8b45189a 0x206c40c877b1322) (w 0x84448989d10d12 0x141c07f89748b8f 0x36f44fb88e911ea 0x379448689071176)))))) (q (q (q (q (q (w 0x244c2ea85dd0bc6 0x171c4e888a70422 0x218e26785728b8f 0x2a4a4e8c2a91379) (w 0x12457b49f78096 0x1bdc03a4af78096 0x18046c44b458f7e 0xdec3b74c6d91aa)) (q (w 0x13645908c310c2a 0x183c3058253049e 0x1662127c5c7114e 0x2f8c501476f837e) (w 0x1934350897d0516 0x186c55085110c8a 0x1b74549879517d2 0x12ac094842b15ee))) (q (q (w 0x235430080f301fa 0x206c390876d0b8e 0x205c400880f126a 0x250445d824f08d6) (w 0x244c3448811130e 0x206c39081250422 0x84448988f50d12 0x22ee120873a849f)) (q (w 0x2c8430a8dcf120d 0x1d8a483c5c7114e 0x31b4486842b085e 0x2a5f1c5311bda) (w 0x31b61b08b8f067e 0x1be419e8c7500e9 0x14dc3e087c30482 0xd541ab8be307ba)))) (q (q (q (w 0x8c57b890718da 0x235430081250252 0x1dec2e388a703f6 0x250440d87210eda) (w 0x1a2440789351022 0x93c47482111226 0xff4322424f91ea 0x20444a0861b0d5e)) (q (w 0x8aa37cc8171002 0x1a418383391482 0xb2417e812903b6 0x1c843b0824f05b6) (w 0x7dc344881b0eda 0x7de1088913114e 0xe72127c67d17fd 0x19ec60288e91876))) (q (q (w 0x26845c7824f121a 0x1a0c40d877b0eda 0x23fc1088913044a 0x22ec0f641f783ee) (w 0x93e37c89bc844b 0xd4c1cec6cf0d8d 0x8442ad85310c1a 0x93a37cc5c703ee)) (q (w 0x24342d881e907be 0xe6416781db1b2e 0x37a44be82fb05fe 0x92429a85330df2) (w 0x183c3008253111e 0x206c3b685c711aa 0x7dc34488111282 0x1b02124c2111226))))) (q (q (q (q (w 0x92447a867b0d9e 0x171c298860d0c22 0x2f0c10881f70ab6 0x244c453860f0c16) (w 0x4344ec41f78422 0x92629989bc8423 0x2c2a127c50b189d 0xa2c2da425383d6)) (q (w 0x6cc50145c7850e 0x1b409346018e9e 0x12c027820c8c17 0x192a307c3a30c1b) (w 0x1bd2308c42f084e 0xcfc59a46f98096 0x1f0e5c4881a8f83 0x223e1048dfb0385))) (q (q (w 0xffc2048cb5090d 0x223c2d889830c8e 0xe7c36e86e10e6a 0x11ac49084ab0c22) (w 0x20444c3881b0e96 0x3cc07e880f126a 0x1a1c40b88010572 0x1b841cf84aa8e6b)) (q (w 0xe0c26c8c30911f 0x121a453c78707ce 0x202245dc37d1802 0x1bf403a44dd89ba) (w 0x1b8430684aa91ab 0x23a621583a28c1b 0x23d6280869f1425 0x36b247fc04b0251)))) (q (q (q (w 0x78c2e68d8f0c0a 0x7fc5ef870e920f 0x367c1d18d8f0f12 0x100c1bf8af7120e) (w 0x1224245812709be 0x261c40d87210eda 0x34144fe88111252 0x248423584ab0856)) (q (w 0x1c3e343880f126a 0x186455681b317dd 0x2a4c1aa83570c0a 0x27f45358e030b9a) (w 0x10ac6cf4619901e 0x186457580f301fa 0x1c8438780fd01e6 0x11ac2558d051036))) (q (q (w 0x1a1c40789351242 0x241e1ab819e8c33 0x20241678a391b32 0x22ec1f384d909c2) (w 0x24a42bf839f111e 0x12ac2158d051282 0x3cc07e892108d6 0x203c49a88a5024a)) (q (w 0x1db43908811130e 0x243630c86871036 0x12ac2158d051b3d 0x3cc07e892108d6) (w 0x1c844078935024a 0x243648686871036 0x2434489caf70251 0x203c3b68721126a)))))))) (q (q (q (q (q (q (q (w 0x83a486c6871036 0x13c10549d980e6 0x83a520c06d0956 0x1ac2535c02f0572) (w 0xdac65a4b0b8d42 0x1b846c88a40966b 0x14da306c7370c1a 0x2c7c255842b09b2)) (q (w 0x3cc60e860d0f92 0x203c49a8c0301fa 0x2434343881b0e96 0x2ef25e1c46b05b6) (w 0x20045e18cf10aba 0x3cc3068409102e 0x206c3a58c0301fa 0x10ac60e82db121a))) (q (q (w 0x1a1c40789350956 0x229a5decb1f08d6 0x10ac29b83e507c2 0x18343e48b1f0956) (w 0x300c07e80f3183a 0x206c3a5880f126a 0x20444c382db121a 0xe0a453c46b0d0e)) (q (w 0x2644453856707f6 0x307430687871032 0x24d460180fd01e6 0x243440d874b101e) (w 0x261c5de848705b6 0x229e23586871022 0x291a5dec0271969 0x12ac093842b004e)))) (q (q (q (w 0x2c7c5efc4df1787 0x1c844528897121a 0x100c40789351036 0x261c23584890916) (w 0x2f8e45386871022 0x122c2018bdf1241 0x34925efc46b0912 0xe7c45185830cf2)) (q (w 0x225c65a8bff808e 0x361a600c3991142 0x2ffc602c42b0daa 0x228444b8c0107c2) (w 0x24d425583991242 0x3cc07e890d08d6 0x229c343880f17c6 0x2ffe47f86e0921b))) (q (q (w 0x10ac452889707ce 0x144426c89350956 0x206c390890d090e 0x3cc07e8811130e) (w 0x203c49a892117c6 0x2436453846b0d0e 0x33c424383fb0a5d 0x4a402586e107ce)) (q (w 0x229444b890d0a66 0x20444c3881b0e42 0x10ac5f180f301fa 0x24d4490846b0956) (w 0x229e4538687101e 0x24363018609122d 0xdac49a88b91785 0x181c16688089787))))) (q (q (q (q (w 0x49c5ef8bbd0c12 0x203c49a870f1786 0x137c40d87210c16 0x1224245840306d6) (w 0x1a1c408898708d6 0xe8a387c8a7163e 0x1e3c094806d0e6a 0x10ac45586190c1a)) (q (w 0x24d407f80f30956 0x206c390874b101e 0x229c58f846b0d0e 0x29ac245460d8e1e) (w 0x20444c3846b01fa 0x1c4343881b0e96 0x10942b2460d8c1a 0x186607f8c02884b))) (q (q (w 0x1c3e0c8829d0d95 0x2c2a0e1c1c30411 0xae45be4735865e 0x8c015820e914f) (w 0x1824303880894d7 0x2f8e3c283829787 0xe0a600c0a500cd 0xa945564c1d8efa)) (q (w 0x14043ca42af855e 0xcc44d64c3b8a22 0x28e14480a2935b 0x1932627c6530d5d) (w 0xec6104c6d880a 0xf9a64bc5a51843 0x16e2636cb7118da 0x78c1d145b983c6)))) (q (q (q (w 0x9560fb8254994b 0x2ae2401c1f71005 0x7dc51d4ab983ee 0x2d6e0fb8b5a9477) (w 0x62009c1f70025 0x7dc00e401983ee 0x22660fb8898803b 0x5f205cc1f70171)) (q (w 0x7dc190417d83ee 0x32d60fb8d408643 0x30f266ac1f71b41 0x7dc6dd4c3d83ee) (w 0x7de0fb8aa699db 0x2a9e35082cf1011 0x362268dc0130f8d 0xd5c5014d258856))) (q (q (w 0x18360fd860c9a4f 0x4c00e80190f79 0x1adc12f81be9a63 0x35064a086151796) (w 0x12aa6aec42f12dd 0xb7435b4d778732 0x36161648d609afb 0x18545e58d7d1a81)) (q (w 0x6468d4d7d9282 0x69c1794d1b803a 0xdec4064d878356 0x184c64a82f4901b) (w 0x32562d185a70cda 0x36461ee83e10a6d 0x3686009801d0f2d 0x2d426ddc35b04a9)))))) (q (q (q (q (q (w 0x280a5f0c35717c2 0x2f846decbd919ca 0x36fe046804497c3 0x4a4370804b0955) (w 0x32c26e2c46b01e6 0xb7a658c1cb0bf6 0xfec1f34dc98ca6 0x206c390852f1b8a)) (q (w 0xb4411880f126a 0x1a044088987090e 0x14d4299816308d6 0x28e44838d9e9047) (w 0x25046cc8bd915ee 0x367a483c46b0956 0x4a251cc04f033e 0x1d541b84907920e))) (q (q (w 0x196c1ab85890b5e 0xdc606b8b8f1b1e 0x250429b879117c1 0x12aa2c4c3e107ba) (w 0x203c49a8be18856 0x241a6e5c46b0d02 0x2c846cc84ab06e2 0x208c6e58d8909c2)) (q (w 0x206c390876d000a 0x121c016880f126a 0x2f640b1846b130e 0x162434088111282) (w 0x206c3b6877b1046 0x356a0b1c6811022 0xcd450143718bde 0xcfc42745898656)))) (q (q (q (w 0x241e07f88b29047 0x1aca6ccc7c91b21 0x115c3264dcd9b92 0x1b1a6e7c2b318ea) (w 0x65c2bb4dd186b6 0x116422f83f68aef 0x19e41ad8d949ba7 0x375e31486c69b2b)) (q (w 0x206c39080fd1b89 0x33c4340880f126a 0x300c0b18535000a 0x32e62358cb899e3) (w 0x13640028dcb1b11 0x58e67881630a22 0x1662678c32f1199 0x14446c44dc58c2a))) (q (q (w 0x2a2a6e5c4d90a0e 0x2a40644ddb832e 0x378603581289bbf 0x24526f1c7310381) (w 0x6400f4de5926a 0xd8a6f5c013003a 0x10441ea43638502 0x139634f84e49bdb)) (q (w 0x36aa6f8c66d0b41 0xb7a6f9c5510ab2 0x8aa6fac3350376 0x58c58f4dfb80aa) (w 0x36543328d9682c7 0x36826cbc25503ee 0x18b43254da18032 0x38161548b509c07))))) (q (q (q (q (w 0xa1c0f64e0786ae 0x382e6c78b8f1c13 0x63c706c05b0319 0x3cc07e86e09c1f) (w 0x356e0e58d5a9c23 0x2412709c25f0381 0x3b42428c1b1a2a 0x2bdc0138c049a2b)) (q (w 0x141c68a848b024e 0x180c35886af0652 0x22e465c88d307ca 0x1c843b6860d114a) (w 0x250449489871036 0xb44163880f126a 0x182434388110cb6 0x2c7c0b1860708d6))) (q (q (w 0x17f434a41638c32 0x183607c886487cb 0x25ca34ac0f910b5 0x112469c6cd09aa) (w 0x2c7e2d389738b02 0x301622f838907a5 0x5a265cc29d031d 0x15408f4d15812a)) (q (w 0x385e28d881e9c2b 0x1b743d18dcf1405 0x22ec01782d1111e 0x33742c88809154e) (w 0x365c487857f073e 0x12ac49083990856 0x24d44ce87df1002 0x208441388290ef6)))) (q (q (q (w 0x224c2358a2b105a 0x362245dc61502c6 0x1dac2e88a5517c2 0x2cc24cec46b0eca) (w 0x16c46c485d117ae 0x3622598c6150856 0x1edc2e887ed1aba 0xbf459884ab0f66)) (q (w 0x1ada4cec46b133a 0x24a44a0859106a2 0x24843dd87b30e42 0x1a7c6ca890f133a) (w 0x22ec329869d0c9e 0xd1c1a4827f0c2a 0x224c2ad83291572 0x2de21a3c1630a96))) (q (q (w 0x1fea1a8c25514e6 0x10ac21786110ec6 0x17d44878d6b1b12 0x18411582310542) (w 0x47c66185110a02 0xbdc07680db1562 0x140fd846b038a 0x30fa5bcc4a502c6)) (q (w 0x19e42fa8d950c66 0x2c84215853697c3 0x1f8449a88290956 0x7c45f045378fb6) (w 0x164401781be97c3 0x32da61fc57f19ba 0x243c61f87db0a6e 0x1bcc3e4873117c2))))))) (q (q (q (q (q (q (w 0x22ec197833d0eaa 0x2de41a8824d04fe 0x247c2ad81fb08d6 0x152c30a8005068e) (w 0x35aa45dc1631126 0x8c42fa890f133a 0x36c08f8cc300c2 0x7ec0e282f701da)) (q (w 0x2de62528163000a 0x36c1498cc30455 0x6bc10f82f70d96 0x24a417e859303b6) (w 0x24843dd87b30eda 0xd6c5f0890f133a 0x193c34f8b7906a2 0x185445d86530d3a))) (q (q (w 0x7ec2a58347123e 0x58c449855b000a 0x11ac571848a9177 0x10bc4fa84aa933b) (w 0x10be6c4842b084e 0x27d623282c115a5 0x10bc38c89411641 0x2de66b5812506fa)) (q (w 0x71417b80ed133a 0x30fe30a855b08d6 0x64409980ad11b9 0x30fc1a8835b031a) (w 0x65c2a58347123e 0x1445d81631126 0x2dc45538754868f 0x30e435b89431042)))) (q (q (q (w 0x2f84487857f0c2a 0x224c1948ab904fe 0x26342988ce102c6 0x2d5245dc50708d6) (w 0x3b45588ab31272 0x2dc25aac21f05ee 0x243c07980fd111e 0x1f345f081250ace)) (q (w 0x2f2c1a887190f66 0x18545aa81af038a 0x338429888bb0d9e 0x141c449846b131a) (w 0xd1c00281631202 0x22ee57189be868f 0x26fe432846b0c1a 0x2b921a3c163068e))) (q (q (w 0x154440f4ae381da 0x64470a822a96ab 0x1b2c14e82990526 0xbcc33186691b2a) (w 0x8ae1ad81cb118a 0x42c0aa8e0f11b9 0xd6c2a5822b020a 0x12944498ab9032e)) (q (w 0x2f7a115c90102ab 0x1dac4c3871f14aa 0x16a40f648c58eca 0x2ab4211873d0c6e) (w 0x2f7e1a88257137a 0x2b41498dfb0321 0x65c2a586cb17be 0xd4c1aa835703b6))))) (q (q (q (q (w 0x11c46282fb05fa 0x414163866911ba 0x87c177891f01da 0x1404432822b05ee) (w 0x140fd85130a22 0x240448481cb1126 0x5544df40ad82c6 0x55457182f682ab)) (q (w 0x24240e5846b015a 0x3032056c1631202 0x2ae4331866906b6 0x3b429882f705e6) (w 0x11ac4df8ae5131a 0x141c2ad81cb1126 0x8ae1bd8abe82ab 0xd1c48481550159))) (q (q (w 0xaf45a740ad82c6 0xd1e2fa875882ab 0x1d662f98633193d 0xd425a7c2bf0465) (w 0x94c3704bdf9572 0x30fe48a83e7181b 0xbdc59687591571 0x357654987be996f)) (q (w 0xfa4219839707b5 0x1dec4034d979906 0x2f265e485949b9f 0x367a6fdce1107cd) (w 0xbfc2558e0f809e 0x1f943ed876d126a 0x2d943b282fa9c2b 0x37142c984850cae)))) (q (q (q (w 0x11ac07980fd1c2a 0x2f261be8bc89c2b 0x384454983e71876 0x1eea70cc0f301fa) (w 0x3e44ce41238246 0x354633a8d50933b 0xc061cf81eb0601 0x248444787c90a6d)) (q (w 0x6bc66e87db126a 0x3b407980fd05e6 0x2b229bc61508d6 0x1ec1a347c991a6) (w 0xb4c0e282549c37 0x2ae470ec2f105ee 0x121421782e69c3f 0x185423585110a02))) (q (q (w 0x248434f8b3085cf 0x24d440482fd0956 0x1adc41688210eda 0x15fc30a846b05ce) (w 0x2cc602386dc9013 0xcf448f8a030f8a 0xb544048329065e 0x3f40798537058e)) (q (w 0x21fc0768e1f04fe 0x164c1cc8a4c8a6f 0x18cc0d7857d19da 0x14dc47d8cb70eb2) (w 0x1a5470f8243049a 0x185443f846b01da 0x15fc5bc8cd8849b 0x35aa29bc46b0c2a)))))) (q (q (q (q (q (w 0x21fc55c8be10a62 0x202623588bb10b6 0x6bc2be8629161d 0xd1c15085cf0232) (w 0x1ec0f989a7075e 0x202448f89c10f8a 0x14dc47d88bb10b6 0x23e43398615049a)) (q (w 0x9362fe800508d6 0x2340f780e30f79 0x3240c88233031e 0x20c0ca82bf0152) (w 0xd6c30a8cab108a 0x361c2fe885f1c3e 0x2a4c1aa8300868f 0x188430f87bf137a))) (q (q (w 0x27f461f45378a6a 0x250c4108bd7126a 0x15fc283846b0d6e 0x26f40d78bc89013) (w 0xca4197833d05ee 0x14d467085371012 0x15fc2358507131a 0x1b744ff8e188a6f)) (q (w 0x14dc11b83570602 0x3f407980ed0afe 0x141c4c6853519c2 0x244c708453788d6) (w 0x2dc43b68721126a 0x1adc4a1882d1042 0x3872404cce10a0e 0x2f8430a88090652)))) (q (q (q (w 0x140fd8537068e 0x14c40768d8701f2 0x9342358507131a 0x223a1a3c0ad0f92) (w 0x1fd41f38abf0f66 0x3f407988090c36 0x141c4c6853519c2 0x2cc43cc453788d6)) (q (w 0xcbc48f89c11406 0x30e448185370652 0x217470f827f17c2 0x141c4c68531068e) (w 0x1f24126800508d6 0x361c07e80f301f2 0x33221a3c0ad01da 0x14de447839f03d6))) (q (q (w 0x11244aac39b12a9 0x141c57249a78a6a 0x934235834713ff 0x63a126c0ad0f92) (w 0xe1c67743478266 0x197c10f85a30b42 0xf960e585fd07ca 0x2cb43e4c3c91005)) (q (w 0x17f434c81cb1962 0x160c3e48d5a9007 0x7a42da47c98bfa 0x186c6e34a4d8c5a) (w 0xbcc3318802961f 0x2ae46f348038396 0x8c40ed81ef05fa 0x41408587c500f6))))) (q (q (q (q (w 0x21fc46288bb10b6 0x27fc076800508d6 0x72c2c385fd08d6 0x2b440180ed07ca) (w 0x148c00e40ad849a 0x2054243424d8a36 0x27a43278b009007 0x1854401c4871006)) (q (w 0x58c46988bc902b 0x141c40a48bb815a 0x2b423588bb1166 0x14de2bf853691a7) (w 0x1d9438c87b31225 0x1ccc5498d7d1603 0x3f4469837d0f7e 0x11ac4c689ff01e6))) (q (q (w 0x22cc283800503f6 0x3702469c0ad1176 0x12ac43c8af7187e 0x24d44fe87cd0252) (w 0x1e944c3876d0e42 0x67a598c46b0f5e 0xd743b688b70602 0x28ec56187d70b06)) (q (w 0xfe41fd88791012 0x121c1bd8a470fea 0x67e29a8c391662 0x263445a80f301fa) (w 0x141c46989ff19c2 0x11ac2fe88bb1166 0x2b40b188bd000a 0xcf4356876e815b)))) (q (q (q (w 0x1dbe57b81268603 0xb9c490865710dd 0x144430a846b085e 0x6fc70a42e78a02) (w 0xb9c2178d6a9013 0x1404288861508d6 0xcf46f7830085cf 0x35ac07e8485156e)) (q (w 0x24843d989291282 0xb9c1aa8357085e 0x185423585110a02 0xbfc51c84aa85cf) (w 0x1dec3b689351342 0xf8c590882d1042 0x25445444301885e 0x254c3dd88210eda))) (q (q (w 0x3cc180486f9242 0x2aca180c61508d6 0x21bc1808ab5177e 0x20541bf837d0c2a) (w 0x2dac556430188d6 0xd4417e82570cae 0x367c5f0804f1572 0x21be44981fb121e)) (q (w 0xacc63a845712d1 0x1b743d18a03067a 0x12ac4378253111e 0x1db449a89fd0fbe) (w 0x20b441088270ef6 0x10bc1f184e11642 0xdfc1be8615137e 0xd5c1aa846b102a))))))))) (q (q (q (q (q (q (q (q (w 0x1417383010a96 0x2b4181890103f6 0x10a4323437f82c6 0xd744de83e38c9a) (w 0x2a2435b869f067a 0x1ecc3db89411002 0x3cc55847a38c2a 0x2484217837f09c2)) (q (w 0xc041aa83570f46 0x1854173881506fa 0x24240fd800508d6 0xb9e056830302c6) (w 0xc0630f837d1005 0x1ccc5498d411601 0x3cc07e83010f7e 0x11ac28389ff131a))) (q (q (w 0xc0c1738909000a 0xb9e0fd8163015a 0x207a1bec0950089 0x169c33583871592) (w 0x362430984230b42 0x1423585fb085e 0x58c18189bf0396 0xdfe280851109f2)) (q (w 0xbd4217c0ed1ad5 0xbec16383610652 0x24843dd876d0ef6 0x2ae450683508f47) (w 0x212c61184651116 0x200e0cb889303f6 0xd9c035833d1b51 0x3f440182bd0252)))) (q (q (q (w 0xd5c6b580ed01e6 0x1dec39087a306aa 0x13e41bf89210f76 0x24044df81cb000a) (w 0x3421bfc1630606 0x2a62113c229044e 0xd82114c2c70ca6 0x1db417d82c71bba)) (q (w 0xdec64a47a38ef6 0x1ebc4168803890e 0x1e8e2fd81cb0f46 0x27d240ac46b15c6) (w 0x2ae41a882f505aa 0x212c61184651116 0xd460cb889303f6 0x3644035838315a9))) (q (q (w 0x280c3c287910dba 0x3cc07e83511872 0x11ac572890101da 0x12436e435182c6) (w 0x8a417e8dbd0252 0x1dec3b687211282 0x1ecc07680f301fa 0xd4449089750f76)) (q (w 0xdfc40a835506ae 0x26fc0e58587000a 0x1e8a1a8c1630606 0x141c23589ff01da) (w 0x2bdc61b8d9e86ff 0x4a4255822919ca 0x1db439089351056 0x1ebc3d289e90ef6))))) (q (q (q (q (w 0x19b46ee89428453 0x291c2d183fb080a 0x17ec114848706f6 0x14d41bf835506ae) (w 0x263407680f301fa 0xd442838ce113fe 0x72c2c3800508d6 0xd4615483648453)) (q (w 0xb9a1bfc6350d95 0x15e2056c0ad0452 0x17f421d4229832e 0x22f4173c6730d9a) (w 0x1e4605688b302c6 0x30e440447a38a0e 0x1ccc54985370c2a 0x14d418087bf07ce))) (q (q (w 0x3f4079898d0a66 0x67a29bc46b13fe 0x3f4079898d0a66 0x67e45a846b13fe) (w 0x1e8c2fe80050a6e 0x2b40fd8163117a 0xc044de45378f22 0x14cc29a819f1872)) (q (w 0xd5c283846b131a 0x1e442fe853706aa 0x58c00280ad117a 0x67e2918e16815b) (w 0xc0629e8547103d 0xc1a29bc55916a9 0x10cc1da430785b6 0x169a1dac3d707b6)))) (q (q (q (w 0x1e462fd81cd071e 0x8ba3d1c6111b11 0x1e420e3c1c7169a 0x20260e6838f12e6) (w 0x383a40ac65f0b45 0x12ac49082fd0856 0x2504695486f88d6 0x22ee2158dca9117)) (q (w 0xbf20fcc28d03f1 0x25fc69548d383b6 0x144428089bc92a3 0x25d62fc869892e7) (w 0x159a4dfc37b1979 0xd6454b49f588aa 0x12be15e84ae9473 0x122254bc0691849))) (q (q (w 0x27a425589211176 0x22ee3ab875f126a 0x22ea395c54b0e55 0x152c6a448bb88d6) (w 0x106254cc4d5032e 0x2b419c80ff1176 0x1cf43df48bb800a 0x69c0d4822c95ab)) (q (w 0xe7c1cd8dac845b 0x2c0615e836495c7 0x342595c5fb1655 0x37bc0e04b318156) (w 0x2d5638c8124969b 0x2dae0f5839f15bd 0x349a5bcc2bd1951 0x9fc3aa4bbf86aa)))))) (q (q (q (q (q (w 0x1c8e54987229793 0xb2468f86a519b5 0x29ee53d84a897af 0x10ea091c1231241) (w 0x1db45294c258be2 0x10ee2fb843a987f 0x168a64ac6a5024d 0x173a658c38f03a6)) (q (w 0x17a46534cb780c2 0x32f62f4884e994f 0x172a664c5e311f1 0x179c44a4cd98c66) (w 0x17a444a4ced916a 0x35062f488a29a4f 0x35261c781cd06e1 0x24826adc03f03b1))) (q (q (w 0x106258dc6851636 0x22e26becaa91c26 0x17744814d099a12 0x9540fb8cd89b23) (w 0x26440f4cd98cf2 0x2660b68173026e 0x36f668782690b41 0x5a26ddc3591b75)) (q (w 0x116c065427b84f6 0x309633a8c249b8f 0x1592586cb0d19b9 0xa441614dcb8892) (w 0x1592161c0d30196 0xa2c3244de78896 0x15446984def86ca 0x24ae4958af29c1f)))) (q (q (q (w 0x2e7251cca3904a9 0x24c2104b9d8c56 0x26564ca83669c27 0x3a607484f30901) (w 0x2ba240c4c914f9 0x17a445340af8ab2 0x229e0cb89b089e7 0x367a1b7c36f143d)) (q (w 0xdb45de49b186da 0x36616880d8943f 0x202253ecd871c3d 0xdac52348098102) (w 0x2ef61b68dc0948f 0x2b8a587c603161d 0x18145ce4ae386da 0x26262388988973b))) (q (q (w 0x2c326c3c0071c15 0x177c0fe4b0d8bae 0x31b61b58c6c83fb 0x21ba6c6c36f1b19) (w 0x12c50f486f9a0a 0x36623980d8943f 0x2a521f2c30307c9 0x1b3454c4a958686)) (q (w 0x2df65be8c6c9533 0x63a636c5d71175 0x11640094d058152 0x310c2db4d9f88be) (w 0x15643188b469887 0x382e2ef82089b83 0x18ba70aca0b0e2d 0x4dc0c644bd897a))))) (q (q (q (q (w 0x2c1c32b8ade9c2f 0x246603989189c33 0x224c5ef85371ba1 0x11543a98b009127) (w 0x15641ad837e8ea7 0x371e0558dc686ff 0x18c464f4dd18122 0x213a70ec5830bd6)) (q (w 0xe9c6e04e1f81f2 0x24d436c89129b83 0x1dc43ba8e219272 0x25ee4bd85669c47) (w 0x1d52712c0f910bd 0x1092713c2b30552 0x1a3a212c8191322 0x2bdc4d8468f88b2))) (q (q (w 0x2c6c25581290a6a 0x1db423580f301fa 0x203c49a881b0e42 0x176459a4b1b8d0a) (w 0x159c0258b1b07f6 0x58c07984ab0252 0x203c49a881b0e42 0x121c01688191322)) (q (w 0x1a1440889870912 0x4c1bc4b1b88d6 0x3642714c019003a 0x178c4414d918bc6) (w 0x38b62ee88b69c57 0xb3467cccf905c5 0x24b64968124859b 0x492717c45d0ae5)))) (q (q (q (w 0x1c045014e319236 0x38d601f84a29c67 0x1bca71bc28b16a1 0x133c6b34e398516) (w 0x38ee21589b09acf 0x152471ec0ab0321 0x160c2f68a369c7f 0x98c12c864c9c83)) (q (w 0x391614782549c87 0x280a723c04b1361 0x1652196c32d0676 0xa9c1b2433b804e) (w 0x392e16582e09c93 0xe2c726c46507b5 0x2f0c1204e4f899e 0x7b46d3873b08e6))) (q (q (w 0x9457b825f061a 0xbf40938cf7050e 0x1c843b0893512b2 0x1a1440d880f0eda) (w 0x394600282c9139a 0x299a729c1070f8d 0x9641b34a67820e 0x2bba72ac33505ca)) (q (w 0x396633a8e578be2 0x2ab436e873d1b0d 0x397623c849a9cb7 0x12a26a7c4cf1a9d) (w 0x1c2c3eb4e5f88d2 0xfdc1ba4e61817a 0xe341c2847908ee 0xf6c24e83a7075e))))))) (q (q (q (q (q (q (w 0x398e2f884d307b2 0x173c59381a906ed 0xdc1dd866b08f2 0x134c731849d0946) (w 0x395a731c6750be2 0x391a72bc675060a 0x391e25484ab0a6a 0x32a732c3850941)) (q (w 0x12a201bc03d006e 0xaf441a403d88e6 0x2940654e678572 0x103421b80189cd3) (w 0x39b607684a29cd7 0x126a345c2c90d15 0x1a9467b4e6f88ee 0x3b467b4e71824a))) (q (q (w 0x1bbe16486ee9ce7 0x1a1a73ac0ed1805 0x11dc3384db59b6a 0x39de0d581ad07ee) (w 0x33ea1acc35905b1 0x19546214e798592 0x173a621cadf05fa 0x196462148d391a6)) (q (w 0x265c2504c439c32 0x78c62149978b4a 0x397e72f84a09c33 0x133c73dc4590ae1) (w 0x39fe06d81129cfb 0xdda740c45f0ae1 0xe645cc4e8387ee 0x1c5c08c8939126a)))) (q (q (q (w 0x3a1649d812903b6 0x383a743c5470af1 0xcb46d74e0f8ab2 0x143628685669d13) (w 0xa8e1ab82a306c9 0x2ac01c4e899d12 0x3a2e37682f48073 0x36d2629cc5310d9)) (q (w 0x17a440e4e8d83c6 0xacc5df4e8f8572 0x1432748c36706c2 0x2ccc3cb450d889e) (w 0x2dca599c195176e 0x1c45134b7380e2 0x18ac1cd896e9d27 0x3a5e6b486e09d2b))) (q (q (w 0x3bc036888f1361 0x24d425581250252 0x206c3908b73101e 0x118422d8da09d33) (w 0x3a7633585a49d37 0x3a7e29984ff0ac1 0x294a750c32d1d21 0x13fc5b84a5383b6)) (q (w 0xd42751c5650ac2 0x3a44196835186ae 0x124549432d8e9e 0x234e1cc88d29d4b) (w 0x3a422c2c45b0b09 0xcb22c4c74f0b12 0x3c43704ea78a1a 0x116c5984ea981f6))))) (q (q (q (q (w 0x3a7e74f8ea69663 0xcea755c78b0e7d 0x28da19dca27037a 0x9c2cc4ead8bf6) (w 0x10342cf4eaf804a 0x16b42564eb18822 0x217a759c9351ac6 0x4c1bb4eb58bba)) (q (w 0x69c0d68eac9d6f 0x3aee46b84569d73 0xf4275ec4771591 0x1b7275fc3db00b2) (w 0x3a82616cbbf185a 0x3462750c1251762 0x2b8c3b14d198336 0x1d8e1cf87629d83))) (q (q (w 0x1a4a4ecc2bb13b1 0x1a4e33586610bea 0x1692761c061023d 0x33721cac1d3072a) (w 0xb7a495c5db1256 0x1cec0de82410656 0x7b66fa81ed1b4e 0x37d62a184c9096d)) (q (w 0x3b161d585f50b9d 0x12da763c4cb0649 0x209a764c4750986 0x17c42e4498b9316) (w 0x143c1a18a429d97 0x2bc60ee8af09d9b 0x1272767c613122d 0x15247174ed18a32)))) (q (q (q (w 0x102e20580889c5f 0x3b4e30a85e50c8d 0x2ff26e7cdcf0c91 0x38cc0444ed599d6) (w 0x6ac0d686709c67 0x39ee2a08e7a9daf 0x174a76cc92917f9 0x3b6e33e84b70cd6)) (q (w 0x37d276ec66b096d 0x9c2474df58cf6 0x1f5c39080fd0256 0x3af276fc7cd130e) (w 0x8c0924ebd8a3a 0xe7c6214ee18252 0x3b843704ee383d6 0x24e436c8b8f1dcb))) (q (q (w 0x1592773c7710eea 0x1c5c3e58129016e 0x3a940944ee992a6 0x1c845c782ff1dc2) (w 0xf9c12787d70eda 0x2ab43aa8ee90a6a 0xd9419e832f054e 0x36b2153cce106c2)) (q (w 0x3b84094824f0092 0x26445c782ff0a6a 0x1de449c89530db2 0x338415387710eea) (w 0x33945ec8aac854f 0x318e5df8c629d4b 0x19d42c185eb0b91 0x3bae27e83e69dd3)))))) (q (q (q (q (q (w 0x4a4024804b0b6d 0x273e08789ce9ddb 0x4a416780491b51 0x381417d82ff1dc2) (w 0x206c3b68b8f0e42 0x19bc25b4e058d0a 0xddc25b4eef8cc6 0x306400f4ef186ea)) (q (w 0x13e4283850f0f36 0x13e42ae8e5e9833 0x25f421682fc9cbf 0x313c12f86a10d3e) (w 0x397c35b8b650d5e 0x206c3b68b750892 0x24d440889411252 0x1e4c5798687101e))) (q (q (w 0x1a1c40b880106d2 0x179e36487990bce 0x27b44138ceb156d 0x185e227861692fb) (w 0x2c3a4f6c5eb0b45 0x169a675c6a10d3e 0xb840d786531d9e 0x299272fc33905ca)) (q (w 0x144c3a84ecf8592 0x221619c88848ea3 0x173a779c6c91139 0x19f41d581a9035a) (w 0x153468d4ef590f6 0x146c1fb4ef78aa6 0xcfc4664ef98a46 0x3bf63518e769df7)))) (q (q (q (w 0x163c25184f90d6d 0x148c09e458f86f6 0x3bfe2378488827b 0x1ee2780c5e10d0d) (w 0x2c6424447b98a3e 0x21b462d82f49e07 0x317c77d83291e0b 0x1a0440d877b119a)) (q (w 0x6ac00d81630f36 0xd4c0d380170022 0x6b40d38a229df7 0x69c12285a10c4e) (w 0x321c2af4a23835a 0x26f44f98f04990f 0x1abc194850f0a16 0x69c00b81ab0d62))) (q (q (w 0x3bf2782c88d10e2 0x2fca77ec3f307da 0x141c5f9c50b0eaa 0xb44a086b71616) (w 0x25f414182b31022 0x2234466881d0d12 0x6c00888dd0bc6 0x21b46ee8615002e)) (q (w 0x377607681a70356 0x1df443d87bf1639 0x128c58ec381098a 0x13e4285837b0caa) (w 0x21c45b285990b26 0x6c008879b111a 0x2c722ccc929002e 0x1adc2c786510a16))))) (q (q (q (q (w 0x166416e897d1456 0x1e6c34488111282 0x18546ee80ff01f6 0x237444688710bc6) (w 0x3b400b801b0022 0x2c7627e8c7c8b33 0x11a448a888f07ce 0x106c4a089350346)) (q (w 0x189c408880f07f2 0x1ef42d286850c26 0x35fc720838b10f6 0x3fc07d80f10f36) (w 0x5c008801b048a 0x223443881ad034e 0x3bec3614c7d81da 0x1a7431b81a30cc2))) (q (q (w 0x189c35883e90836 0xe2c43d85a50c26 0x92c0d682451afe 0x6c00888dd0ab6) (w 0x288c2f685d5002e 0x69c0d582f50652 0x141c4068abe8d87 0x20444a086c310ee)) (q (w 0xbd42ea83290d12 0x220c63e886d1446 0x69c0d580ed0b32 0x6c00888dd035a) (w 0x202c3574599802e 0x1224247865106f6 0x202e0d681a70a0e 0x11245b88e9910f5)))) (q (q (q (w 0x159c328869f1072 0x189c28786af0836 0x1b0c2d28c5b0c26 0x2644405879b0716) (w 0x204440c89871282 0x17542fd87970d02 0x6b40d382451446 0x4446e888d10e2)) (q (w 0x1b0e2cc80170036 0x202e344888b1021 0x203632986ab1159 0x191c22482a51e09) (w 0x20345408b9d0c8a 0x20044f9880b09fa 0x204440b83f91282 0x169434486130c4e))) (q (q (w 0xe2c3de87970baa 0x9147208ead146e 0x166443881ad034e 0x4446e86c30f8e) (w 0x21da406c0170036 0x1f1c406888b9522 0x5c00d80110d86 0x178c60146c39106)) (q (w 0x4446e85990d86 0x288a2ccc0170036 0x20c16246c38bee 0x28f2116c231045a) (w 0x17f44b642c58c9e 0x1b24266867710d2 0x5c008801b0f42 0x1b0c30a8798901b)))))))) (q (q (q (q (q (q (w 0x166400b80110036 0x69c122822c915b 0x8ba116c24b0352 0x20b415087210e36) (w 0x6a40d386b114f2 0x8bc04187d48497 0x4400d82a1057a 0x25b60d481a7002e)) (q (w 0x191c02485b103d9 0x200417e84ab0252 0x24e449a89d70db2 0x1dc43b987750eee) (w 0x25b4536836701e2 0x11d443d83ef06ae 0x1a7432886731dae 0xb24548879b0496))) (q (q (w 0x17f411683030f8e 0x22344388b6110d2 0x16643618799115a 0x7b600d80170022) (w 0x21dc125c46b13fd 0xbd440680ed18b6 0xca419c833f10da 0x69c0d586c303da)) (q (w 0x25b20f6c0170b32 0x166415c88690bfa 0x21c63338e76901b 0xce423489a90955) (w 0x3bd42e786bb0732 0x221c33a84311a6a 0x134c75c87990bae 0x20340d681a90356)))) (q (q (q (w 0x175411683030f8e 0x4400b859903da 0xc0c3e3888b0036 0x5c008801b045a) (w 0x8b62cc81ed0baa 0x1e5c2f28a231105 0x5c008801b045a 0x12aa0f6c1ed0baa)) (q (w 0x1484089422d94b2 0x7b4366887e8b33 0x20360f6887f184a 0x314c179810f069d) (w 0x9440d381ab048a 0x31ec00f488b90da 0x9da00fc4f90a42 0x1b3477e801f1ba6))) (q (q (w 0xc0c3cb82b90ce6 0x7b443f84d11116 0x185400b80110036 0x1a8c6a2401f85b6) (w 0x117c22c83f70a7a 0x351213bc6cd04ee 0x11642b489690d3a 0x15a627c86cd088e)) (q (w 0x9141a7811505e9 0x69c00881ab0036 0x151c114411584a2 0x135413b85691df2) (w 0xc0c3cb82b90d9a 0x1ef42eb81ed10fe 0x5c008801b101a 0x35c443f42298c2a))))) (q (q (q (q (w 0x7b400f81150452 0x1a7454c884c803f 0x20b469589170a26 0x45619c84190ec2) (w 0x4543cd85fd1a19 0x1b34339880d0c2a 0x20cc43481ed10fe 0x1f1c00d80170022)) (q (w 0x5c008801b003e 0x7c3618882803f 0x17545118e2a803f 0x914128834e822b) (w 0x69c0d58e8a8453 0x8a4341881b0e42 0x4400f88dd022a 0x25f2114c0170036))) (q (q (w 0x2c6459f42778c2a 0x4f41fb45698a26 0x3b5c23d81970d1e 0x13e433d85430992) (w 0x185451586b70d3a 0x20444a081ed10fe 0x4400f88dd0d12 0x27aa361c0170036)) (q (w 0xaf41b3480d832e 0x13e411585a49117 0x119409e85730c4e 0x222c3ea819b0992) (w 0x1dec36188830a86 0x914344881b1022 0x7b443f81ad034e 0x7c46e88770452)))) (q (q (q (w 0x8ae00b801b0022 0x2372361c5fb0611 0x6c008801f1806 0x69c0d58c09002e) (w 0x3b12115c22b0652 0x221c434888d8cfa 0x6b40d485dd0bd2 0x6c008801f11ba)) (q (w 0x14844e741a9802e 0x7b443f81a90456 0xe14438422b8452 0x133c251849d0d1e) (w 0x222c3ea819b0a42 0xca4340881b0ef6 0x58c3cd810f05ea 0x21ec0d381ab022a))) (q (q (w 0x6c00f88dd0456 0x7b443f80170022 0x19846ba41a78452 0x1e6c0878521034e) (w 0x8ac43d811502c6 0x23740f6887f0452 0x5c00d8011003e 0x5cc04983f6822b)) (q (w 0x3af40cb85211c7e 0xd4c076879b109a 0x256467b84190136 0x5c19c84a5023e) (w 0x222c3ea80110036 0x1dec3b687610672 0x9141a586851036 0x237408a87c704a2)))))) (q (q (q (q (q (w 0x5c00d8011003e 0x39420d3c1ed10fe 0xce467b41ab81fe 0x237430c88768453) (w 0x6a408a87c7003e 0x6c00881a70f42 0x148468c422b802e 0x33dc3ea80f7109a)) (q (w 0x206c3bd87611116 0x130c2a181a90d12 0x7c46e81ed10fe 0x69c3d0822b0672) (w 0x4400b81150f8e 0x12409340118036 0x7e23289ea802f 0x2efa08ac5010d65))) (q (q (w 0x6a674881a7867a 0x441bb83751be9 0x19045908b7083db 0x1d5460c85610ace) (w 0xd8419c832f0f8e 0xacc3bd89411322 0x2d4440d88111032 0xda43c98e070d0a)) (q (w 0x2b82115c01106e6 0x8ac6d542458592 0xfd41f583f103da 0x19ec5d1422b8022) (w 0x207c1bb8375099a 0xfac1fa83f10456 0x1334778422b8022 0x94633d80110aae)))) (q (q (q (w 0x21e41c18c3116e1 0x1e6c7708a890ace 0x1c844c389411322 0x204440c84c50f0a) (w 0x6a434e87551036 0x27bc3628c390d0a 0x306412888dd0d9e 0x36ac1b983690f26)) (q (w 0xfd41f583f103da 0x3bc41aa835706a6 0x8ac33d80110aae 0x946262879a8457) (w 0x19ec1bb83751745 0x2a44128434b8022 0xfc40f68dab0696 0x1f1c00883f507d6))) (q (q (w 0x304c3b5422b8456 0x3cc07e86dc84a3 0xfde263849e8697 0x17542f18a3b1815) (w 0x21c62f88c84909b 0x28ea443c09102d1 0x44c68e48ad8bee 0x1e6c66b8521099e)) (q (w 0x22b446e85e902c6 0x30ac1bb837306f2 0xfd41f583f10456 0x11943ea49698022) (w 0x25f6419879892db 0x1eaa4b4c2db12d2 0xb162448ab1058a 0xdcc1bc88ad12f9))))) (q (w 0x170a3d5c01107d6 0xdcc24d45c38c2a 0x17a40b1879b06ee 0xfac1f8822b1856) (w 0x4bec01107ea 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(5,207993875794555023565875363844),(8,163),(9,119860593524869),(11,153934245298183),(12,119860593524871),(14,119860593524883),(15,1013430876867133585),(24,7674638256168252850309),(27,7674732831760427630725),(28,66800826311576018872311944),(30,188022797295635),(32,7342691439533838475398),(40,15348006342191923396615),(69,45199187730642313031055823870435065860),(76,5030582337589516297595698224988280),(77,20669964317),(81,1216014784571498502),(86,6235476935654773530676),(87,113811198836890),(88,113260906021007),(90,127558852821199),(92,8043748802220791185540),(108,1932092070642745363),(115,12081062043),(116,117661972979867),(138,1711434934717685820),(139,116560313417877),(140,1071984270166769830),(145,423386199433052168),(150,1153045214162190481),(156,66497856896835771314626700),(157,9224371956933029240979),(158,8302034751047588905117),(159,8560320693277451485382),(166,13208945174268498165830),(170,454914144060538897),(177,66527433515093),(186,671102870770851908),(187,169328347856932),(188,8228238752157111845004),(190,1121523315976626344),(207,9150598491985956544632),(208,1531277205459083284),(209,1031445275242807444),(210,25233924137),(211,222108462866493),(212,222122824515647),(213,4464571480834163777576),(223,10773132750418941878276),(224,10773348923201055662084),(225,49187358565167906820731697376048496644),(227,70126147164342885991891080),(234,810742502202318980),(235,1026915284316102788),(236,1026919682362613892),(246,1013428123457339524),(250,95668787273862),(251,1040433780048076967),(252,126455716831366),(254,14056914439506230026281),(264,8449599696438547423365),(267,9076770979996205637767),(268,1531274456680013892),(270,56631627259945),(271,1112492474403037348),(273,8597029514596345782420),(274,262474118076930293647676858374),(275,70427603671345663134802062),(276,20669964308),(277,118207298977924),(278,169880385634374),(286,9445859000901500125390),(288,1769972931565568044),(290,507957),(292,17614238573116594006839822205619388460),(293,53332153114644),(294,1013431426018943123),(295,193520556679185),(296,2547732),(297,13209409045030117236743),(298,102266259734690),(301,14021128834667986165805),(315,544992736295026748),(317,71635791567149200395419796),(320,13208337187768912715823),(331,136904701436071),(334,16040902799),(337,21475221545),(339,3911146640623465381905),(343,1783483730447704105),(353,62870489056614781230874760),(354,267426484283608800526548107284),(358,29139474219027),(364,102266662445202),(371,16711950505),(372,102266997989525),(384,1117016417612955768),(387,16644513845),(397,103915929829531),(400,1121523316177952936),(401,1121523864994226360),(402,136904768757976),(406,96717976684280812919078941),(409,208913383776285),(413,107604728590813167058591749),(419,8191210140627708829838),(421,1824004582758588422),(422,12685050012),(424,2621487),(428,105015441514642),(433,886461786031288140784453779503),(436,80273342496835),(439,32039670540121858879045636),(440,1040457421158686884),(441,887298196832829572),(442,896305396087570564),(443,950348591616016516),(444,124804368744580),(446,59243748473242993550229637),(447,137455463948463),(448,1459212463857246212),(449,1459221259950268420),(458,8707894651364685815941),(459,1026937276964839556),(462,1117023564505792702),(464,1468220762757849094),(465,1468229558850871302),(472,1108004270019068054),(474,70126184012817578937352326),(478,21475229725),(495,25502367789),(497,1657384043480211504),(498,1121522216397611177),(499,15053020595190753755202),(501,923326993851793540),(503,4161241141),(504,932334193106534532),(506,986377388634980484),(507,9187446939739324186772),(516,15053034108739421585474),(517,9887945740058032709636),(524,169330495422517),(530,1697910392141504583),(534,2150158270771006118244577152696359),(535,81919925215317),(536,9187550532977523703905),(541,1153058410315161825),(545,1878051625705553965),(576,127008694296791),(599,32986691149832),(600,169881795002428),(601,3547285),(604,999917878962077846),(606,33551602663459632861003820),(607,14497276039),(622,15237452008780970213426),(623,1531276106215890964),(625,3088533),(626,15385007946422381330458),(632,544986138151632964),(633,202318260559913),(634,1220729),(646,193520556679197),(651,2150173130585465956269840052797468),(660,123160135106716),(663,544992736026787920),(667,136354408792184),(668,1837520880809984078),(692,4464580486932228972564),(699,9445746397716005126301),(704,1941645),(706,8560329700476303057032),(708,792313664997628419433094881326),(711,940899719710127762573856571429),(716,68010231773569157375869060),(732,13208364209916567142441),(734,55529364168745),(737,4464580495727852331028),(739,13208337187768711503919),(742,1612349146651205673),(744,1878058225996832845),(755,2542574905778865057049024881947901275241455657),(768,17614319690372888063741565640026431525),(773,153934379515911),(774,1116978477548609557),(775,807226369962101599172454383657),(776,1657381843852976176),(779,13577299091390624178253),(780,66527433498677),(786,15906668748),(787,15906472108),(791,1648378493358686254),(795,131407076245678),(813,1878068121400131634),(837,1387164214594281513),(838,436900847075950640),(839,1013430876934627488),(840,421967749342159459622588177011004198264836),(841,127007754363015),(842,1008892084881104917),(843,136904298913976),(850,2531609),(858,14020074990705310277692),(861,1157556511042060466),(865,136355080085689),(867,140753462083774),(868,1026920227353051177),(872,1751936540138848260),(873,123709487759495),(874,1769950938648330244),(875,1927591222076416020),(876,3449113),(877,15680047735518695325703),(878,1823994134176776196),(879,229256362557532),(880,1842008532686258180),(881,7748447747163028619411),(882,1878051626175340564),(883,51509735027119074660960470826538598421),(884,2629652),(885,1445714860993806384),(886,2293909),(887,4026966045),(888,15384953880132746117139),(889,1751958533056086060),(890,19948751844240868136501252),(891,3252489),(892,21460868448531279285133316),(893,3318025),(894,3350793),(895,8302034753247350751389),(896,3318029),(898,3318031),(899,3350799),(900,3481873),(901,3547409),(902,14352044320389790793794),(903,75566940559948561356423318),(904,3252501),(905,186922681647133),(906,3350805),(909,2293897),(911,3514649),(912,3547417),(913,1274554979637575684),(915,3318043),(916,3416349),(917,1153045214430691485),(918,3514653),(919,3547421),(921,3252517),(922,25502253115),(923,3350821),(924,3186983),(926,3252519),(930,2892073),(931,3481897),(932,69823657410009289765077124),(933,3547433),(934,14794766178158820032578),(935,14942340130748496445506),(936,47834460299284),(937,53332488470545),(938,1842030525603495980),(940,1121523315976298665),(941,13208364209916567248966),(944,3547445),(945,15237506058024617959431),(947,3449143),(950,3547447),(951,12618969216239284682759),(957,3547457),(958,3252549),(960,3219781),(961,3252551),(962,3318085),(965,3318087),(966,3318097),(968,129757741392005),(969,80273342496875),(970,14610298737421724516418),(971,756685010740740136),(972,1026900988382969956),(973,954843394345042004),(974,67401599408663191488167984),(976,963850593599782998),(977,7464189208867756729364825588121648),(979,186922815889437),(980,6174711861),(981,9187136147929090662441),(982,810740298078134312),(984,9076798002144061571207),(986,3449175),(988,9445746394417000456352),(990,1035908187637710950),(991,119687567288493311217205314),(992,208915397255197),(993,3088404),(994,1008886589873487968),(995,810728206269186100),(996,9187519006129924776105),(1001,66526963794000),(1002,657604719426961424),(1004,9076870068535266394247),(1006,126034501659974905484714052),(1007,3449189),(1008,3481957),(1011,6493974569610130817159),(1013,33249445004553216239992870),(1014,3481959),(1015,12416516149),(1018,490941842641690628),(1020,6912720937),(1023,3088753),(1024,3481969),(1025,63145226393522141440924388893980794962),(1028,125905423990917),(1029,544994935519805493),(1030,1013430876867526813),(1033,1013428677844287638),(1034,1112516666678870180),(1038,66527433293872),(1039,1117012568181407864),(1041,92369446215720),(1042,10957852425724613115940),(1047,7674638264415596716168),(1049,6778429481),(1052,125908847091925),(1053,1445706061947772948),(1060,1062975421309026341),(1062,68312352516496372314087529),(1066,46732801343517),(1073,8302034753247149424800),(1075,27917778985),(1077,8744801644812892143752),(1079,846844682385747892728970231812),(1080,75264709109550703250309254),(1081,13134550210374361653293),(1082,8560320698774741164228),(1084,193520556744781),(1086,1044953866242154565),(1088,1153045214430691488),(1090,66524010659876),(1091,56825896815999337094086801),(1092,7140250049837769191447580327452754),(1093,21475328017),(1094,1040455773166313638),(1095,1012738319093439253098075930628),(1096,9445746396616225054880),(1097,633900262296499820684259860600),(1100,123710025072775),(1107,1013428127954239645),(1110,1121522216464908484),(1117,761166618121920597),(1120,544992733543440404),(1122,93997893635188841955999764),(1124,990910129817165981),(1126,66527433310268),(1127,1108005919353659542),(1128,484579372508127609298420768501293839138852),(1129,93700827863180148449271858),(1130,15089616805076205092868),(1131,66527433310225),(1132,1026919679208005684),(1134,1116972980930379896),(1140,1468229559991721990),(1146,66526561083452),(1151,18791063559),(1155,1008905279020638229),(1158,25502244917),(1161,1540401515654209543),(1162,12618036870511105556559),(1163,208915397443637),(1164,34088082022417),(1165,2892057),(1166,828761848849604741),(1167,6936804533563372576901),(1168,188022797295701),(1169,6383316631413488566420),(1170,229254953082957),(1171,8523332619641111781512),(1172,3416421),(1173,3984960646213588557860),(1174,51682885550100),(1175,51682885550088),(1176,1121523315238346888),(1177,118761685926095),(1178,3383639),(1179,13209264929842041241638),(1180,3383607),(1181,4161060872),(1182,4161183764),(1183,5704761397),(1184,3416445),(1185,486442092244631612),(1186,549498534677430364),(1187,4161142822),(1188,131401304367238),(1189,1071984270166614182),(1190,140753462083795),(1191,2810137),(1192,169881795002421),(1193,227055460081726),(1194,3800466180030908203087),(1195,1130524467246309524),(1196,20804255797),(1197,15906611372),(1198,999917878962176150),(1199,6936791021115222950025),(1200,6936791011218812985484),(1201,123709488226454),(1202,972894631594459269),(1203,972894631594729605),(1204,8301692432391032184873),(1205,169328347856925),(1206,8301976165764761157648),(1207,13208364209916567396422),(1208,977380083239649332),(1209,262471398990104467996261335084),(1210,9187586560124268249257),(1211,3121473),(1212,32040039506532928642973762),(1213,170980568432720),(1214,66498889729843668869652521),(1215,3121461),(1216,7969804170244597121076),(1217,13577348634285194215472),(1218,2941271),(1219,3416405),(1220,436899197473169428),(1221,3121273),(1222,436900847076171858),(1223,9076843046387410722982),(1224,3514721),(1225,2892097),(1226,436900846270644272),(1227,39216871107069651019518920144064970920),(1228,1878030185027371028),(1229,1040450275608510614),(1230,47834460618781),(1231,1013428677710069965),(1232,21475344429),(1233,122060287959175),(1234,1153058408301502633),(1235,56631359103055),(1237,4501501006575768666150),(1238,169328750534692),(1239,176475777417254),(1240,3763487110841554223108),(1241,1112492474403037332),(1242,990910679573176468),(1243,169328347742228),(1244,33249445004553216240173104),(1245,1126035161671917631),(1246,262470492037476332793191841836),(1247,1121523316177084485),(1248,846777897163399315),(1249,959370087072440467),(1250,1121523316177813670),(1251,968383332164452484),(1252,3088693),(1253,1013406683718885509),(1254,66524010545172),(1256,262470492037476332793191866412),(1257,1026937271394050132),(1258,1044953874564694152),(1259,3416373),(1260,1333122667058069521),(1261,25692699239112873404039188),(1262,77379554463061318959366301),(1263,10921224649951651635208),(1264,66526963810396),(1265,972894631258988691),(1266,270245118056202276),(1267,3579082728199984545812),(1268,3514709),(1269,1013430876867526816),(1270,9187519006130528878756),(1271,2629753),(1272,12080873533),(1273,208914457518133),(1274,193520556802065),(1275,14647034586384019038212),(1276,544983389372448788),(1277,1013414380501647502),(1278,3383655),(1279,53332018872340),(1280,102770058244436240212721684),(1281,1819512527466643500),(1282,8744801638214412869768),(1283,22885113960),(1284,10478187516018175410188),(1285,27716370470),(1286,66497856833787026402869393),(1287,8560320698774472663204),(1288,549492484410327069),(1289,67078330220604),(1290,169882734526524),(1291,186923084324932),(1292,1076487317018214562),(1293,9076816019291618558130),(1294,972894631258988692),(1295,3689691127350883926025),(1296,21475328041),(1298,9076798003793396162710),(1299,153935184723973),(1300,67076719362077),(1301,208915397386300),(1302,114907086069852),(1303,3837202016899514548232),(1304,10920940921525658525704),(1305,3984965147611575386129),(1306,9076816018191502762162),(1307,1044961022799683748),(1308,67101803230257777208434838),(1309,1044961022799610052),(1311,3449129),(1312,846840451219166216171825692679),(1313,549492487162134588),(1314,169328817643556),(1315,32040223973969267557703684),(1316,114861087431616193936982052),(1317,62871706505693199774892168),(1318,1612345848116297775),(1319,8117553784115428565140),(1320,15054128489496455135298),(1321,20805312679),(1322,3514711),(1323,170979897262150),(1325,3579091739247999860806),(1326,1153058960071049431),(1327,436900847075967036),(1328,20670226485),(1329,1540282755446382662),(1330,279256165802983444),(1331,8117526762517664342163),(1332,549492487162134581),(1333,10920940892388331790341),(1334,4026925076),(1335,3984960646214394019876),(1336,20804182054),(1337,138000387637410),(1338,4161241138),(1339,67077457559612),(1340,67077457485872),(1341,423386199231971366),(1342,6789217066326523355284),(1343,8302034751047790600349),(1344,208915396993069),(1345,70126147096801536703266948),(1346,70125593703468927250366550),(1347,193520556818449),(1348,208915397386332),(1349,98966516178965),(1350,4501491993328126410820),(1351,14021056770475804819476),(1352,6510256181),(1353,1787965337157812228),(1354,229253879078941),(1355,1044953874093973513),(1357,999887088206897294),(1358,18790817809),(1359,108210667240147478123102255),(1360,1878068120527716429),(1361,1531305793096949828),(1362,56629009973289),(1363,227055728476219),(1364,169330495365156),(1365,208923115077724),(1366,1783483730447679532),(1367,1126035162746568767),(1368,4501491993328126410772),(1369,1855542426279256084),(1370,486439342995562516),(1371,114861087431616193937047612),(1372,851279847053607069),(1373,176478864769084),(1374,208913383972924),(1375,1878051627853185084),(1376,4058752123909836505136),(1377,3984965147614998298672),(1378,130857387729111),(1379,9224371956933029675165),(1380,120960977617053),(1381,18791604244),(1382,7674638254518985392264),(1383,828761849185280148),(1384,9224227824150620029085),(1385,74961075454361527884324984),(1386,89162190343223924555874370),(1387,2433032),(1388,10367286364749420593160),(1389,47834259308564),(1390,47834460635156),(1391,391858252256002086),(1393,262474421489161483201370275844),(1394,50583239802900),(1395,135255903920318),(1396,3984911097819581169684),(1397,18790817799),(1398,1878034033519509524),(1399,1121531562716471480),(1400,262463237744544753136515039236),(1401,1657384043480219689),(1402,20804427814),(1403,1540401502701559815),(1404,8560320698775009263749),(1405,2629640),(1406,4026925064),(1407,175925887311889),(1408,21475344401),(1409,1121531562515169464),(1410,1121531562515243192),(1411,31435871780660140451610662),(1412,5192853998655932791576339200704668),(1413,208914457526331),(1414,4058770141607484588068),(1415,4021795574920528740398),(1416,13208422760010325221446),(1417,16712007905),(1418,1121523316177961144),(1419,9076843046387409543207),(1421,544988887400505429),(1422,208914457829467),(1423,70126147029229947958919301),(1424,208914457813083),(1425,105014636109975),(1426,1035945576267300947),(1427,9076843046387410083975),(1428,1022420481855627428),(1429,127008962322567),(1430,1022418282630906004),(1431,1013428677844189334),(1432,932341890627543176),(1433,62870636630565721706995752),(1434,3689691126247949647876),(1435,1711427237733433373),(1436,8449437547608159789189),(1437,1153058960070656111),(1438,2150175605558518084890695901233196),(1440,8560329700476370092167),(1441,176479804366908),(1442,144295842390971137499199861702962712723460),(1443,1071978770998018193),(1444,1026899886588960809),(1445,116558702747783),(1446,262473513614020486333089488900),(1447,70124486727690471911596168),(1448,8120680496),(1449,126454307012669),(1450,3407892),(1451,21475229741),(1452,1130533264211607716),(1453,9445840973305092604066),(1454,1747442840008957956),(1455,9150431836806961201300),(1456,3911164660519532986409),(1457,4624934140076169162931527503552660),(1458,15385071003414905454628),(1459,21475172381),(1460,50583239688212),(1461,463918595878305799),(1462,1657456061760471088),(1463,972895730905170070),(1464,15053020599039849799746),(1465,153934379589637),(1466,14021128834667986427981),(1467,16644513833),(1468,1657384043480358929),(1469,64381498707634834069553192),(1470,1010270297069634516180458315824),(1471,1121518367436087446),(1472,968371786755506323),(1473,12416614441),(1474,118209647976595),(1475,3547144),(1476,3547156),(1477,59379802406960),(1478,8560262142083242008711),(1479,20804255763),(1480,4464580466589988864008),(1481,24764162152),(1482,136354743525417),(1483,1531277205727518788),(1484,1540401502702059582),(1485,123323420585954960468557890),(1486,33551491928950896100589612),(1487,1022435323047624836),(1488,108211847831768195333365839),(1489,1108004270019068102),(1490,127008492937429),(1491,13208337187768711561257),(1492,13208337187768912887849),(1493,29058629673),(1494,7969930302377627287687),(1495,8117540287063797440645),(1496,1823994134915096582),(1497,175926021685289),(1498,170427658084359),(1499,7674638256169058181253),(1500,193520556802125),(1501,1261034836450385940),(1502,32040297760945562395926534),(1503,222108462866476),(1504,9224493560170953719986),(1505,227056332455986),(1506,193520556744784),(1507,25502244924),(1508,1842068461975978028),(1509,15385052987366860038180),(1510,1126030763626258622),(1511,32644834516286960214335529),(1512,25502244956),(1513,1585326998728441905),(1514,1117010915222388856),(1515,5704687645),(1516,25502122043),(1517,3099395315889445421062),(1518,1108007568553975958),(1519,815247201609728157),(1520,127008492609705),(1521,1824012829767278596),(1522,15385052987366524493901),(1523,114861087431616193937244228),(1524,1711554781082427469),(1525,153937332477957),(1526,66527232278596),(1527,544994935452770340),(1528,170431214927919),(1529,2150175606465323098536513796145156),(1530,8120336392),(1531,8121024520),(1532,1459212464192790532),(1533,170437120507942),(1534,13134568226422474448964),(1535,15090697699227169079300),(1536,7305658333200229924999),(1537,8121024532),(1538,8302007723402040770693),(1539,108312969494662),(1541,1026940575633997924),(1542,8296391996328656499407974377340932),(1543,10920940921525859852293),(1544,127008023158934),(1545,3514388),(1546,10367538570177045381128),(1547,3837138962656104972296),(1549,1603340298196131908),(1550,1787984032748314628),(1551,67707889651730002742575252),(1552,98967322140813),(1553,1116968032187777040),(1555,2891784),(1556,1819512527466668073),(1557,981902380337037398),(1558,6287809451552621441090624690470916),(1559,1108016365452378302),(1560,1531274456948449348),(1561,4161241108),(1562,3837377684776195489845),(1563,51509735027119074660946957828498800644),(1564,753709),(1565,14610298739071461736514),(1566,981897982156251301),(1567,29059702822),(1568,77380329325404802447556806),(1569,468430991934406694),(1570,1121517267924459668),(1571,887275652884635668),(1572,468400752277372936),(1573,1657381844255637552),(1574,193520556818517),(1575,208914457788467),(1576,193520556818461),(1578,1130504673687797908),(1579,436900846270316552),(1580,15385052987366860038212),(1581,959366236432547868),(1582,7969952822025031950483),(1583,21475344437),(1584,13208337187768711651407),(1585,14905446626106523648044),(1586,8254898236),(1587,6510067741),(1588,9482671416008282644646),(1589,7859209291242790887558),(1590,6235476935105957257301),(1591,118211795656837),(1592,8560262142083711697029),(1593,1044953874564259973),(1594,175925887344657),(1595,544992733543374865),(1596,120411020517574),(1597,59379802308637),(1599,3407993),(1600,8560262141533486194824),(1601,70126110225840184721735812),(1602,74357498236005667501834374),(1603,29319919527918515213860884),(1604,70125962651884296510505096),(1605,15436906723),(1606,3837386672181287919624),(1607,1044953874766020741),(1608,70126110225840185393381574),(1609,1062977070777933988),(1610,20736802824),(1611,71335072983970160288530573),(1612,1531279404817883141),(1613,544992736026804316),(1614,75264709141079201391853767),(1615,1121527164670107874),(1616,959375034069352613),(1617,1153045214162182304),(1618,12027628455864977121286),(1619,125355600846953),(1620,13577290084191100600337),(1621,486445940870971409),(1622,986407079945396372),(1623,436900847076171836),(1624,1044961022799421573),(1625,9224489056570990903486),(1626,123709689569415),(1627,74357498236005667501695111),(1628,8818579617206003564698),(1629,1121526065091354820),(1630,756690507426242588),(1631,9076770979996407218326),(1632,6678478045741919027240),(1633,9150242661430939549736),(1634,7859128219301800099880),(1635,1121527164602982497),(1636,1026943868463816800),(1637,9187523510828929777860),(1638,7969930297429825036421),(1639,136904768757944),(1640,136904567349432),(1641,15385327710792890228828),(1642,1013429776952729733),(1643,1031448024491663570),(1644,70126220951326327857029282),(1645,18791178293),(1646,1603340847884836900),(1647,436900847076204631),(1648,6510305367),(1649,1711543786435739693),(1650,208928684867629),(1651,66526292648006),(1652,8120885315),(1653,554002682785316910),(1654,8412526037911579992116),(1655,15906472125),(1656,66527433310267),(1657,1130525566757953671),(1658,29058572326),(1659,169328817643540),(1660,29140413874196),(1661,3557179421),(1662,990910679573217413),(1663,981901280825409620),(1664,176477455401030),(1665,1071984270166999238),(1666,8191210148874247422097),(1667,29058834461),(1668,15385395272484083482706),(1669,3375225),(1670,9445854497302006997205),(1671,71335183677961894102401192),(1672,267426484283635801780595769380),(1673,990910679572783237),(1674,56825896815999337094086789),(1675,8302034753247350751377),(1676,8302034753247350333585),(1677,981897982156111924),(1678,1031443076219551892),(1679,1387155418031472669),(1680,1878054376632254524),(1681,990910679572709523),(1682,32040076422541273087926338),(1683,810740300024455220),(1684,8560329700476840345736),(1685,208914457788469),(1686,1121518367436087431),(1687,9076770979996205965462),(1688,1035947774888738918),(1689,959366236768223379),(1691,140754200355032),(1692,972894631594926228),(1693,1153058409308528856),(1694,1130540411641463015),(1695,107598936313174022259507261),(1696,1035920281392980070),(1697,9076798001593970114695),(1699,9076798003793396162695),(1700,127008962322565),(1701,15101255815),(1702,2302073),(1703,1031448024491663508),(1704,1121523315305283753),(1705,8120664112),(1706,10920940922624901677063),(1707,1914090322020401200),(1708,1031443076219043987),(1709,1026919682362613909),(1710,2150175607069896720337864199553028),(1711,8449626711987856973988),(1712,1697904893777821703),(1713,227055460081702),(1714,19931742246),(1715,9445746396616023343249),(1716,188022327394323),(1717,51682885672980),(1718,454916894853038140),(1719,67076719624221),(1720,16711950520),(1721,991252),(1723,188029843726418),(1724,153934379515921),(1725,950360688592978068),(1726,93098061459272188368846852),(1727,125908511531156),(1728,1044961021927252132),(1729,188022998655063),(1730,1697904893777846279),(1731,1396277519539568659),(1732,32040076422541273222185026),(1733,66498779337645340180627590),(1734,56494340003890612084253989675800248324),(1735,20804059155),(1736,126459139006569),(1737,1044962120431952038),(1738,137454457438383),(1739,70126110225840185325715588),(1740,224306815295565),(1741,999917878961578119),(1742,7969952820925654245509),(1743,123709689569413),(1744,981897982156013608),(1745,1022438075987951764),(1746,193520556818509),(1747,252559716987521837668862312452),(1748,262463237744553761983627837444),(1749,1008926177124515936),(1750,262470492037476332790507159556),(1751,1819630178432155689),(1752,15238406781248694181926),(1753,15976740414958695407654),(1754,544996035031523366),(1755,11363649242107862130708),(1756,8744747577974843482260),(1757,12819202210),(1758,71335183677961894102442152),(1759,59243416400319521383055493),(1760,15503843473),(1761,153937332576264),(1762,1603338648727093284),(1763,932333093527847048),(1764,1387176309222187044),(1765,193520556818511),(1766,14020912655286051184676),(1767,1445715960773869616),(1768,7637731257222756966536),(1770,10920940892388331929617),(1771,140752388079727),(1772,95668787273879),(1773,1013408883010084885),(1775,6494042131851214160008),(1776,18790621191),(1777,14315123785353289572356),(1778,15237474528977861886031),(1779,1585320401457242129),(1780,207263780880446),(1781,981897982155915292),(1782,8744801638765108428936),(1783,13578244849509985550383),(1784,1062977070777655460),(1785,123160269258848),(1786,123709488251078),(1787,32039854985043497655443502),(1788,10773132750418941878293),(1789,262470492295739762522475110406),(1790,262460819671553603842240454660),(1791,208914457780309),(1792,114859906839988328357994500),(1793,13577272069241694453807),(1794,544993833457795116),(1795,991279),(1796,10847144917140509089798),(1797,10920936388788704559140),(1798,8191210140627507470471),(1799,126458804142182),(1800,1842018981268070406),(1801,71334740861516989099909265),(1802,18858000422),(1803,8191340761509778399382),(1804,468430991934406697),(1805,1040432680335081607),(1806,136904701681871),(1807,756690505009790997),(1808,231474914320391),(1809,21542658055),(1810,1035913683047981077),(1811,224857241894961),(1812,124809201172684),(1814,1035926878462746676),(1815,8302025743848468381841),(1816,2891796),(1817,262466260059102798556430442500),(1818,8117540287062857785477),(1819,66527902957615),(1820,14352066847183013888044),(1821,3763563672035219521540),(1822,8191286718314249896081),(1824,127008962683044),(1825,1657381842846064677),(1826,860289795288826018),(1827,846781818058660489623374995460),(1828,175926021578769),(1829,1387141674538803220),(1830,8560302678877800636552),(1831,8560320698225253294216),(1833,64381941429492603098791988),(1834,1441321209106374676),(1835,1121523315103924392),(1836,136904701550776),(1837,551308944146944954005249222221244913467396),(1838,990910679573102739),(1839,114859317102700197465989140),(1840,13023761630398553096200),(1841,9187519001181854236820),(1842,990909030104408212),(1843,11275468849),(1844,7674566190327542120583),(1845,1076480171736342663),(1846,990910679573102613),(1847,990912329042010308),(1848,4026966036),(1849,169334790389813),(1850,10000212072),(1852,434205),(1853,9445746396616225120463),(1854,9445746397716005167311),(1855,810733704968315012),(1856,9445746397716005191885),(1857,65894242622850078675615876),(1858,8781695141198728511496),(1859,9445746394416664928416),(1860,1819630178432000029),(1862,544996035031523369),(1863,8120664105),(1864,222122824515644),(1865,153935184994309),(1866,13208337187768913027151),(1867,123625283020393905364451332),(1869,981899629007347752),(1870,1062975420302393508),(1871,871606505633623524487230668829),(1872,96724396223269458797633542),(1873,123323420585954960468361245),(1874,14611532850165340405806),(1875,871606505633623526136498110493),(1876,1842008535035191302),(1877,2679079),(1878,1031448573777354916),(1879,13134568226422339477509),(1880,1044961022799651021),(1881,1860044377377456215),(1882,1035913684323213340),(1883,65894242622850079749456006),(1885,831932280243174044696016683070),(1886,14698586269),(1887,1044953874766004359),(1888,68623626609927407822650923306258153476),(1889,117658952589458),(1891,136904768757975),(1892,9076811516241478590662),(1893,9187586565073077551302),(1894,549492487161815069),(1895,34088887427092),(1896,8302021240249244074132),(1897,1657385142790258729),(1898,4464598511778985189444),(1900,15385071003415039746116),(1901,71939609662750368669941926),(1902,9076820523440800456902),(1903,194069977014277),(1904,2293765),(1905,57181517570055),(1906,1842126183651753990),(1907,1842148723640483846),(1908,1121527164602982598),(1909,123314344747336098625716290),(1910,13209129821853220356103),(1911,999917878962077875),(1912,609133602681357510002217107588),(1913,8412679167448890220630),(1915,1004420928095289396),(1919,1531274456545263635),(1920,206716307038249),(1921,102763159247734262047670292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752871 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202a2e1c5e90b85 0x6bc4db480b8bd2 0x302c40586130b4a 0x1d841bc80ed0b86) (w 0x25f427c83731036 0x1eac46e85e90d06 0x441fa83eb07e2 0x18540db8b649017)) (q (w 0x13e44058d1d0f32 0x58c3cd837712fa 0x8ac61586831022 0x441fa83eb07e2) (w 0x202e3d588dd0bd2 0x2ab41578bcf0f79 0x290451d8a930bda 0x194460580fb01e2))) (q (q (w 0x2d9422182e30c9e 0xde427c8c4f0d5e 0x1d2c1b983690f26 0x203c49a881b0ec2) (w 0x1a0c408894113e6 0xfc41158c2b0bd2 0x237400883f507d6 0x29045ed42af8f56)) (q (w 0x164c20180f10caa 0x1e646e285c316ca 0x1e6c1bb82af0346 0x24a440d874b02c6) (w 0x1a0c40789351022 0x23742f4822b1856 0xfac1f883f50f56 0x2b343ea42af8022)))) (q (q (q (w 0x189c2c0826f13ea 0x13e429583cb079e 0x302c0d18a370b4a 0xdcc1bc81af036e) (w 0x1e6c4b48dab06ee 0x1a0c40c899102c6 0xfac1f8822b1856 0x23742f4801107ea)) (q (w 0x2b324bec80b0f56 0x9cc13483cb079e 0x169451d852b03aa 0x184c30a8c0b0346) (w 0x25f44ec82af0faa 0xb6c1bb837306f2 0x58c3cd896903f6 0x30ac341881b0e96))) (q (q (w 0x1eac46e85e90456 0xfac1f883f51016 0x9a456642738022 0xabe4cb85a50122) (w 0x189c2c0826f1599 0x28ec1e583cf055e 0x35e42e187d51816 0x9cc07684970226)) (q (w 0x1e6c40d87211016 0x23742f481630d06 0xdcc1bc81fb0f56 0xfd41158c2b06ee) (w 0xb6c00883eb07e2 0xabe2fd8a3a84e7 0x14d44de43cb86f2 0x13f415582b50b87))))) (q (q (q (q (w 0x27d4127864d0aca 0x13f42e142ab88aa 0x159414282b58a16 0xa16322864d0a5e) (w 0x4a437a80f10249 0x1ef42bf8eed0676 0xdd41b98447124e 0x27f4494881b0e42)) (q (w 0xaac3ea8083101e 0x2004408894113e6 0x1a1c40c8991102e 0x8ac61585e30c2a) (w 0xfc41fa879306d2 0x9cc3cb801107d6 0x193412d82848557 0x24a41b487930556))) (q (q (w 0x205c40088191322 0x1a1c408894113e6 0x8ac61586150bc6 0x441fa83eb07e2) (w 0xd040dd8dc8850b 0xa146d542ab9502 0x134c26788dd050b 0x441f583f107ea)) (q (w 0xf2c3cc849b0677 0x441f5837706e6 0xa121e5c2730f2e 0x441fa83eb07e2) (w 0xf5c0418466850b 0xa143cc45c387a2 0x170c2fe88dd0bf6 0xfac1f8837506e6)))) (q (q (q (w 0x166413987970022 0xb6c1bb8373093e 0x302a142c0110796 0xde4142833b055e) (w 0xfac1f883f506e6 0xa1613987970022 0xde446e884d1175 0x1e6c61583730f26)) (q (w 0xfc41f583f50456 0x2a446d542af8022 0x9cc3cb82af09aa 0xfac1fa82850f36) (w 0x6aa157c01107e2 0x8ac61581630bba 0x441f583f107ea 0x6ae142879b04e6))) (q (q (w 0x1f5407f8339095d 0x17f41eb80690106 0x1e6c15781ab103e 0xdcc1398797050a) (w 0xfac1f883f506ea 0x31b43cd41ab8022 0x1ef41f2849b0f32 0x35441e885c30ada)) (q (w 0xdd41b98793134a 0xc0c1158c2b06ee 0xfac1f883f50bfa 0x9ce0d587c70022) (w 0x3b407c8a7d1bd5 0x19d42e781f115ca 0x141c3cc85d70f7a 0x36ac23580ad115a)))))) (q (q (q (q (q (w 0x9cc26984d50f36 0x1e4c1bc83030bfa 0x8ac615837506e6 0x441f583f107ea) (w 0x1282139c1ab0f8e 0xa1627c850f18b6 0xbec3228e390e61 0xf540178447037e)) (q (w 0xc4412f864f17da 0x2d9435b8a89189e 0xdd451d87990c2a 0x250440d876d03f6) (w 0x20c40b88011022 0xddc14289f50faa 0x2b43cd84cf1b56 0x1a0440c89910f26))) (q (q (w 0xdcc0d587c7109a 0x23741158c2b06f2 0xfac1f883f504e6 0x2934379425f8022) (w 0xbc43981bf0e62 0x15fc35b86a1055f 0x18545b28a8917fa 0x17ec2fa87990f7a)) (q (w 0x25044fe828504be 0x36ac408880f1252 0x7ec1bb84cf0d02 0x237442680ad0f36) (w 0x30ac1bc837304e6 0xfd41f583f10456 0x6ac3e387930022 0x97c73a849e84bf)))) (q (q (q (w 0x237442680ad0f36 0xdcc3c9837904e6 0xfd41158c2b06ee 0x6ac00883eb07e2) (w 0x1cc4b683d2815b 0x43c093852b00d2 0x97e24d849f01da 0xb3c627862d161d)) (q (w 0xe6c17e8db50a66 0x133c6d58e191ac6 0x17b43de81e304be 0xdd41b483791476) (w 0x206c390876d101e 0x1e5c34388111282 0x1f1c0b1879b015a 0xddc1158c2b0356))) (q (q (w 0xfd41b983f107d6 0x1bb42f342738022 0x1e6430a881b0e42 0x1a1c2678dab04e6) (w 0x58c3cd80ad0f2e 0x8ac61581ab0f8e 0xfd41b983f107d6 0x206c390825f0022)) (q (w 0xdcc0b1879b0d0e 0x8ac615837706ea 0x441f583f107ea 0x2b43cb81ab0f8e) (w 0x1ef42f885ce84bf 0x9ce1bc81db03c6 0x17345ce83fb15e5 0x1fb440085910366))))) (q (q (q (q (w 0x1d943b4892916ca 0x30b219dc61506d2 0xae468881b30372 0xda43c98d8f05f2) (w 0x21c43de879704e6 0x441ba80ad0ce6 0x1a7c350833b06f2 0x1e6430a86530c9e)) (q (w 0x1ef43cb8373115a 0x97c40f867310e2 0xfac1f883f5015a 0xbe61bc801106ea) (w 0x1b7450182cf05f9 0xe7c0d981b91b1e 0x1f7c31685b70b26 0x209c0fe876d13fa))) (q (q (w 0x15fc544882d1042 0x9cc43887bd05f2 0xdd41b487930ce6 0x1e6430a80ad0f2e) (w 0xdcc12f881f115a 0xfc41158c2b06f2 0x7f600883f507d6 0x126a12fc67510e1)) (q (w 0x1b34395427389a6 0x37ac19dc4d505f3 0x1e6c2838dab0a26 0xfc41b9837704e6) (w 0x13e400883f507d6 0x133c6d5436983fa 0x58c3cd849b050a 0x7f427c836911ba)))) (q (q (q (w 0x8ac615837706e6 0x441f583f107ea 0x32120d5c1ab0f8e 0x177c40f87bd0cea) (w 0x1e5c0d585d50bd2 0xdd41fa8379015a 0x2b600883eb07e2 0x16920d5c5f91475)) (q (w 0x194c50941fd8c4e 0x11c459084a6850b 0xf2e32884aa86d3 0x1b521eac8751475) (w 0x171c1b143e581e2 0x27f440d877b0afe 0x25640054363901e 0x37f2257c005171e))) (q (q (w 0xc54468820504b2 0x241b18d53119a 0x2044494857f0006 0x2bcc0df42058d0e) (w 0x26f4354873116ea 0xc4400180090de6 0x15fc2e38a9e8013 0x2435485928623)) (q (w 0x138410288730622 0x3c406b865b1786 0x1dec2bf8bf71806 0x20444a089291036) (w 0x205c400880f13fa 0x4c05640098d0e 0x117c65a801d01af 0x13543668880840b))))))) (q (q (q (q (q (q (w 0x170e03c8e688b33 0x8b6235822d0831 0x171e35b89771441 0xe9c64845e7867e) (w 0x25046e646878be2 0xd5415a46a993ae 0xd842b385650506 0x2b5401e42b586ce)) (q (w 0x6dc16646d59b0e 0x1f5c74f472b81e2 0x49438f87210ef2 0x2b5c1074793934e) (w 0x1eae28585668f37 0x143429985350659 0x1c843bc87d70ac2 0x15fc68847bd8e3e))) (q (q (w 0x16740ec47d583c6 0xe2c0ec459d8086 0x213619c86a89017 0x202e24d8cfd1015) (w 0x16742fb8d5b0945 0x10e0218e348b3b 0x202c2ce838b1505 0x4a20ecc04303b2)) (q (w 0x382a2ceca450d4a 0x194c51546a58572 0x1f843b0882905be 0x202e30a8cdd0fca) (w 0x32121fbc47507ed 0x14740094871996e 0x9746a948738a4a 0x38c0b4426584ca)))) (q (q (q (w 0x11e462e487581b6 0x22ee1988af09103 0x1ada468c42b1779 0x115a1a2c3450c3a) (w 0x191c325861b0f7e 0x1e0c3fb879f0c5e 0x804215860f0f16 0x363c14384ab03c6)) (q (w 0x2c257803d08e6 0x183a100c07100da 0x192e25484ab0c22 0x5aa493c2c91109) (w 0xc6c0b949698266 0x160c4f6431b82d6 0x25de4a08e5e92db 0x25f640d88110ec2))) (q (q (w 0x34fa4cbc51d0939 0x148443149a58c9e 0x11e4084849c90c7 0x26de07c8c129353) (w 0x160c3398c9d1dd1 0x141c5f487d2939f 0xfa41f9852a93db 0x4fe2fb813e8a57)) (q (w 0x4a511c083106d 0xf6a05cc0b9074a 0x103c68d4a239446 0x12b251ec4e7086a) (w 0x290649a8d63162e 0xef252ccc6514ed 0x18c408c4a779cce 0x2a7e23e822a9533))))) (q (q (q (q (w 0x1d2408e811b1de1 0x6e407e8c168e93 0x2b5628985e6959b 0x185456bc5d717f9) (w 0x20b46d9882095c3 0x2c6621d88b4962f 0x303a59fc2cf15e1 0x25e2412c1b9104a)) (q (w 0xaec6ea4bcf8892 0x302609b818e97b7 0x37c25d84ef0ce1 0x28f41e844ef81b6) (w 0x159a609cba50756 0x304c7164c179c62 0x304e2ea838b1072 0x236260ccd4d0251))) (q (q (w 0x1f1a609c4c51826 0xf1c2514c258236 0x22cc27c8a2c878f 0xaf44f88d52945b) (w 0x116468d851b18a7 0x28b42328837081e 0x11642408d1a945b 0x317622c8d1a98b7)) (q (w 0x23641c585831475 0x32e43654c658baa 0x31f65c4882c98db 0x20da64ec3cb0d65) (w 0x10ec23288b502aa 0x1b141a989f109f2 0x15b451e867309d6 0x22cc51688bd0a36)))) (q (q (q (w 0x15b6459840f18ba 0x19dc2638475096d 0x245648a89bc996f 0x32e62f2861515e5) (w 0x24405f8dbb031d 0x1fd435b832902d2 0xb4076898d0a6a 0x261c4a084870912)) (q (w 0x11ac0ca85670f9a 0x13e4436851d115e 0x119c27684d7147a 0x156c20784471a36) (w 0x35b445a47f58ada 0x27c427484f91a3a 0x346c3fa852909a6 0x103c51688bd088e))) (q (q (w 0x49269ac56d0ab6 0x214469a80ed0f7a 0x13e445c88ab0fea 0x264c44547bd8ada) (w 0x19ac45647f593ea 0x22b62698d1d0716 0x313c31785ab05f9 0x20043248cab0fe6)) (q (w 0x2c3c120876d1282 0xd5c3eb87cd0fa2 0xcbc15389f519c2 0x20dc15e87f5067a) (w 0x111c45c88ab08b6 0x15b43de842309f2 0x10cc65b85268b57 0x2f8a324c40f07e6)))))) (q (q (q (q (q (w 0x2afc74886150c36 0x2340b483291286 0x22bc2948467032a 0x1c8409280ed07ee) (w 0x159c3eb87cd0ef6 0x13b427c84471172 0x8427484b7076e 0x21b4512811b07ea)) (q (w 0x346c33b84cd1a8e 0x156c2d588b10c92 0x28f451688bd0ada 0x281c781456d881e) (w 0x50419f85131516 0x192654581248b57 0x12243dec02d148d 0x352405647f3890e))) (q (q (w 0x28b60738670940f 0x1a45c34a3d89ee 0x34d6232812c97c7 0x34fe25c89a31849) (w 0x1fce23585330fe5 0xe2c23c81070941 0x126c29281129a8b 0x12e477b83851a72)) (q (w 0x13141d6800d002a 0x1ff26a3c11d08ea 0x4347294d499db2 0x2dfc06d83749a9b) (w 0x346a6adccb71a5a 0x4746124d6d8a3e 0x13dc07183f4984b 0xfd623a80b9071a)))) (q (q (q (w 0x13da563c51d158d 0x33a020c49b0082 0x1a8c11e4d75814a 0x351c6a6849c9b67) (w 0x128a6dac475098a 0x351c26283851a9a 0x13e4459850f10a2 0x127406d81ec9a8f)) (q (w 0x130c40987b119fa 0x31120f6c67b08ea 0x11d42638cfd1ab6 0x155c0f68d469b9b) (w 0x66c2b941ed89f2 0x36d627c8db49a8f 0x36d4428850f1165 0xfd47368c029b6b))) (q (q (w 0x22f460980b90d46 0x7b443684f91b9a 0x155c33d87b11d92 0x36d426184751026) (w 0xfd628c8d6c83db 0x104e209841d0ae5 0x130e4948941156d 0x2ade2eb8d490c8d)) (q (w 0x15fc1408eed1b51 0x173c1dd896c8503 0x160c2fb821b0442 0x3ec1f24d498cea) (w 0xc5c1358e4487cb 0x3ec01289cc9adb 0x11842e149cd944e 0x325e64b8420944f))))) (q (q (q (q (w 0x39626dac0f710b1 0x9c1c04dd38606 0x66c2908d669bab 0x377623f8a1a9acf) (w 0x215a51ac47f1469 0x9e417a4deb867e 0xdca705c1d10b42 0x2b257cc5a315f2)) (q (w 0x288257ccaf903a6 0x2741614afb95f6 0x357e0e88d5e9c57 0x38d6082810b0159) (w 0x22bc45e81631161 0x38fe1d780ac9c73 0x391628c851f1b41 0x28ea728c8331211))) (q (q (w 0xffc4de4e538836 0xd9c1b086b70506 0x2bda72ccce517b2 0x203c49a881b0eda) (w 0xe8c7558e089cbf 0x273e2f589ce9cdb 0x74c17882d50159 0x13c2574e7585ee)) (q (w 0x37a409282ff1dc2 0x12be40d87210eda 0x2a4c081801705fd 0x382417e40178e22) (w 0x534365471185f6 0x207a0a6c69d0c9e 0xbfa6f4c5190a3e 0x63a52bc46b14ae)))) (q (q (q (w 0x17746a04e09826a 0x37ce2a58df29a83 0x3532133c2670815 0x133c4cf440b821e) (w 0x35362648e7a933f 0x7a73bc6751d95 0x134c09f401f8332 0x2b1e23b8ac6827f)) (q (w 0x1d220ecc4d303b1 0x117c62d47498cfa 0x39b60278e6c98b7 0x2462343c3e90d0d) (w 0x3c41664919856e 0x1f562ed87d4859b 0x2b323a8c0f90ea1 0x2f447524acd80e2))) (q (q (w 0x3a2e2ec8eec9cf7 0xa0272ccbd11cb1 0x2cac50342818bb2 0x49c50f8ce6940f) (w 0x1224201881b0e42 0x11ac3428811130e 0x181c6844a1f93f2 0x10ac52346078c12)) (q (w 0x339c50f89210006 0xe342880f126a 0x175407f8c4712f9 0x287a4bec68502c6) (w 0xb1c16882f101da 0x19e431988d31572 0xc2425583991a06 0x1e9c65e897d1a4e)))))))) (q (q (q (q (q (q (q (w 0x1db400885d508d6 0x24d440889871036 0x161c33f8685101e 0x58c6538d410b06) (w 0x16046dc831a8f4f 0x100c2c680028637 0x23d45e382e513f2 0x58c19c80ff0f52)) (q (w 0x20444a0881b0ec2 0x23fc4d8458d8d0a 0x35cc47ac0fd01e6 0x16a467389210856) (w 0x206c39081631b22 0x23fe342880f126a 0x206c39088f50f85 0x203c49a89210856))) (q (q (w 0x1f0e67385a90d0a 0x23d628885011b11 0x3b4401842b06da 0x261c0b185d508d6) (w 0x248467388111282 0x72c342880f126a 0x137c201800286db 0x38b41b689f90912)) (q (w 0x58c2ad89210f86 0x24d4408898708d6 0x16343d38685101e 0x5d2001c8ff0b0e) (w 0x242c1b882f506f6 0x17740e58329058e 0xc45c8bc71786 0x25043d3858d11fe)))) (q (q (q (w 0x58c3428811101e 0x2f443de400388d6 0x15da0bac4870912 0x20421b6c51b0a7e) (w 0xcf463a4371957e 0x4dc09980d68aef 0x1a7c26c86b28b1b 0x141c235898c8f4f)) (q (w 0x1f0e12c85928f7b 0x200e2f6838f0b45 0x19f42c185ed131d 0x160c72984a291ff) (w 0x263e0498a2692fb 0x27e629084d105f1 0x12a250fc1071a45 0x39b2468c4ab11a2))) (q (q (w 0x289e25584a90a6a 0xd92623c3031aa1 0xd2c6148daf034e 0x1c843bd8aeb024a) (w 0xf9c27e8456834f 0xce46a9445787fa 0x5a46b6818e98eb 0x324265eca9b0266)) (q (w 0x3122681c3d1082a 0x2ac01b4d0980e6 0x13543668d349a47 0x36be0d7879a9a6b) (w 0x24da6dcc5211a25 0x206c407876d13fa 0x17862f081e31e02 0x13da49bc13d0171))))) (q (q (q (q (w 0x335a74cc1370a36 0x2b8a74fc4770a32 0xd547024ea581e2 0x149a11cc23f0472) (w 0x8fe0b7818b09ce 0x149e4c387cd10f1 0x1d8409381ff1551 0x248453d87bb0e42)) (q (w 0x3aae164846b01fe 0x49409480f31c8d 0x31b275cc46b17d6 0x492636c6a3026e) (w 0x2c1a762c3e71c22 0x1de42c44b07873e 0x1c7c29a83570a0a 0x4946b5893f15ca))) (q (q (w 0x162607f898908d6 0x2f7c71a81c51c35 0x37b42cf493f94fa 0x1efc7514989870e) (w 0x37b60058a930dc2 0x1dec7448bb11805 0xf6270dc6891036 0x176476a4e898752)) (q (w 0xca40d78a6e9d47 0x29be30a82f105e6 0x37ba3ffc7ff1da5 0x2bac1a58a031852) (w 0xcbc3bd87211002 0x250c3eb87d1067a 0x121c20283fb178a 0x22ac45c85270912)))) (q (q (q (w 0x101645788b108d6 0x1f444008ed30705 0x1efc1b285610516 0x2a4c3c38a031852) (w 0x33945758e110696 0x22ac45c877b0e42 0x3f40798487080a 0x22bc5ec846b0912)) (q (w 0x3b4c3f945279162 0x33941b289bd0516 0x30a4575871f0ef2 0x14cc3df874f1526) (w 0x1f5c4038c4d0a6a 0x22ac45c8bd90a4e 0x122407e80f3080a 0x149e45788b108d6))) (q (q (w 0x26445758d5d1899 0x149c416882b0e42 0x22e424480f301fa 0x22bc458846b1156) (w 0x14cc7624527880a 0x1f345758c4d0a6a 0x149c3d789870e42 0x22ac45c88af080a)) (q (w 0x33b434444059162 0xcf43108b8a8a4f 0x2dc43d54b8b855a 0x294429a853307ce) (w 0x135c69c80b88f57 0x14c45b880ed196e 0x1b642b08567024a 0x11d43bc89910eea)))))) (q (q (q (q (q (w 0x7b443688bd12e2 0x1de44c887ab1162 0x27bc45788b91156 0x2e5c544838293df) (w 0x2f1443c8b7109c2 0x27bc2838beb189a 0x261c3c388ab1172 0x1dd436c87731282)) (q (w 0xef23c3c7791322 0x119468b49ef857a 0x206c3bd89ef106e 0x2e92528c4cf0d06) (w 0x38dc3174c298aae 0x22e458e874f0fee 0x10a415c86151156 0x2d72317c5e516ea))) (q (q (w 0x1a7c4d2870d8e1a 0x2d9454486b70372 0x250449486150bca 0xa2c30085928fef) (w 0x28ac1af864f0d3e 0x10a440d877b1616 0x2bcc5ba82b91da6 0x250430a88171002)) (q (w 0xd7e2f288111252 0x9043cf828b1d75 0xda430787890f06 0xcf4197880f126a) (w 0x1fdc1af833f0a2e 0x10a440d874b0c5e 0x2bcc5ba82b91da6 0x24a44a088171002)))) (q (q (q (w 0x30a445886831022 0x179430a88b7115e 0x1bfa120c8ab1172 0x22cc2a18c5b0992) (w 0x120c71c84f90a0e 0x277c76d43698cfe 0x3b4c1e9862900d2 0x1d2c3ee880106f6)) (q (w 0x1a2440d8811102e 0xeac15c86150bca 0x38e42a18c5b0992 0x21441b4867f0906) (w 0x2972300c5e50b56 0x2a24769869d0c52 0x204440b89411002 0xda430086cf0d12))) (q (q (w 0x120c2d58e3910a2 0x22dc2f286790482 0x395a120c67f0572 0x22f445b88af03f6) (w 0xebc5c643698482 0x376c27c85988b57 0x1f7432a88b30916 0x18544c3859118b2)) (q (w 0x332a2c8c5e51252 0x141c20246018be2 0xcf4216460f8906 0x2bec6248919065e) (w 0x1662216c2b9089a 0x20dc03f87c7049a 0xebc0348197085a 0x135434383d107b6))))) (q (q (q (q (w 0xdec300860f1166 0x161c45588b90b22 0x37fc22385f10906 0x24a44a08b750c2a) (w 0xcec459442d8bca 0x2b5442884f90a0e 0x90445e83690c2a 0x22f42f88b128677)) (q (w 0x3b722c8c8b70482 0x10c426683ab0a62 0x16444598405189a 0x1ff476986290676) (w 0x2b54428842d0f9a 0x120c33a82b90c2a 0x90445e83690be2 0xc1434d433b916e))) (q (q (w 0x2f1445981fb0d9a 0xae432688051322 0x22cc26a86150bca 0x19344028991178a) (w 0x22f41b485f10676 0x18542f282b90482 0x2c845de4241916e 0x3b4c31687548677)) (q (w 0x1a8434f85e516fa 0x128c259880686d3 0x141c5ce88af1da6 0xae412084f90806) (w 0x22ac5b0833d065e 0x101630a8b1d1172 0x280c4de87851c01 0x12ce39a842d87f6)))) (q (q (q (w 0x77e31681df0b69 0x6cc315862d0965 0x1fec66e8af31da6 0x1fa44fe89291282) (w 0x12ce15c86150bca 0x2dc22c8c42b0ac5 0x22ca2dac615163a 0x133426a89710c1e)) (q (w 0xcf45ce462f8cfe 0x1cd458e844f16c2 0x10b457946878c2a 0x2504400832f067a) (w 0x3a8c408881706be 0x18ac30a85e5034a 0x35c445e435f8c5a 0x2e0c45588b906be))) (q (q (w 0x9042bf82b9104a 0x1732216c5e50c2a 0x15fc4128ab70966 0x22e445585e50c2a) (w 0x10b615c842d0482 0x22e41af87ff0a4d 0x20940fd85871156 0x1854120857f0572)) (q (w 0x16441d0435f8bca 0x1e2c2da87ab080a 0x77c0f28a030eaa 0xcf4197896f0fd6) (w 0xd7c45e862f16c2 0x26443fe894106f6 0x209455b84b3100a 0x22ac2f286150afe))))))) (q (q (q (q (q (q (w 0xae476982411172 0x2e720f2c42d1166 0x185458e8a890a16 0x2ac4575834a8743) (w 0x2df45fc845708da 0x2ff45798b7906d2 0x20a439087df1002 0x18542f2882d104e)) (q (w 0x1e343c287550572 0x1e7436543699406 0x1a1c1d0869d0d56 0x1e1c1b2835306d2) (w 0x18a4315862d0eaa 0xd7c45e867303ca 0x22cc5b0832f067a 0x209445588b9085a))) (q (q (w 0x1854120857f0572 0x90645a81e58bca 0x9021afc8b3160a 0x22bc57783698bee) (w 0xc14339835f0c1e 0x295a1afc4a503f6 0x244a1d0c93b0df2 0x1f2c3b68721126a)) (q (w 0x1d541a587ab0fae 0xd541ab8c39177e 0x22e4235850715ca 0x12461344059156) (w 0x2ab43aa8a930f56 0xcbc1678a74885b 0xd944d88d00859f 0x10b415481e903ce)))) (q (q (q (w 0x14d407980fd0742 0x11ac3de8ae51872 0xe8616782a70a0e 0x10b64c88ee70f55) (w 0xd944a3877903ce 0x10b43bc41e78552 0x3b841d08016885b 0x1f5c3b68721171e)) (q (w 0x2ab43aa833f0f56 0xb3c1af89a106c2 0x5e45c88ab03ce 0x1dc43ba8e210859) (w 0x5e45588b9002e 0xe8649c89351731 0x2c621c9c3930945 0x10ea22bc89503ca))) (q (q (w 0xd7c44a443b8d9a 0x65c4ee44b385ce 0x22c42fe8ec68a4f 0x22c433b84570966) (w 0xd2c50144578966 0x115e36684568967 0x8ac404858d022d 0x11ec6e684f701c6)) (q (w 0xe3c04083da81c7 0x38c2b68c25022f 0xe9405c8a250d46 0x17f477b886d075a) (w 0xe3c69f40e38cee 0x38c25b866b0356 0x288a071c6771dee 0x10442d34591888e))))) (q (q (q (q (w 0xe1c4ea83d10442 0x1e4420881168443 0x17f40718c250b9b 0x1734115847d0762) (w 0x33440718221075a 0x12ea071c5fd0cee 0x8ae612822b08fa 0x8aa1d8c08118e1)) (q (w 0x8ae33b83ad0aae 0x309411585570971 0xec62fe83b10457 0x2e743a7833d1d21) (w 0x2c7439a85b30c56 0x1fec3bd894113fa 0x175c65488070ffa 0xf5c45b83990afe))) (q (q (w 0xaf411580811262 0xec4230840d106e 0x22cc45588b907f2 0x22d430a85fd08ae) (w 0x15b451e43b181c6 0x1736351847b0cee 0x19c435783590299 0x1f8428389fd1052)) (q (w 0xe345fe88af0fb6 0x1a8c2e683db06f6 0x322c23d85d71dee 0xe641d580b9116e) (w 0x19dc22b88b310da 0x38c45a86150bfa 0xd66040800f0762 0x1f8c2e6c9911789)))) (q (q (q (w 0x115c45985d717fa 0x3bdc25b462f8c2a 0x4a343c6770cd6 0x1a1c218863118f2) (w 0x111c457862f116e 0xf5c1ec837b071a 0x115c459808106b2 0xec407188b50bfa)) (q (w 0xc1466840e38456 0x38c44a81e5116a 0x8ae182869881c7 0x10cc2308e6f1a35) (w 0xf6c1eb88370ada 0x183c457806900e6 0xda422b88b301c6 0x9cc0ec8d8086b3))) (q (q (w 0x2a0c01a8a3683b3 0x1de41de43b18cd6 0x102c09588510e3e 0x1641d8849f01da) (w 0x7642b6813f07b6 0x7ec0f282b9116a 0x22cc071860f115e 0xdec1ac836908ae)) (q (w 0x128c2b683da827f 0x49409480ed00d2 0x1d541598b5683b3 0x1de43eb87ab06b3) (w 0xd5c0ec871f0e42 0x22ac45c801706aa 0x115c45980e31162 0x4fc44a85fd06f6)))))) (q (q (q (q (q (w 0x2f144fa859086d3 0x4fc44a85fd06f6 0x22cc1b488af0a0e 0x35dc1eb440b88ae) (w 0x4fc44a85fd06f6 0x22c41b488af08d6 0x1c8438d893501c6 0x4fe20587d70f96)) (q (w 0x1ed46d38af51c8d 0x289c6c743698ece 0x185456b836908e6 0x2bdc0ec838b116a) (w 0x4a477085fd115e 0x5c44a840506ae 0x115c45988ab06be 0x1ed409f80e31162))) (q (q (w 0x4fe3ef87670db2 0x5c1aa835706b1 0x4fc3ba87cf0f56 0x38c45888ab1172) (w 0x862071c4571166 0x3a4516413f8a0e 0x8661ab836483b3 0x261c3e588790fe5)) (q (w 0xd6629a87b3126a 0x115c4598405002d 0x1334458867f12e2 0x39642b3401781c6) (w 0xd7e287833f01c7 0xda62568ee115c5 0x142c2af83ff0d5d 0x10161ab86f287ff)))) (q (q (q (w 0xb626f802d0705 0x1d543be8b711862 0x15842b38c391cf6 0x141c5ec8e0710f2) (w 0x1dec0f288ab1172 0x20444a089871036 0x22cc34488191322 0x349c4578017117a)) (q (w 0x79600b88bd112a 0x802205c6ed1afd 0x300c5fb8aeb1c36 0x120c45588b9153a) (w 0x203c49a874b0eda 0x102c45888171002 0x22f4342881b0e42 0x7941208895002e))) (q (q (w 0x5c45e8d27112a 0x5c68588bc83cb 0x1a1421284ac8483 0x22f429a8241126a) (w 0xf9a120c8b3002e 0x194423883ff1dca 0xf425684a9009e 0x90445588b91ac6)) (q (w 0x20444a0881b0e42 0x20644c8880f126a 0x5c45e88b30d0a 0x1914675865a87ff) (w 0x17742d885af050e 0x361c6c782d11ad2 0x1cfc72f8ded08e6 0x12bc60c81251dc2))))) (q (q (q (q (w 0x142c287855d0e9e 0x7ec45588b90a0e 0x1db4408824103ca 0x203c49a881b0e42) (w 0x205c40088191322 0x14cc00b88bd0d0a 0x22f2120c8b307fe 0x90445980170fa6)) (q (w 0x1bf472f8074884b 0x10945b88c191dc2 0xffc299824113ea 0x7940fd88ab1172) (w 0x20644c8881b0e42 0x5c45e88b30d0a 0x1abc1ab8b0e83cb 0x1964328847105f6))) (q (q (w 0x2644626424197b2 0x22f41ffc6851032 0x7b464d4425802e 0x22cc21288af1826) (w 0x7944588017117a 0x22d43aa85b4884b 0x2f64672840b1c0e 0x20443bd87211282)) (q (w 0x7b4344852f1036 0x22ac45c88af1826 0x5c45e81e51162 0x307473d41ed9166) (w 0x206c3bd8e070c2a 0x30c434288111282 0x4944bc80fd1bfe 0x141c4f68bc5084e)))) (q (q (q (w 0x10940f288ab1172 0x25044c3881b0e42 0x1a1440c89911022 0x5c45e88b303da) (w 0x7b623b849c83cb 0x22c400188af0ada 0x31740f28017117a 0x79409280ed08be)) (q (w 0x22f4342881b0e42 0x14846a3440b802e 0x115e2a581e4884b 0x349c46c80831c9d) (w 0x79400b88bd0baa 0x1a7c30d832c8adb 0x250435986b70846 0x204427c83f50ef6))) (q (q (w 0x15b43418a511036 0x115c212885113e2 0xc45788ab1172 0x5c45e81e51162) (w 0x65c431432d8816 0x152c37f44578a96 0x1dec4f788510a42 0xc45786831036)) (q (w 0x5c45e81e51162 0xcb619688370816 0x45c28f8e5d0f8d 0x2364632838b1656) (w 0x22bc2ea8d271c5a 0x5c45e88b10006 0x133c196840b03ca 0x22f44588003115e))))))))) (q (q (q (q (q (q (q (q (w 0x79208bc1e5002e 0x792196c11718b6 0x31b468d440b88ca 0xd4c22f8459032e) (w 0x150c4f788d710a2 0x1dec08b867b03ca 0x22f471686831036 0xcb42058837002e)) (q (w 0x102e1f98db2865b 0x4b40f284c9022d 0x1f1a096c32d03ca 0x21b46a58937199a) (w 0x7940cc81170a86 0x12241bd8a8b0adb 0x11a423e847b09e2 0x1a144088987022e))) (q (q (w 0x13e400b88bd065a 0x16460f2812d0ad6 0x15b60f2851b0ad9 0x146c2b68d231a35) (w 0x46c61286490a46 0x66408b85911026 0xcb4342881b0e42 0x4b42b58017117a)) (q (w 0xa84018456d83ca 0x309442880ab077a 0x22bc4c0842507ea 0x150c252856b0ada) (w 0x206c3bd8199022e 0xcb40f2812d0d0a 0x6644f58017117a 0xc619681e5022e)))) (q (q (q (w 0x79408b832d1019 0x20dc00b88bd18a6 0x3cc457412d8062 0x1c844538a93024a) (w 0x1ac40d8aad13e2 0x381c6a98c3900de 0x22e460c82390d0a 0x22f408b81e51156)) (q (w 0x4b427c832d002e 0x5e0188837057a 0x16ca018c4c9126d 0x1941eb41178856) (w 0x4b66c7800a80cb 0x1e6423b831901d5 0x2a40528c0b04aa 0x3ae44181890156))) (q (q (w 0x2b1c0f2c31d04a9 0x2ac0c180a91816 0x60e04980911106 0x3af418cc5591815) (w 0x60c196c18f063b 0x244046816101d6 0x3ae0498157032a 0x58629f85491815)) (q (w 0x60e2aa854f1815 0x2444418dbb01d5 0x306060844481d7 0x14740ac80af1815) (w 0xa7c0628444815f 0x31603180610c6a 0x299c3cc801902fe 0x3ac0ca80a9015e))))) (q (q (q (q (w 0xfd609b8093011a 0x342060c0590181 0xa3c06080670866 0xfd40c882950536) (w 0x5b43cc81370032 0x24c0ca80af14ce 0x19e05480eb011a 0x19a057c51d149d)) (q (w 0x63a033c093063a 0x95409a8dbb0ab2 0x2ac048888300ce 0x65407580af1816) (w 0x65419640678126 0x1e6405281530126 0x36ec0468067020e 0x1ef2033c0911106))) (q (q (w 0x23e40c188ef0a62 0x19c471809302c2 0xb5c0b38ad080cf 0x9543cc86a70276) (w 0x2ac05480a51816 0x23404980911106 0x3143cc40af80ce 0x4dc09982551816)) (q (w 0x2bc0c78e090322 0x24c04881951106 0x2446dd8067011a 0x2a4447c40679106) (w 0x41400b808d849a 0x302c564810711c6 0x1082057c0e10156 0x34c12a82790792)))) (q (q (q (w 0x5bc2b98d6d062e 0x5a060c24d08c6 0x304062c8f91522 0x41c08288e3015e) (w 0x4cc03381951106 0x2be0c380a90156 0x1494060ca9111c5 0x4d612680eb91f2)) (q (w 0x4d46058ebd0181 0x2ae4126801711f2 0x2a4057816902d6 0x19c0ca88830156) (w 0x10d460540af8266 0x35b427380cf081e 0x306441816902d6 0x62c0338161047d))) (q (q (w 0x148c0624135832a 0x62c0608165026a 0x316471819500ce 0x315c47c846302c1) (w 0x3240678069088e 0x414062816f1ada 0x14c406080ed020e 0x65444180af0316)) (q (w 0x5a057c13300ce 0x1c5c1a4893912b2 0x32403481291b76 0x6040c28875197a) (w 0x6544418353015e 0x139c18c40af80ce 0x5c2c488e28183 0x2a46058ab91d7a)))))) (q (q (q (q (q (w 0x2414060818f0156 0x3060ca88cb1106 0x5c2988d051571 0x238c2358589131a) (w 0x220c48280c10a4a 0x30627c81951196 0x9340558549031d 0x5ac47780c111f2)) (q (w 0x19c0ca80db0236 0x302a060c0af0266 0x634273824d01d6 0x2a455c80170156) (w 0x220c0ca81330312 0x2a442a588f8818b 0x3140b5810711c6 0x6240548ab9002e))) (q (q (w 0x65444180c1031a 0x306057813300ce 0x41c055808d11c5 0x25840b48189002e) (w 0x2bc060887502de 0x23603381950266 0x2cfa055c195131d 0x153420540af85a2)) (q (w 0x31628384888183 0x2b2064c10d12c9 0x14fc74c40cf9a96 0x2f743318b8081d7) (w 0x4d608d81070266 0x268c09a80c90159 0x271a09ac4c508ea 0x54e351854d0276)))) (q (q (q (w 0x233a0b0c0471669 0x144c50a41658cf6 0x147c4da41678686 0x301c01a83d282d7) (w 0x1a14683881a82db 0x61603f8dbe8307 0xa120c3c58310e1 0x27244b583430a1e)) (q (w 0x3b2429641898d0a 0xfcc1d285411a9a 0xc43d428587d2 0xc42b428f90ee) (w 0x133c0b5429590b2 0x23c400188e482d7 0x141c28788568537 0x168413c827a862f))) (q (q (w 0x26dc3bc42799246 0xbb44be8cba84f7 0x2c542f58e410716 0xc766e783668633) (w 0x2f02196ca350039 0x343a1fac6a308fe 0x133469444258c4e 0x15262a88e168867)) (q (w 0x227446f8ad510b1 0x1dcc3298aec8ad7 0xae4510856d94f2 0x164632989168b13) (w 0x364a274c4e91781 0xaf418e45b383e2 0x344c50f80ac8c1f 0xf5c1c680ac8c5f))))) (q (q (q (q (w 0x15ee231857a8c6b 0x192634f85331289 0xb8232dc33d0ea9 0x20cc42e45918b22) (w 0x1a6e55c82f08d0f 0x1a9e37089910f55 0x1eac1b389f31c4d 0x1d844c88773105a)) (q (w 0x1aae19c875f13ae 0x5a37cc6e10f55 0xb6c3d6473f8d92 0x3b434d8e1e8ecf) (w 0x1e1e28785e68d37 0x185449489411491 0x1e46335899a8f1b 0x23423ccca910e7d))) (q (q (w 0x24e449a871f0ede 0x1d5c3af85110a02 0x11ac07f84190f52 0x1e762d4876f8672) (w 0x10ac46982d11361 0x29043058beb0956 0x1ebc3d28721126a 0x142d488c50916)) (q (w 0xae4769448b88d6 0x1e7e5f489bc8c17 0x22a3dac7a706bd 0x187c3808049009a) (w 0x34ac0de8c631b4e 0x110c38482fd12d6 0x24e44eb89410d52 0xd5c3b887730eee)))) (q (q (q (w 0xb2400283ef06ce 0xadc57e404d8672 0x42417a408b80e6 0x44418242b785aa) (w 0x25045f347c78946 0x126a3e7c6151252 0x23423edc475098e 0x34f436547dd8096)) (q (w 0x1fce30d8c4e8fc7 0xe4e00988730725 0x9643fbc7550f55 0x1dc416f8bc706ce) (w 0x24e44eb89411322 0x1ffe19c87650ed6 0x1d5448b84090d65 0x250449a8bc70796))) (q (q (w 0x1c6438b82590a6a 0x4a42ce8afd125e 0xbf46d38049009e 0xfbc1ab83550ffe) (w 0x3c416480050672 0x15643f1440981f6 0x10222cec6750c62 0x8a2204c5a903f6)) (q (w 0x49438c87e393ae 0x1fda204c409100b 0xd5c1aa8dd311ce 0x1c7c3bc800506c2) (w 0x261c0d087210fae 0x24fa3fbc1250e32 0x239c6f587ab1792 0x1d541ab81e69013))))))) (q (q (q (q (q (q (w 0x1d62406c0050f56 0x43c53e82f10cda 0x218440647598606 0xcfc19788090eb2) (w 0x4400287f70652 0x68439087d70606 0x6860928719130e 0x68419e82b314d9)) (q (w 0x25043bc8ce28343 0x1d6619e87190e3e 0x1eac28586d50dc1 0x24d44a089910d6e) (w 0x1de471180231272 0xd9c57e87710ee6 0x8ec19e82b30c3a 0x8e0fd80050b52))) (q (q (w 0x10b44c883551019 0x8ee00287791c46 0x1bd2167c355059d 0x3b8400282a7171e) (w 0x1db4390812915ee 0x20343e589350fae 0x396c5df442d859e 0x3b8457b842d06ae)) (q (w 0x1db439089350252 0x1440687d70f96 0x2f8453e46d5859e 0x1d444c688610a62) (w 0x134c473846b0a0e 0x1b540768303188e 0x16a40fd80170046 0x8e20480170342)))) (q (q (q (w 0x27420d0c2bd1329 0xacc35b8bd90c36 0x46473583d88fef 0x7640c9480987ae) (w 0x1db449a886e904b 0x1dca41bc82d1042 0x1ada428ca210986 0x218e4a08abf137e)) (q (w 0xbfa436c3570979 0x21be00282fb015e 0x21d600283411175 0x134c18c488385be) (w 0xbd40d78d108633 0x464336857d03b6 0x22561d380b50c62 0x1e32453c477132d))) (q (q (w 0x250430a84c30b1e 0x22ae1378dbc8b1f 0x2d02457ca0f12d9 0x19ac5d148b1964e) (w 0x13343c8817c9167 0x22d61dc89c48f23 0x63a45bc46107b5 0x221a45cc0a906b6)) (q (w 0x22e4443cbdf1572 0x221a082c1050266 0x4ce35181371b2a 0x22e40b4809117bd) (w 0x31cc4c783ea910f 0x35e00c80d69177 0x370408281331176 0x7d2099c5f10022))))) (q (q (q (q (w 0x18c42ce811906b6 0x17c40568013074e 0x18c402b81188b3b 0xebc00c8e1d1b2e) (w 0x365a45dc5f1001a 0x3c00e80851c3a 0x2162f888bb0b3a 0x121c255887d1789)) (q (w 0x1c844c389350fae 0x11ac28387190e2e 0x261c3e588888b3b 0x1a472387b3126a) (w 0x3f4079859d0252 0x16a4283846b15ca 0x24d4468459d8be2 0x171c23987710a16))) (q (q (w 0xcf430e86e11442 0xb3c002880d0f56 0x21f6036807119c2 0x2c10082031b1d) (w 0x24d440083bd024a 0x1dec3b687210e96 0x21f43eb87cb0fa2 0x14038806d00e6)) (q (w 0x1f5c40642018572 0x2bec390833d10fb 0x239c16782010252 0x16a42ce88899136) (w 0xc9a2cec017188e 0xe1c12a896d05d6 0x3a40708c2b1c16 0x18cc35c86bf07ea)))) (q (q (q (w 0x160c43d85f10d76 0x1e8412f843d05aa 0x3a62f885831962 0xd944f3834b177d) (w 0xae461c87d70ef6 0xf5c223837b178a 0x11c1d78b271162 0x141c2c18cc701d2)) (q (w 0x237c44e88f30d92 0x34dc62380050b3a 0x5c33a85f10d32 0x17c419288ec81d3) (w 0xc9e6cf8c8e85d7 0x65471a809312d1 0x160c42d8c911a06 0x1f141bd825f133a))) (q (q (w 0x238464783d10b56 0x320a2cecc470be2 0x1e4052823f030e 0x2f7c0858e350122) (w 0x4dc6ca81331572 0x311c33a8df3032a 0x34dc36680110be2 0x1184099cdab0d46)) (q (w 0x4ca0c3cdc10b3a 0x4ce69b86cd1b82 0x4cc23383f30109 0x21669b86cd188e) (w 0x13642708a8911f1 0x10442068d891976 0x23f4002808507f2 0x121a042cd370d9a)))))) (q (q (q (q (q (w 0x11ac1e8837b11ea 0x69c3dd89210f5e 0x311c44f85f1059e 0x4ce470800511fa) (w 0x61e69b86cd030d 0x1db44d08beb10dd 0xe843dd87710e2e 0x21040c383990956)) (q (w 0x311c44f88fd1232 0x23843a8885b08d6 0x1eea0c3cd370d9a 0x227c47e8005034e) (w 0x61c1aa88e1188e 0x21211fcd370d9a 0xe640d38133105a 0x8fc49084ab0856))) (q (q (w 0x1d4442d818706aa 0x238447e889f08d6 0x1407482eb0d9a 0x21600b8d37188e) (w 0x19d41d588b302f9 0x21600b8c47010a 0x3ada074c5f10649 0x4ce22f8459196a)) (q (w 0x1afc35e89490321 0x4c639819d193e 0x97c08f83a70726 0x17c469b8c4706ee) (w 0x11e423a84770cd6 0xf5a0bec011092a 0x3a0a0c3c3af164e 0x61c0be423f8026)))) (q (q (q (w 0x19d42f8866b0926 0x127c0088c6a82fb 0xdd6008837485d7 0x2dc06882b91069) (w 0x1f2c1b285670542 0x6041d08e850ee2 0x19d4365835302f6 0x2de2f88c471de6)) (q (w 0x216c0c0c6150bcd 0x2dc44f88f90727 0x13ac27685bf1a66 0x746ee851d09ce) (w 0xedc1dd837505aa 0xebc17583850716 0x311c1cc83a70756 0x5f44b384f90cea))) (q (q (w 0x13e428e8392816f 0xe4e19485c685d7 0xae430a85e5112a 0x311c44f85f10212) (w 0x13e4440838b11f2 0xe2c47c82eb003a 0x22041c28c47113e 0x227408d8790876f)) (q (w 0x22041c58c470d92 0x36546ec81188777 0xd92206c6310ab2 0xcfc43082b90476) (w 0xadc65082571046 0x3b844d844118652 0x388c29a83a10db2 0xd8452f87710eea))))) (q (q (q (q (w 0x1b52208c0d50822 0x159a249c8a51872 0x1b644c88129152e 0x124a24ac7750ef2) (w 0x2182249c5a91442 0x2baa26cc6030f0e 0x2bc436e806d15b2 0x2dc42b344e1800a)) (q (w 0x138477087210fae 0x95c26c8bbf0eaa 0x208c15b81af1942 0x1254249832906ba) (w 0x1474208835706aa 0x16a4206801d09ae 0x35427c85f1000a 0x97c3328881070a))) (q (q (w 0x3282206cc47002a 0x56c0fa82b70486 0x743188c1f0232 0xeec20686e3195a) (w 0x22040848385076e 0x5f42f88c47002a 0x30fc3eb415b816e 0x111c21a85670d96)) (q (w 0x4640ed805707b2 0xede05a86310cca 0xf6417f844712f5 0x1b2c0ed805706a6) (w 0x25ec17e43bb8232 0x1aec45882c7088e 0x3222206c1db0b82 0x1c8409480691802)))) (q (q (q (w 0x14c0c544118fae 0x111c2d583d9033a 0xeec20684110ace 0x147427384eb09da) (w 0x13e41db8d390032 0xeee33a85f11a6e 0xf5c207807908cd 0x1364100440d87a2)) (q (w 0x213c1a286d48403 0x25040948201114a 0x159c3eb87cd0e42 0x147402a83d9088e) (w 0xe1424c80190776 0x16a405683b7081a 0x259c27c8483188e 0x17c433a80b702fa))) (q (q (w 0x5c04280e902b6 0x227410b8c688403 0x311c05683190d92 0x259c33a85f11a6e) (w 0x3a40ad817d0402 0x251a100c017010a 0x19940ed8217955e 0x10dc15c85c90232)) (q (w 0x19d42078019086a 0x621a2c89f0be2 0xf641c280571532 0xd162f8834507a2) (w 0xd14175831911f1 0x56c100889f0f8a 0x311c0be8967016e 0x2de0748085002e)))))))) (q (q (q (q (q (w 0xcfc2f2861510a1 0x43c47c885b113e 0x39bc24e837b0716 0x20220adcc4708ee) (w 0x62030c05500c2 0x19ac24d83850c62 0x56c33a85cf0232 0x199410b417d8be2)) (q (w 0x39ac21a85c90572 0xf644ea83d70032 0x17c40be81db00ae 0x56c623889f0cea) (w 0x1f14335896682b7 0x26a4623815b04be 0x5f61c687c682b7 0x26a43e283af02b5))) (q (q (w 0x19d42f8869902fa 0x14753415b988e 0x80465c885c8403 0x159429a853309b2) (w 0x1c8440087790fae 0x43c092871d0e3e 0x39ac2e4420181da 0x1274251866b08ee)) (q (w 0x80610086c8842f 0x1c843eb850f0acd 0x3904100884f024a 0x85c07682ed021e) (w 0x19d434c8c47088e 0x1afc0c842018be2 0x43c08c819d0d7a 0x398c02a805300ae)))) (q (q (q (w 0x34dc10085ab07b2 0x97a0adc15b0be2 0x5f44d4815b06f2 0x311c33a85f10d32) (w 0x2dc4d4817d1c7e 0x17c434c808501d2 0x21600b8c470cea 0x2de45286d51139)) (q (w 0x2ebc08880431af5 0x5f619f885882b7 0x344065826d0139 0x8060d3887c813b) (w 0x201c6ff87a31241 0x1d2c4a085d1126a 0xae400287430e82 0x2bc441b8734842f))) (q (q (w 0x2342057c005015e 0x25042e889351bfe 0x3cc09387190e2e 0x28c410681e1015e) (w 0x215a057cacd08d6 0x33fc30a85230bce 0x35a136c4f911c6 0x936291824d0a36)) (q (w 0x15ea06bc01d01ad 0x160c45742eb8336 0x2efc48c43198bd6 0x11c06686dd1082) (w 0x95c13780fd01e6 0xee4313848b04be 0x16041bd83c50792 0x19d42d0896d0632))))) (q (q (q (q (w 0x17ac2c18587000a 0x21426a889f11fa 0x97c02e89c4868b 0x7444b683450772) (w 0x21fc2c1801717be 0x18cc26a875110b6 0x1f2400b425f810a 0x97c4e74345810a)) (q (w 0x21426a88e1068a 0x133404284d511da 0x1334042425f810a 0x1eec403864a86f3) (w 0x38443c782cf034e 0x1b415c846b000a 0xb4409886f0876f 0x234454987250f66))) (q (q (w 0x14442808c3b0e9a 0x282a1ddc46b000a 0xb145598ab503fe 0x10a439a83ba8823) (w 0x2504400860b15e6 0x140446887b30f6e 0x1b41db84110a22 0xae410b8acd015e)) (q (w 0x227c23586150bca 0x1d4447c88fd0b52 0x16cc49f40af91da 0x270448f80ad075e) (w 0xca44458840876f 0x1eec17882bf0ef6 0x14c45318e350466 0x252c1cc83af0782)))) (q (q (w 0x7c42d98be10c66 0x216c0578303127e 0x21fc47685f10ea2 0xde412f8085002e) (w 0x2382057c08509aa 0x134c04280af09aa 0x6411f40af810a 0x14cc27f8cde847f)) (q (w 0x5c2668ef284bf 0x3ae21bcc0af010a 0x20b44108721126a 0xeec5e882008777) (w 0x141c1678c39016e 0x129405780050b52 0x134c05785a91112 0x2de0578023010a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,123703179010133),(2,67),(4,299612925378856201862968360979),(5,207993875794555023565875363844),(8,163),(9,119860593524869),(11,1474612),(12,119860593524871),(14,119860593524883),(15,123709823836305),(17,1121523312150454359),(22,841897153395224078634550132805),(24,557140121105158535093331165341),(27,7674732831760427630725),(28,66800826311576018872311944),(30,188022797295635),(32,340319257460493890709275695937201821098118),(33,990910679572848773),(38,2150187988283862667410608490692625),(40,15348006342191923396615),(48,70126220915314025257164935),(50,8560262135484091793543),(51,1026907036435193956),(66,136904701575220),(69,4026867729),(70,1026907036569444452),(76,5030582337589516297595698224988280),(77,20669964317),(78,515044717463179285298995593348),(81,1216014784571498502),(85,112710479126663),(86,9798992004),(87,136904700592180),(88,113260906021007),(90,127558852821199),(91,136904700518452),(92,981902929958592674),(96,1153056759973896407),(98,1531277205324840980),(100,972894631594532997),(103,123709487726724),(107,14631420108),(108,1932092070642745363),(113,7708187255892936320714767078015036),(115,12081062043),(116,136904701649112),(117,1126023616599310493),(130,67102061439637713155416209),(138,1711434934717685820),(139,108202919607636519910367311),(140,1071984270166769830),(145,423386199433052168),(150,6287754971007812431487058539757572),(153,8302016733900568805522),(154,122060220833949),(156,66497856896835771314626700),(157,9224371956933029240979),(158,8302034751047588905117),(159,1531277205459083332),(166,886439425257448696805203959878),(169,66499000721092221556990084),(170,454914144060538897),(173,8117540287062052610181),(176,4981071301650388500484),(177,66527433515093),(178,120411020517526),(179,1391679360771465245),(181,123709353992340),(182,65289668996528084335247493),(186,7708157478840888916332880029401164),(187,169328347856932),(188,8228238752157111845004),(190,117658213859389),(192,55531511554077),(193,8120868893),(194,7231862353554629075077),(195,74357498236005668710023303),(196,66526963474461),(207,9150598491985956544632),(208,436900846270644241),(209,1031445275242807444),(210,25233924137),(211,15975357796126646812713),(212,222122824515647),(213,9187509997280530301097),(223,10773132750418941878276),(224,10773348923201055662084),(225,49187358565167906820731697376048496644),(227,70126147164342885991891080),(234,810742502202318980),(235,1026915284316102788),(236,75566940541929766276989083),(239,13208337187768711372841),(242,1130507421997170850),(243,3911146640623465381935),(246,990912329042010260),(250,95668787273862),(251,1040433780048076967),(252,126455716831366),(254,8449626711438101151908),(258,123709689569486),(264,8449599696438547423365),(267,6024143079373403355523061320949801),(268,21475229743),(270,56631627259945),(271,1112492474403037348),(272,70126147119324483850543273),(273,8597029514596345782420),(274,262474118076930293647676858374),(275,70427603671345663134802062),(276,20669964308),(277,9187586561773535658152),(278,391859901523525685),(284,8120713275),(285,1445713761012473900),(286,9445859000901500125390),(287,981900731069595794),(288,114859390259094471563657282),(290,507957),(292,17614238573116594006839822205619388460),(293,53332153114644),(294,123709890871453),(295,193520556679185),(296,2547732),(297,13209409045030117236743),(298,102266259734690),(301,14021128834667986165805),(303,53332421566493),(306,8121065517),(307,1207024624592855044),(310,564568668145929510105524109353),(313,1121517267790217412),(315,544992736295026748),(316,574473397570296917097165570196),(317,21542641693),(320,3992214526894656620124988110064459950260895748),(322,9445840974957111795868),(327,1013427578130948217),(330,8301998720048258031644),(331,136904701436071),(333,8486515701484524347494),(334,16040902799),(337,21475221545),(339,3911146640623465381905),(341,1711537189969895469),(343,32705068812221296873488036589984153490152722071589),(346,7140200494150643912600493150928940),(347,959370086870974611),(353,62870489056614781230874760),(354,267426484283608800526548107284),(358,3557064723),(359,59),(364,102266662445202),(371,16711950505),(372,102266997989525),(373,77379554481080115515334801),(380,1121520017039098013),(384,1117016417612955768),(387,16644513845),(392,13209309965838315200559),(395,116558702321757),(396,1121523316177871012),(397,8744747581823134179476),(398,495455338007855152),(400,1121523316177952936),(401,1121523864994226360),(402,136904768757976),(403,8560302679978654875781),(406,74357276762474696936931475),(409,208913383776285),(413,7707583076476418186702894232297478),(418,1121523316177575988),(419,8191210140627708829838),(421,1824004582758588422),(422,12685050012),(424,2621487),(428,849258907173776372392671240277),(431,940940827135368202111934808093),(433,13909313462569875767343),(436,6937277362911205770398609581899794),(438,1153045214363517085),(439,32039670540121858879045636),(440,1697907642758365244),(441,887298196832829572),(442,109411205955716),(443,950348591616016516),(444,9187519005576879849524),(446,59243748473242993550229637),(447,137455463948463),(448,1459212463857246212),(449,1459221259950268420),(457,103911097335849),(458,8707894651364685815941),(459,1026937276964839556),(462,1117023564505792702),(464,227054990180414),(465,1468229558850871302),(472,574473397090852727759310225545),(474,70126184012817578937352326),(475,574474000631303725951405539485),(478,21475229725),(483,8117540287063730061449),(485,188024743452742),(490,1044961022799651012),(495,25502367789),(497,1657384043480211504),(498,1769950940997263366),(499,15053020595190753755202),(501,923326993851793540),(503,4161241141),(504,932334193106534532),(506,9187519006130058969235),(507,1121514519011033236),(511,66526963810389),(514,1751958533391728684),(516,1040424429165404213),(517,1153056759973920987),(518,574471886228748638149097848967),(521,8302034751047588905101),(524,169330495422517),(530,70126147164359929160368296),(534,3911146640623196799016),(535,81919925215317),(536,9187550532977523703905),(537,9187523510828929679496),(541,136905708314849),(545,1878051625705553965),(555,123709354016925),(576,127008694296791),(581,334876401347877409989791644395993930473492),(599,1697904893912137756),(600,169881795002428),(601,262468980437398880948345544710),(604,999917878962077846),(606,33551602663459632861003820),(607,14497276039),(609,15385071003414905258044),(620,85769088409641),(622,15237452008780970213426),(623,1531276106215890964),(625,3088533),(626,15385007946422381330458),(628,75567051244920453612658866),(631,609134811717862121814629720211),(632,544986138151632964),(633,202318260559913),(634,1220729),(646,193520556679197),(651,2150173130585465956269840052797468),(659,9445746394416664912029),(660,123160135106716),(661,123160135065756),(663,544992736026787920),(667,136354408792184),(668,1837520880809984078),(676,986392782737481878),(692,4464580486932228972564),(693,7896161319038137237590),(694,11843296117070194147348),(699,21475205137),(704,1941645),(706,8560329700476303057032),(708,486421748661952532),(710,927853683961716870),(711,126038486647613025459937340),(712,14020912664082144206868),(716,136904298954912),(729,1044962120431952041),(730,123324453603625287427956802),(732,13208364209916567142441),(734,55529364168745),(737,936836693155217543),(739,59379802406953),(742,235851754414160),(752,66527366266921),(755,59379802251293),(768,1121523315238371524),(771,229260254863442),(773,202317522313257),(774,1116978477548609557),(775,495455338007855121),(776,1657381843852976176),(779,13577299091390624178253),(780,66527433498677),(786,15906668748),(787,15906472108),(791,990910679572783238),(794,70125667490463916739330182),(795,131407076245678),(804,486442092244721751),(813,1842030525804920878),(835,1026906480504545308),(837,1387164214594281513),(838,436900847075950640),(839,1013430876934627488),(840,421967749342159459622588177011004198264836),(841,127007754363015),(842,1008892084881104917),(843,136904298913976),(845,3732411555169747862148260462657557),(850,1333122117302272036),(851,1062184593820136263288904269828),(852,1878051626175340580),(853,93393504539384917663432757),(858,14020074990705310277692),(861,1157556511042060466),(865,136355080085689),(867,140753462083774),(872,1751936540138848260),(873,123709487759495),(875,1927591222076416020),(876,3449113),(877,15680047735518695325703),(878,1823994134176776196),(879,229256362557532),(880,1842008532686258180),(882,1878051626175340564),(883,51509735027119074660960470826538598421),(884,2629652),(885,1445714860993806384),(886,2293909),(887,4026966045),(889,1751958533056086060),(890,19948751844240868136501252),(891,3252489),(892,871541827770187700954439139332),(893,3318025),(894,3350793),(895,8302034753247350751389),(896,3318029),(898,3318031),(899,3350799),(900,3481873),(901,3547409),(902,262470492258846274375257702404),(903,75566940559948561356423318),(904,11438305440068817715206),(905,186922681647133),(906,3350805),(909,2293897),(911,3514649),(912,3547417),(913,1274554979637575684),(915,3318043),(916,3416349),(917,55528894308371),(918,3514653),(919,3547421),(921,3252517),(922,25502253115),(923,3350821),(924,3186983),(926,3252519),(927,1026874047126208553),(930,2892073),(931,3481897),(932,8523395679932774629508),(933,3547433),(935,14942340130748496445506),(936,5839167517),(937,53332488470545),(938,1842030525603495980),(940,18858344493),(941,13208364209916567248966),(944,3547445),(945,15237506058024617959431),(947,756655320637808680),(950,3547447),(951,477437641433456693),(957,3547457),(958,3252549),(960,3219781),(961,3252551),(962,3318085),(963,59380137795613),(965,3318087),(966,1878058225996628004),(969,32040334685963854337515540),(970,14610298737421724516418),(971,756685010740740136),(972,1026874047126478889),(973,468400752277356552),(974,1040389793878024245),(975,517285692059805596275738639152109695909932),(979,208913585365052),(980,6174711861),(981,15054128489496455077954),(982,810740298078134312),(984,9076798002144061571207),(986,7708187255892936334218968085004317),(988,9445746394417000456352),(990,53332622893141),(991,119687567288493311217205314),(992,208915397255197),(993,107598382910851810972803117),(999,1878058225996890180),(1001,66526963794000),(1002,3984960646211441074212),(1004,9076870068535266394247),(1005,1121517267924459716),(1006,6936846558568128991572802887278601),(1007,3449189),(1008,3481957),(1009,27984830484),(1011,6493974569610130817159),(1013,33249445004553216239992870),(1014,3481959),(1015,12416516149),(1017,208913383923763),(1018,53332488454161),(1019,940866469785715073010868125745),(1020,6912720937),(1023,770028024096662924035004710958),(1024,3481969),(1025,1040457423171911813),(1026,434196),(1029,463926290983329828),(1030,12986985262784178503724),(1033,1013428677844287638),(1034,1112516666678870180),(1038,66527433293872),(1039,1117012568181407864),(1041,92369446215720),(1042,41543364900657120375310088965553569934),(1047,7674638264415596716168),(1049,6778429481),(1052,125908847091925),(1053,1445706061947772948),(1060,1062975421309026341),(1062,229254348840996),(1066,46732801343517),(1073,126039704213831212998500412),(1075,27917778985),(1077,8744801644812892143752),(1078,33551602663459633196646444),(1079,11437458741348236861444),(1080,74357498236005667501834391),(1081,995412629462950021),(1082,32038784961277988551409668),(1084,193520556744781),(1088,972894630655205523),(1089,6247244617233154960164267145445380),(1090,66524010659876),(1091,4503160452175312940403766284419217),(1093,21475328017),(1094,1040455773166313638),(1095,1012738319093439253098075930628),(1096,9445746396616225054880),(1097,633900262296499820684259860600),(1100,123710025072775),(1107,986407079945412756),(1109,70126147164346734819516584),(1110,1121522215592493204),(1112,74357498236005668710121607),(1114,9187519006129924907174),(1115,8560262140433840349320),(1116,999895335282360465),(1120,544992733543440404),(1122,93997893635188841955999764),(1124,990910129817165981),(1126,66527433310268),(1127,1108005919353659542),(1128,846783027168961058541601914886),(1129,93700827863180148449271858),(1130,15089616805076205092868),(1131,66527433310225),(1134,1116972980930379896),(1140,1468229559991721990),(1151,127008962699430),(1155,1008905279020638229),(1158,25502244917),(1162,3813571725788089097428966604677465285943738412),(1163,208915397443637),(1164,4161085457),(1165,2892057),(1166,828761848849604741),(1168,188022797295701),(1170,229254953082957),(1171,8120606756),(1172,3416421),(1173,3984960646213588557860),(1174,51682885550100),(1176,1121523315238346888),(1177,118761685926095),(1178,3383639),(1180,3383607),(1182,4161183764),(1184,3416445),(1185,486442092244631612),(1186,549498534677430364),(1187,4161142822),(1188,131401304367238),(1190,140753462083795),(1191,2810137),(1192,169881795002421),(1193,227055460081726),(1194,3800466180030908203087),(1195,1130524467246309524),(1196,20804255797),(1197,15906611372),(1198,999917878962176150),(1199,6936791021115222950025),(1200,6936791011218812985484),(1201,123709488226454),(1203,972894631594729605),(1205,169328347856925),(1206,1121523316177797284),(1209,262471398990104467996261335084),(1210,9187586560124268249257),(1211,126041880934135517332021268),(1212,32040039506532928642973762),(1215,3121461),(1217,13577348634285194215472),(1218,2941271),(1219,3416405),(1220,8560320698774472671368),(1221,3121273),(1222,436900847076171858),(1224,3514721),(1225,2892097),(1228,1878030185027371028),(1229,1040450275608510614),(1231,123709354033357),(1233,122060287959175),(1235,56631359103055),(1236,990910679572979859),(1237,4501501006575768666150),(1238,169328750534692),(1239,176475777417254),(1241,1112492474403037332),(1244,33249445004553216240173104),(1245,1126035161671917631),(1246,262470492037476332793191841836),(1247,1121523316177084485),(1248,846777897163399315),(1249,959370087072440467),(1250,1121523316177813670),(1251,968383332164452484),(1253,1013406683718885509),(1254,153939748495365),(1257,1026937271394050132),(1259,3416373),(1260,1333122667058069521),(1261,25692699239112873404039188),(1264,66526963810396),(1265,972894631258988691),(1266,270245118056202276),(1268,3514709),(1269,1013430876867526816),(1270,14021056786419528933453),(1271,21475074065),(1272,12080873533),(1273,208914457518133),(1274,193520556802065),(1275,14647034586384019038212),(1276,136904298897565),(1277,1013414380501647502),(1278,3383655),(1279,53332018872340),(1280,102770058244436240212721684),(1281,1819512527466643500),(1282,8744801638214412869768),(1283,127008962322578),(1284,10478187516018175410188),(1286,66497856833787026402869393),(1288,549492484410327069),(1289,67078330220604),(1290,169882734526524),(1291,186923084324932),(1292,1076487317018214562),(1293,9076816019291618558130),(1294,972894631258988692),(1295,990910679572783251),(1296,21475328041),(1298,9076798003793396162710),(1300,67076719362077),(1301,208915397386300),(1303,3837202016899514548232),(1304,10920940921525658525704),(1305,3984965147611575386129),(1307,1044961022799683748),(1308,67101803230257777208434838),(1309,1044961022799610052),(1311,3449129),(1312,124830667718256849698144343),(1313,549492487162134588),(1314,169328817643556),(1315,32040223973969267557703684),(1317,62871706505693199774892168),(1318,1612345848116297775),(1321,20805312679),(1322,3514711),(1323,391859901523542054),(1324,7248265276),(1325,3579091739247999860806),(1328,20670226485),(1330,279256165802983444),(1332,549492487162134581),(1333,10920940892388331790341),(1334,4026925076),(1335,55617266225349729339613276),(1336,20804182054),(1337,138000387637410),(1338,4161241138),(1339,175933135912989),(1340,67077457485872),(1341,423386199231971366),(1343,8302034751047790600349),(1344,208915396993069),(1346,70125593703468927250366550),(1347,193520556818449),(1348,208915397386332),(1350,4501491993328126410820),(1351,14021056770475804819476),(1352,6510256181),(1353,1787965337157812228),(1354,229253879078941),(1356,1044962121036120230),(1357,999887088206897294),(1358,18790817809),(1359,118211661054084),(1360,1878068120527716429),(1361,1531305793096949828),(1362,56629009973289),(1363,227055728476219),(1364,169330495365156),(1365,208923115077724),(1366,1783483730447679532),(1368,4501491993328126410772),(1370,486439342995562516),(1372,851279847053607069),(1373,176478864769084),(1374,208913383972924),(1376,4058752123909836505136),(1377,3984965147614998298672),(1378,130857387729111),(1379,1126021967331893405),(1380,120960977617053),(1381,18791604244),(1383,828761849185280148),(1385,74961075454361527884324984),(1386,59379332489245),(1387,1603340847884836932),(1389,47834259308564),(1390,47834460635156),(1391,391858252256002086),(1392,195719982784580),(1393,262474421489161483201370275844),(1394,50583239802900),(1395,135255903920318),(1396,3984911097819581169684),(1397,18790817799),(1399,1121531562716471480),(1400,262463237744544753136515039236),(1401,1657384043480219689),(1403,1540401502701559815),(1404,574473397570477072627467960454),(1406,4026925064),(1407,175925887311889),(1408,21475344401),(1409,1121531562515169464),(1411,31435871780660140451348487),(1412,5192853998655932791576339200704668),(1413,208914457526331),(1414,4058770141607484588068),(1415,4021795574920528740398),(1416,13208422760010325221446),(1417,16712007905),(1418,1121523316177961144),(1419,1715931938147852326),(1421,544988887400505429),(1422,208914457829467),(1423,70126147029229947958919301),(1424,208914457813083),(1425,105014636109975),(1426,1035945576267300947),(1428,1022420481855627428),(1430,1022418282630906004),(1431,1013428677844189334),(1432,932341890627543176),(1433,62870636630565721706995752),(1434,3689691126247949647876),(1435,1711427237733433373),(1436,8449437547608159789189),(1437,1153058960070656111),(1438,2150175605558518084890695901233196),(1441,176479804366908),(1442,144295842390971137499199861702962712723460),(1443,1071978770998018193),(1444,1026899886588960809),(1445,116558702747783),(1446,262473513614020486333089488900),(1447,70124486727690471911596168),(1448,8120680496),(1449,126454307012669),(1450,3407892),(1452,1130533264211607716),(1453,9445840973305092604066),(1455,9150431836806961201300),(1457,4624934140076169162931527503552660),(1458,15385071003414905454628),(1459,21475172381),(1460,50583239688212),(1461,463918595878305799),(1462,1657456061760471088),(1463,972895730905170070),(1464,15053020599039849799746),(1465,153934379589637),(1466,14021128834667986427981),(1467,16644513833),(1468,1657384043480358929),(1469,64381498707634834069553192),(1471,1121518367436087446),(1474,118209647976595),(1475,3547144),(1476,3547156),(1477,55531511586857),(1479,20804255763),(1480,4464580466589988864008),(1481,24764162152),(1482,136354743525417),(1483,1531277205727518788),(1485,123323420585954960468557890),(1486,33551491928950896100589612),(1487,1022435323047624836),(1488,108211847831768195333365839),(1489,1108004270019068102),(1490,127008492937429),(1491,13208337187768711561257),(1492,13208337187768912887849),(1493,29058629673),(1494,7969930302377627287687),(1496,1823994134915096582),(1497,175926021685289),(1498,170427658084359),(1499,7674638256169058181253),(1500,193520556802125),(1501,1261034836450385940),(1502,32040297760945562395926534),(1503,222108462866476),(1505,227056332455986),(1506,193520556744784),(1507,25502244924),(1509,15385052987366860038180),(1510,1126030763626258622),(1511,262472608284913018291815546946),(1512,25502244956),(1513,1585326998728441905),(1514,1117010915222388856),(1515,5704687645),(1516,25502122043),(1517,1333122667058085905),(1519,815247201609728157),(1521,3547273),(1522,15385052987366524493901),(1525,153937332477957),(1526,66527232278596),(1527,544994935452770340),(1528,170431214927919),(1529,2150175606465323098536513796145156),(1530,8120336392),(1531,8121024520),(1533,170437120507942),(1534,13134568226422474448964),(1535,15090697699227169079300),(1536,7305658333200229924999),(1537,8121024532),(1538,8302007723402040770693),(1540,8191340761509778399374),(1542,8296391996328656499407974377340932),(1543,10920940921525859852293),(1544,127008023158934),(1546,10367538570177045381128),(1547,53332488618004),(1548,991240),(1549,1603340298196131908),(1551,67707889651730002742575252),(1552,98967322140813),(1553,1116968032187777040),(1558,6287809451552621441090624690470916),(1559,1108016365452378302),(1560,1531274456948449348),(1561,4161241108),(1562,3837377684776195489845),(1563,51509735027119074660946957828498800644),(1564,753709),(1565,14610298739071461736514),(1566,981897982156251301),(1568,77380329325404802447556806),(1569,468430991934406694),(1570,1121517267924459668),(1572,468400752277372936),(1573,1657381844255637552),(1574,193520556818517),(1575,208914457788467),(1576,193520556818461),(1578,1130504673687797908),(1580,15385052987366860038212),(1583,21475344437),(1584,13208337187768711651407),(1587,6510067741),(1589,7859209291242790887558),(1590,74357424408493127189659805),(1591,118211795656837),(1593,1044953874564259973),(1594,8120606768),(1595,544992733543374865),(1596,120411020517574),(1597,59379802308637),(1598,3121172),(1599,3407993),(1600,8560262141533486194824),(1602,74357498236005667501834374),(1603,29319919527918515213860884),(1604,70125962651884296510505096),(1605,15436906723),(1606,3837386672181287919624),(1607,1044953874766020741),(1608,70126110225840185393381574),(1609,1062977070777933988),(1610,20736802824),(1611,4787215711312213236697871265726632),(1612,1531279404817883141),(1614,14021065777675193860156),(1615,1121527164670107874),(1617,1153045214162182304),(1618,12027628455864977121286),(1619,125355600846953),(1621,486445940870971409),(1623,436900847076171836),(1624,1044961022799421573),(1625,9224489056570990903486),(1626,123709689569415),(1627,1121518367436087494),(1629,1121526065091354820),(1631,9076770979996407218326),(1632,6678478045741919027240),(1633,9150242661430939549736),(1634,7859128219301800099880),(1635,1121527164602982497),(1636,1026943868463816800),(1639,136904768757944),(1640,136904567349432),(1641,15385327710792890228828),(1642,1013429776952729733),(1643,1031448024491663570),(1644,70126220951326327857029282),(1645,18791178293),(1646,1603340847884836900),(1648,6510305367),(1650,208928684867629),(1651,66526292648006),(1652,8120885315),(1655,15906472125),(1656,66527433310267),(1657,1130525566757953671),(1658,29058572326),(1659,169328817643540),(1660,29140413874196),(1661,3557179421),(1662,990910679573217413),(1663,981901280825409620),(1664,176477455401030),(1665,70126110248360382821957830),(1668,468400752277372945),(1670,9445854497302006997205),(1673,990910679572783237),(1674,56825896815999337094086789),(1676,8302034753247350333585),(1678,1031443076219551892),(1679,1387155418031472669),(1680,1878054376632254524),(1682,32040076422541273087926338),(1685,208914457788469),(1686,1121518367436087431),(1687,9076770979996205965462),(1688,1035947774888738918),(1690,16711950481),(1691,140754200355032),(1692,972894631594926228),(1693,1153058409308528856),(1696,126455112474729),(1697,9076798001593970114695),(1698,1031445275242373267),(1700,9187519006127777194121),(1701,15101255815),(1702,1153045214430683343),(1703,1031448024491663508),(1704,1121523315305283753),(1705,8120664112),(1706,10920940922624901677063),(1707,1914090322020401200),(1708,1031443076219043987),(1709,75263823593770421912248452),(1711,8449626711987857039533),(1712,1697904893777821703),(1713,227055460081702),(1714,19931742246),(1715,1153045213960446097),(1716,188022327394323),(1717,51682885672980),(1719,67076719624221),(1720,16711950520),(1721,991252),(1722,7674638256168252833927),(1724,153934379515921),(1725,950360688592978068),(1726,93098061459272188368846852),(1727,125908511531156),(1729,188022998655063),(1730,1697904893777846279),(1731,1396277519539568659),(1732,32040076422541273222185026),(1733,66498779337645340180627590),(1734,56494340003890612084253989675800248324),(1735,20804059155),(1736,126459139006569),(1740,224306815295565),(1741,999917878961578119),(1742,7969952820925654245509),(1744,981897982156013608),(1745,1022438075987951764),(1746,193520556818509),(1747,252559716987521837668862312452),(1748,262463237744553761983627837444),(1749,1008926177124515936),(1750,262470492037476332790507159556),(1751,743151116342337544),(1752,15238406781248694181926),(1754,963856087936049173),(1755,11363649242107862130708),(1756,1013428677709635717),(1757,12819202210),(1759,59243416400319521383055493),(1760,15503843473),(1761,153937332576264),(1762,1603338648727093284),(1763,932333093527847048),(1764,1387176309222187044),(1765,193520556818511),(1766,9187478468785342161058),(1768,7637731257222756966536),(1770,1459212463857246217),(1771,140752388079727),(1774,9076816019291618295955),(1775,6494042131851214160008),(1776,18790621191),(1777,14315123785353289572356),(1778,15237474528977861886031),(1779,1585320401457242129),(1780,9150598491986426708088),(1781,116558702215229),(1782,3925075450783618377343316166826187305271738372),(1784,1062977070777655460),(1785,14966947936),(1786,123709488251078),(1787,32039854985043497655443502),(1788,10773132750418941878293),(1789,262470492295739762522475110406),(1790,262460819671553603842240454660),(1791,208914457780309),(1793,13577272069241694453807),(1794,544993833457795116),(1795,991279),(1798,8191210140627507470471),(1799,126458804142182),(1800,1842018981268070406),(1801,71334740861516989099909265),(1802,18858000422),(1804,468430991934406697),(1806,136904701681871),(1807,756690505009790997),(1809,21542658055),(1810,1035913683047981077),(1811,224857241894961),(1812,124809201172684),(1813,4219246329085584953432720050028676),(1815,8302025743848468381841),(1816,2891796),(1817,262466260059102798556430442500),(1818,99516339626118),(1821,3763563672035219521540),(1822,8191286718314249896081),(1824,127008962683044),(1825,1657381842846064677),(1826,8302030245798761267240),(1827,846781818058660489623374995460),(1828,175926021578769),(1829,1387141674538803220),(1830,8560302678877800636552),(1832,1117018059966947369),(1833,8744801651961127215300),(1834,1441321209106374676),(1839,207263780380679),(1840,13023761630398553096200),(1842,990909030104408212),(1843,11275468849),(1844,7674566190327542120583),(1846,3763487110844574400551),(1848,4026966036),(1849,169334790389813),(1850,8449455563656137965702),(1851,1121527164602958022),(1852,434205),(1853,1783634381123584046),(1854,9445746397716005167311),(1855,810733704968315012),(1856,9445746397716005191885),(1859,9445746394416664928416),(1860,8560262142083845914759),(1861,108209191577182775024566279),(1862,544996035031523369),(1863,8120664105),(1864,222122824515644),(1865,153935184994309),(1866,13208337187768913027151),(1867,123625283020393905364451332),(1869,981899629007347752),(1870,1062975420302393508),(1871,125909182669013),(1872,96724396223269458797633542),(1874,2150190460839210870385627648663556),(1875,871606505633623526136498110493),(1876,1842008535035191302),(1877,423386199433322537),(1878,1031448573777354916),(1879,13134568226422339477509),(1880,1044961022799651021),(1881,1860044377377456215),(1882,1035913684323213340),(1886,14698586269),(1887,1044953874766004359),(1888,68623626609927407822650923306258153476),(1889,117658952589458),(1891,136904768757975),(1894,549492487161815069),(1895,34088887427092),(1896,8302021240249244074132),(1901,71939609662750368669941926),(1903,194069977014277),(1904,2293765),(1905,57181517570055),(1909,123314344747336098625716290),(1911,999917878962077875),(1919,1531274456545263635)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752871 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11541e08b4f107d 0x2ae44a181f10b66 0x18541db80110652 0x133446f88ef0a0e) (w 0xc0c2f98011015e 0xd1404280b709a6 0x31f435b4201802e 0x21640be80f90c2a)) (q (w 0x133418b88df11de 0x134c05783450402 0xef2100c085016e 0x216444e82b904f6) (w 0x21426984cd11be 0x23ca13dc0b70402 0x2fac1b74345899a 0x250436c817515d6))) (q (q (w 0x2efc1b287730eea 0x1f420bac0050e9e 0x21e4227861b1aae 0x158443c897886df) (w 0x2bc00289870f9a 0xede05b8085068a 0xae461c836f02e9 0x161c266889d076e)) (q (w 0x8041bc8cc70c52 0x21405b8345015e 0xdbe266889c82eb 0x1e0431f83831519) (w 0x6bc38182070416 0x35c14483190142 0xbfc1cc843d00a2 0x403681e1190a)))) (q (q (q (w 0x160c2c38675008e 0xdbc1bc8cc70bd6 0x135c1f080b70402 0x1d940ba869f08da) (w 0x2143e689f50e86 0x3f46c64051815e 0x280a050c0c501e6 0xc2c50c42078546)) (q (w 0xa8e1a581248513 0x16840e88289040e 0x20ac6ff86130c3a 0x1c6402880a113d2) (w 0x4400b80050ee6 0x331c2f585830b0e 0xdbc1a280af06f2 0xf8404280b70402))) (q (q (w 0x37fa028c17508da 0x261c4a08b97137e 0xde4057817500a2 0x3212028c0b70402) (w 0x26ba050c0470772 0x2bc4501820706ae 0xa6445a4175800a 0xd2c0ba830b04aa)) (q (w 0x196423780fd0142 0xdec0e88487091e 0x184c30e8cbb0b42 0x4400b80050cea) (w 0xd1466385eb0b06 0x8041bc898706de 0x28604280af016e 0x160420d81390159))))) (q (q (q (q (w 0x357c12a804703a6 0x2cd44b68cbb1476 0x3cc07e837b0c66 0x1944062848701da) (w 0x218c19480a10d5e 0x4400b89871282 0x331c2f585830b0e 0x2bc05b820106f2)) (q (w 0x28602883dd04f6 0x112405087cd1789 0x237a028c0af00a2 0x142050c4d3099a) (w 0x21405b80a10a0e 0x32546db4051815e 0x10dc63c80d6810b 0x2b141108d4907b2))) (q (q (w 0x2c542f883ab0642 0xa5c0ca8c88815f 0x336429481c704f2 0x76406f82d709ee) (w 0x35c1c583f508fe 0x2d405786750356 0x160c64f86bd0d72 0xc146a48a070be2)) (q (w 0x2c5402882db1a76 0x21ac65d40af8022 0xc146a480af070e 0x2c542f8805105b6) (w 0x2de16b832c815f 0x9f406180bf0315 0x37c07288a7069a 0x1aec1ec8c8901ce)))) (q (q (q (w 0x84c10d821503ee 0x39dc2e78c850d7a 0x19d434c805105b6 0x11fc00a8d370be2) (w 0x1854258896a817f 0x23bc42c80c393e2 0x30c42d413985b6 0x13e409c802311f2)) (q (w 0x39c06f84f7114e 0x327c35c86bb0d7a 0x14416482db060a 0xeac23f86750d32) (w 0x2bc1cb8625017e 0x2dc0078d370be2 0x377205fc01d0cea 0x1a64139849f05d2))) (q (q (w 0x30e23f85f10cea 0x238447688fd0edd 0x62e54888de82eb 0x10ca0d5c0510812) (w 0x71e2f8888d0436 0x71c0fbc1ab02e9 0x14416d85a9060a 0x2dc05f80c3038f)) (q (w 0x17c433a8699003a 0x11dc50d8cfc816f 0x1442d481f6817f 0x30c1d58c788187) (w 0x2bc0e383970026 0x1a6402882db060a 0x6320e3c5f10cea 0x1714233822f018e)))))) (q (q (q (q (q (w 0xc7c273803f193e 0x9cc24f80e705b2 0xe3405f83db08ee 0x47c1ba80810026) (w 0xc1405b83ab075e 0x19d434c805105b6 0x18d2009c1c70be2 0x4c2e781f30436)) (q (w 0xb6c05b8305038e 0x17c433a869900a2 0x892009c5f1016a 0x49c6db82870092) (w 0x1db4390876112b2 0x2b7c1a083310f76 0x3fc235822d0956 0x23b447e88f911c2))) (q (q (w 0x62c476403f8592 0xc1205fc051016f 0xb6c2d481750046 0x17c433a869900a2) (w 0x153c6d540bf817e 0x39e2a78cfe818f 0xdec3908acb07ad 0x141c2af8c870fae)) (q (w 0x10d406380e701fe 0x12dc6488531088e 0x14433a80bf0756 0x4c33580af0be2) (w 0x39e2f2820a818f 0x4641ec821b0609 0x14416d8441086a 0xeac25b85f10d32)))) (q (q (q (w 0x31e4714418b8cea 0x62e33583ab0316 0x1af418281f30231 0x1a6469b805105b6) (w 0x6361d785f10cea 0x216c30a895112d5 0x4e609c802311f2 0x44c24e84f9060a)) (q (w 0x54006818d158e 0x199402882c905b6 0x17c433a86990cd6 0x38a405780c70316) (w 0xb2409c418d8026 0x3741b9413980a2 0x126c24e8cfd09ee 0x154475e813909f2))) (q (q (w 0x1a6402882db060a 0x17c4714818d0cea 0x62c33581ad0cca 0x3760578013018e) (w 0x23bc41f833902a9 0x1320aac0510812 0x23f447c8841057a 0x10d4365835302aa)) (q (w 0x46410d83d90b0a 0x13e418281fb0c62 0x16a41f8862f01aa 0x6b4332805105b6) (w 0x62c2f886750d32 0x32406e83a7015e 0x136009866b018e 0x13418281f31531))))) (q (q (q (q (w 0x19d434c805105b6 0x13606e83a70be2 0x10d421c819d1535 0x46410d83d90b0a) (w 0x19d434c83050c62 0x307c08983a70be2 0x1342958cfd07e6 0x31c009866b01ba)) (q (w 0x1802009c05105b6 0x1361c287db081e 0x31e446821b1261 0x11e469c80df0d75) (w 0x86c04085cf06ea 0xe140c384311a6e 0x4c6a880c70186 0xc7206ec6750be2))) (q (q (w 0x20fc19c82bd0c2a 0xf6c22384610812 0x31c061838501ba 0x17c402884310c52) (w 0x4e2061cd510026 0x37613984f90a4a 0x4c0578385009a 0x20403d8b9e809b)) (q (w 0x13405f89311336 0x23ba026c0130cd6 0x13406380c30812 0x4c05780511aa2) (w 0x30e04188b6809b 0x275c4a082ab1379 0xc743b9869f089a 0x185415e888b14f2)))) (q (q (q (w 0x14419c88fd000a 0x37c3148c9e81bf 0x210453a82cf06ae 0x5d41c283390186) (w 0x17c402882c90b52 0x2bc47c801307f2 0x31c6a8404d809a 0x2e8a026c013009a)) (q (w 0x13433a866b0756 0x2fc1c280dc8187 0x2bc026866b0186 0xb6c11540138026) (w 0x17c433a801300a2 0x24e4469401381d2 0xb2411684190eae 0x122420188d0809b))) (q (q (w 0x2ed426f88fd13b6 0xb247558a9108d6 0x1d5c49a893901fe 0x2be554875f13d2) (w 0x16a4057879911d9 0x161c00984cd09aa 0x375205fc051036e 0x80c2ca85930c3e)) (q (w 0x1f8436882fd0efe 0x1d7403680711272 0x146db80850eae 0x1ad2036c1b70592) (w 0x18845df40c38a16 0x1dfc06183810b2e 0xbf436e86d110ea 0x1f844168959176a))))))) (q (q (q (q (q (q (w 0x1d5c3ae87611272 0x23840db82c9000a 0x194426988e709aa 0x1954239806d01f6) (w 0x14400980bf0142 0x1440db82c902ee 0x3ec72380e680db 0x1d1c52a82e301e2)) (q (w 0x1d943b4876b13ae 0x6dc16485a905fa 0x135426988e100a2 0x1b400980bf0142) (w 0x12ac71d84a88187 0x1a2c3ab8935018f 0x21206ec1e110ea 0x372042c0fb00e2))) (q (q (w 0x1b406180850e56 0x16a405f80a111ce 0x14400984d30592 0x1e241f2893c80db) (w 0x12a42158e6d0746 0x14400285a90956 0x6ec1988224810b 0x1cec1f282e319ee)) (q (w 0x1d844ac8711050e 0x16a404287bb0eda 0x1b402882c9000a 0x8e011889a8143) (w 0x13542d4803f1522 0x14400984cd09a6 0x1eca01fc06d0b0e 0x13c04280a10c0e)))) (q (q (q (w 0x1b402882db007e 0x134c26a80b6809f 0x2160288013099a 0x181c09385110fb9) (w 0xb6c07f848909be 0x8c47040a1930e 0x1c7c52a80a10047 0xbf453d87650ed6)) (q (w 0x16a4042803f009e 0x134c26a80510592 0x8a01fc06d0026 0x1b401f808508d6) (w 0x8e00984d309aa 0x135447081ab1135 0xfe00984cd09a6 0x23e42c183390099))) (q (q (w 0x17c433a803f1522 0x8c028801309aa 0xdec245403f810a 0x23f447c896d0b06) (w 0x3fc0578a91035e 0x17c402886750b52 0xfc011801309aa 0x94417e404d810a)) (q (w 0xb241dc89c503b6 0x134c02688e300a2 0x33e2027c0230026 0xb24027896d035e) (w 0x134c02688e300a2 0x28e2027c0230026 0x12b429881950c66 0x331c42b8877010a))))) (q (q (q (q (w 0x13447184d511c2 0x1b6011801309a6 0x1db43b0888305f9 0x29cc41240a18592) (w 0x14c44a486331b76 0x32141cc84ad00da 0x754007800d023e 0x13342f882db0cea)) (q (w 0x2384663887703f6 0x8c471858309aa 0x3ec0d780a10f76 0x134473804f01e2) (w 0x4c01f808509a6 0x13a40b8400f80a2 0x1a8c00a81d905b2 0xe1c1dc8c3d190a))) (q (q (w 0x9d41388cbb1c3a 0x19d4610800f048e 0x7ec26685f105b6 0x238c2c18857007e) (w 0x8c00984d3009a 0x3e028804f01da 0x10942c088ab0199 0x1dac38f8a9d107a)) (q (w 0x32140ed805d05fa 0xf141dc83c9138a 0x3c4b683190b42 0x7ec02688e30b06) (w 0xb2416d8675007e 0x4c26985f100a2 0x1441648cfb0046 0x4e7188bc4801f)))) (q (q (q (w 0x8e6bc891b13e9 0xfe358897f19ed 0x13619c823b1441 0x2244027c53d01ad) (w 0x932028c2eb0aea 0x135436685991946 0xfa421b8b0880db 0x216205823d0d82)) (q (w 0x2e72050c303002d 0x2be323864d07fa 0x2fe2bf85d71869 0x12ea061c521143d) (w 0x4ca066c47d0236 0x3a7c66b83db08f2 0x32d474440dd8716 0xdec56b40df81ae))) (q (q (w 0x3a60f186a481cf 0x391209cc325113d 0x55636685991946 0x102a0b8c3550809) (w 0x14f420541758cf6 0x38f20bbc00f0ce6 0x199c24f418b8ab2 0x6765d88a02831b)) (q (w 0x117c22c8e9f1b41 0x12ca0d5c8a9194e 0x226a0d6c1e903d6 0x387c09241b78006) (w 0x12e408d8796838f 0x7662628c6f1346 0x7520fbc9a30f2d 0x188c28f87971352)))))) (q (q (q (q (q (w 0xf6c2cf8a3b006a 0x6ac1c58e410b06 0x22a42ea8ca71a82 0x58c44e4201899e) (w 0x4345bd42039136 0x1d3c2858c388417 0x1de43eb81a9101a 0x84e1aa871f0e42)) (q (w 0x856561835d1285 0x1d3c15986eb0351 0x2c3c10a850b137a 0x235210ac35706aa) (w 0x3b8c10a8b7108aa 0x269c10981291dc2 0x227c44b88a519c2 0x18e43b188a2842b))) (q (q (w 0x22a4357800f0c7a 0xf2c25686850aba 0x1c7c4a089351032 0x284a10dc7190e2e) (w 0x12b4081855d0672 0x24d44c8835f0796 0x203c40c877b1282 0x1a140b1881b1022)) (q (w 0x3b8c451800f1152 0x86c09280070e2a 0x225c4528b710096 0x8ae72f86848443) (w 0x2632123c00f1152 0x11ac28384ab06b2 0x1c452833f0206 0x25041e586b0800f)))) (q (q (q (w 0xd9c3b88773126a 0x40c19c80068207 0x2dc438a821b024a 0x175c452889719c2) (w 0x18f432182471146 0x88409440078096 0x11241cf8ce10436 0x338411041038002)) (q (w 0x228c00788a917ee 0x40e00084490206 0x886451800f1151 0x86c40c839f0d0a) (w 0x40c00381290e3e 0x6dc45440018002 0x5a003c4d5099e 0x208c19c8103821e))) (q (q (w 0x3a6c5c28b32836f 0xd8441a82a11046 0x31ca10dcb0106ca 0x195c2db88350baa) (w 0x30dc025806b0f2e 0x3cc0d6834b170a 0xd5c09481251c3e 0x2f6425f821b0352)) (q (w 0x1db4390894113fa 0x1f343e58edf0ef6 0x229444b85670fae 0x13341f6800f1146) (w 0x226c2838c390f5a 0x1140e782c28097 0x24c3cb838900fe 0x86e5c28cc1032a))))) (q (q (q (q (w 0x20b4123cabd0e25 0x208c70f8b890f5e 0x25e2128c507109e 0x12fc10d427189be) (w 0x111c22a883504a2 0x141c3d684cd0096 0x29bc00b404b9136 0x1a7c1648a108437)) (q (w 0xd9c18982a9137a 0x158c2248c3918be 0x2240108d5b0a62 0xc4c1548a030e02) (w 0x1dcc62f888b06ce 0x2644504814b0dca 0x1b5c61c884f0e5a 0xe143ed84f90a4a))) (q (q (w 0xfe443488a5112e 0x11d469c81b701da 0x155c6ad4089898e 0x34e404480170222) (w 0x21a402584c708ea 0x1f5c29a8c508097 0x97c3908759137a 0xd9c14183550dda)) (q (w 0x213c28786e906c2 0x225c07681b7021e 0x22600b889d114a 0x213c128c4d31439) (w 0x9e61fc808918a2 0x1c8449a803d06d1 0x229413c87d70f96 0x3c45183f919c2)))) (q (q (q (w 0x208c7484279913a 0x14d43a78251114a 0x9e467088a5112e 0x12c44e83f90112) (w 0x3bc5718c9c84f3 0x229442788230a1e 0x3c4518ce107f2 0x3b84128804b113a)) (q (w 0x24d44a086d9024a 0x9e43b887730eea 0x9e602583f90112 0x143c07b86e516a9) (w 0xb2c141891484f7 0x13f462f83670cb2 0x24d43bc82e11caa 0x1c5c38f89d70dca))) (q (q (w 0x49413ec3390e32 0x9ec427825101da 0x3c45188a5112e 0x227413c833907f2) (w 0x45e242518096 0x2a4c25589350f96 0x3f40798ae30f7e 0x225c5728ce1131a)) (q (w 0x3c45183f9114a 0x94444d850708d6 0x2272025c04b113a 0x109c13842518496) (w 0xfec4c387d70ac2 0x49400987190e42 0x229444b827196d2 0x3b413cc507094a)))))))) (q (q (q (q (q (q (q (w 0x17543f4814c8513 0xc8c3728a1106a6 0x5c42782c914ea 0x33141cc810d060a) (w 0x34b465b8d5b09f2 0x228c43485571b9a 0x6dc33b80ed001e 0x6420a6c2891136)) (q (w 0x2220a8c19302a2 0x9ec0a785670802 0x94444d81b70a1e 0x1f5c38c872901da) (w 0x142c37240898e42 0x213a0c9c71904fa 0x64c00b810f0112 0x3c45188a5112e))) (q (q (w 0x94444d81b7113a 0x534076812501da 0x6b43f982fc8113 0x1db44a08ce517b2) (w 0x225c3eb87cd0ef6 0x141c00788a3114a 0x2e45b7410f90f2 0x53643488cf1b42)) (q (w 0x43c5b483fb0025 0x186c4a140138a0e 0x199c1bf410f889e 0x27c36d427d9266) (w 0x2f1441a87d100d6 0xf9c5b88399032a 0x368426b8c7918da 0x2ab43aa8a9304fa)))) (q (q (q (w 0x225c6dd8bdf04fe 0x1e5c0108869114a 0x155c0a6811b023a 0x5a40bd86ca813f) (w 0x19bc499858d0c6e 0x2541a482f50cd2 0x6b404f8243039e 0x9e470f80f31872)) (q (w 0x1e5c45288970aae 0x141c3d6811b023a 0x53400788a3059e 0x226c0098677099a) (w 0x3682009c04b0112 0x27e27380958aaa 0x1e5c05c80e51bb9 0x21a45bf8d2d196e))) (q (q (w 0xe34645809f0cee 0x4c1fb8c451afe 0x4e044804b001e 0x290a04fc2d5002d) (w 0x26f2072c69f09fa 0xc4441482b30e6a 0x1dcc3f487e106ce 0x175c30a858f17fa)) (q (w 0xe2c6d088a10846 0x134c25188a706f6 0x228c02588a5112e 0x13f427c8089001e) (w 0x226c287884f0a16 0x2efc0f3414d8a0e 0x3684211874f137a 0x229444b84d3114e))))) (q (q (q (q (w 0x143c427850b09fa 0x141c44d832f067a 0x4c44e804b029a 0x11444a140898112) (w 0x24d457b414d8c3e 0x1f2c094834b0eda 0x20341098bbf0fae 0x14d40e7cc39085a)) (q (w 0x3af444d82510f7a 0x135c4528897059e 0x73a0f3cda1113a 0x33844528897059e) (w 0x79c44e842304a2 0x73e02580130112 0x3c43ff8c391859 0xb3c738835701f6))) (q (q (w 0x229444b82c907de 0x227419c800f1146 0x4b2109c0890026 0x12ac10a8af70b5a) (w 0x10b40948ee10482 0x1c844a08935024a 0x1f5c3e687cb0eda 0x225c61c82cf101a)) (q (w 0x3c451855b114a 0x79c10984230282 0x22740e780890096 0x2f4c35b404b8026) (w 0x1c6439089410fae 0x37b2096ca6d024a 0x225c2b3850d0002 0x607780f5114a)))) (q (q (q (w 0x186c31f863b1d81 0x1dec4a083670d6e 0x43eb87cd0f96 0x338409680f501de) (w 0x213c41182130ea2 0x4c44e80890096 0x600788a3114a 0xa40b58b691135)) (q (w 0xc4c501870104ce 0x25040a5814f0d6e 0x1d6414182bd0e52 0x30cc0928a6d0e32) (w 0x5ac44d4013914a 0x213c44f80131c3e 0x245c12c8dc88027 0x12e19a826506ce))) (q (q (w 0x22611782ed0465 0x3d63d7882d151d 0x5a0e7c349002d 0xbbc00b41c5838a) (w 0x84e179801683cf 0x5a10ac91d002d 0xbd400b424185e2 0x94617b80168487)) (q (w 0x44a132c961002d 0x42c00b411385b6 0x42608480168217 0x5a088c111002d) (w 0x72400b426785da 0x9e64af80168393 0x5a144c2d3002d 0x74400b41cb8396)))))) (q (q (q (q (q (w 0x74e0e9801683a3 0x5a0eac2db03a9 0x2b3c00b42979572 0xb4e59480168587) (w 0x5a16acb2d002d 0x2d7c00b42d7970a 0xba64b3801685b3 0x5a175cb63002d)) (q (w 0x330400b42ed9192 0xbc659c801685df 0x5a179cc6f002d 0x31ac00b42f59b16) (w 0x87e10f801685ef 0x5a181c2db120d 0x270400b430597be 0xc664d980168617))) (q (q (w 0x5a18fc893002d 0x88c00b43219962 0xc8e1ca80168447 0x5a196c2db1cfd) (w 0x220400b43459352 0xd364e180168693 0x325a1accaf9002d 0x38d400b436985b6)) (q (w 0xdce73a801686df 0x5a18dc2db0635 0xb6c1d8437598aa 0xde66bd801685b7) (w 0x5a15bc2b7002d 0x41400b43958d36 0xe5e4438016820b 0x5a0adc15b002d)))) (q (q (q (w 0x22400b41d983b2 0x9c0128a00802f 0x11e434983768113 0x23ac00788e48763) (w 0xeee2c18802876f 0xf1628e852501ad 0x30da1e5cda30b49 0x17d42c243dd81f6)) (q (w 0x11e476843e58106 0x1e46ce88dc87db 0x212c15d8c8c87e3 0xd4c1e9806907e2) (w 0x35c36086c5087a 0x356409986670cc2 0x17541808e9f0022 0x17ec45485ed121e))) (q (q (w 0x133c68e866b1476 0xfce0b588ad0716 0xc8c0348e2b1095 0x1aa410789d903a2) (w 0x1dd42d28a3f035e 0xae451086130ee6 0xfcc2b785e7067e 0x28ec2ea85fb1152)) (q (w 0x1484335813310ca 0x34746ac88ad09f2 0x4474f838b1a9e 0xba2191c16b099e) (w 0x3dc2ff822706f2 0xec0a783a707b6 0x2740438d9d006e 0x288445440378196))))) (q (q (q (q (w 0x243c07383d28077 0x242401b83e5087e 0x27bc425403790ca 0x1cbc3ef803b006e) (w 0x1adc41688270ef6 0x133c2b984f91bd2 0xcfc484861502d6 0x1dcc4f7403790ca)) (q (w 0x219419f858f010f 0x2b41f6881e813b 0x243c1c683a7075e 0x17542eb83db07b2) (w 0x5ac267884b013a 0x5ac18080370332 0x1dca01bc3231212 0x308c01d8b950b1e))) (q (q (w 0x242426780b30106 0x194c4b583448167 0x250435b86b109f2 0x23744f7877313ae) (w 0x2e54454808100f6 0x133c059884b013a 0x219419f89090c2a 0x37a40f6881e813b)) (q (w 0x133c04e803708b2 0x127201bc32302d6 0x24a456b890f0762 0x16f444588a90ee6) (w 0x128c1bd8d130c2a 0x1754458890e813b 0x1854494858f15ae 0x39e3b9888a8167)))) (q (q (q (w 0x198433581330166 0xd1424e862f114e 0x212c251837b013a 0xc0426785211a32) (w 0x2c34487409d82d6 0x17fa059c6290c62 0x17406f85d30446 0x6bc059844500a6)) (q (w 0x4cc00c82430752 0x229c330866f0cd6 0xce41a2849d0c5e 0x212c15e809d0652) (w 0x4401b85211a32 0x18540b58301099e 0x20d200cc3231212 0x31ea01bc8430302))) (q (q (w 0x3232029c6151cce 0x14c45089031692 0x217c7338c8c80a7 0xf4c0348053109e) (w 0x2534362843d06a6 0xb9c007849f031a 0x11643398d0d0baa 0x39f429084f9099e)) (q (w 0x5ac0bb80d70a8e 0x27bc42140538d9a 0x24a43bb8ae110ba 0x78c10687430e8e) (w 0x240c0c0885e80bb 0xde01b8830813b 0x27415c807300b9 0x399c3b983bc80bb))))))) (q (q (q (q (q (q (w 0x174450884f0f9e 0x34d4029837b006e 0x34342ea82e7001e 0x39f429084f90ce6) (w 0x1b340bb80d70a8e 0x20ec510405382d6 0x2761a180f700bb 0x6619180530031)) (q (w 0x15aa029c4590409 0x832059c8ef0c2a 0x18540f18073042e 0x218442e885f1062) (w 0xcfc5d587ae8267 0xae423581330e26 0x4cc41180128267 0x9b444d4013801e))) (q (q (w 0x13e429683e90026 0x2cc2a58d350ae2 0x5dc02982e70ab6 0x6419285d50d9a) (w 0x36bc022401389aa 0x46c01b83eb00e6 0x13e417380111a6a 0x150c2b8841d082a)) (q (w 0xa1406b805309aa 0xae436681770ce6 0x4ce19482428167 0x135419285d50165) (w 0x27bc69a80368167 0x213c544882d0ef6 0x204c1e180b31142 0x1a7467984f91bea)))) (q (q (q (w 0x150c04285710cce 0x135400783250026 0x5dc02982e70ce6 0x1b2009c0190d9a) (w 0x4e0098037832e 0x22a456a819710c9 0x10a425e40b38c2a 0x1cd4518860b15e6)) (q (w 0x1ddc4a08a3f1002 0x60630a87730eea 0x13e40d78b650e31 0xd2c17582510242) (w 0xec1b281a90652 0x78c0ee81e10302 0xae45ca88db1222 0x22a456a88651066))) (q (q (w 0x60648480b30c2a 0x2bcc22984290e9d 0x201c6ff81a90c16 0x1d1c3a589410eee) (w 0x6041068a2f0e86 0x185446d891100e6 0x22a415c8b951212 0x94427c8cd28353)) (q (w 0x1b6456541dd85d6 0x1dd424281570196 0x171c26188b90152 0x77419482970076) (w 0x2b544328833172a 0x152c48486151152 0xca40d782508197 0x1dcc3a1803b0412))))) (q (q (q (q (w 0x2e5406588a90572 0x32e48488a91066 0x18540ee83290f19 0xcf4214886c82af) (w 0xd943058af3065e 0x55c3b987fd0076 0x32c0f1818103fe 0x2cc0d4884b08ca)) (q (w 0xae45ca89110612 0x22a456a88651066 0x4c47589090c2a 0x26f201dc0110032) (w 0x25046ff897317ca 0x283418240b38c2a 0x15b444540cb852e 0xd1a0abc339057a))) (q (q (w 0xb5c0674181832e 0xe3c33681fc8353 0x4f417881d3042a 0x77626481970352) (w 0x15e4029848102e9 0xebc1ac41758a86 0xd242c185ed07a2 0xd643358d1c83db)) (q (w 0xf441ed805905ee 0x160474e40598692 0x74c0888045093e 0x168a0fec34911ba) (w 0xcbc32d41ff85aa 0x3b6c59186ca840b 0x12e405a86310bea 0x19f425b866b0cce)))) (q (q (q (w 0x22e414b42178756 0x6ec4054223872e 0x142c08741bb8682 0x11d426280c8844f) (w 0xa162ab88f684db 0xb9e23a84c51265 0x1642175c6511add 0xfaa191c9d71282)) (q (w 0x267a1a3cd13020e 0x10400e439788ea 0x44c4b184b90036 0x132432e8cfd065a) (w 0x14ec512839708ea 0xd1406d8963003a 0x761cb84c9002a 0x11d42648cfd0159))) (q (q (w 0x33a00ec01d1a96 0x7408384c91a26 0x7623a84c9093a 0x147c28c82e701ad) (w 0x37ac1b0401d803a 0x33e12e87c28083 0x1f3c199802f1bf9 0x97630a894116ca)) (q (w 0x2192199c4f9003d 0x72c2d34345852a 0x5c46f143978bf6 0x2fe1bd80be874f) (w 0x1adc35086151699 0xec64a08a130886 0x213c2b085350f69 0xf9644e889f1046)))))) (q (q (q (q (q (w 0x1dca1f4c5891151 0x380a1f5caff0d52 0x116c5d643ed854a 0x11e423b823e87e7) (w 0xfd632f8c2e847f 0x41c6ac44018ab2 0xfce03c83f2880b 0xae42ef81e31891)) (q (w 0x5603480151986 0x308a026c9110099 0xce461c804d0fea 0x5446e404d89f2) (w 0x1346a28da3021a 0x131426788f71202 0x562c1890f0716 0x13e4026c33900b9))) (q (q (w 0x32424d80ed1986 0x19ac00a84051a3a 0x21241f540158716 0xfc42e3884b0c26) (w 0xf342fd83c31152 0x13e42928a3b0672 0x32620280150716 0xb240f18e150241)) (q (w 0x330c16d85ed121e 0x18bc10880ed00f6 0x1014064849b0946 0x28ea064c0690716) (w 0x7ec6618d450a4a 0x167c01a827503aa 0x5406483cf146e 0x33bc13c40158716)))) (q (q (q (w 0xb62064c38b072e 0x169a108c59b19de 0xae42ef82111b5e 0x160c48780c91152) (w 0x27c2928a3b0423 0x40c034838b1a8a 0x84213cc3cf002a 0xe2c2928a3b0cda)) (q (w 0xf3c00a810300d2 0x243c2ef8a328423 0x184c66185cf1096 0x198403c8057035e) (w 0xd6451b859f0642 0x9e41088da30346 0x133c1e783c11202 0x54081838b0022))) (q (q (w 0x2b041a98b3a80af 0xae442584550ea6 0xf341e188a907e2 0x28ec36780c90baa) (w 0x1984337866b1202 0x63450e84f90a42 0x15c20284a31a3a 0x561c580150206)) (q (w 0xcdc510888b1845 0x3dc095871f0ef2 0x15e00a886500d2 0x330c15b832915f9) (w 0x308c04081cb057a 0x27d2064c0691152 0x26446bc80bd028a 0x1ddc3bc86d90e12))))) (q (q (q (q (w 0x51622a82b90eea 0x51c0a18e6113e9 0x1c2405e414388aa 0x4ac011871d0292) (w 0x11540a2888b0286 0x14346f640238572 0x7ec184834c8287 0x4ac5758142828b)) (q (w 0x1de436c899116e6 0x5141948a210eea 0x1fc03c88dd01aa 0x120c06480231096) (w 0x2194034891111b6 0x2572011c057002a 0x23dc2628475050a 0x8c47b8d7f01b6))) (q (q (w 0x2b41428d9a80af 0x35fc262803300ae 0x482011c02311ee 0xaec02bc1e3182a) (w 0x1e448785d51096 0x330c05681ed00b2 0x4407680330226 0x133c00a80690716)) (q (w 0x8c4808e9f00a6 0xce01189010032 0x13e407b86e5010d 0x219423c83430936) (w 0xe2c0198349002a 0x21e0118901099e 0x3dc043805d1845 0x11e41a1849b09f2)))) (q (q (q (w 0xcc1a4801510ca 0x8c48084cf0716 0xbcc08480ac802b 0xea40fe40239afe) (w 0x3a7c02983d31bd2 0xce26780150716 0x212c1a9819913f5 0x15c0f18073128e)) (q (w 0x22a4031805f0572 0x17ec487837701da 0x335c6a7815b0baa 0xd2402c83d303da) (w 0x133c74f80530066 0xce00a838b0022 0x126c076846915b5 0x2eac454405f8946))) (q (q (w 0x9040e587bb0652 0x11a424883790956 0x1f5c75340638cde 0x1c7c39085330ef2) (w 0x40c092892d10ca 0x269c03181a301da 0x20e447b891111b6 0x243c02f80331202)) (q (w 0x20e447b838b075e 0xefc1ac405f8732 0xbd42518da308f2 0xe2c008805f05ee) (w 0xe2c4c48a3a80bf 0x78c4874063802a 0x18c2ea85ed0412 0xae45108775147e))))))))) (q (q (q (q (q (q (q (q (w 0x6bc0e583291152 0x19ac24883790482 0x4b202fc05f0cde 0x18e480850f067e) (w 0x40c43280ed0066 0x219202fc05f0346 0x128c076810300c6 0x17e019838b00be)) (q (w 0x363c2b3844f15c5 0x1de429989391322 0xae4510868d0ee2 0x3594074406383c6) (w 0x94412081af058e 0x312403880630652 0xae42ef8e1903c6 0x17b4729859e80c7))) (q (q (w 0xe2c031890f0b06 0x240402f84f91222 0xcfc53640338066 0xcc076810310ca) (w 0xa144d140338572 0xcc47b84c50046 0xe5c20d8a048067 0x17c01988a90bf6)) (q (w 0x2372019c0150716 0x5c088849700ca 0x33bc1378243056e 0x3ab4336841b0c4e) (w 0xe2c2fd81cb072e 0xc240194017802a 0x1e4a00bc01700bf 0x3904487891111b6)))) (q (q (q (w 0x3b4081826710ca 0x5c41c88f70066 0x17c0e58eac80c7 0x5c1c580631b46) (w 0x133c36180dc80bf 0xcc00b805f1202 0xfa200bc0150022 0xda4019c6130672)) (q (w 0xcc2d2405f81da 0x8fc1d480ad0086 0x19ac23c80ed00be 0xf4c00b8cd71a9e) (w 0x14c26783db0bf6 0xe2c00a89011d3e 0x148404e88648067 0x17ec454803309f2))) (q (q (w 0x133c74f805307b6 0x5c00a838b1202 0x1acc31c8b108067 0x9ec00b40438d6e) (w 0x33844de405f8066 0x30e41f782cf06ae 0x5c087891111b6 0x108c17388f70066)) (q (w 0x13e402f8865078a 0x4945758ea880bf 0x5c19c805e80c7 0x25143288a5a80bf) (w 0xe743198b5a80cb 0x1942988dbb0d9e 0x1961cc855b0cf2 0x5e419486ab1489))))) (q (q (q (q (w 0x244446d8dbb1966 0x18c3d540878ab6 0x68c3338086813b 0x21946a280ad021a) (w 0x184c1d780650a1e 0x6bc13a8989083e 0x17b47208a3b0b3e 0x541c580110b06)) (q (w 0x17c41c88f7002e 0x253c44740158066 0x37943e5406580c6 0x11a403287ab07ce) (w 0x13f4432810d0346 0x244446d850f0a16 0xcc02f883911ee 0x5c4548015121e))) (q (q (w 0xfb46d440658042 0x200457589ad0682 0x1f4439087610d52 0x1eac5b887d70f9a) (w 0x3552043c2cd0bbe 0x18c370871d0e8e 0x1eac42687cc8193 0x236c01080650192)) (q (w 0x243c45485df1222 0x23dc01982cd002a 0x19600b805f1072 0x13f434f853314d1) (w 0x17c41c88f70066 0x3a4c04340c9802e 0x213438c408780c6 0x23dc48888db010e)))) (q (q (q (w 0x5c019805f1072 0x32400a890f1152 0xd041528754810f 0x1d1c172820f135a) (w 0x1c7407d807113ae 0xb3403186e10e32 0x27f43ad84a681b7 0x14d4315839b126a)) (q (w 0x1eac1f387cb01bb 0x3514056804701b6 0x21c287850b10ca 0x244446d80650192) (w 0x17c41c88f70066 0x243c45485df002e 0xb745dd4065802a 0x142c30d86b71586))) (q (q (w 0x4ba043cb7107ce 0x3b3401e830f0e46 0x1a7c29984e50d66 0x374043847109fa) (w 0x250449a8aeb00c6 0x1f5c3e687cb0e42 0x1b92043c1b50bbe 0x113c19c80431d4a)) (q (w 0x2444670890f0ace 0x3b41e540439282 0xb2c4f982e10c26 0x19542ae84a88193) (w 0x36e2ef81df07da 0x36c3aa83310191 0x24d44fe88010086 0x1c5c38e89d71282)))))) (q (q (q (q (q (w 0x21c3d580630e32 0x1940d781b1036a 0x236c1c588a90bbe 0x243c01980171222) (w 0x17c41c88f7002a 0x5c4eb89768087 0x368c07680430bf6 0x3b45aa805f0716)) (q (w 0x10c0d78ead1b46 0x1a9a021c05f0716 0x2914738875f01f6 0x3b8437c4063859a) (w 0xf72032c71f1322 0x256417e82e3050e 0xd04032876b0ebe 0xb2416680630662))) (q (q (w 0x1d94076899880c7 0x7ac23482fd0346 0x10c164806316d6 0xcc00b891111b6) (w 0x20e447b8015121e 0x116c06b401580be 0x25044c883e48067 0x206c40888190ef6)) (q (w 0x225c00088a90d0a 0x1fc0564043913e 0x504287804280bf 0x1a7c3fb40438ab6) (w 0x229441183bd0d66 0x38ba031c84f112e 0x18a043c5210336 0x21c0cc8e2f09f2)))) (q (q (q (w 0x250440d877b0846 0x213a031c6831022 0x1a0c40d877b13de 0x2282043c063106a) (w 0x6bc1bd8dc50716 0xca40db82d90946 0x1dec33f888b18ea 0x1a0c40889291036)) (q (w 0x20d404385211cce 0xe2c75f406380c6 0x19fc1008ca70356 0x18e03180878baa) (w 0x39140b5823f0939 0x18c043868309c6 0x14d46e54063899e 0x227c34288191322))) (q (q (w 0x3b845ff408780c6 0x369427e83e7095a 0x225c452803d0ac2 0x203c49a881b0e42) (w 0x227c34288191322 0x90a064c08700c6 0x93c03a40db83a2 0x3765df89bd0df6)) (q (w 0x15dc672850b1689 0x8e470384af01ba 0x229477081290456 0x1c843bd8483112e) (w 0x264440889411036 0x129402186851032 0x227c0648533010e 0x62444f404380c6))))) (q (q (q (q (w 0xa04450408780c6 0x1e5c7708d1d01aa 0x9b43d888a30416 0x11d444b88a5174a) (w 0x326021889d098a 0x32429880e51735 0xa0c02583550eaa 0x27f44c88c5f06ce)) (q (w 0x203c40c877b0e42 0x31fc4eb86851036 0x19ec19c8087109e 0x18c44f8897114a) (w 0x252043c043113a 0x149417640958a9e 0x762064c043113a 0x21a406480950172))) (q (q (w 0x2560438043113a 0x227404a851d05d9 0x3142021c0870086 0x1dec4c8835f084e) (w 0x1a143e9881b1032 0x208c28786b30d3e 0x227c44b8043109e 0x2282021c98b00c6)) (q (w 0x102c02940638bee 0x21e339800f0ae2 0x10c45484d10d9a 0x31ec30a8062812b) (w 0x66402188a91cce 0x213c268855b0272 0x55402188a913f2 0x22a4268809509f2)))) (q (q (q (w 0x14c2b840638086 0x326000889e812b 0x152c02188a900c6 0x10c4548001113e) (w 0xb7c13186468087 0x226a031c3350566 0x22a206ec04307fe 0x37606e80e58002)) (q (w 0x43e2a184c91d01 0x213c4118e1f0ad1 0x3682096c0431136 0x16a408780c11a9a) (w 0x66c4f5410f8cf6 0x1dec096888b106a 0x22a46a086831036 0x11942d4810f0d9a))) (q (q (w 0x206c3bd888b106a 0x22a42d48d410d06 0x772097c10f0d9a 0x150c09783390612) (w 0x1b344548d41025a 0x37444f85a9021e 0x4be339843a821f 0x43c44e80031152)) (q (w 0x10c44d80dd113e 0x1a8c23d80ea81bb 0x3c4f088a8821f 0x227c021889b0a0e) (w 0x22a444e80030287 0x516021889b001e 0x132402988b11909 0x19f42f685830902))))))) (q (q (q (q (q (q (w 0x5140a181478756 0x31206ec0dd1146 0x19bc2348987072a 0xc2434284c11022) (w 0x227c283876710e2 0x23fc1d581470532 0x14c443485ed158a 0x22a433e858301ba)) (q (w 0x50e021889b001e 0x5162fb80010271 0xf5c1ed8eb10171 0x11ec33585a3006a) (w 0x26ec1b24147871e 0x111c74d8e671306 0x1b3c53f812c8293 0x5241d280b9047a))) (q (q (w 0x206c3bd88171002 0x21a40a385d50d06 0x199c23d81451152 0x14c40a188a30cf6) (w 0x1c6c1e9415581ba 0x1c84400814902aa 0x1a0c40d88170ef6 0x21a41c781470baa)) (q (w 0x199c33d80dd0a62 0x228c0a288a908f6 0x268c1bb41438286 0x14c4434847d0286) (w 0xf0c0ff414381ba 0xe3c0e982ef008a 0x51c04b80b8828f 0x12dc3d888691592)))) (q (q (q (w 0x19ec06e85310286 0xc240928cdb1c3e 0x19fc342881b0e42 0x46c3cb80431136) (w 0x14c40a187b112ba 0x22a20a1c67b01ba 0x226a0a1c143028a 0x20620a2c043038e)) (q (w 0x10c44d86850b9a 0x132444f84cd1152 0xbbc0c241478286 0x115466d883503a6) (w 0x514006838f028e 0x226c342881b0e42 0x227c26688a90086 0x1e5a006c1430992))) (q (q (w 0x30c407980fd02c2 0x336c4bc812505ae 0x10c44d8897114a 0x15742278147894a) (w 0x20444c381450b0e 0x22a4342881b0e42 0x50c264889f099a 0x14144bc414581ba)) (q (w 0x22940a2856709f6 0x227c25280dd112e 0x1a1440c89910992 0x133445480431136) (w 0x2f12006c00d0286 0x1a1440c8991084e 0x133445480431136 0x3740a184c9113e))))) (q (q (q (q (w 0x1774101400d801a 0x234c67340dd8086 0x19e42cf8613189e 0xdec06e88a30b06) (w 0x1db44c38941027e 0x1a14283881b1022 0x80c00185d5113e 0x10c44d800d113a)) (q (w 0x4097889e801b 0x3d2006c00d1152 0x3f452340dd9712 0x50e243848907f6) (w 0x10c44d8e1f1ae5 0xb544ad85a4828b 0x341c781d3042a 0xf8470885388293))) (q (q (w 0x5243cb8147008e 0x1c842c3889705ae 0x158440889871036 0x20644c8800d09f2) (w 0x10c44d80ed113a 0x2c6c2b08427024a 0x19fc00684f90612 0x264440d8721028a)) (q (w 0x10c44d86851032 0x264400684f90ace 0x336a0a3c6851032 0x1a1440d81498e42) (w 0x51c021889b02ab 0x56e5518242828f 0x4e2072c14701c9 0xc45480070bee)))) (q (q (q (w 0x39444f80431136 0x51e2fb8ec68273 0x227c09c889d0612 0x146c6d0416181ca) (w 0x39444f800d0a46 0x132408d81f682f3 0x39444f8139113a 0x258c2a08eef05e2)) (q (w 0x148c28d81790172 0x58466888a9028a 0x2274264800d10d2 0x396072889f0272) (w 0x13e402187671135 0xea006c0e5001a 0x17fc33f806d02be 0x93405c82171a06))) (q (q (w 0x10c43485230a36 0x1bfc2a184c9001a 0x22a201dc5430992 0x1b3430a864d1726) (w 0x1204451840b0bae 0x111c23280531cce 0x3445085430076 0x396064803b8cf6)) (q (w 0x2f146268b1d179d 0x21e440889410c2a 0x329c34488191322 0xec44f80e51152) (w 0x344508897114a 0xee25280431136 0x228465385d70441 0x14c4f540e5801a)))))) (q (q (q (q (q (w 0x1b340af80868237 0x14c4036c01300da 0x3400380031152 0x10c44d803b113a) (w 0x1c2178012800f 0x226c00188a9001a 0x1e01d889d0086 0x44548ca70405)) (q (w 0x3401d8007113e 0x1dec53b40018086 0x185435b882d1a6a 0x10c44d88230a26) (w 0x4427800d1142 0x59c68f40078192 0x27a424686590ca2 0x4096400d8dae))) (q (q (w 0x607280071152 0x1e40f800f1a61 0x1c4201dc69f0229 0x1ce45388dc30092) (w 0x1c843b08d7d0e62 0x10e342881b0eda 0x1a1432886df1021 0x1d4442d404989e2)) (q (w 0x3261d58df4810f 0x1a12021c2c90085 0x40400640e586e2 0x206c3bd80e2801b) (w 0x20644c888111282 0x40611a800081c7 0x208ac66d0481 0x184c210412d8396)))) (q (q (q (w 0x51633482408273 0x58a0afc9750001 0x5448441618bd2 0x5e61cd897282cf) (w 0x6161a1850f0d6d 0x39ca0c4c2310001 0x3e42b441a38672 0x6c600788f08357)) (q (w 0x30a0dac4cf1b71 0xdbc0b940c3899e 0x212c001883c82e7 0x154c06b41b7907e) (w 0xff428b41c78a9a 0xca44c3815a8397 0x39634280e51022 0x3a520bbc6cd02ed))) (q (q (w 0x19ec06041d98bae 0x77626787b88183 0x5d20efc553042d 0x19ec13e41758992) (w 0x38607084ee83db 0x1c320fbc1eb160d 0x181443641fd86d6 0x1460cd80508403)) (q (w 0xe7200dc01b0209 0xce41914105801e 0x8262a88c6c8407 0x682105c4fd0c91) (w 0x65411141a188aa 0x4e33f8012841f 0x222065c1950195 0xd0c006408981fa))))) (q (q (q (q (w 0x8462bf8e8a801b 0x19a416181e50289 0x7961608000828b 0x20e2c1c50001) (w 0x17f400042178bf2 0x88e2f780008443 0x2115c5fb0001 0xafc00042318bea)) (q (w 0x20e0418000846b 0x203ec07d0001 0x1ec000407780ee 0x7260e4800080f7) (w 0x20f7c1ef0001 0x7cc00041f183e2 0x7360e6800083e7 0x2040c0810001))) (q (q (w 0x8cc00040a18142 0x611780008467 0x75a0fac1fb03e9 0x7ec0ea41d783f6) (w 0x7ee0fd87ee83ab 0x168a0c9c3390325 0x9d40ea422f825a 0x2b8a0eac59f0b46)) (q (w 0x4fc2558bc507f6 0x3f43d787bb0fae 0xb3c4ff81a701e6 0x38a09fcce108d6) (w 0x109c40889410f4e 0x38e40c89910ace 0x39ea11ccb1d12f1 0x23442142639526)))) (q (q (q (w 0x94171408d90ba 0x34a012c0fb024e 0x1f604781e500fa 0x23e19c86ef10c9) (w 0x1834136c33f01b9 0x18cc082427990ca 0x73c68a410586b6 0x42c0bd8dbb02fe)) (q (w 0xdd41bf830482ff 0x1b7210ac10b042a 0x12ea13dc34b1dfe 0x242a13ec4c10772) (w 0xed2140c911001e 0xe3c58f4283816a 0x144c13c4285839a 0x151446f427990ca))) (q (q (w 0xa961bc84a08533 0x195425585af14e1 0x70601581c0856f 0x344a15fc437191d) (w 0x14740a942c190e6 0x54e17382c118f2 0x362073c0e71081 0x6f461b87270262)) (q (w 0x1a7c1ab8bbf0ebe 0x8a44058765062a 0x80c164803f1d9e 0x231c30a81bb0672) (w 0x36600788fb11fa 0xf1437283f301cd 0xf54335849b09f2 0x17dc1c58ebf0672)))))))) (q (q (q (q (q (w 0x41c05680d911f2 0x5040768103021a 0x6bc09940d99202 0x1ec49588330b8e) (w 0xea475f83d7088e 0x39e25184f90c2a 0x20cc083c3930485 0x2b41418081006a)) (q (w 0x19bc23c84f901ce 0x39e30a849f0946 0x18a432b8bfb1799 0x24e44fe85b9174e) (w 0x7cc08c410d83c6 0x15465f4119875e 0x6cc0574055875a 0x1e342f38b0b0d3e))) (q (q (w 0xae42ef86151456 0x1ddc40087731282 0x1a62098c33f1442 0xf52099c2210142) (w 0x17dc58180590cbe 0x19ac0ea42038716 0x4040fc818883ab 0xa0e1fe8d8883f3)) (q (w 0x12a2165c3311c95 0x1ada166c4ab0856 0x88457742d98b16 0xb7603b87e685b7) (w 0x17dc1c581d504e5 0xb7e0d9886e83ab 0x15e42ba851900a5 0x151c02742e1899e)))) (q (q (q (w 0x402027c1dd05c2 0xf9a0eec26f04ea 0xe0c50b42759c4e 0x136c26e42e181fa) (w 0x37ac071856085c7 0x20644c888bf062e 0x24c05380d685cb 0x1f2049cd7501a2)) (q (w 0x2f3203ec51b19aa 0xa1405640a78c52 0xd54159869085df 0x1db4466881d1182) (w 0x1c844e68e070592 0xbc62ee86831036 0xcac61b80f11805 0x381c4e682f1066a))) (q (q (w 0x206c3b687210592 0x22fc47385dd0d06 0x36fa178c15511ca 0x8ac14242f5871e) (w 0x116c230858c85ef 0xa7408e80d1031e 0xd4c1508bcd0e1e 0x65433d88cd1aa6)) (q (w 0x6ae19f81aa831f 0x3cc131430990b6 0x98e18882111932 0x9f2187c3ad1a85) (w 0x8bc19080ad023a 0x19b4337809f045f 0x37446dd43158456 0x65400886c5047a))))) (q (q (q (q (w 0x1994333822e8647 0xb450b422f8646 0x39ec213877d137a 0x21e44f08c390a5e) (w 0x206c3bd80051c0e 0x2f4440c8991130e 0x20444a0850717b2 0xabc5f6402d8d02)) (q (w 0x27f440889290afe 0x39ea157c681101e 0xcf40df87331c0e 0x185435b8c59005e) (w 0x1dec283802d1796 0x1a0440889411036 0xa7408e81508663 0x216c12186c706de))) (q (q (w 0x235c4f7832906a6 0x8ba0a8c5571116 0x155c115867b05ae 0x2104184822f8106) (w 0x4b42ab831502a2 0x1a0440d877b0cf6 0x54633f86cf0662 0x21042ab80830645)) (q (w 0x1a74289885b1116 0x33741578a2b0d6e 0x54447c86150e6a 0x1b3c19888fd11f6) (w 0x1dec33d82f10cfe 0x20444a089291036 0x185411c41518d02 0x2f14626802d0892)))) (w 0x23b446188f310f2 0x2644408894102c6 0x5460a886811032 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8560081975006121230376),(1,123703179010133),(2,67),(3,981897982155620454),(4,299612925378856201862968360979),(5,207993875794555023565875363844),(6,414377899526103069),(7,2040039),(8,163),(9,136904500322452),(10,136354811519096),(11,1117018615964434484),(12,123709353525368),(13,8191075030988949168180),(14,15101255893),(15,123709823836305),(17,1031442526463115316),(18,1387262620415180805),(22,544992736228155477),(24,557140121105158535093331165341),(25,119860794851473),(27,16711950493),(28,66800826311576018872311944),(29,208913316880444),(30,188022797295635),(31,549498532194066452),(32,1441268439460773950),(33,36573769629540264821719044),(36,544994934714441796),(37,14020966817232929071149),(38,50581091983380),(39,140752589594784),(40,9445746396616224645265),(41,15101280465),(42,9076770979996406718599),(43,3837386664484236591112),(44,574473397201542205998965735476),(46,414364154624024596),(47,80274080735366),(48,70126220915314025257164935),(49,111232539094348426329341997),(50,129661205300309602452258822),(51,1026907036435193956),(54,75264044999740254126841976),(59,79723788034088),(61,9195020328),(62,557139817213248943731787210792),(64,9195003944),(65,9731907624),(66,5192915902911894740673522975801500),(67,1008892084881121365),(68,12545173125540526235653),(69,4026867729),(70,1026901535856230416),(71,136349911810101),(73,539804727765020336780639010951),(74,9445746397716005208280),(76,5030582337589516297595698224988280),(77,20669964317),(78,871594416375427378194678194217),(79,12013690932),(80,136901613223976),(81,1216014784571498502),(83,1126021967063269487),(85,112710479126663),(86,9798992004),(87,61146678563865985976694842920517632044),(88,113260906021007),(89,69288159473228783636778057580763529260),(90,127558852821199),(91,1008923978502946869),(92,981902929958592674),(95,887265758219567157),(96,140752925188311),(97,123709353599123),(98,1531277205324840980),(99,103366921104700079951888388),(100,127008694264018),(101,66497340275411716762902580),(102,1108007568621101203),(103,13134550210374361554989),(107,14631420108),(108,554662427453129675593678061655),(109,8449455560357066211380),(110,50583239622676),(111,70125999554385141145075847),(112,74357276821028091041325203),(113,13909281932973833732156),(114,53803250049893313158873140),(115,38552196237187767953605206529396236389),(116,162734633459748),(117,1126023616599310493),(122,1945605622263676948),(128,8560118009300698333224),(129,117108525670452),(130,127008627212463),(131,53803250171499299660529705),(132,117107988783156),(133,86321663090740),(134,1022614038504772721218538749993),(135,123709756727453),(136,117107988668468),(137,702643465285042229),(138,1022420481855356980),(139,108202919607636519910367311),(140,1071984270166253608),(141,1013430877068910752),(145,423386199433052168),(150,125905154768936),(151,16711983329),(152,463926291385884701),(153,1121531561641410600),(154,122060220833949),(156,8117504253867792105581),(157,9224371956933029240979),(158,8302034751047588905117),(159,32040334685963855612887081),(161,6896281738756436541406337187848270),(162,9261094283002015547444),(163,136904567431383),(164,29058834485),(166,3726679202635887116305),(168,69521499724015847860772904),(169,8080646800016091136157),(170,8120868917),(171,59377184833553),(173,841856052795360005665344487476),(175,9187586560124268249128),(176,66526292647977),(177,66527433515093),(178,120411020517526),(179,136353737015396),(181,123709353992340),(182,65289668996528084335247493),(184,213862125658156),(185,66497856775238580838645812),(186,140752589611168),(187,16711950555),(188,17614360262622456017952743823327477804),(190,117658213859389),(191,7047385905618480046132),(192,8302034736750716412046),(193,8120868893),(194,1711427238538682397),(195,74357498236005668710023303),(196,8560118003803140194344),(197,932349587208978577),(198,1130522268021588116),(199,41543040372197823910885342740587806780),(201,695754342413069678347645526036),(206,262463237744553761984366157830),(207,9150598491985956544632),(208,53332622671889),(209,20670750773),(210,25233924137),(211,15975357796126646812713),(212,1013428124195520564),(213,66527433498653),(214,262474421304599456974683562005),(216,136903559790678),(218,123709353599109),(219,9150598488138068394000),(221,56631627259949),(223,10773132750418941878276),(224,10773348923201055662101),(225,49187358565167906820731697376048496644),(226,95118829191208),(227,14967038156),(228,90718635196456),(229,2150173130585465956271489454456860),(230,125905155432488),(231,103915459944500),(232,125905692565556),(233,125905155432500),(234,75264081870705449968771113),(235,1026915284114505769),(236,1612345298226176079),(238,8744801627218558124072),(239,127008090284239),(242,97318390079528),(243,846777896962129972),(246,118761685901487),(247,96218475716648),(248,127005338427432),(249,127004801294376),(250,95668719894569),(251,3837386691975114801159),(252,70126183868674899044253736),(253,12415574057),(254,32039855012066195602448388),(255,70126147029240944149037108),(256,4095636594410694066220),(257,75264081852691054949842996),(258,224857241919534),(259,14906410421716085211177),(260,9076834032588669845661),(261,59380138205271),(263,67101360440841614916722740),(264,13209129831199069216775),(265,828760198978109492),(266,609129068028712650845142949940),(267,136904835899432),(268,21475229743),(269,55617155409752559115272244),(270,56631627259945),(271,1112492474402897972),(272,16712015912),(273,128108608659496),(274,262474118076930293647676858374),(275,6510190652),(276,20669964308),(277,15638241320),(278,391859901523525685),(279,633894821798319687926150496296),(280,15638257704),(281,8560118009300832550952),(282,97318524297256),(285,1445713761012473900),(286,9445859000901500125390),(287,117112150016204),(288,846777896961998900),(289,846774597487591476),(290,507957),(291,14021056770475804819485),(292,17614238573116594006839822205619388460),(293,53332153114644),(294,123709890871453),(295,193520556679185),(296,846777896022474804),(297,13209409045030117236743),(298,102266259734690),(301,14021128834667986165805),(302,69288159473228783894915370026329767965),(303,53332421566493),(305,34714656182836675100561858563534719068598211985429),(306,6936696433976699617332),(307,101715899752500),(310,50583239368724),(312,32040113302516423205601300),(313,1121517267790217412),(314,32039854985043497655418929),(315,544992736295026748),(316,136349911810133),(317,122416283436329225825599492),(318,9076798001593970106518),(320,8053940326),(321,262472306053471627632427253826),(322,8560320655888888143912),(324,12550823988),(327,1013427578130948217),(330,8301998720048258031644),(331,851275997957562420),(332,1013432525932642388),(333,8486515701484524347494),(334,16040902799),(337,1824111786417733638),(338,66498779274586697919266868),(339,3911146640623465381905),(341,1711537189969895469),(343,20106723629187501392466248431569272869),(346,7140200494150643912600493150928940),(347,12618969118933311479861),(351,8818588621107864584325),(352,972894631326097541),(353,828760199582089268),(354,267426484283608800526548107284),(357,169328750534676),(358,188022327492687),(359,59),(361,1022420481855488052),(362,1022418281489924148),(363,118208037281844),(364,14019998429511644913724),(365,1121531561441165352),(366,6493974569610130808872),(367,93695662184775037441318916),(368,102770648607813239860461589),(369,1860040528415645746),(370,1697973618220998740),(371,14430150863),(372,972894631594336308),(373,53332622860317),(374,990910129816969268),(375,70126146813047269435162664),(376,126458065264693),(377,118211795263540),(378,69217054412140212074381445),(379,1031405687656194088),(380,1121520017039098013),(384,1117016417612955768),(385,1008859098793811989),(386,783720904035377204),(387,16644513845),(388,8264843973091182510165),(389,846777895552704564),(391,1108007568553951367),(392,13209309965838315200559),(394,74357387515002780008218664),(395,116558702321757),(396,1112492474402766900),(397,8744747570827816501301),(398,495455338007855152),(399,633900262296499815735450599476),(400,1044961022799028276),(402,136904768757976),(403,8560302679978654875781),(406,702644564997996597),(409,123709487718493),(413,7707583076476418186702894232297478),(418,9150598488138068492316),(419,544758907139062813325907894406),(420,972894630654926900),(421,1824004582758588422),(424,2621487),(433,13909313462569875767343),(438,1153045214363517085),(439,86321663098932),(441,8449455563653923258420),(443,950348591616016516),(444,950360687451996212),(446,59243748473242993550229637),(448,1459212463857246212),(464,227054990180414),(465,1468229558850871302),(467,32040223852353383504846852),(472,567611094747724820999634964483489845780484),(474,70126184012817578937352326),(475,116556286443604),(477,127008962281605),(478,21475229725),(482,121510330744989),(483,8117540287063730061449),(490,1044961022799651012),(495,25502367789),(497,1657384043480211504),(499,15053020595190753755202),(506,130857119236286),(507,1121514519011033236),(512,130857119113406),(514,1031443076219117715),(518,574471886228748638149097848967),(521,8302034751047588905101),(555,123709354016925),(576,127008694296791),(599,1697904893912137756),(604,999917878962077846),(607,14497276039),(609,15385071003414905258044),(620,85769088409641),(633,202318260559913),(634,1220729),(651,2150173130585465956269840052797468),(659,9445746394416664912029),(661,123160135065756),(667,136354408792184),(676,986392782737481878),(699,21475205137),(704,1941645),(710,927853683961716870),(711,126038486647613025459937340),(730,123324453603625287427956802),(737,936836693155217543),(739,59379802406953),(752,66527366266921),(755,59379802251293),(773,202317522313257),(774,1116978477548609557),(775,495455338007855121),(776,1657381843852976176),(779,13577299091390624178253),(780,66527433498677),(787,15906472108),(791,990910679572783238),(835,1026906480504545308),(838,436900847075950640),(839,1013430876934627488),(840,421967749342159459622588177011004198264836),(842,1008892084881104917),(843,136904298913976),(867,140753462083774),(873,123709487759495),(875,1927591222076416020),(876,3449113),(878,1823994134176776196),(882,1878051626175340564),(883,51509735027119074660960470826538598421),(885,1445714860993806384),(887,4026966045),(889,1751958533056086060),(890,19948751844240868136501252),(891,3252489),(894,3350793),(898,3318031),(899,3350799),(900,3481873),(901,3547409),(911,3514649),(912,3547417),(918,3514653),(922,25502253115),(923,3350821),(926,3252519),(927,1026874047126208553),(930,2892073),(932,8523395679932774629508),(933,3547433),(935,14942340130748496445506),(936,5839167517),(938,1842030525603495980),(944,3547445),(950,3547447),(951,477437641433456693),(957,3547457),(958,3252549),(961,3252551),(962,3318085),(963,59380137795613),(965,3318087),(966,1878058225996628004),(970,14610298737421724516418),(972,1026874047126478889),(973,468400752277356552),(974,1040389793878024245),(975,517285692059805596275738639152109695909932),(980,6174711861),(981,15054128489496455077954),(992,208915397255197),(1002,3984960646211441074212),(1004,9076870068535266394247),(1005,1121517267924459716),(1009,27984830484),(1013,33249445004553216239992870),(1014,3481959),(1018,53332488454161),(1020,6912720937),(1024,3481969),(1026,434196),(1029,463926290983329828),(1033,1013428677844287638),(1034,1112516666678870180),(1038,66527433293872),(1039,1117012568181407864),(1047,7674638264415596716168),(1049,6778429481),(1052,125908847091925),(1066,46732801343517),(1075,27917778985),(1079,11437458741348236861444),(1084,193520556744781),(1090,66524010659876),(1093,21475328017),(1095,1012738319093439253098075930628),(1100,123710025072775),(1107,986407079945412756),(1110,1121522215592493204),(1122,93997893635188841955999764),(1126,66527433310268),(1140,1468229559991721990),(1151,127008962699430),(1158,25502244917),(1164,4161085457),(1168,188022797295701),(1170,229254953082957),(1171,8120606756),(1172,3416421),(1177,118761685926095),(1178,3383639),(1180,3383607),(1184,3416445),(1185,486442092244631612),(1187,4161142822),(1188,131401304367238),(1193,227055460081726),(1194,3800466180030908203087),(1195,1130524467246309524),(1196,20804255797),(1198,999917878962176150),(1209,262471398990104467996261335084),(1212,32040039506532928642973762),(1218,2941271),(1219,3416405),(1220,8560320698774472671368),(1222,436900847076171858),(1224,3514721),(1225,2892097),(1235,56631359103055),(1237,4501501006575768666150),(1238,169328750534692),(1244,33249445004553216240173104),(1246,262470492037476332793191841836),(1251,968383332164452484),(1253,1013406683718885509),(1257,1026937271394050132),(1259,3416373),(1265,972894631258988691),(1266,270245118056202276),(1270,14021056786419528933453),(1271,21475074065),(1273,208914457518133),(1274,193520556802065),(1275,14647034586384019038212),(1278,3383655),(1279,53332018872340),(1281,1819512527466643500),(1290,169882734526524),(1291,186923084324932),(1294,972894631258988692),(1296,21475328041),(1300,67076719362077),(1301,208915397386300),(1307,1044961022799683748),(1311,3449129),(1312,124830667718256849698144343),(1314,169328817643556),(1317,62871706505693199774892168),(1318,1612345848116297775),(1321,20805312679),(1322,3514711),(1323,391859901523542054),(1324,7248265276),(1325,3579091739247999860806),(1328,20670226485),(1330,279256165802983444),(1333,10920940892388331790341),(1334,4026925076),(1336,20804182054),(1338,4161241138),(1340,67077457485872),(1341,423386199231971366),(1344,208915396993069),(1346,70125593703468927250366550),(1347,193520556818449),(1348,208915397386332),(1352,6510256181),(1353,1787965337157812228),(1354,229253879078941),(1358,18790817809),(1359,118211661054084),(1360,1878068120527716429),(1362,56629009973289),(1363,227055728476219),(1365,208923115077724),(1366,1783483730447679532),(1368,4501491993328126410772),(1370,486439342995562516),(1373,176478864769084),(1374,208913383972924),(1377,3984965147614998298672),(1378,130857387729111),(1380,120960977617053),(1385,74961075454361527884324984),(1386,59379332489245),(1390,47834460635156),(1391,391858252256002086),(1392,195719982784580),(1394,50583239802900),(1395,135255903920318),(1396,3984911097819581169684),(1397,18790817799),(1400,262463237744544753136515039236),(1401,1657384043480219689),(1403,1540401502701559815),(1406,4026925064),(1409,1121531562515169464),(1415,4021795574920528740398),(1417,16712007905),(1419,1715931938147852326),(1421,544988887400505429),(1422,208914457829467),(1423,70126147029229947958919301),(1424,208914457813083),(1426,1035945576267300947),(1431,1013428677844189334),(1432,932341890627543176),(1435,1711427237733433373),(1438,2150175605558518084890695901233196),(1441,176479804366908),(1443,1071978770998018193),(1445,116558702747783),(1448,8120680496),(1449,126454307012669),(1452,1130533264211607716),(1453,9445840973305092604066),(1458,15385071003414905454628),(1459,21475172381),(1462,1657456061760471088),(1464,15053020599039849799746),(1466,14021128834667986427981),(1467,16644513833),(1468,1657384043480358929),(1475,3547144),(1477,55531511586857),(1479,20804255763),(1480,4464580466589988864008),(1482,136354743525417),(1486,33551491928950896100589612),(1488,108211847831768195333365839),(1490,127008492937429),(1492,13208337187768912887849),(1497,175926021685289),(1499,7674638256169058181253),(1500,193520556802125),(1502,32040297760945562395926534),(1503,222108462866476),(1505,227056332455986),(1506,193520556744784),(1507,25502244924),(1510,1126030763626258622),(1512,25502244956),(1514,1117010915222388856),(1515,5704687645),(1516,25502122043),(1517,1333122667058085905),(1521,3547273),(1525,153937332477957),(1526,66527232278596),(1527,544994935452770340),(1528,170431214927919),(1529,2150175606465323098536513796145156),(1530,8120336392),(1531,8121024520),(1536,7305658333200229924999),(1537,8121024532),(1538,8302007723402040770693),(1540,8191340761509778399374),(1542,8296391996328656499407974377340932),(1543,10920940921525859852293),(1544,127008023158934),(1547,53332488618004),(1548,991240),(1549,1603340298196131908),(1551,67707889651730002742575252),(1553,1116968032187777040),(1558,6287809451552621441090624690470916),(1564,753709),(1565,14610298739071461736514),(1568,77380329325404802447556806),(1569,468430991934406694),(1570,1121517267924459668),(1572,468400752277372936),(1573,1657381844255637552),(1574,193520556818517),(1576,193520556818461),(1583,21475344437),(1584,13208337187768711651407),(1587,6510067741),(1593,1044953874564259973),(1594,8120606768),(1595,544992733543374865),(1596,120411020517574),(1597,59379802308637),(1600,8560262141533486194824),(1605,15436906723),(1607,1044953874766020741),(1609,1062977070777933988),(1612,1531279404817883141),(1617,1153045214162182304),(1618,12027628455864977121286),(1621,486445940870971409),(1623,436900847076171836),(1627,1121518367436087494),(1636,1026943868463816800),(1639,136904768757944),(1640,136904567349432),(1646,1603340847884836900),(1648,6510305367),(1650,208928684867629),(1652,8120885315),(1655,15906472125),(1656,66527433310267),(1658,29058572326),(1659,169328817643540),(1662,990910679573217413),(1664,176477455401030),(1668,468400752277372945),(1673,990910679572783237),(1676,8302034753247350333585),(1678,1031443076219551892),(1680,1878054376632254524),(1682,32040076422541273087926338),(1685,208914457788469),(1687,9076770979996205965462),(1690,16711950481),(1697,9076798001593970114695),(1701,15101255815),(1703,1031448024491663508),(1705,8120664112),(1709,75263823593770421912248452),(1712,1697904893777821703),(1713,227055460081702),(1715,1153045213960446097),(1716,188022327394323),(1717,51682885672980),(1720,16711950520),(1727,125908511531156),(1729,188022998655063),(1730,1697904893777846279),(1731,1396277519539568659),(1732,32040076422541273222185026),(1734,56494340003890612084253989675800248324),(1735,20804059155),(1736,126459139006569),(1740,224306815295565),(1742,7969952820925654245509),(1745,1022438075987951764),(1747,252559716987521837668862312452),(1750,262470492037476332790507159556),(1752,15238406781248694181926),(1754,963856087936049173),(1757,12819202210),(1759,59243416400319521383055493),(1760,15503843473),(1763,932333093527847048),(1766,9187478468785342161058),(1770,1459212463857246217),(1771,140752388079727),(1774,9076816019291618295955),(1775,6494042131851214160008),(1776,18790621191),(1779,1585320401457242129),(1780,9150598491986426708088),(1781,116558702215229),(1784,1062977070777655460),(1785,14966947936),(1786,123709488251078),(1787,32039854985043497655443502),(1788,10773132750418941878293),(1789,262470492295739762522475110406),(1791,208914457780309),(1794,544993833457795116),(1795,991279),(1798,8191210140627507470471),(1799,126458804142182),(1800,1842018981268070406),(1801,71334740861516989099909265),(1804,468430991934406697),(1809,21542658055),(1810,1035913683047981077),(1817,262466260059102798556430442500),(1824,127008962683044),(1825,1657381842846064677),(1828,175926021578769),(1830,8560302678877800636552),(1832,1117018059966947369),(1839,207263780380679),(1842,990909030104408212),(1844,7674566190327542120583),(1846,3763487110844574400551),(1848,4026966036),(1852,434205),(1853,1783634381123584046),(1859,9445746394416664928416),(1860,8560262142083845914759),(1862,544996035031523369),(1863,8120664105),(1864,222122824515644),(1867,123625283020393905364451332),(1871,125909182669013),(1872,96724396223269458797633542),(1876,1842008535035191302),(1879,13134568226422339477509),(1880,1044961022799651021),(1881,1860044377377456215),(1882,1035913684323213340),(1886,14698586269),(1889,117658952589458),(1891,136904768757975),(1904,2293765),(1905,57181517570055),(1909,123314344747336098625716290),(1911,999917878962077875)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752871 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66c1ec851b0061 0x4423280831a32 0x20414242398992 0x8ac6a581a906de) (w 0x140435680ae850b 0xf8c3cf864c8647 0x19b40ad43319bfe 0x56e2d385a106f6)) (q (w 0xcbc19183310c26 0x222c15e85770652 0x13e41bd80e48647 0x1194041801f07b6) (w 0x381c19140e58992 0xc5407288310647 0x4b4142885f10c2 0x261c40d877b0456))) (q (q (w 0x205c40088111282 0x3960d580050d12 0x3bbc0f682970485 0xdbc01880d70392) (w 0x4f46a5810f0352 0x13240088543032e 0x306c2428c02862b 0x25044948bd1120a)) (q (w 0x20c21a0c6891022 0xabc44586b70666 0x217430a8bef0e6a 0x3941a0831510be) (w 0x20443bd89410356 0x150c33d86891036 0x2cda072c2f102a2 0xcce33f834502fa)))) (q (q (q (w 0x24406882350609 0x29604185c3014a 0x6c052836f05dd 0x6dc232822b0106) (w 0x19fc115812d0646 0x65c2a588c3051e 0x6ac14a816311e6 0xdbc6df80ac85df)) (q (w 0x1194041801b014a 0x6bc157888b036e 0x2b8466e873506f6 0x65c17788ef0c2a) (w 0x19fc0d582950a96 0x206c3bd88f3051e 0x20444a08929130e 0x58c34188171002))) (q (q (w 0x58c0a880e511e2 0x27d442240e585e2 0x26443678507045e 0x364433f86851032) (w 0x3ad20a8c5dd11f6 0x39417881510306 0x250455e80c482a3 0x91a062c507130e)) (q (w 0xa1475a8513067e 0x1a1440889871282 0x54407282f11b22 0x23c42838b1a82a3) (w 0x54407285dd11f6 0x60c2ee829a8307 0x222a072c0e502a2 0x20f45bc89f50d5a))))) (q (q (q (q (w 0x264440086cf045e 0x206c40c88170ef6 0x1774178867f0d12 0x54607288e111ca) (w 0x155c515869d031d 0x1cd441e8083055e 0x200430a8b7919ba 0x204440b89291282)) (q (w 0xbc40a888e30d06 0x238447285dd11ce 0xb94344415181ca 0x23942ee88e102a2) (w 0x2b9c296415181ca 0x34c0688413053a 0x150c33d8199003e 0xd4c04184650992))) (q (q (w 0x27bc46682a1107a 0xc5442b8deb077a 0x544341881b0ef6 0x39447282f10bba) (w 0x11cc004803c803f 0x24d40928ee10016 0x1c8440789fd0422 0x90a004c6891036)) (q (w 0x191c19486131be2 0x16c400082a106ce 0x1a46c78d6903b6 0x3b8409480ed0016) (w 0x1c843b6877b024a 0x4b440b88011036 0x203c49a89fd04a6 0x22fc11585dd0d12)))) (q (q (q (w 0x22fc00440d18282 0x203c4fe81d90282 0x34447185dd0d12 0x239400f88df05e2) (w 0xd5c702400981ca 0x17741298ea1046e 0x1c8449a89fd01a3 0x1a2440d880f0ef6)) (q (w 0x239c2ee800910ae 0x7c46f88e5117e 0x20c080400981ca 0x3960e683ba803f) (w 0x261c04485e30085 0x206c4088bf50ec2 0x16a407f86190d0a 0x1841bb40438012))) (q (q (w 0x324597832708fa 0x22626484810756 0xdec02441518462 0x4b42d085a30c26) (w 0x20405640498b06 0x794069418380f6 0x2b2069c1950122 0x23fc1dd818f83e6)) (q (w 0x12611180488357 0x26f43be85b505c1 0x112473d8755024a 0x2f1470389ed19ca) (w 0x206c390877b000a 0x2f6440c8991130e 0x1a14408894117a2 0xb5c42d42118a0e)))))) (q (q (q (q (q (w 0x8be02481ab0a26 0x210211bc6791881 0x191c22382bd01a6 0x60c11b86290c8a) (w 0x332430a830905ae 0x2d6c0e2822f11f2 0x8c41d58557020a 0x84434288171002)) (q (w 0x19e4008867f0d9e 0x2902117c0430012 0x140428884ab1a4a 0x203c2c18049126a) (w 0x11ac34285d51992 0x231c47e88ed02c6 0x10c00486790422 0x4746004211845e))) (q (q (w 0x1de1d981f300ee 0xaf42bb8e070661 0x261c40d877b000a 0x250439a88171002) (w 0x5420f9c6811022 0x84400481518022 0x4dc05a80d6845f 0x144c14a819702de)) (q (w 0x105c677804909f2 0x4b42d085a30b02 0x10c00485830446 0x8d44e540498422) (w 0x29406980ad060a 0x152c00d84650106 0x440f98197036e 0x250419988f30086)))) (q (q (q (w 0x18542f186831022 0x8bc33f804911de 0x20f2001c2110006 0x354c44582a1003e) (w 0x6bc3bd8231060e 0xce434289271036 0x7e00180090cfe 0x26b416586150381)) (q (w 0xaa439b87550e6a 0x1dec6a987ab0096 0x20444a0881b0ec2 0xce434288191322) (w 0x1cf46c38a928087 0x19446c282248093 0xaac5158cf513e6 0x250440d87610c2a))) (q (q (w 0xe9c19c86851022 0x1912025c2c9110a 0x185c58e8735167a 0x238c4e986290c2a) (w 0x8c41d581ab046e 0xb5c1828257038a 0x155c4a08801020a 0x381c1728811102e)) (q (w 0x4433f86cf0d0a 0x7c45f88e70012 0xa7a052c00311c2 0x7c41ad80a9046a) (w 0x8143d5416f8c66 0x34c22382b51c0e 0x20c0b7830504ae 0x22fc47380090022))))) (q (q (q (q (w 0x1dec00182e5003e 0x1a1440c89911036 0x14d42998df68357 0x93c70385651aa6) (w 0x6ac41e82bd08aa 0x239c34288191322 0x29446f88e1117e 0x240a880a58006)) (q (w 0x5cc03e80ac8357 0xa5c0f2809105ba 0x6642a5801b060a 0x397c024407d82de) (w 0xb3c0948ee1155a 0x1db43bd85771c0e 0x126342881b0e42 0xd5c0948e5f1d41))) (q (q (w 0x20f403e83450082 0x206c3bd87210092 0x16a4008867f0d0a 0x7c45f88e70012) (w 0xc0d588df014a 0x3a341a980a68007 0x1a2440d876d05fe 0x271c6a1400983c6)) (q (w 0x2a24016401f815a 0xd4c29886c50d3a 0xae433d83650ac2 0x20644c8881b0ef6) (w 0x17a434488111282 0xc33f86cf0a0e 0x7e008801e805b 0x2efc19886ad04f5)))) (q (q (q (w 0x28841b2833d065e 0x261c3bd82b91c0e 0x205c40088111282 0x206c3908beb15d6) (w 0x231c020c5e90d02 0xb6016800311fa 0x19ec5e68a530ba5 0x37d2024c66b0cce)) (q (w 0x178400483990cce 0x73c06d40098a86 0x2961b7837280fb 0xb4004890b0081) (w 0x29e00280030bd2 0xde41618c0503ad 0x300c09480ed00d2 0x77c77785ed01ae))) (q (q (w 0xeac04480c90902 0x206c3908b77014e 0x554008867f0d12 0x13242a180030bd2) (w 0xe646fa402d805a 0x74c03f82f4814f 0x55609e80d681b7 0xb447988c30081)) (q (w 0x1f2016c00302c2 0xc141b780ad013e 0x172c2e78633075e 0x160c2f683210cf2) (w 0x5862858bb88083 0xc3a0b9cdeb1441 0x1cfc36280a50cce 0x2d4463a832906a6))))))) (q (q (q (q (q (q (w 0x155c0b98b77103a 0x694367881b0ef6 0x12942f4867f0572 0xb447080030cf6) (w 0x61c31981f482e7 0x2b1447f85ed0b06 0x2db20c3c67b070e 0x238c02486150572)) (q (w 0xeac04480c90bda 0x17a4008800911ca 0x206c3b681730a86 0xb40d288171002) (w 0x264404e40098006 0x1a1440d88190e42 0x237c00188bf11ce 0x126004802d11c2))) (q (q (w 0x2262a88137041d 0xa2c143860b0385 0xcf439b820514d6 0xd9440e87ab024a) (w 0x1d2c390877b0572 0x200440c89911036 0x3262f48689102e 0x113c5b88bbd1d2d)) (q (w 0x12406441738892 0xc45f88e711c2 0x126016800911be 0xf8c35b82830951) (w 0x1874328869f15e6 0x6ae15c833d07be 0x1c60388a6b024d 0xf46b486110745)))) (q (q (q (w 0xae40f181e115e2 0x6ac5df878b06aa 0x2e4472f86dc807b 0x1db45df803d1b1e) (w 0x24d440b88010356 0x1c44088941101e 0x206c390874b0572 0x1c443785e9034a)) (q (w 0x1db42f482b90356 0x250440d874b0e42 0x200440789351022 0x239c01ec1a5102e) (w 0x237c024855b117e 0xe001802d0012 0x354a004c0050545 0x379a016c2ad067a))) (q (q (w 0x13d40c640498a6a 0xe14262867b047a 0xc17380c101ae 0x1c633f86cf0aae) (w 0xcfc628850f01c5 0x1c2071c8191322 0xc5d28003003a 0x271c4f180b880e3)) (q (w 0xb9c26282c102a6 0x155c03841278022 0xf1c1a3832c80e3 0xf440308081081e) (w 0x13141d58c1107ae 0x1861188011070a 0x35a0c6c1cd0b4d 0x6ae00880b91902))))) (q (q (q (q (w 0x70648785d702cd 0x38606b8c8b01c1 0x219409ac5570269 0x70e283850f11d6) (w 0x1f6c0e3c385038d 0x4427c81d79b9a 0xacc015869083cb 0x2fc4522822906aa)) (q (w 0x1db43b08c5f06ce 0xae16483390ef6 0x3ac447185d71895 0x20f41ed82bd08aa) (w 0x19ac05c8c730712 0x440b2895d0972 0x275c0d180448173 0x222c4f28773035e))) (q (q (w 0x25c1c4883d057a 0x116164833918e6 0x25e564893301ad 0x12d436582bf01ad) (w 0x11404b866708f6 0x201c05c824506a6 0x20445f88e70056 0x155c25f80cd015a)) (q (w 0x88418b867709f2 0xedc0f28507099a 0x1160e181e50a0e 0x23ac05cc0151ca1) (w 0x68e00881d682cb 0x238c0e1c1fb19a1 0x141c0b281a31066 0x252022c4f9008a)))) (q (q (q (w 0x132c36681770a86 0x68c0b2c8e1012b 0x23e20d1c04509f2 0x6aa0ebc8330386) (w 0x2b4639809708f6 0x133425f8083019a 0x1dcc44588410442 0x19dc2ab822913ae)) (q (w 0x13e40eb83030672 0x35a04bc0450346 0xbe20d1c45d08c6 0x25e27c80970996) (w 0x34bc41c838501c1 0x311467e832d0226 0x3c23a87db098e 0x216a070c1650cee))) (q (q (w 0x13e407080950a26 0x23aa04ac097008a 0x65c08d4097803a 0x25448084f9021e) (w 0xe3c0c640e1808a 0x240428980968227 0x2540708865008a 0x25611a8dde808b)) (q (w 0x26e204bc50711c9 0x169c2d186130afa 0x323c1ed8399006a 0x18540b34035871e) (w 0x33dc3b0882d030a 0x26f2070c34301ee 0x285467b411b889e 0x2f5c07088ea82cb)))))) (q (q (q (q (q (w 0xac030890e81c3 0xb9c0a9882d01ae 0x131448486151a56 0x236c4888045002a) (w 0x11b457240618022 0x15842b3844912f2 0x1f5a0a9c0ff10f2 0x236c25281530292)) (q (w 0x52647580451222 0x2404070886500c2 0x18648081490172 0x952040c08105ed) (w 0x4414b40b98022 0x5260088b5a81c3 0x1d220a9c0110609 0x446ad41678022))) (q (q (w 0x6360088dba830b 0x83a018c0110061 0x4402c41ab8022 0x32e00880ca80b3) (w 0x5120ebc011138d 0x4410141458022 0x7ce008821483cb 0x1020bfc01102fd)) (q (w 0x4404440418022 0x22607580d68023 0xc4c01484071c65 0x1cb41b0814b029e) (w 0x1b5c15e82a90ee6 0x30e442a800d152a 0x11443283371222 0x18400e88eb01fe)))) (q (q (q (w 0x242405f83d2801b 0x243c0cf822b074a 0x150c0a88d190472 0x222c4258c2308ca) (w 0x11419c86e50ee6 0x7447580ff0992 0x132006c00d00c2 0x7447580ff008a)) (q (w 0x2382006c00d00c2 0x20c72640298f52 0x32dc0e3849a80c3 0x612093c127078a) (w 0x158c2d38531039a 0xd9c69586410c26 0x1d843b987cd105a 0x3b419c82290dca))) (q (q (w 0x52e1108d7f0716 0x11d417384cd024d 0x158c08b8902824f 0x2dc430a8b0f0c76) (w 0xd9c3aa8d2b0c7e 0x1a7c3508357105a 0x1f343f486090c9e 0x59453287610ee6)) (q (w 0x1416482290dca 0x2fc42f41179872 0x3b407b83f710ba 0xce4007814b022e) (w 0x1bbc42d40bf824e 0x3b1c0938339017e 0x44c47140bf8442 0x34ac05686130c2a))))) (q (q (q (q (w 0x155c41684bf019a 0x2a4447288e70056 0x13341108677001e 0x3b1c01480bf000a) (w 0x3402280bf0442 0x31141e2885c8053 0x20cc02e80ed01ee 0x238a02ec2e70672)) (q (w 0x129402e88330f32 0x87447c405d8386 0x7ec668869711f6 0x114014805d001e) (w 0x2a44472400d801a 0x11601781fc8053 0x4144de82570291 0x19e42ad85310a6a))) (q (q (w 0x11841c28e1280bb 0x37040ca881f0636 0x142c02e81a11096 0x23dc48888db09f2) (w 0xce42ad86cf001a 0x113c02e40bf9d7a 0x185405f8caf1286 0xd5c07680151212)) (q (w 0xb3c6708e7111d6 0xce45488245011e 0x156c48888db0d9e 0x2e1a00ac00d11ee) (w 0x30343d540bf8dea 0x1fc407d80f10382 0x39c447587bb0fae 0x243c19c8a910056)))) (q (q (q (w 0x23dc48888db002a 0x64c0924015801a 0x3af402984568227 0x54480808f022f) (w 0x15cc01c8de8811f 0x1bac1b340398332 0xe62a58038824f 0xe6c49a8d891241)) (q (w 0xce4530822d0eae 0x244446d890f0293 0x23dc3d485010a22 0x23dc488879d001a) (w 0x23c4758015001a 0x23e1fa85ca802b 0x25220a5c50b0299 0x2c42e585cf075e))) (q (q (w 0x19e42f68583016a 0x143c1758a5a8163 0x2efc3508a28829f 0x25ca0b2c74f137a) (w 0x11ac1ab8355059a 0x64e1268098830b 0x2c3c44786510d61 0x1f5c41683570f56)) (q (w 0xb3c07d80f10f76 0x44c015824519c2 0x214c089c9a70672 0x54007885f10c2) (w 0x66673c800d10b2 0x6660cc8e7910b5 0x6620d0c2210649 0x70600a82211626)))))))) (q (q (q (q (q (q (q (w 0x3dc1de87e30ee5 0x6820e1c1c10572 0x4bc34341a189a2 0x540cc81c30382) (w 0x9cc33583d48333 0x706269838b07b6 0xf120e1cd1303a9 0x7041eb83b50752)) (q (w 0x3c1c584050306 0x3a220e0c4d30442 0x71e05580d708b6 0x39c47488e231d51) (w 0x29345f941cd8672 0x1cd469581bd15c2 0x6ec3f287f1105a 0x15fc2eb86151016))) (q (q (w 0x23cc47888ef0056 0xce400a800f001a 0x7341f3402b800a 0x287406b84230e9e) (w 0x39c467080ed1d7a 0xce411380051216 0x3ec07880be839b 0xfc41681eb057a)) (q (w 0x243448289ab14f2 0xce430186090c0a 0xac0e68113000a 0x3426981c1000a) (w 0x120c0cc8015001e 0x2b404181c68057 0x30b41c6884101aa 0x1d94073888b12b2)))) (q (q (q (w 0x28742c780d70ee6 0x6ec0de80d91d7a 0x23e416485d71016 0x88426981c11916) (w 0x23ec46388fd11da 0x3c00683390056 0x132015c0150332 0x13e429288ad01da)) (q (w 0x134c41988ef0386 0xfe0cc8015001a 0x264448680050139 0x1dd43bc89410db2) (w 0xfc19c8a210ee6 0x364456403f8056 0x20cc47c81c30a4a 0xfc00688ed09a6))) (q (q (w 0xae00a81990056 0x55a01fc0150342 0x57442183850272 0x359c029889901da) (w 0x5dc036804f0032 0xfc0e188330d9a 0x148400a84d10c5e 0x23ea015c1990056)) (q (w 0x22fc08940298052 0x2dc007802911ce 0x54548802b001a 0x14042888148807f) (w 0x231c47e88e10f52 0x3405b8029007e 0x360158015001e 0x143ab8bc30291))))) (q (q (q (q (w 0x144423582c914c2 0x52014c7a90a02 0x360068199006e 0x1440d18e870499) (w 0xa43b740158336 0xb2453087571786 0x35a014ca9108d6 0x1c4478402b9946)) (q (w 0xfe03888ec806f 0x23ca026c2c90dcd 0x1c4477404f80e2 0x2d4318840080a3) (w 0xce2308032813b 0x1419a832b0099 0x13205bc2c917e2 0xd84522825906aa))) (q (q (w 0x1dec09280b71aa6 0x2fc400287610e42 0x1a1440d876d0592 0x8d441740b7801a) (w 0x2b403c8092817f 0x1c442c4093976e 0xa845f1810081ab 0xc1c6a981af1036)) (q (w 0x3433f89270d0a 0x3401b82310672 0x2434002804281b3 0x3434288111282) (w 0x27475e80d68087 0x10e02180d881cf 0x2da06cc22b1925 0x1a144088941121a)))) (q (q (q (w 0x3baa021c00d0086 0xc9c0b340b78a16 0x12041d584c90532 0x8fc04440fb803a) (w 0x133c0b5868f12ae 0x3582044c1970a42 0x12c6d38a810ca2 0xb244088941121a)) (q (w 0x12e1ab800d19d2 0x390c171862b0395 0x177415b804d00c6 0x941d880f10096) (w 0x8a41aa835714e2 0x26c67489590052 0x1db419c82c9124e 0x24d440d87610e42))) (q (q (w 0x243440b8801101e 0x3434288111282 0x22446f40258086 0x3b411880fb1b6a) (w 0x217c04488e48053 0x3fc01280ed0052 0x176413b402981ee 0x353c251805106f6)) (q (w 0x3540018521099e 0x9419c800d0052 0x3401f80f701da 0x9640280250086) (w 0x9400683391d1d 0x960198092801b 0x371a014c66101d5 0x1ec1eb404382b2)))))) (q (q (q (q (q (w 0x8c262822b075a 0x57a025c00d0716 0xf5a026c00d0142 0x8c1d685f700aa) (w 0x3433b84c70716 0xe2c40a82da8047 0x3410b80a1025a 0x18e15d8d0880ab)) (q (w 0x1682049c1db0311 0x14c02c409b85a6 0xe2c1158e9f099e 0x2540a940eb801a) (w 0x40c0ca807d0106 0x38c5bc80d5107e 0x160430988171002 0x28dc336804b01b2))) (q (q (w 0x1774006812d0456 0xfc115804b150a 0x1a1409680050b0e 0x814748404b801a) (w 0x2f0c16687ab0e9e 0x2bdc00582d108e6 0x381c0b08c191dc2 0x1dec00280e3024a)) (q (w 0x264440d87210eda 0x203c49a8d831032 0x189a078c00d0d0a 0x40c03e8da30a4a) (w 0x3c203ec00d0cda 0x216a07bc04b0906 0x28dc47d807d01a2 0xe2c11580d91c82)))) (q (q (q (w 0x3447e812d000a 0x203c49a89fd0096 0x1a1440d877b0e42 0x3400b80eb01ee) (w 0x18cc2f687d88097 0x7440748153006e 0x94408a8319035e 0x3541948103014a)) (q (w 0xef43a585e9103a 0xae40d2881b0ef6 0x40c044407d801a 0x36600680d5007e) (w 0x1f60258b7700f9 0x363c6b482cd1949 0x143c18a9308e6 0x3a42798aac81d3))) (q (q (w 0xb3c7708aeb005a 0x206c390876d1c0e 0x205c400880f126a 0x5c025807d0d0a) (w 0x8e0118017801a 0x20542d0839119dd 0x85c026821f0cbe 0x3400b812d0142)) (q (w 0x169c30985e6805b 0x40c13384f910b2 0xf543358d1d04e6 0xe2c2fb81e500b2) (w 0x8c016800d002e 0xb667785a08047 0x8e00b84d30045 0x14a025c055002d))))) (q (q (q (q (w 0xe2c2fb80591d3e 0x23ec02ac00d002e 0x3b427c8c1680fb 0xf543358d1d04e6) (w 0xe2c2fb8059088e 0x2ba074c00d002e 0x1fec5108561067a 0x78c6b187710f96)) (q (w 0x1fe41ab8b0f0572 0x81409340af934e 0x2dc2075c55d016e 0x3ac2e38ac3040a) (w 0x103207bcb0f015e 0x40c056852b0732 0x347417482731c32 0xd241ea866b0bbe))) (q (q (w 0xe2c2fb805900aa 0x36c202ac00d002e 0x15401140599272 0x8e00b84d30096) (w 0x3c01180e900f9 0x5e00b84d3002e 0x61c1d58c79000d 0x63a003c90f03be)) (q (w 0x77404d402381ca 0x34096810104d6 0x1564a0803a8097 0x56a03ec0170005) (w 0x344c389411556 0x2f6467282068137 0x1c844a08aeb0012 0x3963eb87cd0ef6)))) (q (q (q (w 0x3a600b850711d5 0x23da07dc4a504e1 0x5c47580fb0496 0x90a07dc0e91222) (w 0x19bc3358989005a 0xb5c00f818303ae 0x8ac096867b0aae 0x1daa00fc00d0102)) (q (w 0xd4c02382fb00ca 0x19a404f86c5015a 0xb60068663058e 0xca41b3822704e9) (w 0x14c429a802d0486 0x263411d82cf19c2 0x30e400f88f708d6 0x3b407986cf0102))) (q (q (w 0x23ac2ad80e901f6 0x140968911002e 0x168a00fc00d00fa 0x4b4336866f04fa) (w 0x19c2016c00d0456 0x1960068321153e 0x1834074c50904d9 0x23ac00f80fb90ca)) (q (w 0xc7a00fc07d002e 0x170c04881530526 0x212c56981950156 0x27d4052830b088e) (w 0x3945bb86cf178a 0x141c00f89110ab6 0x3403e801711d6 0x112402a8978814b))))))) (q (q (q (q (q (q (w 0x21e434687730476 0x39461c8a21178a 0x141c05283290572 0x244400b88eb000a) (w 0x130200fc07d003e 0x3ea02ac4bb077e 0x1f400b88eb003e 0xf241b781fe803f)) (q (w 0x296006812d00f6 0x12c0c4828d02a5 0x3409680a50202 0xf240ee834e8097) (w 0xb540ff82890b42 0x34096821304a2 0xe3c03f8b1e814b 0x12fc056836f03a6))) (q (q (w 0x342fb84cd05ae 0x18a40bf83f481f7 0x25743c387eb10ae 0x169c335857d0c26) (w 0x2b40e9838f0642 0x177c2ab84bf019a 0x19fc00b83b703c6 0xae426686770bee)) (q (w 0x3fe0068cd10142 0x44e4fa874517b5 0x41a06dc00d01b5 0xc842d3866d0c26) (w 0xdbc05681d3071e 0x3428384bf05ae 0x1fc56a8830820f 0xe3c01a83db0c72)))) (q (q (q (w 0x14c425f80cd015a 0x3945e28c4d088e 0x141c089810709b2 0x19dc2fb81e30bbe) (w 0x334405082b9099a 0x3a201ac00d01fe 0x211407d885f1c4a 0xa0404b80e513ea)) (q (w 0x334405080ff006a 0x3433f800f002e 0x20f404181f8806b 0x37ac05287f51696) (w 0x19cc581804b062e 0x4b42fb800f002e 0x1fe006801f0142 0x1c640f383290189))) (q (q (w 0x1a40c1812b013e 0x2940768b4b03f2 0x1fc3398b030096 0x3c00b812d0142) (w 0x1fe006801f0bee 0xd5c1aa8ce101ed 0x239c46f89a70ff2 0x177c15c8035002e)) (q (w 0x17e03c805e814b 0x4fc3028b1717a1 0x54a03cc50703c6 0x2441d48b470526) (w 0x17c0558e6901ae 0x2ae00681950036 0x2ac1b780db0159 0x340ca801b004a))))) (q (q (q (q (w 0x216407c80e8818b 0x14c44bc84d7018a 0x313443c84470892 0x23cc41f80e5178a) (w 0x294283811300f2 0xd403f81e30bbe 0x13203fc005003e 0x342fb80a10096)) (q (w 0x2f143d781428097 0x217c02580e5034e 0x1d4416786730a6a 0x2c9404b8ce1131a) (w 0x1fc14088e511e2 0x1400b8587006a 0x7e00f867f001e 0x73a01ac0330189))) (q (q (w 0x34120407f801a 0x3160068242814b 0x99206dc00d04a1 0x3408140e9801a) (w 0x3fe006810881ef 0x27a081c00d0221 0x340df409f801a 0x4260068288820f)) (q (w 0x382088c00d03a5 0x3416b40e1801a 0x2e006800a8227 0xbb208ac00d0e7d) (w 0x34179412b801a 0x50e00681528273 0xc820a4c00d0615 0x3410d4153801a)))) (q (q (q (w 0x56600681aa82af 0xdba00dc00d0035 0x34085415b801a 0x576006825c8217) (w 0x6a2065c00d0195 0x34050415f801a 0x4b6006812c8143 0x7220a2c00d0289)) (q (w 0x340e24167801a 0x4ce006813282d7 0x37e20bfc00d0549 0x340f94187801a) (w 0x32600680c8831f 0x102008c00d0021 0x36646c6400d801a 0x3f40798e111242))) (q (q (w 0xe6c1cf898714aa 0x295c3b2876b118a 0x2b92020c1e305fe 0x6660f481ad12e6) (w 0x140401d83290135 0xdb4015403b9282 0x2fac6c6402b832e 0x6860d888f68137)) (q (w 0x24020d1c00311d5 0x42c04041a7807e 0x1bc090408182be 0xf7c50181ad0dba) (w 0x1b6417d8b8f0ca6 0x7a40f589391282 0x251c3b887730eea 0x1be16782bd06ca)))))) (q (q (q (q (q (w 0xb4333866b00c9 0x8ac26486d31026 0x1f02016c5430cf6 0x29d43b986531282) (w 0x183a032c33f06c2 0x212c22386130c52 0x1841ed85a707ea 0x2f540c1838f02a6)) (q (w 0xcfc0328353019a 0x68c096808110ca 0x150c33d822b0992 0x69c03e802d002e) (w 0xc47b402d803e 0xb600b802d00c3 0x50c0c682911811 0x6c069803515a6))) (q (q (w 0x6dc232819b0a96 0x2444002806f1846 0xc4808751068a 0x129400b801f0346) (w 0x8c0004065805a 0x1a8c09d826f0306 0xe1c18080d70c4e 0x2d42d185a1033e)) (q (w 0x6115812d0b06 0x6b40cc839b15b9 0x11341f3402388d6 0x49c28885011c22) (w 0xcf430e8c3914da 0x5e45724081857a 0x2efc011834b1886 0xd5c2358ee30102)))) (q (q (q (w 0x34042bb408186aa 0x8e23580230b5a 0x1444280839b1b11 0x11ac5728add1ad6) (w 0x16ec2bb8b9c8217 0x1dec55087ed0076 0x1ecc3db86530cae 0x142558adf0f76)) (q (w 0x30ec61c403b88d6 0xe7c1a58a931406 0x3f4079803b0736 0x1404080230216) (w 0x8e1aa8357003e 0x2b4c60482910285 0x119400d803501a6 0x65c0118c23036e))) (q (q (w 0x243c03283530a96 0x8ac3a883450002 0x129400189011222 0x68c096801f005a) (w 0x9e40d14001802e 0x23b2016c0170047 0x134266804b010e 0x7c00b88e10ce6)) (q (w 0x85c0508ccf0002 0xc48040018002 0x43c0c781548077 0x132406680ad032e) (w 0x12e6a5867b0a86 0x2d6433580a70219 0x2d9c30987710b4a 0xe3c025886515aa))))) (q (q (q (q (w 0x3345bb80ad0222 0x132400385df1a96 0x68c03e867b0a86 0x5c00f803b0002) (w 0x1e94168809a800f 0x13653d83f90e2e 0xd435180290411 0xd4c0408197036e)) (q (w 0x161c3a88041068a 0x68c47b8911000a 0xc48785df0a96 0x400b801f0076) (w 0x16c08f4029800e 0xd400d8c090a92 0x6440c08ec2806b 0x65c2a580350162))) (q (q (w 0x26407688c480b7 0xd4c0c682ff00fe 0x2d40ed824d00b6 0x142c385ed001a) (w 0xc47b81a31222 0x65c0148583000e 0xb400b801f0076 0x2102003c0170006)) (q (w 0x78c07d800d9a12 0x1c00788fb0bbe 0xa600f80010572 0xcfc289877b01e9) (w 0xa442d869516ce 0x400f801711c2 0x132014c007028e 0xd42988df31ac6)))) (q (q (q (w 0x1044208353032a 0xae43a88d0910b6 0x177c70c8ee30736 0x23ec476846b03c6) (w 0x5c2c388e111fa 0x1c007801f000a 0x1c09780010052 0x1e293802a8003)) (q (w 0x5e07f81030159 0x2f405d806b0145 0x2b40b380da803f 0x1334099402982b6) (w 0x56c062402b8cee 0xb625c8eef023a 0x219201ac2350465 0xca419f80a501ee))) (q (q (w 0x1bcc39881068077 0x3022026c02f0083 0x16e09b853f1c1a 0x34447c811710b9) (w 0x1c8449a89fd01e2 0x1a1440d880f0ef6 0x242402880030906 0x1960008005120a)) (q (w 0x1ae06982350285 0x7f203ec35519e1 0x58458e8129004e 0x13c241861517da) (w 0x206c39088111282 0x15fc40789fd1742 0x176434188191322 0x141c1318124804f))))))))) (q (q (q (q (q (q (q (w 0x261c40d87210ef6 0x203c4fe88111282 0x68a03fc5d90d06 0x194002807f004e) (w 0x128c1bd8ae0804f 0x1fe267852101ee 0x574201802f0701 0x1e1430a8ae119ba)) (q (w 0xd841b180cf177e 0x1fc06a817d077a 0x13c2bf8483003a 0x2044494881b0ef6) (w 0x19400185d90d06 0x4aa013c027007e 0x27c6ee407f878a 0x5c056849d183e))) (q (q (w 0x11d4173807f097e 0x19ec00e84c50272 0xd541b0401d91ee 0x162c590407f865e) (w 0x25044c38979142e 0xd5c7244087924a 0x2f1422580868133 0x378439087d70ac2)) (q (w 0x141c4c38c9904f6 0x15dc03f80991406 0x1c646f08008810f 0x1fc04c8a03010e) (w 0x1ac56940098aee 0x308c019811300d7 0x1b3c65580c11096 0x156c28385d70c2a)))) (q (q (q (w 0x9c00e81a311ee 0x42d48c8b00ca 0x7b4070802c810f 0x4f401880d702ce) (w 0x150c0cb810f02be 0x23dc04381a70992 0x740d18279004e 0x401385a91916)) (q (w 0x26f41028c76803b 0x922013c4fd016e 0x93c013856119ca 0x15fc03e83111742) (w 0x20444a0881b0ef6 0x20644c8880f13fa 0x39ea013c5d90d06 0x1d437e86f7016e))) (q (q (w 0xb442398bc3004e 0xc445fb8ee10016 0x58c2bf8ba1024a 0x250440d87210ef6) (w 0x264440789fd1022 0x176477186831032 0x1a7c5ba8516804f 0xcf41ef8e430d6e)) (q (w 0xb630a87350082 0xbc016808911f9 0x2fb466e81d9149a 0x2504494857f0c2a) (w 0x200440789fd1022 0x58c34180f7102e 0x140a080270bb2 0x1a0c07180268083))))) (q (q (q (q (w 0x33c0ce40278bb2 0x4945e3836300fa 0x1dec2bf833f077a 0x2504494881b0e42) (w 0x1f62ec86831022 0x764526802f0059 0x15fc30a8bed19ba 0x1f443085d902c6)) (q (w 0x147718041004e 0x27f440889411252 0x1a0c40b8801101e 0x17640b181a30bb2) (w 0x53a013c01d00ca 0x3482016c5350736 0x12ac3d9894105b2 0x11ac2bf839f03ee))) (q (q (w 0x3dc00c40418a0e 0x3184281804480fb 0x27f43c684c308a6 0x1dc43b9812718f6) (w 0xcfc2bf888b057a 0xe2043c6150bae 0x1ec043884b08ca 0x2d9201cc019002e)) (q (w 0x11443e68c17030e 0x2dc398861f049e 0xcf41028171137a 0x112c4aa408786ae) (w 0x375426140898a6a 0xac43be877315fa 0x26f43ca86210aee 0x21e1ab80870296)))) (q (q (q (w 0x61c00f84070b2d 0x1f3460b870b1252 0x187c12784510fae 0x26f405b87050e62) (w 0xd741028bbf02e2 0x165a04dc357067a 0x37542ae801f04c2 0x2bf475989290e12)) (q (w 0x1df43b887730eee 0x1c1c31085770562 0x142c05b89bd0f2a 0x22415383570afe) (w 0x188455d8576803f 0x26c00f814d137a 0xa9c1ab8089010e 0x2fc0a1401f8afe))) (q (q (w 0x308c0ca803301a6 0xb3c75e801f1096 0x1403e890119c2 0x74013891100ca) (w 0x30e40b2407d8906 0x33846338357044e 0xb619f850f005a 0xb448084cf0071)) (q (w 0x14241807d10ca 0x74013891100ca 0x1040a68dac8073 0x33842bf82a70136) (w 0x27fc07980fd059e 0x11ac283898d0a6a 0x6c019806a8083 0x212c61181950022)))))) (q (q (q (q (q (w 0x263407685310082 0x2444002850713fe 0x68c3a8886508d6 0x9c032801d0072) (w 0x1be040806e8083 0x308c232801b00d5 0x1ae0cb854b1096 0x10448085d700de)) (q (w 0xe40d1875110ca 0x9c4888065000a 0x37c056401d803a 0x229c50e81b50306) (w 0x8c4013c0f70186 0x10606981428073 0x196041803302de 0x20fc2f1861516f1))) (q (q (w 0xc06a8ebd00ca 0x1a1440b880100e2 0x1a14071800100a2 0xe2038c01d006e) (w 0x1342614039899e 0xcfc12d82a90f1a 0x24a41de807f0c2a 0x206c408877b1282)) (q (w 0xe406a85e30d06 0xc0028071007e 0x14400e8037009e 0xb3473640378002) (w 0x2c2398d691b1e 0x4a477084af1cbe 0x206c390876d024a 0x9a005c80f126a)))) (q (q (q (w 0x140054027899e 0x2e00186850906 0x369c17e8659018d 0x381c77080ef1cbe) (w 0x1400581250252 0x24d440d87210eda 0xdc00e8685101e 0x2c09a88f68017)) (q (w 0x21e449287cc806f 0x18540048caa8073 0x56c00840098a0e 0x22026c06500ee) (w 0x13442589f51326 0x242448880050a0e 0x741db88f7121e 0x2600080370016))) (q (q (w 0x243c0048151034d 0x2600588f7003a 0x242ab8ba50045 0x74005890f11ee) (w 0x2a1c52087ca8013 0xfe41c2805d1b46 0xd5c04e80e7078a 0xb3c67082a706a6)) (q (w 0x156c33c89110d9e 0x3af4032884b01ee 0x243c11880050012 0x17201bc01d0016) (w 0x319c1138caf06ae 0x1b3c167833f0a1e 0x219412f855b1222 0x2400e890f006e))))) (q (q (q (q (w 0x86201bc00b000a 0x30e402e82750476 0x263429a86cf0072 0x11ac28382cf19c2) (w 0x142ad8037076e 0x7448789091222 0xde000800b0012 0xaf430a833f0639)) (q (w 0x18a422384651096 0xebc03d811907b2 0x642678865002e 0x243c4848231004e) (w 0x2c01b8901003a 0xb3419d40178002 0x254c1d08941124a 0x1dc43b98e23126a))) (q (q (w 0x64a013c46b06ca 0x1360cb814301c2 0x19e431981f1011d 0x11c3c588e8809f) (w 0x56c5df8d6b15ba 0x50c026825701da 0x9c1a9809d009e 0x2444118806b057a)) (q (w 0x18543a88865121e 0x2400e8017076e 0xdc480854b1212 0xb6a004c0010016) (w 0x7bc01a400b8ce6 0x5ac0b380b9015a 0x2e200bc109013e 0x62408081ef04d6)))) (q (q (q (w 0x42400b80db03f2 0x5e050800f02ae 0x2e00480a10015 0x13e401980bf0195) (w 0x20c11080170022 0x5840224017832a 0x24a43eb8ae10b26 0x3b409287190e42)) (q (w 0x7c42b883d002e 0x82c4d382cf005a 0x35c401588e111be 0x238c2bf85d70c2a) (w 0x3c00588e511ce 0x400480a1000a 0x7601580088017 0xd2c0a480470051))) (q (q (w 0xa9c3fa8bbf0652 0x30e400480a1000a 0x2c283846b15ca 0x2540198040803f) (w 0x60c03381950022 0x3b400f808d1086 0x2414477846b15ca 0x40a0800b0a0e)) (q (w 0x5c0768270803f 0x32ac0048005107e 0x7400f86150bae 0x37ea014c00b0a0e) (w 0x3b8c572802d934e 0x175c014846b0416 0xe430a8507000a 0xa6005801d003e))))))) (q (q (q (q (q (q (w 0x9d43a78bbf004d 0x26341058535059e 0x3c0148b250342 0x120c00280090cfe) (w 0xe430a85071872 0xa6005801d003e 0x2ac416380ed02ad 0x2f4423588211786)) (q (w 0x185430488f30502 0x7400f8029006b 0x141c00480a10cfe 0x1d44477401d8016) (w 0x24005885d0056 0x3e406e401f8002 0xb2014c85902fa 0x2b9442f85d71dc6))) (q (q (w 0xa423587510416 0x185401c802b006a 0x19fc007801d003e 0x141c00280090142) (w 0x333c47c401d8016 0x24a4757401f8002 0x248409187b300ea 0x140461d8d890dee)) (q (w 0x261416640298a22 0x6bc049402d83b2 0xa455a82c515d2 0x20c00b80ed005a) (w 0x3b8c037885b1082 0x23b42eb846b0ea2 0x185466788fb11fa 0x3c0158221003e)))) (q (q (q (w 0x7400580050142 0x11466e40098012 0x2e30a8ae103b2 0x26f200bc0630011) (w 0x93c04c85770092 0x1c7c3bc8ce1059e 0x2b200ec7210fae 0x18ba00fc0250156)) (q (w 0x6c1d4805f0086 0x15640ca8b4702b2 0x3dc4538a1d01ae 0x140648114804b) (w 0x1a2440b880109e6 0xa600480010bd2 0x14014803d007d 0x1a2440b880109e6))) (q (q (w 0x47a014c0090bd2 0x62c598801b0156 0x287401980d70ab2 0xae07b8011032a) (w 0xd4c2988dd70fd5 0x78c55280af0afe 0x185408a82cf0572 0x1b02016c0010012)) (q (w 0x35c0828631028a 0x219a01ac6790a6e 0x19bc0d7803b0f1a 0xe142928e6502fe) (w 0x3af4016890f006a 0x18543c3886501ee 0x144848b770d9e 0x2408a8ce10052))))) (q (q (q (q (w 0x46c561402d8002 0x211c01ac0eb1716 0x2458782b91086 0x129401540378002) (w 0xae4552835309a6 0xae0048001022a 0xac26c803510b9 0x1a45878787006e)) (q (w 0x2bc6848c4906ae 0xae40f189a7154a 0x45467082cf000a 0x2a72015c0010012) (w 0x40048115003a 0x10f46ce801e803b 0x65401280330036 0x383c06b801d108a))) (q (q (w 0x217c07b88a7143a 0xa0448186150f0e 0xb400784d30056 0x400480050052) (w 0x177c0078902803b 0x40048b950bca 0x3200ec01d003f 0x1fac42d8629004a)) (q (w 0x23ec2bf81e30262 0x240430a800f09a6 0x7c002801d11f2 0x400480290572) (w 0x5840058172801b 0x26446078aeb1896 0x24a451f86d91002 0x1ddc3bc893513fa)))) (q (q (q (w 0x7c3b887730eea 0x2430a81150416 0x156c06c400b8002 0x20045b384f3007a) (w 0x69440d88170ef6 0x7600480050ab6 0x200401783e303f9 0x1dcc3bb84c30f1a)) (q (w 0x179c5b385030a2a 0x185407b8865067e 0x7448889090032 0x2400682b9003e) (w 0x34d441840198002 0x3c42f805700e6 0x34d4421401d8012 0x6cc10040258002))) (q (q (w 0x1e3430583e314b2 0x1cc01286150262 0x1b6440082cf0242 0x2d9c3b987750eee) (w 0x3b407b801d067e 0x7c00280190026 0x4004800d0572 0x3ac5b88ac2801b)) (q (w 0xd4405789a7040a 0x28841868115003e 0x400482b906ca 0x45430a800b0416) (w 0xc1db82b911c2 0x3445f88e311ce 0x215a005c0010012 0x5dc0298131000e)))))) (q (q (q (q (q (w 0x22fc00584d50d9a 0x68c00183b711c6 0x2e0008009001a 0x240008115034d) (w 0x4e241800a801b 0x371c1be84150b19 0x2b40b480cb04d2 0x3a40ad8ad300be)) (q (w 0x9fc0a180910b86 0x171c0ca8329040a 0x212c2238b710046 0x1854655820b1586) (w 0x236c488801f0572 0x240400685071212 0x2c00980090006 0xc40b6400d8002))) (q (q (w 0x12c0cb815f00a6 0x21940878d4b019a 0x242430a8b7715aa 0x3426485430cf6) (w 0x4c004800b0006 0x27dc5d440198002 0x1d0c3f48d8f041a 0x6e40598aad0eca)) (q (w 0x18b431587d50366 0x18542bf81e30fd6 0x760058009003e 0x7439a8aa71041) (w 0x185415c846b0afe 0x1e3200ec00b0012 0x1dc43b9893905be 0x8e004801f1766)))) (q (q (q (w 0x6e45df818504f5 0xcf40f087af0f76 0x24646848b870f36 0x2400580730116) (w 0x2a452580d6804b 0x65c001804d0022 0x2440c640118026 0x56c0558e6900b6)) (q (w 0x370402f8ad30022 0x940db84650036 0x1d441a2854b032e 0x7c15c801d121e) (w 0x18448488db1222 0x2400580130006 0x2d0c51040038002 0x6400140118012))) (q (q (w 0x19a40624003801a 0x171c1a983290d96 0x12fc0ad80090ff2 0x242528114801b) (w 0xd5401140198002 0x18b40068973065e 0x6bc0d986290c56 0x4c43ea87eb10b6)) (q (w 0x33405680210c2a 0xae42bf81e3097e 0x23e447e88fb003e 0x133433b800f0032) (w 0x155c00080090016 0x2c5a006c0050006 0x240c42e87c103c6 0x66000800b0012))))) (q (q (q (q (w 0x78c02c87fb0c15 0x2d4c008401b8012 0x1b1c31480190036 0x199c34e805502f6) (w 0x3c0368175010a 0x132c36686770cfe 0x3476385d50a86 0x3600080130006)) (q (w 0x23e4477813f1205 0xc006800f120a 0x46000800b0012 0x2c00480790229) (w 0x1400840198002 0x176c00280188023 0x7447640198012 0x14006801911fa))) (q (q (w 0xd5c10240198022 0x39401385c70f56 0x68404b82b90c2a 0x4400c88fb0502) (w 0x3433f800f000a 0x4c00580090006 0x2b5400388588023 0x13540bb80530c2a)) (q (w 0xc00688ef0d9a 0x400580090022 0x5400b8842800f 0x135419281770baa) (w 0x1b340f1875110ba 0x44001800f1206 0x240058001000e 0x7430287ea8003)))) (q (q (w 0x176c0f18005000e 0x430a82b90afe 0x94422400d8012 0x5dc00a85d50572) (w 0x1d4442f84d5064a 0x400682810d9a 0xc33f800f000a 0x2c00480070022)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  intro h11 h12 h16 h27 h28 h32 h44 h56 h58 h59 h62 h64 h79 h91 h100 h120 h122 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752871 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R u1 Z3 1),(R u1 Z3 1)⟩,Z995,(R u37 Z1909 37),Z2700⟩,⟨⟨(R u100 Z183 100),Z4001,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1130 21),Z2112,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z478,Z4138,Z478,Z478⟩,(R (R u27 (R Z1367 u11 11) 27) u59 59),(R u62 Z2335 62),Z3378⟩,⟨(R u79 Z767 79),(R Z1734 u36 36),Z2511,Z3633⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,Z1029,Z1957,(R u62 Z2771 62)⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z4026,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,Z1182,(R Z2168 u122 122),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),(R u85 Z1487 85),Z2368,Z3439⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1787 u36 36),(R Z2589 u122 122),Z3694⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3909,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1998 101),(R u56 Z2875 56)⟩,⟨⟨Z392,Z4082,Z392,Z392⟩,Z1220,Z2222,(R u127 Z3258 127)⟩,⟨Z671,(R u62 Z1518 62),Z2413,Z3508⟩,⟨Z906,(R u100 Z1853 100),Z2633,Z3752⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3955,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1082 21),(R u100 Z2050 100),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z441 65),Z4115,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2290 37),Z3327⟩,⟨Z714,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3570⟩,⟨(R u27 Z944 27),(R u37 Z1875 37),Z2656,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1011 u28 28),(R u37 Z1913 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z270 u5 5),Z4005,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1143 21),(R (R Z2140 u44 44) u58 58),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z495,Z4145,Z495,Z495⟩,(R (R (R Z1445 u76 76) u91 91) u96 96),Z2342,Z3395⟩,⟨(R u79 Z771 79),(R u100 Z1751 100),Z2547,Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1035,(R u37 Z1961 37),Z2806⟩,⟨⟨(R u79 Z334 79),Z4031,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u56 (R u32 Z1191 32) 56),(R (R (R Z2193 u11 11) u44 44) u59 59),(R u62 Z3167 62)⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),Z1500,(R Z2378 u126 126),Z3452⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1798 100),Z2594,Z3710⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3913,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1064 85),(R u56 Z2019 56),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z400,Z4086,Z400,Z400⟩,(R u57 (R u27 Z1239 27) 57),(R u100 Z2254 100),(R u127 Z3262 127)⟩,⟨Z691,Z1543,(R u79 Z2417 79),Z3514⟩,⟨Z923,(R u100 Z1859 100),Z2641,Z3757⟩⟩,⟨⟨⟨Z141,Z3982,Z141,Z141⟩,(R u85 Z1103 85),Z2064,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z450 65),Z4119,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1317,(R u101 Z2307 101),Z3337⟩,⟨Z718,Z1659,Z2463,Z3577⟩,⟨(R u27 Z954 27),(R u101 Z1889 101),(R u56 Z2665 56),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1016,(R u101 Z1934 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z287,Z4011,Z287,Z287⟩,(R u85 Z1158 85),Z2147,Z3097⟩,⟨⟨Z505,Z4156,Z505,Z505⟩,(R u21 Z1456 21),(R u62 Z2346 62),Z3415⟩,⟨(R u79 Z775 79),Z1755,(R Z2562 u58 58),Z3661⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3896,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1039,(R u37 Z1973 37),(R u127 Z2849 127)⟩,⟨⟨(R Z349 u69 69),Z4040,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u32 Z1196 32),Z2201,(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨(R (R Z642 u5 5) u15 15),(R u62 Z1507 62),Z2382,Z3488⟩,⟨Z894,Z1808,Z2613,Z3716⟩⟩,⟨⟨⟨(R Z113 u11 11),Z3944,(R Z113 u11 11),(R Z113 u11 11)⟩,(R u85 Z1069 85),Z2026,(R u57 Z2924 57)⟩,⟨⟨Z404,Z4090,Z404,Z404⟩,(R u57 (R u27 Z1251 27) 57),Z2261,Z3317⟩,⟨Z698,(R (R Z1552 u96 96) u126 126),(R u127 (R u79 Z2424 79) 127),Z3521⟩,⟨Z927,(R u100 Z1865 100),Z2645,Z3761⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3991,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1107 85),(R u57 Z2076 57),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u12 Z462 12),Z4126,(R u12 Z462 12),(R u12 Z462 12)⟩,(R Z1337 u122 122),(R u101 Z2317 101),Z3342⟩,⟨Z722,(R u37 (R u1 Z1678 1) 37),Z2482,Z3614⟩,⟨Z969,(R u101 Z1894 101),(R u100 Z2681 100),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3863,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1022,(R u101 Z1938 101),(R u56 Z2766 56)⟩,⟨⟨Z293,Z4021,Z293,Z293⟩,(R u85 Z1168 85),Z2161,(R Z3102 u122 122)⟩,⟨(R Z511 u76 76),(R u85 Z1478 85),Z2356,Z3433⟩,⟨(R u79 Z812 79),Z1765,(R Z2567 u58 58),Z3668⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3904,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1046 21),(R u101 Z1988 101),(R u56 Z2862 56)⟩,⟨⟨(R Z374 u16 16),Z4044,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u56 (R u32 Z1200 32) 56),Z2218,(R u127 Z3239 127)⟩,⟨Z650,(R u62 (R u32 Z1513 32) 62),(R (R Z2408 u15 15) u63 63),Z3498⟩,⟨Z899,(R u100 Z1846 100),(R Z2619 u59 59),Z3722⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3951,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1077 21),(R u100 Z2042 100),(R u57 Z2928 57)⟩,⟨⟨(R Z429 u11 11),Z4094,(R Z429 u11 11),(R Z429 u11 11)⟩,(R Z1282 u91 91),(R u37 Z2278 37),Z3322⟩,⟨Z706,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z2428 79) 127),Z3564⟩,⟨Z933,(R u100 Z1869 100),Z2649,Z3774⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3997,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1111 85),(R u121 Z2100 121),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨(R u12 Z472 12),Z4133,(R u12 Z472 12),(R u12 Z472 12)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2329,Z3355⟩,⟨(R u79 Z754 79),(R u101 (R u65 Z1704 65) 101),Z2486,Z3618⟩,⟨(R Z988 u91 91),Z1905,Z2688,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R u1 Z5 1),(R u1 Z5 1)⟩,Z999,(R u37 Z1910 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u100 Z186 100),Z4002,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1131 21),Z2117,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z484,Z4141,Z484,Z484⟩,Z1435,(R u62 Z2339 62),Z3384⟩,⟨(R u79 Z768 79),(R Z1735 u36 36),(R u121 Z2516 121),Z3635⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1030,Z1958,Z2798⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4027,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u32 Z1187 32),(R Z2169 u122 122),(R u127 (R u121 Z3143 121) 127)⟩,⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),(R u85 Z1490 85),Z2370,Z3445⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1788 u36 36),(R Z2591 u122 122),Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3910,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1060 85),(R u101 Z2000 101),(R u56 Z2878 56)⟩,⟨⟨Z394,Z4083,Z394,Z394⟩,(R (R Z1230 u96 96) u120 120),Z2250,(R u127 Z3259 127)⟩,⟨Z688,(R u62 Z1519 62),(R u127 Z2414 127),Z3509⟩,⟨Z908,(R u100 Z1854 100),Z2636,Z3754⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3956,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1083 21),Z2052,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z443 65),Z4116,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2291 37),Z3328⟩,⟨Z715,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z2459 u16 16) u64 64),Z3572⟩,⟨(R u27 Z945 27),(R u37 Z1879 37),(R u56 Z2658 56),Z3782⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3835,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1013 u28 28),(R u37 Z1915 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z272 u5 5),Z4006,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1144 21),(R (R Z2141 u44 44) u58 58),Z3083⟩,⟨⟨Z502,Z4148,Z502,Z502⟩,Z1447,(R u62 Z2343 62),Z3399⟩,⟨(R u79 Z772 79),(R u100 Z1752 100),Z2553,Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1036,(R u37 Z1969 37),(R u56 Z2812 56)⟩,⟨⟨(R u79 Z335 79),Z4036,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u56 Z1192 56),(R (R (R Z2194 u11 11) u44 44) u59 59),(R u62 Z3168 62)⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u32 Z1501 32),(R Z2379 u126 126),Z3454⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1799 100),Z2601,Z3712⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3915,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1065 85),Z2020,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z401,Z4087,Z401,Z401⟩,(R u57 Z1242 57),Z2255,(R u127 Z3263 127)⟩,⟨(R Z694 u16 16),(R (R Z1548 u96 96) u126 126),(R u127 (R u79 Z2418 79) 127),Z3515⟩,⟨Z924,(R u100 Z1861 100),Z2642,Z3758⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3983,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1104 85),(R u57 Z2067 57),(R u121 Z2942 121)⟩,⟨⟨Z455,Z4121,Z455,Z455⟩,Z1325,(R u101 Z2310 101),Z3339⟩,⟨Z719,(R u37 (R u1 Z1666 1) 37),Z2473,Z3578⟩,⟨(R u27 Z956 27),(R u101 Z1890 101),Z2675,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1017,(R u101 Z1935 101),Z2753⟩,⟨⟨Z288,Z4012,Z288,Z288⟩,(R u85 Z1159 85),Z2148,(R Z3099 u122 122)⟩,⟨⟨(R Z506 u76 76),Z4157,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u21 Z1461 21),(R u62 Z2348 62),Z3417⟩,⟨(R u79 Z776 79),Z1756,(R Z2563 u58 58),Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3899,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1040,(R u101 Z1985 101),(R u127 Z2850 127)⟩,⟨⟨Z353,Z4041,Z353,Z353⟩,(R u56 (R u32 Z1197 32) 56),Z2209,(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨(R u79 Z645 79),(R u62 Z1510 62),Z2383,Z3491⟩,⟨Z896,Z1811,(R Z2615 u59 59),Z3718⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3947,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1073 85),(R u56 Z2027 56),(R u57 Z2925 57)⟩,⟨⟨Z405,Z4091,Z405,Z405⟩,(R u121 Z1268 121),(R u100 Z2263 100),Z3318⟩,⟨Z702,Z1553,(R u127 Z2425 127),Z3524⟩,⟨Z929,(R u100 Z1866 100),Z2646,Z3762⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3992,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1108 85),(R u57 Z2080 57),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨(R u12 Z463 12),Z4127,(R u12 Z463 12),(R u12 Z463 12)⟩,(R Z1338 u122 122),(R u101 Z2320 101),Z3345⟩,⟨Z723,(R u101 (R u65 Z1692 65) 101),Z2483,Z3615⟩,⟨Z972,(R u101 Z1895 101),Z2682,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,(R u101 Z1939 101),(R u62 (R u56 Z2767 56) 62)⟩,⟨⟨(R Z296 u69 69),Z4023,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1170 85),(R Z2164 u122 122),(R Z3104 u122 122)⟩,⟨(R u79 Z551 79),(R u85 Z1481 85),Z2359,Z3434⟩,⟨Z818,Z1782,Z2574,Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3905,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1048 21),(R u101 Z1995 101),(R u56 Z2863 56)⟩,⟨⟨(R Z377 u16 16),Z4045,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u56 Z1201 56),Z2219,(R u127 Z3242 127)⟩,⟨Z651,(R u32 Z1514 32),Z2409,Z3500⟩,⟨Z901,(R u100 Z1848 100),(R Z2620 u59 59),Z3724⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3952,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1078 21),(R u100 Z2044 100),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z434 65),Z4097,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1288,(R u37 Z2281 37),Z3323⟩,⟨Z707,(R u127 (R u79 Z1599 79) 127),Z2435,Z3566⟩,⟨Z936,(R u100 Z1870 100),Z2651,Z3775⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3998,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1112 85),(R u121 Z2102 121),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨(R u12 Z473 12),Z4134,(R u12 Z473 12),(R u12 Z473 12)⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2330,Z3357⟩,⟨(R u79 Z756 79),Z1712,Z2487,Z3619⟩,⟨Z989,(R u37 Z1906 37),(R u100 Z2689 100),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3831,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1001,(R u37 Z1911 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z188 u76 76),Z4003,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u21 Z1133 21),Z2135,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z491,Z4142,Z491,Z491⟩,(R (R (R Z1441 u76 76) u91 91) u96 96),Z2340,Z3388⟩,⟨(R u79 Z769 79),(R u100 Z1749 100),Z2537,Z3639⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1032,(R u37 Z1959 37),(R (R Z2800 u120 120) u126 126)⟩,⟨⟨(R u79 Z331 79),Z4028,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u56 Z1189 56),Z2170,(R u127 (R u121 Z3144 121) 127)⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R u85 Z1493 85),Z2373,Z3446⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1796 100),(R Z2592 u122 122),Z3707⟩⟩,⟨⟨⟨Z87,Z3911,Z87,Z87⟩,(R u85 Z1061 85),Z2009,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z395,Z4084,Z395,Z395⟩,(R (R Z1232 u96 96) u120 120),(R u100 Z2251 100),(R u127 Z3260 127)⟩,⟨Z689,(R u62 Z1520 62),(R u79 Z2415 79),Z3510⟩,⟨Z920,(R u100 Z1855 100),Z2639,Z3755⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3958,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1085 21),(R u100 Z2055 100),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z446 65),Z4117,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1314 u28 28) u58 58),Z2299,Z3331⟩,⟨Z716,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3574⟩,⟨Z946,(R u37 Z1885 37),(R u56 Z2660 56),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1014 u28 28),(R u101 Z1932 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z284,Z4007,Z284,Z284⟩,(R u85 Z1156 85),(R Z2142 u58 58),Z3085⟩,⟨⟨Z503,Z4149,Z503,Z503⟩,(R u21 Z1449 21),Z2344,Z3403⟩,⟨(R u79 Z773 79),(R u100 Z1753 100),Z2557,Z3649⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1037,(R u37 Z1970 37),(R u56 Z2813 56)⟩,⟨⟨(R u79 Z343 79),Z4037,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u32 Z1193 32),(R (R (R Z2195 u11 11) u44 44) u59 59),(R u62 Z3178 62)⟩,⟨Z618,(R u32 Z1503 32),(R Z2380 u126 126),Z3456⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1800 100),Z2604,Z3713⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3942,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1066 85),(R u56 Z2021 56),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z402,Z4088,Z402,Z402⟩,(R u57 Z1245 57),(R u100 Z2257 100),(R u127 Z3296 127)⟩,⟨(R Z695 u16 16),(R (R Z1549 u96 96) u126 126),(R u127 Z2420 127),Z3517⟩,⟨Z925,(R u100 Z1863 100),Z2643,Z3759⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3984,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1105 85),(R u57 Z2070 57),(R u121 Z2943 121)⟩,⟨⟨Z459,Z4124,Z459,Z459⟩,Z1328,(R u101 Z2311 101),Z3340⟩,⟨Z720,(R u37 (R u1 Z1672 1) 37),Z2475,Z3579⟩,⟨Z959,(R u101 Z1891 101),(R u100 Z2676 100),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1020,(R u101 Z1936 101),(R u62 (R u56 Z2764 56) 62)⟩,⟨⟨Z290,Z4017,Z290,Z290⟩,(R u85 Z1166 85),Z2150,(R Z3100 u122 122)⟩,⟨(R Z507 u76 76),(R u21 Z1462 21),(R u62 Z2349 62),Z3420⟩,⟨(R u79 Z805 79),Z1758,(R Z2565 u58 58),Z3665⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3900,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1041,(R u101 Z1986 101),(R u127 Z2852 127)⟩,⟨⟨Z369,Z4042,Z369,Z369⟩,(R u56 Z1198 56),Z2211,(R u62 (R Z3183 u58 58) 62)⟩,⟨(R u79 Z647 79),(R u32 Z1511 32),Z2387,Z3495⟩,⟨Z897,Z1817,(R Z2616 u59 59),Z3719⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3948,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u56 Z2031 56),(R u57 Z2926 57)⟩,⟨⟨Z406,Z4092,Z406,Z406⟩,(R u121 Z1271 121),(R u100 Z2266 100),Z3319⟩,⟨Z703,(R u32 (R u27 Z1554 27) 32),(R u79 Z2426 79),Z3525⟩,⟨Z930,(R u100 Z1867 100),Z2647,Z3763⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3995,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1109 85),(R u121 Z2093 121),(R u121 Z3027 121)⟩,⟨⟨(R u12 Z470 12),Z4128,(R u12 Z470 12),(R u12 Z470 12)⟩,(R Z1339 u122 122),(R u101 Z2322 101),Z3351⟩,⟨(R u79 Z751 79),(R u101 (R u65 Z1698 65) 101),Z2484,Z3616⟩,⟨(R Z983 u91 91),(R u101 Z1898 101),(R u100 Z2683 100),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1026,(R u101 Z1940 101),(R u62 (R u56 Z2768 56) 62)⟩,⟨⟨(R Z298 u69 69),Z4024,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1171 85),(R Z2166 u122 122),Z3105⟩,⟨(R u79 Z556 79),(R u85 Z1482 85),Z2362,Z3436⟩,⟨(R (R Z829 u76 76) u96 96),Z1784,Z2583,Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3907,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1052 21),(R u101 Z1996 101),(R u56 Z2871 56)⟩,⟨⟨(R Z379 u16 16),Z4047,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u56 (R u32 Z1202 32) 56),Z2220,(R u127 Z3245 127)⟩,⟨(R u79 Z657 79),(R u62 (R u32 Z1515 32) 62),(R u127 Z2411 127),Z3501⟩,⟨Z903,(R u100 Z1849 100),Z2630,Z3735⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3953,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1080 21),Z2046,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z437 65),Z4098,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1305,(R u37 Z2284 37),Z3325⟩,⟨Z708,(R u32 Z1608 32),Z2437,Z3568⟩,⟨(R u27 Z941 27),(R u37 Z1873 37),(R u56 Z2652 56),Z3776⟩⟩,⟨⟨⟨Z179,Z3999,Z179,Z179⟩,Z1128,(R u121 Z2106 121),(R u121 Z3039 121)⟩,⟨⟨(R u12 Z474 12),Z4135,(R u12 Z474 12),(R u12 Z474 12)⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R u62 Z2332 62),Z3359⟩,⟨(R u79 Z761 79),Z1729,Z2488,Z3620⟩,⟨Z990,(R u37 Z1907 37),(R u100 Z2693 100),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3832,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1010 u28 28),(R u37 Z1912 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z247,Z4004,Z247,Z247⟩,(R u21 Z1140 21),(R (R Z2138 u44 44) u58 58),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z492,Z4143,Z492,Z492⟩,(R (R (R Z1443 u76 76) u91 91) u96 96),(R u62 Z2341 62),Z3390⟩,⟨(R u79 Z770 79),(R u100 Z1750 100),Z2541,Z3641⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1033,(R u37 Z1960 37),(R (R Z2803 u120 120) u126 126)⟩,⟨⟨Z333,Z4029,Z333,Z333⟩,(R u32 Z1190 32),(R (R Z2191 u44 44) u59 59),(R u121 Z3150 121)⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),Z1496,(R Z2376 u126 126),Z3447⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1797 100),(R Z2593 u122 122),Z3708⟩⟩,⟨⟨⟨Z88,Z3912,Z88,Z88⟩,(R u85 Z1062 85),Z2011,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z399,Z4085,Z399,Z399⟩,Z1235,Z2252,(R u127 Z3261 127)⟩,⟨Z690,Z1532,(R u127 Z2416 127),Z3512⟩,⟨Z922,(R u100 Z1857 100),Z2640,Z3756⟩⟩,⟨⟨⟨Z139,Z3981,Z139,Z139⟩,(R u21 Z1086 21),(R Z2061 u120 120),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z449 65),Z4118,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1316,(R u101 Z2304 101),Z3333⟩,⟨Z717,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3575⟩,⟨(R u27 Z953 27),(R u37 (R Z1888 u5 5) 37),Z2662,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1015 u28 28),(R u101 Z1933 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z285,Z4008,Z285,Z285⟩,(R u85 Z1157 85),(R (R Z2143 u44 44) u58 58),Z3096⟩,⟨⟨Z504,Z4151,Z504,Z504⟩,(R u21 Z1455 21),(R u62 Z2345 62),Z3408⟩,⟨(R u79 Z774 79),(R u100 Z1754 100),Z2560,Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1038,(R u37 Z1972 37),(R Z2832 u63 63)⟩,⟨⟨(R u79 Z346 79),Z4039,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u56 Z1195 56),Z2200,(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨(R (R Z639 u5 5) u15 15),(R u62 (R u32 Z1504 32) 62),(R Z2381 u126 126),Z3458⟩,⟨Z883,(R u100 Z1801 100),Z2610,Z3715⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3943,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1068 85),(R u56 Z2025 56),(R u57 Z2923 57)⟩,⟨⟨Z403,Z4089,Z403,Z403⟩,(R u57 (R u27 Z1248 27) 57),(R u100 Z2260 100),(R (R (R Z3316 u96 96) u120 120) u126 126)⟩,⟨(R Z697 u16 16),(R (R Z1550 u96 96) u126 126),(R u79 Z2421 79),Z3519⟩,⟨Z926,(R u100 Z1864 100),Z2644,Z3760⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3989,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1106 85),(R u57 Z2074 57),(R u121 Z2944 121)⟩,⟨⟨(R u12 Z460 12),Z4125,(R u12 Z460 12),(R u12 Z460 12)⟩,(R Z1336 u122 122),(R u101 Z2316 101),Z3341⟩,⟨Z721,(R u37 (R u1 Z1677 1) 37),Z2477,Z3613⟩,⟨Z968,(R u101 Z1892 101),Z2677,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3862,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1021,(R u101 Z1937 101),(R u56 Z2765 56)⟩,⟨⟨Z291,Z4020,Z291,Z291⟩,(R u85 Z1167 85),Z2156,(R Z3101 u122 122)⟩,⟨(R Z508 u76 76),(R u85 Z1475 85),Z2351,Z3432⟩,⟨(R u79 Z807 79),Z1763,(R Z2566 u58 58),Z3666⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3901,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1044 21),(R u101 Z1987 101),(R Z2855 u120 120)⟩,⟨⟨Z372,Z4043,Z372,Z372⟩,(R u32 Z1199 32),Z2217,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨(R u79 Z648 79),(R u32 Z1512 32),(R (R Z2406 u15 15) u63 63),Z3496⟩,⟨Z898,(R u100 Z1845 100),(R Z2618 u59 59),Z3721⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3950,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1076,(R Z2033 u36 36),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z414 1),Z4093,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1280 121),Z2276,Z3321⟩,⟨Z705,(R u32 (R u27 Z1558 27) 32),(R u127 (R u79 Z2427 79) 127),Z3563⟩,⟨Z932,(R u100 Z1868 100),(R u56 Z2648 56),Z3764⟩⟩,⟨⟨⟨Z173,Z3996,Z173,Z173⟩,(R u85 Z1110 85),(R u121 Z2096 121),(R u121 Z3028 121)⟩,⟨⟨(R u12 Z471 12),Z4130,(R u12 Z471 12),(R u12 Z471 12)⟩,(R Z1340 u122 122),Z2325,Z3353⟩,⟨(R u79 Z753 79),(R u101 (R u65 Z1703 65) 101),Z2485,Z3617⟩,⟨Z985,(R u101 (R Z1904 u69 69) 101),(R u100 Z2687 100),Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3868,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1028,(R u101 Z1941 101),(R u62 Z2770 62)⟩,⟨⟨Z307,Z4025,Z307,Z307⟩,Z1180,(R Z2167 u122 122),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R (R Z562 u76 76) u91 91),(R u85 Z1484 85),Z2366,Z3437⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,(R Z2588 u122 122),Z3691⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3908,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1057 21),(R u101 Z1997 101),(R u56 Z2872 56)⟩,⟨⟨Z383,Z4081,Z383,Z383⟩,Z1214,Z2221,(R u127 Z3246 127)⟩,⟨(R Z669 u69 69),(R u62 (R u32 Z1516 32) 62),(R u79 Z2412 79),Z3505⟩,⟨Z904,(R u100 Z1852 100),Z2632,Z3742⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3954,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1081 21),(R u100 Z2048 100),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z440 65),Z4114,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2287 37),Z3326⟩,⟨Z710,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z2456 u44 44) u64 64),Z3569⟩,⟨Z943,(R u37 Z1874 37),(R u56 Z2654 56),Z3778⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4000,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1129,(R u121 Z2109 121),Z3052⟩,⟨⟨(R u12 Z475 12),Z4136,(R u12 Z475 12),(R u12 Z475 12)⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2333,Z3372⟩,⟨(R u79 Z762 79),Z1732,(R u57 Z2490 57),Z3632⟩,⟨Z992,(R u37 Z1908 37),(R Z2695 u120 120),Z3828⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
