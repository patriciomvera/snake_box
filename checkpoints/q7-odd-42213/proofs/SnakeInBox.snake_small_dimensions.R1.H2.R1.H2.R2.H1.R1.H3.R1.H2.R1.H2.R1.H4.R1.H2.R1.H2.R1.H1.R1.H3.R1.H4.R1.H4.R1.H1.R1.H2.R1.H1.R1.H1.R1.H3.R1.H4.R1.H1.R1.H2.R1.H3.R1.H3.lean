import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s2755311 : Store4 := (node (node (node (node (node (lf 57349) (lf 8254890043) (lf 9003074083391570215076) (lf 138548129792016)) (node (lf 29138736029715) (lf 15637995717) (lf 131407143362735) (lf 14227767363)) (node (lf 125906229502117) (lf 6510223377) (lf 563017030879117372) (lf 125906229502117)) (node (lf 3288719399) (lf 14832853205) (lf 3178801) (lf 3288719399))) (node (node (lf 10000375941) (lf 2072765) (lf 7047274597) (lf 17046683672)) (node (lf 1677885448) (lf 1695949) (lf 811059) (lf 17046683715)) (node (lf 1384489) (lf 1744981) (lf 1153061709118619886) (lf 1384489)) (node (lf 26941055115281) (lf 53332690001999) (lf 3195205) (lf 26941055115281))) (node (node (lf 9740061023700435124228) (lf 140750106329264) (lf 909419) (lf 15435874339)) (node (lf 1269903) (lf 14027432133) (lf 1728691) (lf 17046683734)) (node (lf 385069) (lf 52232641470535) (lf 3293443) (lf 385069)) (node (lf 11289668610479358230546) (lf 53332690051153) (lf 3244369) (lf 11289668610479358230546))) (node (node (lf 13892722831) (lf 15369609413) (lf 139104127590605) (lf 126455112319016)) (node (lf 29140078370853) (lf 7449862223) (lf 8523833403) (lf 16912449643)) (node (lf 3288703013) (lf 9224371956933029675162) (lf 3195173) (lf 3288703013)) (node (lf 9002857885867424759956) (lf 106993846205060452603936802) (lf 3252619) (lf 9002857885867424759956)))) (node (node (node (lf 1335429) (lf 1548349) (lf 61029808136231) (lf 11274616856)) (node (lf 46730922074117) (lf 15638143185) (lf 7449976913) (lf 15033172035)) (node (lf 8412526040113757855906) (lf 15101206733) (lf 9445872513900345131196) (lf 8412526040113757855906)) (node (lf 7449468967) (lf 15101305045) (lf 3178813) (lf 7449468967))) (node (node (lf 13221666949) (lf 16980091053) (lf 7047274537) (lf 12080930868)) (node (lf 155035032051730) (lf 1695939) (lf 2056437) (lf 125358553464916)) (node (lf 26940786647049) (lf 46734747664404) (lf 1148555360443678942) (lf 26940786647049)) (node (lf 11215841098488869093392) (lf 69825364418639) (lf 3342661) (lf 11215841098488869093392))) (node (node (lf 11342585993) (lf 680003) (lf 1958123) (lf 1925283)) (node (lf 53328528744465) (lf 15906480325) (lf 16980549813) (lf 15772418144)) (node (lf 483375) (lf 6308945990) (lf 3211535) (lf 483375)) (node (lf 1482805) (lf 53332622934096) (lf 3342685) (lf 1482805))) (node (node (lf 44533509529617) (lf 15369543813) (lf 1135037413930401964) (lf 139649252048936)) (node (lf 55528088969221) (lf 14966989007) (lf 16980598971) (lf 139654889193596)) (node (lf 7315234853) (lf 68725718605909) (lf 3326245) (lf 7315234853)) (node (lf 1515699) (lf 55531981545509) (lf 9663873040) (lf 1515699)))) (node (node (node (lf 1409359877) (lf 1423205656064114732) (lf 495453140528185382) (lf 14227767320)) (node (lf 10182981059645083369476) (lf 1044949476048404616) (lf 60480388137040) (lf 15435874371)) (node (lf 56627600613383) (lf 1728595) (lf 9445872510601273245884) (lf 56627600613383)) (node (lf 16040468655) (lf 139103053717709) (lf 3326269) (lf 16040468655))) (node (node (lf 4764803079) (lf 12685090993) (lf 860201) (lf 14227767331)) (node (lf 14698373275) (lf 1053962173398220994) (lf 2056439) (lf 138552693194836)) (node (lf 468400752277372936) (lf 134704738771093) (lf 17249050849) (lf 468400752277372936)) (node (lf 11879686313) (lf 140202833862875) (lf 3162443) (lf 11879686313))) (node (node (lf 13758505101) (lf 1728707) (lf 8389501029) (lf 17046986878)) (node (lf 319523) (lf 15906480269) (lf 17114783975) (lf 15301697636)) (node (lf 10994736881380318609442) (lf 6241869907) (lf 3244315) (lf 10994736881380318609442)) (node (lf 33538661720085) (lf 9445746397716005191888) (lf 3342687) (lf 33538661720085))) (node (node (lf 936828446616682632) (lf 1630279) (lf 7449927727) (lf 12080300084)) (node (lf 88255274378863047984037892) (lf 16040845519) (lf 2072701) (lf 88255274378863047984037892)) (node (lf 15906250925) (lf 68725718556749) (lf 3309863) (lf 15906250925)) (node (lf 135252279705766) (lf 468429893160960036) (lf 13087408144) (lf 135252279705766)))) (node (node (node (lf 4630683653) (lf 16980091067) (lf 9076870068535266164902) (lf 15435874328)) (node (lf 117110136283269) (lf 745549) (lf 1007715) (lf 1597547)) (node (lf 127005338443943) (lf 6107619411) (lf 69827176546398) (lf 127005338443943)) (node (lf 1450033) (lf 9298167940976811344076) (lf 3309887) (lf 1450033))) (node (node (lf 22541666164743) (lf 140750106329264) (lf 15638241449) (lf 15033172003)) (node (lf 120956615032972) (lf 7315529805) (lf 2056403) (lf 15435874390)) (node (lf 8560118009301034123428) (lf 9003002018649834406036) (lf 3195139) (lf 8560118009301034123428)) (node (lf 1466419) (lf 17114603743) (lf 3293515) (lf 1466419))) (node (node (lf 918828891648401540) (lf 55531042021381) (lf 8389500973) (lf 116559507521576)) (node (lf 1368227) (lf 7449747535) (lf 8523849851) (lf 15435915366)) (node (lf 1925295) (lf 4501428942933745877018) (lf 3178785) (lf 1925295)) (node (lf 32988905898004) (lf 1153045214564909264) (lf 3342691) (lf 32988905898004))) (node (node (lf 1812111379) (lf 12027736546106338197510) (lf 69826438291503) (lf 12080472116)) (node (lf 125905692598437) (lf 6510223439) (lf 68726792364093) (lf 125905692598437)) (node (lf 15906349229) (lf 123709890978005) (lf 3244331) (lf 15906349229)) (node (lf 12416622761) (lf 9003074085041039229124) (lf 125353990062096) (lf 12416622761))))) (node (node (node (node (lf 155653) (lf 4228341811) (lf 9003074085041038983332) (lf 139647641436176)) (node (lf 46730922074131) (lf 15638077639) (lf 1076488969238724782) (lf 14228676692)) (node (lf 125905692565637) (lf 12396644407632502292496) (lf 68726725247036) (lf 125905692565637)) (node (lf 4228259887) (lf 16980353243) (lf 3277107) (lf 4228259887))) (node (node (lf 11074117765) (lf 12685058221) (lf 57731273498665) (lf 11274616867)) (node (lf 2147688456) (lf 1679555) (lf 679987) (lf 17047249022)) (node (lf 26940786663461) (lf 51132995510293) (lf 1153061709118619870) (lf 26940786663461)) (node (lf 3288703017) (lf 69825498701911) (lf 3227973) (lf 3288703017))) (node (node (lf 92918464454789) (lf 1597507) (lf 876643) (lf 15436374118)) (node (lf 1826971) (lf 14832771277) (lf 9224480056518695862450) (lf 125359358771296)) (node (lf 368675) (lf 51682885648454) (lf 3326211) (lf 368675)) (node (lf 1482931) (lf 53332690051105) (lf 3178845) (lf 1482931))) (node (node (lf 113261375783055) (lf 13758931077) (lf 139104127590573) (lf 11275165736)) (node (lf 55528357437477) (lf 7449731087) (lf 114248139091603012690067514) (lf 16913358972)) (node (lf 4094042157) (lf 1810525) (lf 3227941) (lf 4094042157)) (node (lf 9002839869819446395028) (lf 15504023779) (lf 3187075) (lf 9002839869819446395028)))) (node (node (node (lf 1597573) (lf 68723570860085) (lf 495453140528414790) (lf 12080021528)) (node (lf 46732801155093) (lf 15638143113) (lf 7449976881) (lf 15033983072)) (node (lf 8412490009117514285188) (lf 14027432081) (lf 9445872513900345000124) (lf 8412490009117514285188)) (node (lf 7449600047) (lf 139103322218701) (lf 3244349) (lf 7449600047))) (node (node (lf 13221798021) (lf 174826577149998) (lf 860261) (lf 1597475)) (node (lf 155037179789339) (lf 1925327) (lf 2007267) (lf 126458065109076)) (node (lf 57727112224777) (lf 50583239688212) (lf 141304359002337) (lf 57727112224777)) (node (lf 11879702697) (lf 12913153249393756520526) (lf 3211591) (lf 11879702697))) (node (node (lf 1155085) (lf 811075) (lf 1925347) (lf 16912449571)) (node (lf 158336117121040) (lf 13758931085) (lf 16443547861) (lf 138553498501216)) (node (lf 876591) (lf 15101272277) (lf 3178773) (lf 876591)) (node (lf 33538661834789) (lf 53332622934048) (lf 3211615) (lf 33538661834789))) (node (node (lf 2951695242168969052168) (lf 125908377247941) (lf 1957999) (lf 12080144436)) (node (lf 55528894341157) (lf 16040730831) (lf 17114816731) (lf 55528894341157)) (node (lf 7315365933) (lf 53332555767885) (lf 3211559) (lf 7315365933)) (node (lf 1515687) (lf 59930162274341) (lf 10939924496) (lf 1515687)))) (node (node (node (lf 2483101701) (lf 12685107381) (lf 9076870068535266394310) (lf 704536)) (node (lf 12147925125) (lf 1044953874094915720) (lf 60480388137008) (lf 15436636262)) (node (lf 10846892702916925472774) (lf 5839167571) (lf 2089087) (lf 10846892702916925472774)) (node (lf 16040452263) (lf 14832804045) (lf 3162431) (lf 16040452263))) (node (node (lf 4765048839) (lf 17248526513) (lf 15638257893) (lf 14228414548)) (node (lf 14832328845) (lf 1679437) (lf 2023635) (lf 139652204838996)) (node (lf 468400752277356552) (lf 134705007206549) (lf 141304291885280) (lf 468400752277356552)) (node (lf 11879686289) (lf 15101321435) (lf 3195211) (lf 11879686289))) (node (node (lf 11610988677) (lf 1859779) (lf 7315693645) (lf 98967321215016)) (node (lf 417827) (lf 1695823) (lf 2089207) (lf 15772450916)) (node (lf 1417379) (lf 8255152219) (lf 3277083) (lf 1417379)) (node (lf 32988906012708) (lf 1013431976714764496) (lf 3162467) (lf 32988906012708))) (node (node (lf 936845489248256140) (lf 56630687948871) (lf 8523735119) (lf 123157382692916)) (node (lf 88255274414894044026257412) (lf 16040714383) (lf 68727732019293) (lf 88255274414894044026257412)) (node (lf 12684992677) (lf 12839366271999406669900) (lf 3326247) (lf 12684992677)) (node (lf 1515701) (lf 486445941139210276) (lf 116557896908816) (lf 1515701)))) (node (node (node (lf 4630814725) (lf 1548469) (lf 9076870067985174806694) (lf 876568)) (node (lf 116560313360516) (lf 745551) (lf 1007699) (lf 1925315)) (node (lf 15503532199) (lf 5839151123) (lf 69827176546366) (lf 15503532199)) (node (lf 26941189333009) (lf 1826911) (lf 3326271) (lf 26941189333009))) (node (node (lf 22541666164741) (lf 17181409464) (lf 128108541542568) (lf 15033720928)) (node (lf 120958896783508) (lf 6241755205) (lf 2056371) (lf 876630)) (node (lf 8560118005452542083208) (lf 9002984002601856041108) (lf 3227907) (lf 8560118005452542083208)) (node (lf 3959857203) (lf 17114587355) (lf 3342667) (lf 3959857203))) (node (node (lf 1216014781417381894) (lf 11953868503918561476612) (lf 68726792429645) (lf 11274993704)) (node (lf 1466531) (lf 6375989319) (lf 8389615707) (lf 15772467302)) (node (lf 1532067) (lf 14967087323) (lf 3293473) (lf 1532067)) (node (lf 103915996881045) (lf 1153045214430691536) (lf 3309933) (lf 103915996881045))) (node (node (lf 3422724115) (lf 15503843527) (lf 110621361574202983892762670) (lf 15772057652)) (node (lf 99517145063557) (lf 5436465169) (lf 68727664902236) (lf 99517145063557)) (node (lf 15906218125) (lf 139103322218715) (lf 3260715) (lf 15906218125)) (node (lf 1531963) (lf 9003074085041039229092) (lf 126453501706256) (lf 1531963))))) (node (node (node (node (lf 155655) (lf 8254906427) (lf 1892455) (lf 286744)) (node (lf 46732801122323) (lf 15638143175) (lf 1144045712696787118) (lf 704579)) (node (lf 125906229436549) (lf 15101206735) (lf 141304224653533) (lf 125906229436549)) (node (lf 7449485359) (lf 123709890928845) (lf 3309875) (lf 7449485359))) (node (node (lf 13221601413) (lf 139100905971885) (lf 860263) (lf 11275624488)) (node (lf 17593863929864) (lf 1794253) (lf 67076786634802) (lf 14227783764)) (node (lf 22542605918217) (lf 50583239802948) (lf 1153061709118554334) (lf 22542605918217)) (node (lf 3288702993) (lf 69825498701903) (lf 3260741) (lf 3288702993))) (node (node (lf 9731907717) (lf 565315) (lf 1007723) (lf 1925155)) (node (lf 1826959) (lf 15906513101) (lf 16980549861) (lf 126458870415456)) (node (lf 876589) (lf 6308946002) (lf 3350935) (lf 876589)) (node (lf 12550840499) (lf 53332689952801) (lf 3277149) (lf 12550840499))) (node (node (lf 1187857) (lf 15369674949) (lf 130307497500845) (lf 15771959336)) (node (lf 29139809902597) (lf 4058707078566841466894) (lf 17114833147) (lf 17046683755)) (node (lf 7315267629) (lf 53332555817045) (lf 3260709) (lf 7315267629)) (node (lf 9002857884217955877012) (lf 1876069) (lf 3219847) (lf 9002857884217955877012)))) (node (node (node (lf 13020446852) (lf 68723570810925) (lf 495453140528414758) (lf 548888)) (node (lf 46732801122309) (lf 1044953874766020804) (lf 7449747505) (lf 15301640259)) (node (lf 1368103) (lf 15101206673) (lf 9445872513899808129212) (lf 1368103)) (node (lf 4058562945784431820814) (lf 15101305037) (lf 3277117) (lf 4058562945784431820814))) (node (node (lf 7231862348606289805445) (lf 174830805049402) (lf 7047258153) (lf 1335363)) (node (lf 1532059) (lf 1794243) (lf 2007251) (lf 14227955796)) (node (lf 468400752277372964) (lf 134705007239381) (lf 17249067261) (lf 468400752277372964)) (node (lf 97318524493969) (lf 12913288357932669026382) (lf 3227975) (lf 97318524493969))) (node (node (lf 9731940485) (lf 1614019) (lf 2056427) (lf 16912769148)) (node (lf 1335331) (lf 15906611405) (lf 16443547829) (lf 139653010145376)) (node (lf 483363) (lf 15034163412) (lf 3227925) (lf 483363)) (node (lf 33538661834773) (lf 53332622835744) (lf 3277151) (lf 33538661834773))) (node (node (lf 2951695242168969035784) (lf 125907840311429) (lf 8523735143) (lf 13087703092)) (node (lf 55528894275589) (lf 14966972615) (lf 17114816699) (lf 55528894275589)) (node (lf 11879686309) (lf 68725987057749) (lf 3227943) (lf 11879686309)) (node (lf 2023609) (lf 486445941139456068) (lf 92368640737296) (lf 2023609)))) (node (node (node (lf 4630585349) (lf 1548475) (lf 9076870068535266394278) (lf 15033171992)) (node (lf 14295408773) (lf 1044953874766004360) (lf 60480119504944) (lf 876611)) (node (lf 10847144907794593103878) (lf 6107603027) (lf 69827243532351) (lf 10847144907794593103878)) (node (lf 16040452239) (lf 16980353237) (lf 3211583) (lf 16040452239))) (node (node (lf 1122313) (lf 17248493745) (lf 128108608659625) (lf 704547)) (node (lf 14832607381) (lf 5436448837) (lf 2023603) (lf 15033172054)) (node (lf 128104984289447) (lf 9003002018649834406084) (lf 3162371) (lf 128104984289447)) (node (lf 11879653521) (lf 140202833862863) (lf 3244363) (lf 11879653521))) (node (node (lf 13758472325) (lf 1613893) (lf 7315693613) (lf 11274838056)) (node (lf 811043) (lf 5436465223) (lf 2023655) (lf 138553766936676)) (node (lf 1925293) (lf 6376087635) (lf 3293467) (lf 1925293)) (node (lf 32988906012692) (lf 1153045214564942040) (lf 3228003) (lf 32988906012692))) (node (node (lf 936845489248256136) (lf 56630687883271) (lf 8523735087) (lf 125356405981236)) (node (lf 99517413531813) (lf 8781650092566125265038) (lf 68727732019261) (lf 99517413531813)) (node (lf 11611185293) (lf 12839492374438441861196) (lf 3162411) (lf 11611185293)) (node (lf 12416622761) (lf 128108474179749) (lf 9664380944) (lf 12416622761)))) (node (node (node (lf 10000343173) (lf 16980091061) (lf 1908841) (lf 1925144)) (node (lf 18143619751945) (lf 745539) (lf 1007667) (lf 16912449603)) (node (lf 15503581351) (lf 14698586323) (lf 69827176415294) (lf 15503581351)) (node (lf 3288719401) (lf 53332690034775) (lf 3350935) (lf 3288719401))) (node (node (lf 22541666230281) (lf 17181409456) (lf 1925227) (lf 15301640227)) (node (lf 120958896783500) (lf 7315497029) (lf 1859795) (lf 1925206)) (node (lf 8560118009301034123400) (lf 9003002017000365523092) (lf 3252619) (lf 8560118009301034123400)) (node (lf 3557187603) (lf 17114587343) (lf 3178833) (lf 3557187603))) (node (node (lf 1216014783430647814) (lf 11953940561512599404548) (lf 68726792429613) (lf 123156577386536)) (node (lf 1859747) (lf 7449731143) (lf 8389615675) (lf 138553901154406)) (node (lf 1053944579064430754) (lf 14832853147) (lf 3326241) (lf 1053944579064430754)) (node (lf 6936804533563976614036) (lf 1859683) (lf 3211631) (lf 6936804533563976614036))) (node (node (lf 369322658980069395) (lf 126457663250626) (lf 140203773452495) (lf 138550545711156)) (node (lf 125906229469349) (lf 6510223437) (lf 68727664902204) (lf 125906229469349)) (node (lf 8707709976289488437388) (lf 15101305051) (lf 3309867) (lf 8707709976289488437388)) (node (lf 4228358203) (lf 8707908163813707907236) (lf 9664552976) (lf 4228358203))))) (node (node (node (node (lf 9518817198302440767492) (lf 1126003273486450842) (lf 56631493189671) (lf 1335320)) (node (lf 29138736029701) (lf 15638143173) (lf 7449976937) (lf 1597526)) (node (lf 6641602578041397330052) (lf 14027448465) (lf 9445872513900345131228) (lf 6641602578041397330052)) (node (lf 4228243495) (lf 139103322218709) (lf 3326259) (lf 4228243495))) (node (node (lf 11074183301) (lf 16980091061) (lf 7047274537) (lf 12080021539)) (node (lf 1269787) (lf 1925325) (lf 2023669) (lf 123159530176596)) (node (lf 26940786663433) (lf 50583239802900) (lf 1153061708850118878) (lf 26940786663433)) (node (lf 3288670225) (lf 69825364451415) (lf 3293509) (lf 3288670225))) (node (node (lf 11342520453) (lf 581699) (lf 1941739) (lf 1335403)) (node (lf 14899429518) (lf 14832738501) (lf 16980549845) (lf 15033262176)) (node (lf 385059) (lf 5839142982) (lf 3178761) (lf 385059)) (node (lf 1532083) (lf 53332555735073) (lf 3293533) (lf 1532083))) (node (node (lf 26940249612297) (lf 14295801989) (lf 1067481769849749676) (lf 138549740404776)) (node (lf 55528894308389) (lf 14027448519) (lf 16980599003) (lf 17047576702)) (node (lf 4094009381) (lf 68725987057755) (lf 3309861) (lf 4094009381)) (node (lf 9002857885867424645268) (lf 59930162520133) (lf 3342715) (lf 9002857885867424645268)))) (node (node (node (lf 1089541) (lf 1423171021246464044) (lf 468430992672604198) (lf 1597464)) (node (lf 10182836929063844724740) (lf 972891882010476680) (lf 7315529777) (lf 15302418532)) (node (lf 56628003282983) (lf 1008921229322190992) (lf 9335178535360133824700) (lf 56628003282983)) (node (lf 11879702695) (lf 16980386013) (lf 3309885) (lf 11879702695))) (node (node (lf 2617319431) (lf 174830805049390) (lf 7047258153) (lf 1597603)) (node (lf 1794203) (lf 1925339) (lf 2007219) (lf 15772319828)) (node (lf 468396903785332744) (lf 121510599237781) (lf 17249067233) (lf 468396903785332744)) (node (lf 11879702673) (lf 12913288357382577635406) (lf 3342663) (lf 11879702673))) (node (node (lf 11611021453) (lf 1630403) (lf 1941613) (lf 17046683683)) (node (lf 303139) (lf 14832738445) (lf 16443416757) (lf 126459138850916)) (node (lf 876603) (lf 6376104027) (lf 3326229) (lf 876603)) (node (lf 29140480991253) (lf 53332488618016) (lf 3318163) (lf 29140480991253))) (node (node (lf 792713258540826760) (lf 125908377182341) (lf 7449927759) (lf 116560312827956)) (node (lf 88253503491431971867082756) (lf 16040714439) (lf 16846119099) (lf 88253503491431971867082756)) (node (lf 12685025453) (lf 68725987057741) (lf 3260711) (lf 12685025453)) (node (lf 1466535) (lf 486445941139456036) (lf 98965710602256) (lf 1466535)))) (node (node (node (lf 2483200005) (lf 16980091067) (lf 9076843046387410583718) (lf 15301640216)) (node (lf 14295670933) (lf 647245) (lf 59380607877168) (lf 1925187)) (node (lf 11745435815) (lf 5704933395) (lf 69826438225983) (lf 11745435815)) (node (lf 1071953480082833550) (lf 16980353229) (lf 3277119) (lf 1071953480082833550))) (node (node (lf 13745036271623) (lf 12617973936) (lf 15638257833) (lf 1335382)) (node (lf 103364428988556) (lf 6241787981) (lf 2056419) (lf 15301640278)) (node (lf 6789194545579406164104) (lf 8117540287063797563540) (lf 3187075) (lf 6789194545579406164104)) (node (lf 797232803100295312) (lf 15101321423) (lf 3260747) (lf 797232803100295312))) (node (node (lf 13758734477) (lf 55531042086981) (lf 8389501005) (lf 13087604776)) (node (lf 1351843) (lf 6376005711) (lf 2056315) (lf 139653278580836)) (node (lf 1433763) (lf 8255168603) (lf 3326235) (lf 1433763)) (node (lf 29140413874196) (lf 1153045214564942032) (lf 3309923) (lf 29140413874196))) (node (node (lf 936845489248239752) (lf 12027664488512300269574) (lf 69826438291535) (lf 126455917625396)) (node (lf 95119098552453) (lf 1712209) (lf 68727731888189) (lf 95119098552453)) (node (lf 15906218149) (lf 12839492372788973043788) (lf 3195179) (lf 15906218149)) (node (lf 1515689) (lf 130307497435301) (lf 123154966773776) (lf 1515689)))) (node (node (node (lf 11074084997) (lf 1548461) (lf 7047274597) (lf 16912449560)) (node (lf 2147688468) (lf 12175328519692063703106) (lf 811091) (lf 16913031292)) (node (lf 1035923583082487970) (lf 119860996235458) (lf 69826371108926) (lf 1035923583082487970)) (node (lf 3288719377) (lf 69825498701915) (lf 3178821) (lf 3288719377))) (node (node (lf 9739988966106397196292) (lf 17181376688) (lf 893035) (lf 15302156388)) (node (lf 120958896734348) (lf 7315628109) (lf 1859763) (lf 16912449622)) (node (lf 8560118009301034107016) (lf 9003002018649834291348) (lf 3260675) (lf 8560118009301034107016)) (node (lf 3959840787) (lf 1843297) (lf 3211601) (lf 3959840787))) (node (node (lf 11745239183) (lf 14295867589) (lf 110016824868412175078228012) (lf 125355600674856)) (node (lf 1351717) (lf 5302181903) (lf 8523833435) (lf 139653412798566)) (node (lf 1417261) (lf 14967070875) (lf 3178789) (lf 1417261)) (node (lf 9002857885867424759972) (lf 6913040483) (lf 3285391) (lf 9002857885867424759972))) (node (node (lf 1220629) (lf 14564253893) (lf 140203773452463) (lf 139650057355316)) (node (lf 125905424130181) (lf 53331750395921) (lf 68727664771132) (lf 125905424130181)) (node (lf 1433647) (lf 139103053766869) (lf 3326251) (lf 1433647)) (node (lf 4094124083) (lf 9003056068993060733092) (lf 15771762704) (lf 4094124083))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd0a271c44509c5 0x79a375c2730742 0x3ec0eec1dd095e 0x136428e41e78126) (w 0x1bbe18983448ddb 0x1bc627d849b0649 0xa42379c49b0a39 0xb2c02c46f5886e)) (q (w 0x1444254850c8597 0x144604581d48a1b 0xff61fe84ab0805 0x1052031c19500c5) (w 0xac2201c4b5097e 0xd1237bc3b70766 0x12b419b46f98946 0x12e419c4337867e))) (q (q (w 0x1bee2638507067f 0x13fa37ec313064d 0x7b40f046ff89b2 0x177c2b74701894e) (w 0x1c0e1ef840a8adf 0x1c16272852d0a15 0x1c12383c5e50b65 0xf52384c21d0992)) (q (w 0x1252385c3b90a5e 0x7dc304470d884a 0x1c4626c85188e1f 0xd0c389c49b0a31) (w 0x1c5e12f83348e2b 0x142238cc4d90a35 0x6c40ae471b89ca 0x1c7e12f83368e3b)))) (q (q (q (w 0x1c861b1844f0a1d 0x1c8e26484c70cdd 0xa7c2be85cf0b71 0xb8c38a472582a2) (w 0x87428542df85be 0x15142bf42e38992 0xc4c194457f82a2 0x1c9e25083f08e2b)) (q (w 0xce2394c4e902b9 0x185a395c395098e 0x135420c472d8856 0x1cbe11381e08833) (w 0x1cc626380970386 0x4ea399c4c10679 0x143239ac0d701b2 0x137c28e4737889e))) (q (q (w 0x1cee25183288e73 0x147a2bec57d02a1 0xb1c158473d88da 0xf641ed82ed06b6) (w 0x1cfe236840a858f 0x1324397474187be 0x884120472f8386 0x1d160c782368e87)) (q (w 0x7523a3c26507fd 0x178429d47498946 0x1d3600385790e97 0xfe41ff817708d1) (w 0x5c40bb813e8e9f 0x1d2c2da475188d2 0xf223a5c29f000e 0x17842da475386de))))) (q (q (q (q (w 0x1d5e24c83ee8eab 0xfe23acc3a30685 0x8a40ae475b88c2 0x9c0be42198432) (w 0x8a62a2854282fb 0x150e192849f07d9 0x4b22a2c1c70985 0x1d7e216875d81ce)) (q (w 0x2a2397c0930e5d 0x13ea03cc32700f2 0x13b40ae476189b2 0x1d9618083cc8ec7) (w 0x1a3b3c2f7079d 0x8e229dc53d0a76 0x128c193453d831e 0xf4051476983ae))) (q (q (w 0x1db615e84fa8ed7 0x19ea3b7c1c303bd 0x4640ae47718386 0x1dce05680bc8233) (w 0x7523a6c74d02a1 0x15e40a84775893a 0xc9c24d84fa8af3 0x1de624c83ec8eef)) (q (w 0x5722dac5b5053d 0x13fa111c2230426 0xe6c294477b8936 0x1dfe25d81e48efb) (w 0xeec3c0c0af06c1 0x5cc0f0478389d6 0x1e1e04581d68f0b 0x14723c4c46307f5)))) (q (q (q (w 0xdac192478b893a 0x14dc29a80068f1b 0x14de22687628a6b 0x1e1a3b1c4d70ef9) (w 0x14a23bec0cf01a6 0x81a3c7c4eb0776 0x13942904791838e 0x1e5613783fe8f27)) (q (w 0x13ea3cbc21b03c1 0x21c052479988a2 0x1e7624e84fe8f37 0x19a23cfc26f066d) (w 0x13f23d0c65b0746 0x172a3d1c459041a 0xebc383c29f0e0e 0x1e962768528875f))) (q (q (w 0x1e9e1ff82c907f5 0xa523d4c255066d 0x12841f747ab803e 0x127c20547ad83ae) (w 0x77a3d8c3470f5f 0x5c428484bb02da 0x1dbc01387008f67 0x1d23dac4a70386)) (q (w 0x11b428c47b780be 0x6440b781b68f73 0x88a3ddc23f0476 0x5723dec21d0dc6) (w 0x148a10fc215043e 0xf7c20647bf8772 0x16862f285a08f83 0x12123e1c0df03b9)))))) (q (q (q (q (q (w 0x11e439242ef85de 0xf8c20a447988ee 0x1f1e18483da8f8b 0x19ec37b47c98716) (w 0x114427e46f78cda 0x11ac138841a8f97 0x1f3e22883f28f9b 0x8fa3e8c363066d)) (q (w 0x17c0cb418f831e 0x1f5623585188fa7 0x1f5e298838f0a15 0x7c23ecc0ad040d) (w 0x2b405d47db89a6 0x1f7e23686aa8fbb 0xfca3f0c46d0e21 0x12fc0ef47e38f86))) (q (q (w 0x1a3f2c3fb0956 0x63c0f842298452 0x12a42538520831f 0x1fa60d386028fcf) (w 0x1fae266810503c5 0x14843f6c19303e1 0x78a3f7c4d309ca 0x11b424947858f0a)) (q (w 0x1f0e10487c28fe3 0x2fa3f9c46b0a51 0xf7c20747f58046 0x113c26b850e8fef) (w 0x1fee0d385e88ff3 0x180217ac06105e9 0x69c2f947fd834e 0x20060d385f88fff)))) (q (q (q (w 0x168a401c46d0821 0x9743aac29f0eaa 0x201e2288457100b 0x148a404c4b70801) (w 0x87411d480b8a6e 0x14942588526901b 0x8c0ba810a8a4b 0x18e17980628a4f)) (q (w 0x149a165c0250595 0x93c13e452781ae 0x120e224848284fb 0x47a18fc251063d) (w 0x1124242411f81b2 0x119e2238466890b 0x42a234c44708d1 0x35c083410b81ae))) (q (q (w 0x42606b8108820f 0x117a177c44905dd 0x12d4380445f887e 0x44e06881128e03) (w 0x70208ac0d10229 0x91412e41c181a6 0x9de123827684bb 0x3ba13cc24704f1)) (q (w 0x91412d40ef819e 0x11ee220847a84b7 0x3c21f0c44307c1 0x33c07940f1819e) (w 0x1d1e265874681e7 0x1ed23c4c4c50f11 0x132c3ca41ed83da 0x89611287b28f2b))))) (q (q (q (q (w 0x1d42163c24d058d 0xea416f4751888e 0x1ece21f880685bf 0x1a23cc44108f1) (w 0x14e400345418a82 0x1e29f80068a73 0x54229fc57502a1 0x15ec0a845758aee)) (q (w 0x15de2c181c082a3 0x7022bdc5850381 0x16c414f41c18b0e 0x16162d9829e8b07) (w 0xa7a2c3c5b7053d 0x16ec14f45b18b72 0x16ce2ea83e0853f 0xf822dbc5d907c1))) (q (q (w 0x174c1f045b98bae 0x138e2f384e287c3 0x14fa2c9c5e30b25 0x178c2c1453f8bc6) (w 0xf862f183e08b07 0x14e22b0c5e50ac1 0x17942ba45398bca 0x16162f285848aeb)) (q (w 0x158a2a6c5e10a99 0x17842b645638bc2 0x168e2f085a28adb 0x16ca2d6c5e10b59) (w 0x177c2b245b38bc2 0x16962ef85a48acb 0x542003c5df000d 0x177c2c341518bbe)))) (q (q (q (w 0x15562e785548b0f 0x169a2adc5cf0ab5 0x173c2e345a78b9e 0x15062e785408b77) (w 0x166a2d8c5cf0b61 0x16742b4459b8b3a 0x155e2ce85568ad3 0x153a2b9c59d0ae5)) (q (w 0x16742c8454f8b3a 0x15762ce855c8b23 0x320e0c59d0381 0xaa4006459d8d36) (w 0x946128800c8553 0x32126c24d0019 0x1a6400645c78c56 0x90e121800c8b9f))) (q (q (w 0x32127c24f0019 0xa8c006425384a6 0xab6156800c8547 0x322e9c6570019) (w 0x1a0c00645d58d1e 0x176634f800c8baf 0x322efc6a30019 0x1a4c00645e18d0e)) (q (w 0x1796307800c8bc7 0x322f3c68b0019 0x17c4006460f8cda 0x17c631782b0801b) (w 0x17c2005c00b0561 0x19242ce42b18c92 0x171e06685c68b3b 0x90a2e7c6470b9d))))))) (q (q (q (q (q (q (w 0x37412942438c5a 0x16de06a85b684a7 0xf822dcc0d50b71 0x3542d943e181aa) (w 0x174e31285d28b67 0x175a2eac63f0ba9 0x19342ec45d78c66 0x177e32885de8bb3)) (q (w 0x178a2f0c6370bc1 0x181c2f245e38c86 0x179e31d85e68bcb 0x322f8c6290c1d) (w 0x1324112400d8bd6 0x17ae12287b2844b 0x1002307c0e70f59 0x39c1f9462b889e))) (q (q (w 0x39c39381d28c5f 0x6f40dd874c8c93 0x7640ea80e50caf 0x1a0e26a84168cdb) (w 0x5e428546878236 0xb2425c868b88ce 0x1bec2638339066e 0x11b433b468f870e)) (q (w 0x1a6607d81e28d27 0x1b5a34dc42b0ce9 0x1a2c283469f8856 0x1a8e08d84148d17) (w 0x1bee0d3803d0265 0x8fa393c0e703a5 0x1eb611d8219035e 0x1c9a3d9c2550679)))) (q (q (q (w 0x77a403c7cb093a 0x167c12d480f804e 0x77429380be9023 0xfbc24c84fa9027) (w 0xc5c18a874a902b 0x205e17e83ce8e97 0x1ca239dc73b03a9 0x1ca6286850b02e2)) (q (w 0x1d3240cc77509fd 0x148a3a6c10f0222 0x5dc085481b89ca 0x12ec0ef81e1004e) (w 0x4b240ec50d0a16 0x57240fc0df021a 0x8dc410c1b3035e 0x20960cc82369047))) (q (q (w 0xa7a39cc39f0e71 0x143a413c2f905fa 0x1440f284670976 0x20a605f8527009e) (w 0x1c861e78721092d 0xd62415c1c50fb1 0x1104249407980f2 0x33c096482d887e)) (q (w 0x7cc11b482f81a2 0x16c42ed845e9063 0x42c0b682369067 0x7cc3b781e1004e) (w 0x20d626481210386 0xf2a41bc3650649 0x203241cc365073e 0x524117483b83e6))))) (q (q (q (q (w 0x7cc3b7422d845a 0x20f62358494845f 0x42a40bc36b102d 0x3a412d483f82da) (w 0xdda420c3ed07de 0xd3c421c5830b86 0x211e1ca850e908b 0x20d2424c0970671)) (q (w 0x1fe428c4835844e 0x1c92425c4910ff3 0xf2423984e106d6 0x213639c851f0a3a) (w 0x213e373800b0bbd 0x134428c04500ed 0x2156296881a90a7 0x8aa42bc363064d))) (q (q (w 0x1da42cc59b09c2 0x134022800b060e 0x10fc220849090b7 0x3541f7863c90bb) (w 0x11441f6485f819e 0x92c346869d10c3 0x13f43704863848a 0x1f2a432c43f088a)) (q (w 0x1ac4354886789b2 0x21ae2c4820e90d3 0x2052436c2010a7e 0x21aa437c45106da) (w 0xbf426d82010b06 0x125c28184fb05f2 0x20b4437845101c6 0xb841e6420186da)))) (q (q (q (w 0x20b4413829f092a 0x136c3aa884090e3 0x111443647558932 0x13ea436c50309f6) (w 0xec12d4873888a 0x1bb243ac13307e6 0x11ee23d857f03fa 0x38c23d8149041d)) (q (w 0x177442083df10ea 0x160c2c285910b3e 0xd9c1e383c110e2 0xbf43aa87cb09f6) (w 0x114424b849305f2 0x13fa23dc82d105e 0x1342f045dd89ba 0x1a9404b821b017e))) (q (q (w 0x17d4436836306da 0x7240d3819d0346 0x1d5635b84510c6a 0x1afc3aa820108f5) (w 0x10c40e488630d6e 0x1fc19d4201906a 0x11c4087840c88f7 0x60c0c2851a8eab)) (q (w 0x92412283248307 0x2106296871a906b 0x16f2438c01907e5 0x8a42d445bd8b06) (w 0x21d6122801904b6 0x21de0e181f303c1 0x21e629a854b0121 0xfba3e9c11d0fa5)))))) (q (q (q (q (q (w 0x86c418487b8886 0x21ce21f887290fb 0x150a43fc1630a05 0x13ea2a1c45b04ae) (w 0x220622d82b50ef2 0x220e0c281810f81 0x221601d80890149 0x102a443c3df07dd)) (q (w 0x222e16d888985c2 0x2236264821d10ed 0xfb2447c2b504b5 0x3a4438489187be) (w 0x132410e876e90e3 0xafc1f9489383e6 0x8ac28d48958576 0x79425d850a912f))) (q (q (w 0x111422085189133 0x1b8438486e49137 0x227e10d81dc913b 0xafc1f648a183e6) (w 0x226626488989147 0x141a452c4cf0d61 0xb6428c48a7889e 0x21ea454c3a5079a)) (q (w 0x58c27e487b887e 0x1de427e48ab88ba 0x22b6015824c8ef3 0x1d5e22e87571155) (w 0x21fa455c00b0ba9 0xec099487f82ca 0x132445248af81d2 0x87432687bc914b)))) (q (q (q (w 0x22c604b833c8f7b 0xfb2456c0d71159 0x146a459c43f0886 0xae437848b589c2) (w 0x136c27f48b7856a 0x1af400585e09173 0x22f604b88769177 0x22f245fc3150649)) (q (w 0x1ca45ec4cf0436 0x12dc20948c1809a 0xe941cf85b09187 0xe941cf85b4918b) (w 0x20de18a8836918f 0x77a17fc2ff079d 0x86c464c0db01ae 0x233615a83ec9197))) (q (q (w 0x782467c4db09f5 0xc2c147480f901e 0x782131c04504c6 0x1212468c0970446) (w 0x7d432f48d385d6 0x235e04b81e491ab 0x9da445c88b0799 0x169c2ed48d98066)) (q (w 0x95c37845a784ba 0xb54205445b88b6 0x7c22edc88b05b2 0x22419546f1822e) (w 0x11ac206488b84b2 0x2376132810a91b7 0x237e1db830507b1 0xcda406c5311019))))) (q (q (q (q (w 0x2c2e948e1870e 0x2396215865e91c7 0x125a473c52d0f25 0xc041e748e98602) (w 0xac1fa810a91d7 0x237613388dc87eb 0x23b629a859f04b9 0x2152477c4250fe1)) (q (w 0x100c0f848f189a6 0x237646e833691e7 0x23d610a8821047d 0x23de11083950e09) (w 0x146247cc08b064d 0xb7c17248fb88e6 0xb9647a823a85bf 0x8ec2928191043d))) (q (q (w 0x99419a48f5847e 0xd2c46e48fd8696 0xe1c28648dd83c6 0x1fae04987ea91ff) (w 0x24061ef841f07dd 0xc9a481c0930ba5 0x218a1aac34f06aa 0xca2431c68d0856)) (q (w 0x241612282490116 0xce2483c4d90949 0xcda19cc3350052 0x142a484c09504ce) (w 0x10ac1f6490b8442 0xfc2486c24b048a 0x91c3ac490f885e 0x91c1a349118492)))) (q (q (q (w 0x39c48749138492 0xcea487c24b048a 0x41a19dc4cb04ca 0x884286491582ee) (w 0x3f40fc81dc922f 0xfde1fb833c9233 0x149248dc21b03c9 0xef4292491d8772)) (q (w 0x211e2638846923f 0x119a490c8210479 0x13d41f642c98592 0xbdc1cd83d09247) (w 0x249613283f887a3 0x1c62493c0c90ec9 0x86c48c492988da 0x24ae01e80a49233))) (q (q (w 0xffa496c17b08d1 0xedc1e9492f87c6 0x24c626388f6876f 0xbae17482eb0a49) (w 0xb1419a84b90a0d 0x4ca160c4c70582 0x37c1fe493381e6 0x24de1b68324926b)) (q (w 0x12f41ff891507f1 0xbdc1eb4915895a 0x91c39f49398736 0x134c294473f8496) (w 0xe1c26383349277 0x24fe0dc81d4927b 0x41a4a0c56d0229 0x1fc3cb494382ea)))))))) (q (q (q (q (q (q (q (w 0x1a1a4a2c1f30386 0x11c09d4947886e 0x2c2eb4949886e 0x7140ef494b8d5e) (w 0x6ac38e494d81fa 0x253e26a81f08e3b 0xa7a4a8c313068d 0x15124a9c2bf069e)) (q (w 0xac083454589aa 0x255e1f1868692ab 0x84217ac30705e9 0x62c0fe81510b1a) (w 0x214046822892b3 0x187400585e492b7 0x12cc29587be92bb 0x7409b495f8972))) (q (q (w 0x195c0ea401d804e 0x258623284008caf 0x14224abc43512ad 0xe1438b49638442) (w 0x25960b485028e2f 0x6560ca82f30905 0xbce106896503a5 0x171a4b2c4bb031d)) (q (w 0x114442f49678126 0x1a624b5c63d12d3 0x1cc24b6c4cf0132 0x236c320473183ea) (w 0x25be11181dc91b7 0x241a4b8c4511029 0x1324318864b0626 0x25ce06a80d3099e)))) (q (q (q (w 0x25cc0f180fb0b8d 0x25d64b381f50386 0x45c2e380fb12dd 0x25d432784d303e2) (w 0x7d40e18645019a 0x1e5a4b7c63512ce 0xd124bac1c3094e 0x1f124bbc5290736)) (q (w 0x70c3cb47c5823a 0x193c18989768f2f 0x12a426789730c62 0x25d40e187ed0f2e) (w 0x1e5e0f989670c6a 0x25bc3f6c4310c45 0x1c4e389834492cf 0x259c4b9c825105d))) (q (q (w 0x88c0f9896f0c46 0x1e5e06687970c8a 0x259e1c584670a11 0x1f9607e84390fc9) (w 0x14624b7c9730c45 0x1bf24b9c4d90746 0x1344291497586da 0x18f4215896892f3)) (q (w 0x1334109894c92d3 0x122c27d494d83f2 0x19041b1882f081a 0x10e4219833d0c46) (w 0x3444b584cb04ca 0x1fc06a84a50622 0x1e5c31380d303ae 0x20be318841d019e))))) (q (q (q (q (w 0x103c24483410791 0xf8c3208425081a 0x18f4265826507f2 0x13ec31c844f08a2) (w 0x35406883630712 0x132c132833c92d7 0x20bc4b5896912f7 0x1fc06a84a50622)) (q (w 0x33c069863103ae 0x1d3a417c7970c4e 0x9944bd83e30726 0x10ac320863d0996) (w 0x13c420e8645084a 0x1d1c07f85c692d3 0x107425e842b0c7a 0x25a403f81d68b8f))) (q (q (w 0x189c06780d30b8e 0x12422e3c7ed0f2e 0x11ac138829105ee 0xd41328977068e) (w 0x134c0fb8623025e 0x13d442f80cf01a2 0x189c06780d303a6 0x193c24d84d70f2e)) (q (w 0x18c441785c709b2 0x19044ab896e8c47 0x25dc138846b081a 0x134c06a80d1068e) (w 0x74c10484f510be 0x1e5c31380cf01a6 0x1364327849b09ae 0x188c318882f0b8e)))) (q (q (q (w 0x10cc46d89768c47 0x74c27a885f09a6 0x136432785c70c46 0x34441784d70936) (w 0x189c06a80cf01a6 0x7c2068c6310f2e 0x1df430240d5838e 0x3463cb862701a2)) (q (w 0x13d63cb877d0c4d 0x119a2e3c2090e6d 0x1812311c2d102f6 0x34c0eb44f589ea) (w 0x18163cb8627019e 0xcf231ec3950a15 0x1fc3d446418972 0x18f6272863c8e6f))) (q (q (w 0xf6a0d6c1ad0f6d 0xadc1bb477d85d2 0xcf449082ca8f53 0x143405684b902f6) (w 0x88405f80bb0a16 0x1914066860500fe 0x18c41c38531098e 0x336068864b09ea)) (q (w 0xd142c9822b0de5 0xe8c0e982110b12 0x33c06980cd0c72 0x3440a681470286) (w 0x1d62066c7970c4e 0x33e45482d50936 0x1f62069c4d50f89 0x23dc3274143838e)))))) (q (q (q (q (q (w 0x13d431884c7019a 0x239a066c0d10c96 0x1f3438940d189a6 0x13540f884bf0692) (w 0x20620a6c3a3028f 0x10843fb44f586da 0x33606686348c0b 0x16ca2dcc24b0b71)) (q (w 0x92c2db45b38496 0xf8612583e08b6f 0x1832313c2d11259 0x10843e04631920a) (w 0x18e626588fc8c6b 0x254a160c2c30581 0x107c3a04645887e 0x116e1b8845a8c97))) (q (q (w 0x20ca327c4cd0fc9 0x133c4684741887e 0x1e5e264881c8eb3 0x21823d6c5310f59) (w 0x5843ab47b78856 0x1e163c288dc8eaf 0x22022a1c3710a85 0xdc445b47c5856e)) (q (w 0x1e1626787848f9b 0x1f96214842f0d9d 0xdae1b2836b053d 0x143444c84b907ed) (w 0x25c11383950a16 0x5dc164833c87ef 0xb8c44c850d0972 0x131c1ca8097044e)))) (q (q (q (w 0x188e31180be8593 0x220c09647ed8a1a 0x44401c812e8fef 0x20be06688ec903b) (w 0xd1a419c30d07b5 0x134c40d485f8636 0x1394296897890c3 0x220e36988aa9103)) (q (w 0xeb244cc02f0225 0xc92455c5850b96 0x8a4417829f06d2 0x1db419248b7819a) (w 0x152c04748d186e2 0x3ca2a5c0cd0a6a 0x11fc29448db82c2 0x17fc005800c91bb))) (q (q (w 0x1df63be83d491db 0x23de0c081890929 0xf5a47dc49b11f5 0x1f6a47ec305076a) (w 0x183a482c1f70236 0xc8c31749218116 0x10bc22888150c1e 0x5943a0492d81ce)) (q (w 0x14620b2c491092a 0x9e24a9c4df074e 0xea439249698b5e 0x14424b5c0cd074e) (w 0x14ac43045118376 0x12ac25e833c8a57 0xf3415b83ca92df 0x11e6066847892f3))))) (q (q (q (q (w 0x19b2426c0cd1099 0x3343a6466d819a 0x14d606685348e9b 0x14e2003c0cd000d) (w 0x3343a54539819a 0x8a606682288e97 0x150229dc0cd0a75 0x3342be4541819a)) (q (w 0x15fe066857e8afb 0x14fa2bcc0cd0af1 0x3342ba453f819a 0x54606681508aeb) (w 0x1c92436c0cd10d9 0x33443c4725819a 0x21d6066887490f3 0x195a4acc0cd12b1))) (q (q (w 0x3344ad4657819a 0x1ea42c385c4819b 0x46c21a84148f53 0x14d42a3495b87c6) (w 0x159a020c0410a8f 0x44a4bec0f10a82 0x179a4bfc5790ada 0xa7a4c0c6c90016)) (q (w 0xe0c4ae49838452 0x7443bd4985872e 0x25724c3c36d0656 0x239c40d835b05e2) (w 0x210438482cd0a5a 0x1032384c21d0992 0x134c38448418942 0x4f402385e48e13)))) (q (q (q (w 0x7c09c4989886e 0x5e405f498b827a 0x36408c498d82f6 0x160c2e183728233) (w 0x75400b897c931f 0xb5c248497d83a6 0x1dba4c8c4730a32 0xe742da499383ea)) (q (w 0x7d44b649958742 0x265e073876892db 0x14224ccc08b0c39 0x266e223844d098a) (w 0x256a4cec20b0e49 0xdb4193499f89aa 0xdb428686e29343 0x24924d1c44706c6))) (q (q (w 0x112c22384cb0866 0x26961d186ec924b 0x167a4d3c9250da5 0xc8c44781890a7e) (w 0xfcc24b8493002a 0x20543af81330c1e 0x1144403820d0416 0x39c09949a981ce)) (q (w 0x16d42d682789357 0x11342648508935b 0x32447549af888e 0xd8c4cb888291d7) (w 0xaac153850d1336 0xfe24d8c447055e 0x112c22382650996 0x26d604580a09367))))))) (q (q (q (q (q (q (w 0xc924dbc10d03e1 0x13fa4c3c36d130e 0xc5426d832703a2 0xbf417c8987100a) (w 0xdb4294839b0792 0x16124c3c9810a66 0xc0c04285bf06aa 0xb5c018849f116e)) (q (w 0x1044206851908ae 0x11b43f884d9092a 0x261c1df852f0dce 0xaac1538449089a) (w 0x1b8c34b843d055e 0x1abc096813101ca 0x132c26289b70cf6 0x66425384af099a))) (q (q (w 0x6dc0328665084e 0x8d40ac81550da6 0x266438a88ba930f 0x8bc33d82650d5e) (w 0xaac153815507ea 0x1aba117c255055e 0x1fc35e89b30e2a 0x8bc1fd895510ee)) (q (w 0x112c223815504aa 0xfd62de8302845f 0x254c1d183a90572 0x11b43f88713092a) (w 0x2da2dec697087a 0x1b9c26985290186 0x1af4224844d0b7a 0x109c2ce80270046)))) (q (q (q (w 0x8bc200866500ca 0x6644c3844b088e 0x1b4c0ac8155036e 0x82411d40658466) (w 0x134c29040c38dfe 0x30c4c3c6e7045f 0x1abc224844d06da 0x2666110899a8187)) (q (w 0x2472061c0c30dc6 0x1bbc35e49b98892 0x1b9c292839b1377 0x11241b184ff09b2) (w 0x1b8c11d82090d5e 0x125449c8518937b 0x26e4373846d09b2 0x8ec11086e3137a))) (q (q (w 0x30e21380c30d92 0x254c19280191009 0x1a5c21e83130dfa 0xf5c1b188bb08da) (w 0x115c17b839b05ae 0x13643f884950a32 0xa9c4dc86e708da 0x199421382af0556)) (q (w 0xe413b49398d5e 0x43c098841112ba 0xe7c46387250b5a 0x115c22c81fd05f2) (w 0x1bfc4b984950a32 0x11b426c89290fe2 0x10f415782ab054e 0x261c4dcc4270d2e))))) (q (q (q (q (w 0x1b8c49c89811346 0x1abc06182311336 0xa9c224844d0332 0x199436982af0556) (w 0x99420040c380ca 0x132c22584471273 0x1124226822e930f 0x12541e089b8845f)) (q (w 0x136423684270a32 0xbdc1a583d89337 0x136428c84950736 0x266c4c049a38dc6) (w 0x11b44cc86e31346 0x664061822f0dce 0x109c15782ab054e 0x19603286650da6))) (q (q (w 0x7c2061c4590e49 0x26660e1811f823e 0x19ec269840502b2 0x1144332890101ce) (w 0x8d4032852d0dc6 0xabc45d499b845e 0x26c24d1c2a70556 0x26bc357867b0116)) (q (w 0x19ea4d7c44711fe 0xf409849b183e6 0x26fe10d81de9373 0x26fa3dac21b0f69) (w 0x266425387b50216 0x10140ac81550386 0x16f23dac06507ca 0x1942118199007a)))) (q (q (q (w 0x268c4cd86e70cca 0x108c0cc81330c3a 0x196332806501ce 0x26c22dec7b50cf6) (w 0x7dc032c5bd00ca 0x239c25389628b7b 0x113422484470a5a 0x266621c89b28f6b)) (q (w 0x24ea4cdc07f12f5 0x257406483cd0736 0x8bc29789810602 0xabc15581b511da) (w 0x11342248065054e 0x111c2268962845f 0xc0438649638dc6 0x66429889811347))) (q (q (w 0xabc15581b511da 0x1b9c032846d054e 0x26dc3e049b1845e 0x129c25784c51106) (w 0xabc15589b112c6 0x1b8c23685bd054e 0x258e11786e7084a 0x10e44d989bd07ad)) (q (w 0xbdc18086d30d92 0x1fc4386839b08a2 0x1364278846d0f72 0x16f411786e7084a) (w 0xabc15581b511da 0x258c0cc8065054e 0x201400d81d89363 0xeac37e871509f2)))))) (q (q (q (q (q (w 0x22c1aa85850b96 0x26cc32786af0cf6 0x115c17d86d30872 0x1ee43f8870d08a2) (w 0x10f42128533077e 0x13c42368697088e 0x8cc4ae86e709b2 0x16f411789631362)) (q (w 0x66403281b511da 0x19615782ab054e 0x4340738771129d 0x1482117c1310266) (w 0x1edc37142fb89a2 0x24941c382551106 0xc4c01a86af052a 0xe6c1a18131093e))) (q (q (w 0x10c418683db07b2 0x46c1388665036e 0x135420a8413021a 0x1af40ac81550332) (w 0x19436d84490896 0x55615382ab055e 0x104c0acc2710691 0xbec37383a309aa)) (q (w 0x112422586bd089a 0x260414ac0650db6 0xa9c15582af02aa 0x16f64a886ae82ab) (w 0x1af414a86c90696 0x1354209429584e2 0x1b6c2258155052a 0x25a20aac44900ca)))) (q (q (q (w 0x1d8437142958452 0x219a327c363070e 0x1dbc3b8c6e30412 0x37c33d889303e6) (w 0x1b8a476c12d0ebe 0x7cc284867b1352 0x23b4086814d0462 0x1b9c223843d0332)) (q (w 0x112403286db05f6 0x56420d4231889a 0x1bbc357450989aa 0x4343af867b099e) (w 0x199444182310a12 0xa9c0cc84370866 0x107422582af0556 0x1b6c17d86e70746))) (q (q (w 0x22ec226844900ca 0x8c615782ab054e 0x7cc26487710475 0x220c3af88ed0cf6) (w 0x43409a86650866 0xabc15582a70332 0x19436d82fb0dce 0xbee20e844d0892)) (q (w 0x1af41ec839b0691 0x1b2413882850506 0x112c17d841b0462 0x112403286db09aa) (w 0x10dc36d415582aa 0x11ec0eb423180ca 0x220c4a880e70d5e 0x10cc14282810d7a))))) (q (q (q (q (w 0x70c33d82310cca 0x9c40dc84af0982 0x112c224841b129e 0xaac1578155046a) (w 0x19436d84d5054e 0x774049859c8463 0x10cc441875f0cf6 0x4d4332812d01be)) (q (w 0x8cc0cc8231021a 0x55403286db046a 0xa9c15582af083a 0xda41b683f4826b) (w 0x1ddc118c697087a 0x116c24b849305b2 0x132435786e308a2 0x135420a4281899e))) (q (q (w 0x1b6c224844b026a 0x135436d428380ca 0x24942de428580ca 0x112420982710d7a) (w 0x1fc14042fb8896 0x39c33d876f03ba 0x8bc096803d01be 0xa1417d88830856)) (q (w 0x6643328283021a 0x4d40aa82350466 0xabc4ae80650db6 0x1a8a0aac2a70556) (w 0x8be26a84490896 0x19436d813502aa 0x4d649286ae80cb 0x5561fd895507f1)))) (q (q (q (w 0x239a119c31b0949 0x1d2c192428189a2 0x1a5c21e83a50782 0xa161dc85288507) (w 0xa9e0b3816b07dd 0x2ea155c2091325 0x7c2157c0bd0042 0x6f43a642fb895e)) (q (w 0x14ec463447b8376 0xfe2a3803e8b7b 0x151e26d836909f5 0x74a351c3410949) (w 0x11c4392475f81be 0x114407389008edf 0x239e26c84fc8ee3 0x1c92476c5410ae1))) (q (q (w 0xe8c1e4495583fa 0x25a6045873a92c7 0x41a4d8c4db0e49 0xd9c1e449b3804e) (w 0x26f63a58326936f 0x14624dfc1bb03a5 0x7624e0c3a508ee 0x2824e1c0e70116)) (q (w 0x9641f849c58106 0x9d430249c781d2 0x22c04f46058222 0xb5447d83429393) (w 0x14c411089ae9397 0x4cc01e80ca935f 0xa7c392855d01c6 0x10c434b843d06d2))))))))) (q (q (q (q (q (q (q (q (w 0x10f44d449cd8c3a 0x19ea4d4c6650862 0x1abc4d489cf917a 0x264437681fd139a) (w 0x11d426c84fb0f96 0x114424b87c50926 0x187436489af0dc6 0x20c24e6c6650862)) (q (w 0x24b44e8c67b00ca 0x1f144e6834f131e 0x264434b843d092e 0x114427d87cb0412) (w 0x1b244d786e309b2 0x273630e86650862 0x156e2be855b0195 0x10f437689d383fa))) (q (q (w 0x26bc37184d90f96 0x6740d3861d0d92 0x275633289cd0346 0xa7c4ebc55d0195) (w 0x276e34b843d13b3 0xaec357862f139d 0x69c4c889db06e2 0x136422884fb069e)) (q (w 0x10c436489af0dc6 0x19944e689d50c3a 0x144443e867a939b 0x10f41b489cf8e4a) (w 0x13fc4eac0650d2e 0x11cc23a84d90c3a 0xd6404180a893b7 0x1c942aa8315064e)))) (q (q (q (w 0x276c0fe84f90afa 0x116422b89250d5e 0x1bb434b843d092e 0x136428c847308ea) (w 0x8c24eec4310c3a 0x1c940b38133007a 0xadc34b843d06d2 0x13f40fe81350463)) (q (w 0x11cc4ee848909f6 0x1364376851908ea 0x10c436489af0dc6 0x2734369861d0cca) (w 0x27409949dd8db6 0x95406f871513bf 0x10cc1fc83fb0d7a 0x2494357844b088e))) (q (q (w 0x1c9410585108897 0x133433d808b06aa 0x11d423986af0896 0x1254492845908ae) (w 0x187434b843d092e 0x61c4dc49258862 0x157438c89d50196 0x13f432284590912)) (q (w 0xb5c26c86970dfe 0x1b244d786e30f9a 0x24ca4f0c4310c3a 0x157c00c809d0116) (w 0x1c9429f88bf06aa 0x26f22afc697087a 0x4c401d8039013a 0x116427c855f030e))))) (q (q (q (q (w 0x10f428b81fd0926 0x145e218861d0d2e 0x172c25283130755 0x16c42c281ff0b72) (w 0x122427d834f0462 0x278428b871908ea 0x136434b843d0f9a 0x1b4c36d892505ae)) (q (w 0x10c436489af0dc6 0x1b6c4ee81350c3a 0x157e4e686d30cca 0x26bc371851713c1) (w 0x145e16b861d0d92 0x17fc03b80230b39 0x37c0998035007a 0xbdc28b86af130e))) (q (q (w 0x1ee4386892908ae 0x1942af846d0fe2 0x1b244d786e309b2 0x1b4c30e86650862) (w 0xdc44aa4517939a 0x122c27d84fd06d2 0x10f4376851908e6 0x19122afc4d90d2e)) (q (w 0x1a5c37f84fd13ae 0x274a492c55f09b2 0xd3c4ec4933887a 0x24cc38c848b09f6) (w 0x136434b843d124a 0x6740d1855f034e 0x187436489af0dc6 0x26f61d486bc92ab)))) (q (q (q (w 0x274e22b837109f5 0x13642af89bd12aa 0x187436489af0dc6 0x1b6c09a81a3033a) (w 0x24cc49241358da6 0x187436489af0dc6 0x26f40d1819d034e 0x1b8c26c87b91252)) (q (w 0x249630e86c9135e 0x7cc0e181db0f09 0x263a0edc67b1062 0x10f437f8785869e) (w 0x165411549558d2e 0x27760fe89d78aea 0x24944de843d12aa 0x1ee4494849108ae))) (q (q (w 0x1b8c26c813508da 0x187421886c9135e 0x145c0d1819d139a 0x24cc27e41358cca) (w 0x4d4246848f0e32 0x145c0d3819d0346 0x1b244d786e309b2 0x146209ac61d0cca)) (q (w 0x26bc37184d913b6 0x155403c45178c3a 0x7f4392857d062a 0x10f422c851709f2) (w 0x11cc23a86ed0d2e 0x26bc37184d90a32 0x7f411840798c3a 0x187427d84fd092e)))))) (q (q (q (q (q (w 0x115c03c45178862 0x146423a84730a2e 0x26bc37184d90dda 0xd3c4e740798c3a) (w 0x19434b843d0dfe 0x145e36489af0dc6 0xd542c4808b041d 0x1a5c21e87250a7e)) (q (w 0x249410589d0924b 0x116423a85170412 0x26bc3718497092a 0x1b2403c861d0862) (w 0x24ce01e83028a2f 0x16fc4ea81870262 0x10f437f834f0b0a 0x122438c84590d2e))) (q (q (w 0x10c436489af0dc6 0x20419349558c3a 0x20c43a588b70cf6 0x24940c381310072) (w 0x255410484f903fa 0x114422c84890e32 0x1b8c0328697087a 0x187421886c9135e)) (q (w 0x82c418867a8e97 0x82423a823112ab 0x1d2c27d84fd0926 0x1b8c26c80650a2e) (w 0x18742188885135e 0x1252118c6c900f2 0x8c228bc2d708e6 0x136403c851713a6)))) (q (q (q (w 0x10c436489af0dc6 0x11444d340798c3a 0x16244d4820e8463 0xcda3a5c43d0a7e) (w 0x19ec12a80970696 0x1d2c071820d07e6 0x7f44d386650862 0x11d411884fd0c9e)) (q (w 0x1bb43dc85190db6 0x19944d786e309b2 0x1b6a3a5c6af0c3a 0x269e23682318462) (w 0x1e1634b843d0f09 0x261a4d4c43d13ad 0x61c09689cd81be 0x1e1437f81fd1352))) (q (q (w 0x115c36989a70e32 0x26bc371845108b2 0x1e43a585170d5e 0x10c430e86c9026a) (w 0xadc4c747858cca 0x1e1427d8497069e 0x10f403c874b0a2e 0x26bc37184d90d2e)) (q (w 0x187433284310d92 0x275437f4079826a 0x4d40fe8924826b 0x122c22b8719137a) (w 0x1b8c0d1819d0abe 0x249209ac61d135e 0x13f41b8820912aa 0x157c09a899109f6))))) (q (q (q (q (w 0x26bc37184d900ca 0x68c0ce861d0862 0x74c0ed41358d92 0x1c94101898701be) (w 0x10f437f8363069e 0x68c0ce80650d2e 0x1b4c22b81350d5e 0x122c28c871908a2)) (q (w 0x26bc37184d900f2 0x2774332861d0d92 0x1c640d1819d087a 0x26bc37180790916) (w 0x26f430e86650d92 0x1b8c26c848b0a32 0x1e430e86c9135e 0x277427e41db8cca))) (q (q (w 0x19944d786e309b2 0x674376843d0c3a 0x19944d786e30346 0xc341e945178c3a) (w 0x193c28b839b0696 0x17fc09a86af03b6 0x1b243328079034e 0x1324288867a80f3)) (q (w 0xd8c1b2850f0e4a 0x113423a84890792 0x187434b8447087a 0x277a09ac45308aa) (w 0x126c192832707d6 0x76e24a8519078e 0x10c40ed84730269 0x1c9209ac61d0442)))) (q (q (q (w 0x80423a867b0a22 0xe7c1d283a3092a 0x11542298135078a 0x187434b843d07ca) (w 0x22440241358862 0x126c26f8325064e 0xbf417c84890a32 0x187434b843d0792)) (q (w 0x112c23686da86cb 0xd941e284950897 0x1b4c262850f06c6 0x111c2268221026a) (w 0x4c209ac4310c3a 0x214c2ce4517830e 0x1d9417b85ff0abf 0x193e032859d879a))) (q (q (w 0xe8c10089c30cf5 0x1d2e30e83e50c9e 0xf2c1b182210a1d 0x1c823c2c447089a) (w 0x4b2492c44d0442 0x5a41418133005e 0x249417e8741100a 0x1b4c2628785074a)) (q (w 0x4d441c88850e96 0x10c430e8697087a 0x256442641358dc6 0x10f40ed84750912) (w 0x4d40b584310d2e 0x22c4cb41db8c3a 0xf0c1d182010cf6 0x76e1f2861d03b6))))))) (q (q (q (q (q (q (w 0xe8c10089c90cf5 0x18741f281db0c9e 0x1254225872083b7 0xe7c1d2874105fa) (w 0x1314287836306ca 0x8240b581db0da6 0x1a5c223844d026a 0x4d637184310c3a)) (q (w 0x213428c84e113ad 0x76e03c8697087a 0x22d433d81fd0a21 0xe941d187250402) (w 0x114c34b843d073e 0x19ea141c61d07ca 0xcac03f808b111a 0xafc1e743658786))) (q (q (w 0xa0c0b282bd06ca 0x123c0ed839f074a 0x4d40ce81a30916 0x10c430e80790d2e) (w 0x211a09ac6e30cca 0x596223844d0442 0x4d609a86af0dc6 0x248433d86ef0401)) (q (w 0x1942af41db87ca 0x125c18085ff05ee 0xe8c35e42838862 0x137c270872486cb) (w 0xbf417c848d0a32 0x143a1cfc697087a 0xd8c3698221098a 0x11341cf83c903b6)))) (q (q (q (w 0x1b8c218861d088e 0xd9414181a3033a 0x76c0b286ae83b7 0x199403c81350dc6) (w 0x14cc032823c826b 0x8241df851309e2 0x76e1b686ff02cb 0xd9426c87b90461)) (q (w 0x13f20edc1db0d5e 0x4d426c81db02ca 0x1134142407980f2 0x1b9c09ac4d30892) (w 0x76e364807902cb 0x8c6224844d1275 0xa0e1cd80790dce 0xa1626d834f09f5))) (q (q (w 0x4cc04e86f903ad 0x39c4c386d286cb 0x22f433d836501be 0x199421889bb0d5e) (w 0xd9c41343658c3a 0x1b8a1cfc3cb079a 0x111e03c86e70f6a 0x76c03283650b39)) (q (w 0x8c2141c2830d7a 0xb744ce42318736 0x1a5c21e849109fa 0x1b4c4e681d286cb) (w 0x126c1b2845109f2 0x6741a283490df2 0xd9c4dd86af0346 0x111c21883c906de))))) (q (q (q (q (w 0x19ec0ed86650506 0xd964dd86af117a 0xf1c27d84dd1361 0xd9417e82f9091e) (w 0x6740ed8697087a 0x199414184470346 0x13f4105867a86cb 0x123c39284dd117a)) (q (w 0xf344bc836705f2 0x26ec35783650796 0x6740ed8697087a 0x199414184470346) (w 0x137410584fc83b7 0x76e0ed86bc8507 0x76c118c2310dcd 0x10dc117407980f2))) (q (q (w 0x1940fb874283b7 0x1b24371853100f2 0xd960b18724845f 0x76c36d87e102c9) (w 0x59611786c900f2 0x1c4a223c1db00f1 0x111c36d844b88da 0x95438a44478d7a)) (q (w 0x111c06886e68a23 0x96a2afc6e30892 0x1edc00d888f0ea6 0x1b4c22883df1202) (w 0x8b42ca85a11332 0x59435781db0db6 0x111c4dd80790abe 0x13f424d897682cb)))) (q (q (q (w 0x112422682370412 0x7dc269855f00ca 0x2664369845100f2 0x1e435e86ef0d5e) (w 0x157c0b286ed0dce 0x161c2e2837482cb 0x111e1a583d283b7 0xaec0ed444985ee)) (q (w 0x1af41d18230889b 0x8be117823182ca 0x21f22afc30d07ad 0x125a2cec67b00ca) (w 0x116407845a1856e 0x7643e584fd0036 0xa7c2b482370412 0x1a5c21e84d90752))) (q (q (w 0x8bc0b2812100ca 0x22c4b4807903ee 0x13f437f8457131e 0x124222cc2370412) (w 0x17fe22b84fb056e 0x13641d483a708b1 0x10f40fb81350dce 0x59403c80650d2e)) (q (w 0x8bc30e86bd0d92 0x82449f40658b3a 0x209c22b849080f3 0x1961188064826b) (w 0x245a0b2c31311a1 0x1e7a117c531071e 0xe2419b4231812a 0x116624c840c887b)))))) (q (q (q (q (q (w 0x8422cec46d0f72 0xbfa30ec53f0b12 0x88411e42ff86de 0x61c0c5840c8c9f) (w 0x19ee0b584968ccb 0x4c234bc0390141 0x9e401886af8066 0xb8416b84948d7b)) (q (w 0x1b4e22882848d93 0x4ca295c3b90a55 0xb6c1a346db8036 0x1b9e0b3857c8dc7) (w 0x1d0e1148275068d 0x1f343a5c457092d 0x9741a788be8ea7 0xc923c2c5a9053e))) (q (q (w 0x12923cfc2571146 0x15de222814f0aee 0x1f021a9c3530949 0x496220887b024a) (w 0x1ed637782731111 0xd0c3e6c2dd0e21 0x9d44a8484d8752 0x15dc3da85b490fb)) (q (w 0x1ed618980070a76 0x9cc4a9845103b5 0x1fc6325846d0fe2 0x8a41a380390d5d) (w 0x15de2218576910b 0xa52444c3691171 0x228e041808905b6 0xa4245cc2271061)))) (q (q (q (w 0x45221dc30d0876 0x22fe09781330302 0xb6c1e1812513b1 0x27141a3809f007a) (w 0x72419383550f6a 0x1e7c4e386050dde 0x8ea092c31307be 0x234610d86e90a5e)) (q (w 0x7cc0f8821b0e01 0x13fc46886ca8e03 0x15ec0ff888d03e6 0xd3c1ab83a7094a) (w 0x20c3da8541073a 0x271c3cf812500fe 0x72418983df0c0a 0xb6c2c141258dde))) (q (q (w 0xd541ba89510b86 0xc4c19383290576 0xc9c1e1809e8f6b 0x1a5c11448d18626) (w 0xd1c0028278924b 0xa7c2c289250b56 0x256618986e292ab 0x86c0ee80930b9d)) (q (w 0x25a643d80df03e6 0x9644b4895912a9 0xc9c19483550576 0xcc09749598626) (w 0x261e01c834712d3 0xc4c4c388a3068d 0x28c0d380ca9147 0xa7c2ae88850252))))) (q (q (q (q (w 0xc8c45983a70752 0x228c04180890626 0xc941f587608abb 0x150c45183130aba) (w 0x13ec26e820e8abb 0x37c45048b38a06 0x4944ac807f1146 0x37c44f41258dde)) (q (w 0x7cc19483f100fe 0x494125c2450496 0x240c40941258626 0xd8c0f983e50436) (w 0x22860928313064e 0x228e10e85310f2d 0x37c409836312e1 0x199c1f2821b03ba))) (q (q (w 0x7cc450807f111a 0xe3c3f64125824a 0xdb43cc48138a62 0x143c26b85189143) (w 0x265e26e84fc92b3 0x20ba4ccc1f303b9 0xc0c248499d848a 0x10fc22085a30b82)) (q (w 0xf41e1880504ba 0x28404f82db0076 0xd5412282bb068e 0x49418983270652) (w 0xad41e743038dde 0x261a2e0c36b064a 0x15a4442822911b6 0x1c0798986934f)))) (q (q (q (w 0x1e0a285770aca 0x4ca079c2990f09 0x1374107816702c6 0x261c46d86bc828b) (w 0x163429a856504ea 0x14d64d385af0b12 0x159636188130da9 0x15942bbc4cd10ed)) (q (w 0xa7c1b885658436 0xc4c0e489a7000e 0x244c1a382db069e 0x224041807f0626) (w 0xeb43b08564800f 0xb6c12e8299057a 0x269c2e885a9068e 0xc4c19281c91226))) (q (q (w 0x224041807f000e 0x67443f886c800f 0xdb444e4565892e 0x1b522c6c36306d6) (w 0x15de10d8577111a 0x13ec281809d0289 0xad415e8577079e 0xd1c03f825d0a6a)) (q (w 0x72448989a70b52 0x1c1d1858d064a 0x244c1a382db134e 0x1bbc18180890106) (w 0x1e09281c90626 0x20ba0a2c2bb105d 0x544024303802a 0x14d61a380a105b6)))))))) (q (q (q (q (q (q (q (w 0xca415d86ef06aa 0x19542bbc313064e 0x163600381250cc6 0x16322d7c5c1053d) (w 0x1c32f84cd128a 0x13e40ec4007824a 0x163649080e7024b 0x1bb40fe818b0455)) (q (w 0x19e429a45c18e22 0x6f425246bd848a 0x15dc18184450886 0xd5434b86bd0142) (w 0xc9c19482bb048a 0x157c2f746bd8626 0x19f429880a1007a 0xc9c1b1839b0ce6))) (q (q (w 0x67436447858626 0x24942a0857d053e 0x7640de81bb054e 0x39c21f83e70f0e) (w 0xd5434b87851242 0xc9c19482bb048a 0x10ea3c2c6bd0626 0xf44aa85ef080a)) (q (w 0x28413882db006a 0x163433c8673068e 0xaec35e83e50f0a 0xca41aa8255048a) (w 0x1bbc0038313064e 0x15ee2a0857a8877 0xeb22c6c2211025 0x161c3a185cd0aba)))) (q (q (q (w 0xd1c16d86d3053e 0xf942c6867d0a86 0x19ac041807f0626 0x157604586730cf2) (w 0xea426c8165053d 0x2c02c45cd874e 0x11842738305061a 0x142c1eb80bf02f6)) (q (w 0xe3c1178221098a 0x3ca0bdc0650a62 0x3ce33c866b0536 0xc4c35ec6e3053d) (w 0xeb2369c6790cd6 0x174407986d3052e 0x269c0bd867d0b9a 0x19e4339855d0cea))) (q (q (w 0x1fc04580830cd6 0xe6c00383130876 0x102c45f40f38dde 0x1c942ba82e10ad6) (w 0x10ee09781330302 0x1576044803b0141 0x95c3c640f381e6 0x2154459867c8aeb)) (q (w 0x13441e1832507d6 0x261c33b81610146 0x16243a188850072 0x26542c1829f0a76) (w 0xe741d0839b0626 0x20c04483a30cfe 0x19ac377867911a2 0x19f22bac3130aea))))) (q (q (q (q (w 0xad415e88f10aca 0x269c14f836b064a 0x234404480830aea 0xc4c33586790cfe) (w 0xe741d183a10736 0x159607980070dde 0x1bbc2b2808b11a1 0x241c3da40f381e6)) (q (w 0x8a413c81bd07be 0x16b41a380a10062 0xaec1d4829f0b6a 0xca412c8355064e) (w 0x238a2b2c3130116 0x13ac47e83d70612 0x19a429784d30a46 0xd8c33186550aca))) (q (q (w 0xc4c329808b064e 0xe6c079865d000e 0x19542bb80650dde 0x3cc329808b0cc6) (w 0x23443774575800e 0x3cc329808b0aea 0x14c41204007800e 0x43c3924241843a)) (q (w 0x25042bc457584e6 0x1b4e00a86da8ba3 0x182c30f87090c41 0x4400b81328db7) (w 0x111422184a48e13 0xb5416e84908f0b 0x66e0cd857885ab 0x9cc23689531009)))) (q (q (q (w 0x15d42b688be8f1b 0x14723dac12f0af2 0x97228ec4e103fa 0xaec1ba85c50b4a) (w 0x167c13983e08b4b 0x13dc252825d100a 0x15e22d2c2bb0b4a 0x16d22e2c1a3033a)) (q (w 0x66a409c37106d2 0xfc097419b8342 0x14ec2bc819b0302 0x82c4df403f8c1a) (w 0x1d3401f812c8337 0x101c096403f8c1a 0x8442718163094a 0x14ec2c5803f041a))) (q (q (w 0x51419441a18c1a 0x88411d4145864e 0x138e15e8502880f 0x14ec40988b7064a) (w 0x215624e84fa8b17 0x25a2442c4e7109d 0x185a44ec3470062 0xafc2d048b382f6)) (q (w 0x218436645a183b6 0x22de011894290c3 0x1686364834f0b41 0x1b3246dc74d0819) (w 0x23c431048e38a62 0x36c06c81f091fb 0x238e29688e2920f 0x1c1cd88fd0c3d)))))) (q (q (q (q (q (w 0x164c44b49218dde 0x11140a7814b0882 0xaec1ba81db0b86 0xea418983270652) (w 0x1c30683a3074e 0x18520a7c9210dde 0x1c0a7807f1166 0x248437783a30736)) (q (w 0x8a20a7c0070c3e 0x75c12c8645037a 0x39c19383290c1e 0x164e30683130dc6) (w 0x115401fc1bb007d 0xf7c4808357094a 0xd1c16d8295053e 0x214046887b04ae))) (q (q (w 0x22743068593019a 0xdd244bc31301ce 0xc9444a834f132a 0x33429d85c9112e) (w 0x22742c9808d010a 0xc4c0a780e710f6 0x53e37780070c1a 0xdd630681bd105d)) (q (w 0x43c1d684790821 0x161439285b30b96 0x16a412e44798b6a 0xf8408784108b93) (w 0x17242bf825d0b3e 0x1694252847905c2 0x754070820b09ee 0xdb41ba878503ae)))) (q (q (q (w 0xca41aa832706e2 0x21921bac3130c1a 0x1b8c40243e189e2 0x227430681cb07c2) (w 0x7542d283468397 0xdb41ba81cb0f0a 0xca41aa832706e2 0x10ea0e5c3130c1a)) (q (w 0x8340c0861b0f6a 0x4bc09984a10376 0x39400a81d703b2 0xd541b881cb0002) (w 0xc4c30683270652 0x140415e882e8303 0x22740e6849d0646 0x2140468313039e))) (q (q (w 0x1b8c40941cb8c1a 0x234189889d0a76 0xc94432860d010a 0x13c40e781cd0396) (w 0x148a0e5c1810626 0x744281437589a6 0x82c0d0829487c3 0xa642c5834703a2)) (q (w 0x16a42e6825d052e 0x214046860d019a 0x60418981cb0f0a 0xa6637188aa8343) (w 0xc4c3c2843b8c1a 0x74437f888909c6 0x72c19181a1113a 0x1bbc0a781810626))))) (q (q (q (q (w 0xaf44024479800e 0x11e41d0839d0a06 0xc8c0d0889d03a2 0x1e140c0808d0c1a) (w 0x1c377814f0396 0x33435e41a18626 0x200a23cc60d0626 0x12942d9811104ea)) (q (w 0x16142e583ad09b2 0xc4c3c2860d1026 0x1b8c1b8834f06da 0xc941a7837108f2) (w 0x6040e587850342 0xc4c0a786ef000e 0x129422e803e8223 0xd1c14a83df1202))) (q (q (w 0x21423c829b06ae 0x21ec44e8593011a 0xc4c08880e70a86 0x53c37780070c1a) (w 0x1b2c4498672807f 0x1b2c4718860810b 0x4461cd83a10752 0x41a0a7c8f10cfd)) (q (w 0x10cc20b418188c6 0x576032815c8343 0x8620e5c065058d 0x194111421980ca) (w 0xa6e032874e8447 0x2a10fc065043d 0x194394400b80ca 0xeb60328820858f)))) (q (q (q (w 0x1d62271c06510b5 0x194411450180ca 0xb9603282e48a47 0x1eb22c5c06511e9) (w 0x19438e459380ca 0x19603281188b4b 0x46633f88810ced 0x1ef22d4c2231331)) (q (w 0x14bc292823b08fe 0x172600585f08b67 0x185c0e187eb0bc9 0xfc079860b03e6) (w 0x1f0c28145cb8242 0xa9c10746bd902a 0x15d43fb8724841f 0x83c28183eb08ba))) (q (q (w 0x26b41ef84a509ba 0x23c002807b068e 0x265414f854d0b22 0xe7449b825904ae) (w 0x183401f83130742 0x172c09086ef01e6 0x1c762ba87f68a9b 0x2274252807b0a95)) (q (w 0xd5c14283eb07ce 0xfc079843b0c1a 0x150c2a681210dde 0x172c189832504b2) (w 0x23c03d84a48877 0x17343b0854f07ce 0xc9412c843b09b2 0x183401f86ef0626))))))) (q (q (q (q (q (q (w 0x1bf42e5812101e6 0x10ee189829887cf 0xdc4377834f0c1a 0x48407983e706da) (w 0x6240c387188a87 0x12941ef89ac8a97 0x1364002807b068e 0x271c1ef88be8a9b)) (q (w 0x23c0008011002e 0x17342b9854f0a9a 0x183418985430752 0x172c1b886ef069e) (w 0xf9c09080f3007e 0x6fc38e857c8003 0xfbc279845d094a 0x14fc435401787be))) (q (q (w 0x13f41f58016811f 0x12940df820f068e 0x26b41a3401787be 0x16c426c8005002e) (w 0x7fc0e040178c1a 0xfa41f584a509fa 0x164400b8229113a 0x150c1d484d90b9a)) (q (w 0xdc4000832904b2 0x1bbc18983e7069e 0x484079860d007e 0x484079861b0b96) (w 0x5e24e84fc8003 0x187a0dfc3a30db5 0x3cc01f860b111a 0xc9c03f80010242)))) (q (q (q (w 0x16cc36e41c18626 0x19f20ffc6cb0dd2 0x9c41f414f829e 0x223445180851172) (w 0xf9430581f30c3e 0x1bbc01f80f3037e 0xd8c00085cb0242 0x8843f640018382)) (q (w 0x3ce00585e2807f 0x1e00080070c11 0x45c2f280fb0b51 0x70c26981f100fe) (w 0x1c3c303861f12ea 0xa7a0dfc0070002 0x20d404182570e86 0xc4c4458327064a))) (q (q (w 0x83e0e189048383 0xa3212cc049051d 0x59c07743e7886e 0x59e228886f0a06) (w 0x158c0b3820f0db9 0xc940e082570b6a 0x4189824b1116 0x6fc1ce83a10392)) (q (w 0x70436f41bf800e 0x70c03f87010236 0x6fc31086e912ea 0x6fe1ce83a1000e) (w 0x63c0e0c2230475 0x185429781c309a6 0x63e38786070c42 0x92c19282570531))))) (q (q (q (q (w 0x524089420f8626 0x9d42a0857b0ae2 0x12941ef8703081a 0x1e64365424b87be) (w 0x92c23585250a5e 0x1294445832700f6 0x7241ef80010626 0x1e640fc81fe80f7)) (q (w 0x83c14e835700f6 0x1fc35e407b8736 0x1ba40fb84510dfa 0x1c000818f00f6) (w 0x11441f0407b837e 0x187c305897510de 0x26542b18166831f 0x19ac33e893704ae))) (q (q (w 0x63c468808b0112 0x59e03d80010626 0xdd411f84ed0b49 0x181c30a870f0a5e) (w 0x12ec06c87da831f 0x134c29787bf0b16 0x1bf4045867303ee 0x63e0038001031e)) (q (w 0x59e0b3807b0736 0x6fe33f88f90c41 0x1ee189807b02ce 0x59e11f81ab0381) (w 0x70612288171009 0x124443f818510d9 0x91440285eb0ea6 0x7060e083c50032)))) (q (q (q (w 0x641ce83a10392 0x1b5200cc313126e 0x1c03f80191232 0x6603d8313064e) (w 0x232a0ffc9190d85 0x14bc0b3863f099a 0x1c03f81f903fe 0x1fc48c86d682cf)) (q (w 0x64003807b02ce 0x14dc0a140198dfa 0x8dc0d581b10b4a 0x137415e80c28287) (w 0x87c27f850302fe 0x50c00341678412 0x24dc0b3870f0c0e 0xc4c30686070c3e))) (q (q (w 0x70449b41438002 0x50c044808b0cfa 0x50e18983a1073a 0xe6c189818f037d) (w 0x6418981bf0286 0x23c400cc6fd00f6 0x1634339407b8736 0x169411b414380fe)) (q (w 0x1fc0f081c502cf 0x87437e81f90ca2 0xc4c03d81bf0992 0x174a00cc0070032) (w 0x169411f407b8016 0x6fe11d8217031f 0xb1c4a684e912cd 0x9040d582250b4a)))))) (q (q (q (w 0x18620e0c4c9043a 0x20c3a141c590fa 0x786189860b0cee 0x74a0ffc04d0059) (w 0x7d4003420f893a 0x89621a892e842f 0x90630a808b0ce5 0x79a125c20f09fd)) (q (w 0x7c408b85d90446 0xa660e184d3120e 0xa7633a808b0c2d 0x143c027805108cd) (w 0x134446e4357817e 0x57402b895c87d3 0x2fc05d80ad015e 0xfa423e8219130a))) (w 0x2bc60709ca 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,57180443811881),(3,92365956767829),(5,119860593524869),(6,9664757776),(11,68726724984883),(12,38085074496031039651766357),(14,6789194545579406041221),(31,1153060608130384020),(32,19948751844240868136501252),(43,77078356129421226354573336),(49,16040198287),(50,1040433780048076967),(60,103915861745684),(61,981897982156013608),(66,1008896484806754356),(71,3910984495093021786156),(97,2535571103424878000936832075251758),(102,15089819494550180372486),(103,4685909891720273322016),(104,17114833134),(105,1071984270167023791),(106,135252481081510),(119,10773132750418941878276),(120,10773348923201055662084),(121,1035947774888738918),(131,810742502202318980),(132,1026919682631073957),(133,1026915284316102788),(136,1008874492627968079),(137,1324083581899038726),(138,1324114368627269638),(140,9335052399378812420148),(143,9076834013346411167912),(146,4612176961917619044372),(154,8275532636549074095612825636020290),(161,9335079420974562967573),(162,247613700556306142509884555268),(163,8523224515653237719127),(166,8523224515653237743703),(167,999898081779482676),(168,1806001728584532012),(170,604186074354943536044875022504),(172,13355434071),(174,102266259734690),(178,563017029469773901),(179,846778996876452002),(189,1139536614907429012),(190,71333560125763488272449669),(192,76473302878739515617616004),(193,69827176046639),(199,1153023771537645730),(202,16040902799),(205,68723436593188),(208,9076838541688271585446),(214,936844941103079560),(223,1153060605177176226),(224,77380587521248647590518946),(226,1035875748755472391),(229,9445746394416664862917),(237,307041169819187842248950251586),(238,846777897163456660),(240,8296075034716476477290273396924420),(243,846777897163497605),(246,135802303979653),(255,7231862348606625349765),(256,8412530502476195242009),(263,67623992074276),(267,833265443845890133),(268,139100905914530),(271,12685000866),(273,103915996954786),(274,9003051565391419875492),(276,1842008532686258180),(278,21341651007),(279,16980476129),(280,1031445275444158597),(281,549493036447842323),(288,1008905279020638229),(289,1081411),(293,563000534983155748),(294,13221773444),(295,13355991172),(296,14161297540),(297,1859716),(300,7969930297429825233041),(301,1459212463857246212),(302,1459221259950268420),(305,972890232742617221),(315,1468220762757849094),(316,1468229558850871302),(318,15436726471),(320,140204713033959),(321,68726724976693),(322,68726725271643),(330,30830486412040401280090116),(332,9408974485865186533500),(333,76171329691790631067287748),(334,1026919677798555669),(335,15053020595190753755202),(337,13758644356),(339,468429893160902701),(340,13892862084),(341,1098977826223456317),(342,14698168452),(343,120958896783493),(344,119860593524899),(352,9445872495206566863053),(355,633901773675207329297907171490),(356,1153060608130326709),(357,108313439240333),(362,59380607868999),(367,38387453479846891496267846),(369,1153060609606779061),(370,140749837713553),(373,140754602827983),(375,139654017376430),(377,563000534513369133),(378,1071978770998018193),(381,135256373395622),(383,563003284902903825),(385,30225949706249592599814150),(399,14631469267),(411,990910679573102740),(412,9003002018649834406021),(413,1031443076219551892),(415,9261364524272049627284),(425,441403896880578610),(426,52232909922324),(427,626473226745166383066574389393),(434,2150158270771006118243477641109550),(437,123314344747336099095494722),(442,140754603163870),(463,123315045764145496331927584),(470,102266460979345),(471,311992929939422362203222278210),(475,1013430876934635727),(488,9445746396616224137297),(496,4612172457768235868181),(499,8523368653935823323305),(506,262472305868950137102397882384),(507,9445872510600803426485),(510,1062977070777794724),(513,1071984270166614182),(515,17181941944),(524,1071984270166769830),(541,2555846082366163931532538208157762),(542,1013428677709955220),(547,1013431976714739920),(548,1013431976714739793),(549,69825901346903),(550,307041169819187842248950194242),(556,554003234286264358),(557,68726255427661),(559,13429788191944442740780),(563,130307430383788),(564,138554371571884),(572,17614197995917986568899581444951810054),(573,2150190453584401461496005454520324),(577,131407076245678),(578,139654017433774),(625,981896880765149317),(634,4612122914324513988628),(640,7859141737249454276770),(644,8781690634855623934039),(646,1153060608667254972),(648,108307734503444),(651,3837206520499544596488),(654,69825297096763),(657,846778996876394641),(658,140754603065566),(659,125355601207437),(661,17114833121),(666,144296340851476987808024374821576117526548),(667,1148555905367113890),(668,1769950938648330244),(669,1787965337157812228),(670,1153024871049322663),(671,1751958533056086060),(672,1823994134176776196),(674,9224471042172615540923),(675,68726725238869),(677,69827377356839),(679,3350805),(682,3318043),(683,3350811),(685,32040076255883895471611920),(686,46731995848709),(687,1153045214564941969),(688,3219749),(689,3252517),(690,21103644618596432220003676026472669209),(692,3350821),(694,3252519),(695,3285287),(698,144296839210555928168030771995941166981159),(699,32040223960462316294840340),(700,1783483730447679532),(702,1819512527466643500),(703,1842030525603495980),(705,14352044320389790793794),(706,14499618272979467206722),(707,14794766178158820032578),(710,139103523578004),(712,3350845),(713,1139534413132218513),(717,3350847),(718,572014334193680422),(720,307041170114349260976970809392),(721,3252549),(722,102266461036706),(723,1643868844672458756),(726,3252551),(727,8275485590897981956027835883208736),(728,14942340130748496445506),(730,14610298737421724516418),(731,224307217989731),(732,222108194734179),(733,3318109),(734,2576128492272046993798198600974340),(736,1432214508881559613),(738,1783483730447704105),(739,1153060607592603709),(740,981897982156111924),(742,1010197460063806521014512951362),(743,1081451),(744,32040297616812779986280454),(745,11275370536),(746,15301902436),(747,14228160596),(748,16912515196),(749,3837386691975785865248),(750,68725651243067),(751,17046732926),(752,1081430),(753,15436120166),(754,1081368),(755,15033466976),(757,4612176960270029594628),(760,12080676916),(767,563017031013433421),(770,463926292795170823),(775,3984965149811403989012),(782,4575269945379467411500),(785,1067478470777864340),(787,16913375373),(789,9003042556542897651821),(791,3984965149812410720297),(792,5704802357),(794,60480052568102),(796,1031448024491663570),(798,9445881522748867125436),(800,9261364524271848161428),(802,15053034108739421585474),(804,3837377668281373466665),(805,69825901404230),(807,17181941936),(811,2150098844208105591415719610859524),(818,468430992672546863),(822,2150098844208105591415721020260358),(829,468418345805676589),(833,1044962122311188646),(835,1044962122311188649),(837,77380587633871626778149068),(839,77380587534781988810170516),(841,1035926878865449012),(843,22541666254855),(844,73751264213560905203613829),(845,125356406022196),(847,139653278580841),(849,4501446958981254275122),(855,3837242549296160636935),(868,57180980633648),(873,468412297619251205),(881,52232641462351),(883,14905446626656816316453),(885,463924093772251215),(886,69827377741886),(887,6308946005),(888,1107986675349708969),(889,69825297276990),(890,8523332619641111781512),(891,1013432525396541492),(892,6308945971),(893,468396903651024913),(894,50583374045204),(895,69827377725500),(897,495453140528439366),(898,1148557009576755388),(899,12950091770787864870978),(900,468400752277233669),(901,140202833838296),(902,60480052396080),(903,12415467544),(904,69827377872990),(905,69826371108951),(906,47834460618772),(907,9003024536647971258573),(908,69827377872958),(909,9445881522748867313852),(911,990910679573176468),(912,5132068673494926748087891515539488),(913,139104663273524),(914,262470492037476332793191841836),(915,454896551270432809),(917,1139529467276443796),(918,15301681176),(919,139100570427525),(920,139102516584617),(921,9003002016999425859732),(922,1044936279962443912),(923,990910679572062229),(924,69825498669118),(925,382843355748802580),(926,69825901346878),(927,69825968529475),(928,307042076661112988414421516332),(929,123616465476733269268643844),(930,103366442475687),(931,1044961022799683748),(932,45633759518740),(933,563007133395296304),(934,2150190453584585897409895756611588),(936,76171071437359852419358856),(938,468430992672415785),(939,563007134804353069),(941,76473561146694288360972484),(942,3837377660034230853670),(943,90713736257586),(944,69827377856604),(945,1148553160882610271),(946,53332622442513),(947,114905475416096),(948,414377898519330836),(949,22542136057873),(950,563017029805252677),(951,2251609940426824538008949281472556),(952,563006585048571945),(953,120958897053836),(954,67623992074260),(955,563009333223923732),(956,4612172464368527114300),(957,68725651431484),(958,1153045214430691535),(959,9261364506677514371220),(960,1126021967399051474),(961,140202498285778),(963,382835108740366361),(964,9335097462319832473764),(965,69825297104947),(966,21103644623549401007767359283610009604),(967,140204243271899),(968,137451571470490),(969,1153061709319946478),(970,8560320698775009263749),(971,633901773084911518939671339176),(972,68727664844892),(973,238708374114467845),(974,68725651243059),(975,3837377684775725842509),(976,1144006670839177256),(977,68727664451629),(978,1148553160883421371),(979,9003056068993060806820),(980,2515281262251981731508037960171586),(981,8560262142083107954821),(983,495453140528291910),(984,495453140528324678),(985,9003002017000365129797),(987,68726255534148),(988,69827176489054),(989,1153052908595773584),(990,103915996954748),(991,1153061709118619873),(992,495453140528439334),(994,563007134804615245),(995,1153045214430691533),(996,1153060607929024717),(997,68727664844860),(998,572025878461669447),(999,563007134804508708),(1000,972894630654935133),(1001,1071983716719779985),(1002,131400163344478),(1003,1139548161054613692),(1004,137451571470514),(1005,140200082030758),(1006,120958897053844),(1007,1035944471051493460),(1008,69827377815646),(1009,465521072037393203112423759940),(1010,126459138875433),(1011,140754603122926),(1012,1143993478645424169),(1013,1031425481885761669),(1014,9445872501804106219668),(1015,9445881522744840306863),(1016,172881056776406534531495927460168416641072),(1017,1148555360443547759),(1018,990895283188695173),(1020,626471412470813050467133530206),(1021,79168125870104),(1022,1134986279256465449),(1023,954842291477291049),(1024,1026899886588960809),(1026,262473514794756239832709087236),(1027,563005482785480745),(1028,9261364533069014925476),(1029,77380661402821424854696098),(1030,139103321915573),(1031,9002857885867424759941),(1032,1747442840008957956),(1034,4612172464368527310884),(1035,53332018831392),(1036,563000534983155732),(1037,1153061709319946462),(1038,3837386660635610390535),(1039,752191854459879465),(1042,12617973809),(1043,15053020599039849799746),(1044,5132053813379933015035347532415121),(1045,137451571470517),(1046,7181500464),(1048,12617949360),(1049,1153045214430691473),(1051,53332421550148),(1052,572010485097603104),(1053,17181941941),(1054,131398619496496),(1056,495453140528029734),(1057,307041169708493863709275947074),(1058,307041169782294350802996265026),(1059,1139548160517644476),(1060,9003002018649834406069),(1061,5132053810960900509426757543903312),(1062,572025877991931983),(1063,1144034165945630846),(1064,936845489248239749),(1065,114361021636741),(1066,68726725247027),(1067,121501739794452),(1068,1842042074837803054),(1070,7181500496),(1071,5839044627),(1073,16913301571),(1074,16912310332),(1075,69827377799228),(1076,9298185950421410545724),(1078,4612172457768168833068),(1079,4612154448320481894436),(1080,3984965149810598518789),(1081,8389484636),(1082,3099395315889445421062),(1083,134153036538004),(1084,25389877416323669033009156),(1085,58830852235300),(1086,56630687997959),(1089,1026940575633997924),(1090,9372085538152712339582),(1091,486445941273698340),(1094,16980025492),(1095,1459212464192790532),(1096,486445941273698372),(1097,16980025508),(1098,468429892825489444),(1100,1324083581899038729),(1101,8523702366),(1102,3837314625581896466439),(1103,101167217803412),(1104,563017030409396309),(1106,134702322122836),(1107,9445872513900345000045),(1108,572024229395554336),(1109,311992929976338370547801489474),(1110,1613989),(1111,3837377657284981891077),(1112,9003002017000365523125),(1114,69826370846779),(1115,98967322140813),(1117,119860593524822),(1118,1745077),(1119,88859885123832280323784710),(1120,936845489248256133),(1121,9261373541367982907590),(1122,122408425186410819356295234),(1123,119688342092277903713206338),(1124,1098981675520925859),(1126,3984965149814424215629),(1127,68726725247067),(1128,3579096240098713477140),(1129,139654017458350),(1130,1026922432013565992),(1131,9002970478057132277924),(1132,1468220762757849127),(1133,149741855825782718108185127149784916967428),(1135,140752589619407),(1136,9335065929974743072916),(1137,141304223744096),(1138,125355600715816),(1139,69827377856572),(1140,486445940870610961),(1141,53332488167441),(1142,1328598175166021636),(1143,69826236964912),(1144,17114833118),(1145,9076870068535266050214),(1147,57179973738535),(1148,414377900465627161),(1149,69825297277007),(1150,139103120113688),(1151,9445872506202488479932),(1152,59380540940324),(1153,99517077823528),(1155,16510288035),(1156,120960776315013),(1157,1153060609606975708),(1158,7248584771),(1159,55529833930793),(1160,69825498636355),(1161,712771),(1162,70126147096801536703266948),(1163,140754468831452),(1164,125906229469332),(1165,1098977826827436180),(1166,140754603065569),(1167,140754603065551),(1169,37783470230429187420225597),(1171,53332622385169),(1172,69827377815614),(1173,184665178586120209),(1174,563005484463202345),(1176,17114833109),(1177,831924723608170158328480210953),(1178,1062977070777794597),(1180,9003074083391570354340),(1181,140204511707358),(1182,9335065929974743187652),(1183,98410317651988),(1187,127008761233577),(1188,8523224517305122979973),(1189,981901280825409620),(1190,125906632220841),(1191,127005942497446),(1192,5839167558),(1193,69826371084375),(1195,127008962560169),(1196,626471413061253009550160543838),(1197,1108016365720871081),(1198,119860593524760),(1199,140204712927443),(1200,73752924623204367514050724),(1201,572010485164728400),(1202,1153059509826420911),(1205,2576128491667288936085707345477676),(1206,959366238378991749),(1207,1022438075987951764),(1208,563007134804705316),(1209,572025879535558743),(1210,563003285574426644),(1211,9408965512754616787026),(1212,53332622811168),(1213,1031445275242807444),(1214,2028404386586195586886435954900998),(1215,32038674249289998237229062),(1216,1008926177124515936),(1217,262470492037476332790507159556),(1220,8523224521153615020056),(1221,8560118009301034123397),(1222,130306893258900),(1223,262472305979671137239970709570),(1224,572024230133956687),(1225,1098981675319500964),(1226,119687567288493311217205314),(1227,68726724984891),(1229,1031445275242807317),(1230,3689691126247949647876),(1231,130857387729065),(1232,563003285440184340),(1233,495452590369538065),(1234,572025878663061566),(1237,3837377660034230853640),(1238,262474119257666047147430658054),(1241,810742502202318997),(1242,46732801155080),(1243,563003286044237904),(1244,3837138962656239230993),(1248,572024229798355023),(1253,572008835561693263),(1259,477416199010238508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755311,get4 s2755311 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755311 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x106417b81991079 0x46c21b86f51316 0x3f4151846687d3 0x264c28788c901ea) (w 0x132427282270e5e 0xd8c00382998532 0xfae10b801906da 0x1b1222ec43907f9)) (q (w 0x7c4086811b0822 0x134c45582db05c2 0x90c21d44678d12 0x7c408b822303ce) (w 0xdc4269834f120e 0x70c10b8019000e 0x85c14c43eb87d6 0x641b183eb000e))) (q (q (w 0xdb41b888aa8533 0x8540c743eb869e 0x10ee297818f8476 0x53a279c05f00dd) (w 0xa6400c839b06da 0x150e01b80a2829f 0x194c2a6c1f70875 0x53c33986290002)) (q (w 0x13e449f414f8532 0xd3c0fb849108ce 0x9041f582d705c2 0x1a241b8814f0392) (w 0x641b680010cba 0x14a402b81c48533 0x22c066861f09ca 0xdac269839b00fe)))) (q (q (q (w 0x53c00c86310742 0x2344478861e80af 0x76a02bc0570736 0xca415d834f0222) (w 0x15c12086890626 0xa640a781c90032 0x336056815c80af 0x134c0fb89070a99)) (q (w 0x15e00380570223 0x264a0a7c8f10ccd 0xfaa0e2c4cd01fa 0x1a8400c83130dc6) (w 0x203c2ef401980ae 0x7dc26481c3043a 0x6fa120c6e90cfe 0x238c0df429983ee))) (q (q (w 0x7dc120808b11a2 0x1ba432880010cd2 0x6602b86210032 0x1bba02bc0ad02cd) (w 0x12bc3ec40198032 0x51600d814482cf 0x572120c4710929 0x1bba170c2190fba)) (q (w 0x119e00c83eb8746 0x1e6410483230fc5 0x246430b84510f96 0x251c2f144af80fe) (w 0x79c43b84ab0a9b 0x46c4a745718436 0x17343a185708ae7 0x1fc189824704e2))))) (q (q (q (q (w 0x136425780890106 0xc4c1a38019000e 0x15c602b80ba895f 0x86c05685a51061) (w 0x86c0ee80bb01ae 0xc4c1938363000e 0x1fc42b985e28af7 0x70c41885d50332)) (q (w 0x1c10d8093038a 0x6426c8165048a 0x16a60cc87f08b17 0xca4193858b0af5) (w 0x12be25784670626 0x46c34384bf03e1 0xd1c138843709aa 0x1c189808903c2))) (q (q (w 0x64305866b0b9a 0x10d433b41e1895e 0x3c4c586750f1a 0x45c1a385f108a2) (w 0x82410f84fd0356 0x15ee314866b09b2 0x15c05e80210be1 0xc9c1b1857b0ae2)) (q (w 0x12bc31481e10652 0x13640b280070626 0x78600381f70032 0x8dc16781b500b1) (w 0x3ec02b8571016e 0x86c0ee80d701ea 0x14c40e040f580fe 0xb3e44686ca8383)))) (q (q (q (w 0x77407d880d0bb1 0x129c34c85d8895f 0x1ef408b81c303e2 0xb3e16784af043a) (w 0x21604280fb0bcd 0x20c437e81990b41 0x1932257c1c10d3a 0x17622bdc0d71126)) (q (w 0x1ef42d28117003a 0x15ec0e084af0426 0x78407a82cf010a 0x50a00ec00708ce) (w 0x216339807f02f6 0x19cc33e8531037d 0x119c003801d0c52 0x1bbc00381f703c2))) (q (q (w 0x3d62988298803b 0x253421c85a5027d 0x129c378414381fa 0x3ec0f381e30446) (w 0x94c2a641bf8386 0x78613a86188383 0x1ee20f3c4750a35 0xbbc4ad421389be)) (q (w 0x782167c4d512ae 0x6ac08b83471312 0x181c3878571043e 0xca403f808b08f2) (w 0x74000831306e2 0x7861b18019074e 0x105414e83dd0f3d 0x135408d8437133e)))))) (q (q (q (q (q (w 0x1244235846d0c32 0x22c0ed82bf056e 0x72418986310652 0xea41d383a3003a) (w 0xc4c19281e10032 0x87c02b41db800e 0xea41d3844c83c3 0xade00c83a3048a)) (q (w 0x641d185650039 0x18642d48236864b 0x11c3e583e90412 0x5941d183250bca) (w 0x1792192c01909b2 0xc9412e800f0a6a 0x954189834704e2 0x13640b285830b3e))) (q (q (w 0xc8c12283a70752 0x11d424941658032 0x76a192c1830647 0x2342f5416582ca) (w 0xe9c0b286fd0ec2 0x7400c81db0752 0xadc0ed408d83ee 0x11c1f4408d811a)) (q (w 0x18641a385e504e2 0x9541d3847910fa 0xc4c47c86fd03b6 0x59600e8019011a) (w 0x11ac236899f0c31 0xad415e829d0922 0x72437e816504ae 0x23447c801903b6)))) (q (q (q (w 0x43878313003a 0x74046831311f2 0x2162003c6ef000e 0x3c40eb4019830e) (w 0x2360bd858c803b 0x191c2e78093037d 0x19e410b80010cc6 0x103436c4165800e)) (q (w 0x110c220810d0236 0x594045861a82f7 0x5447641bf800e 0x103413a80a11132) (w 0x186c4a786d90816 0x1a5422184410296 0x6fc194866302f6 0x12940dc8001037a))) (q (q (w 0xc4c0b28443088a 0x433181f7000e 0xbbc20a4001800e 0x52e313802c800f) (w 0x5ac047416587fa 0xe6c3f9417b8316 0x76e0ca80c6837f 0x20aa10bc0f90f11)) (q (w 0x105212bc15d0a6e 0x5fc0ae42b588d6 0x30e22b80c2856f 0x125c24982d907e9) (w 0x14e029802c857b 0x1722194c37d0b91 0xff21c5c37b0716 0xfa621c80ff04d2))))) (q (q (q (q (w 0x52e07f82690296 0x1692221c02f081d 0x7dc0c7444581aa 0x2e605780b8831f) (w 0x260a226c2150fb1 0x1252233c27504e6 0x6d411b44798602 0x153610480be895f)) (q (w 0x51639d814503b1 0x1c122b2c2750f61 0xbc440d458b8442 0x1daa2c6c4e50a42) (w 0xeb411e45a18192 0x16ce064892a8b53 0x171e0ec85c70c1d 0xffa2e5c1bd0f0d))) (q (q (w 0x60626283f90302 0x1736134810507fd 0x1c3a343c4310c11 0x1a5600086870242) (w 0x4f234cc43111c9 0x198235ec7350b4a 0x10c433446db8862 0x1bf621886248dc7)) (q (w 0xa0610c847f0501 0x194a380c47f0829 0x1a1c000471d8862 0x169403281388e53) (w 0xf8c4a680fd042e 0x46c222898881fb 0x3fc112413989aa 0x1a5409c421784d2)))) (q (q (q (w 0x4e630c87290c0e 0x120a112c4310cc5 0x109400046958322 0x1e4209cc1390e53) (w 0x34a39ac0ad09d2 0x1c20b473b8322 0x7e40e185728e9f 0xa3e01a828e8ea7)) (q (w 0x8ea3acc4310001 0x7dc203476b83ee 0xf8c2e685d28f0b 0x132420e865f0db6) (w 0x1a7c07e86de8f0f 0x21207ec1f9083a 0x215c16340858116 0x1b6c262823d0e76))) (q (q (w 0x1b0a39dc41d0cbe 0x1e1439d478981ea 0xe6c3ac8313010a 0x10ac21286ef0746) (w 0x7143c4473b8002 0x1094215873b0f0e 0x1bbc1d187590002 0x13540fb89068e77)) (q (w 0x1e2600084210c86 0x18fc262851107fd 0x420e80850f12 0x37406b83a30736) (w 0x13240fc88c8810b 0x1d6439d8625010a 0x53c33444c98dde 0x1bbc1cd875909e2))))))) (q (q (q (q (q (q (w 0x20a7c1390992 0xa640a745118856 0x53c4788650829f 0x4e426486ef0736) (w 0x3f621280fc829f 0x1f6a0a7c221029d 0xfac32e44c983ee 0x46c0a643eb8eb2)) (q (w 0x93c4ab414d83ee 0x10942628677042e 0xa76045829d042f 0xe8c1d386c70a69) (w 0x1c5419382bb0dde 0x1a6a29ac3130c62 0x414e8535042e 0x214377421787d6))) (q (q (w 0x4e41f58511042e 0x1e1a042c14f0a62 0x10943674217884a 0x85c0e28753053b) (w 0x404287590a22 0x19fc0458576838b 0x1b94350842b01fa 0x409c86e30ca2)) (q (w 0x71207ec14f0a5a 0x21607e8085043a 0x13440ae80650e01 0x3f6130875a80cb) (w 0xfea09cc423110d 0x1c20a7c15502da 0x120c3c94155860e 0x11841cb8506838b)))) (q (q (q (w 0x98601c80a2842f 0xfae1ea87c90ded 0xfaa191c44f0645 0x4521c5c8df0716) (w 0x16340e2411591da 0x5ce0b98400838b 0x1dba069c47f01a5 0x3840e943eb88de)) (q (w 0x14d60e1896c8847 0x1efa1fbc4cd07ed 0x13342e645778a5e 0x85e26282168b9b) (w 0xc0a14ac2470529 0x7e40a14303848e 0x95e11182568287 0x20120a5c0470295))) (q (q (w 0x91c4d646f7848a 0x111611a84448e03 0x119a061c43f0185 0x11041f5443f848e) (w 0x119e296829887d7 0x272a2bac2470ae9 0xfdc164473b85ae 0xc0e01883028593)) (q (w 0xfde113838f0f2d 0x1d6e239846d0529 0x1b9a3b7c16b0925 0x11f417a46e78a82) (w 0x3940eb42f5877a 0x89e113882888fb 0x1e1e05180350521 0xa3a0aac06102a9))))) (q (q (q (q (w 0xe7421f428f84e2 0x197c21086608f13 0x10c432e478d8fca 0xdec1d983d48f27) (w 0xede18283b68f2f 0xd123cfc27112a1 0x10ac14e47ad8746 0x12dc255850a853b)) (q (w 0x7d40e1894e8957 0x12fc0e3806483eb 0x18fa032c11b129e 0x109433b47b58856) (w 0x171e07385c68f7b 0x1d6a3dfc1bd03ad 0x23823e1c7130636 0x1d1c1a58181004e))) (q (q (w 0x1f761f1843304ca 0xe461bf839100f5 0x4661cd83a30231 0x1f8e1cd88f10f41) (w 0x1f961cd83a311f9 0x1c123f8c395122d 0x9c3fa47f38502 0x10cc13287470302)) (q (w 0xcda0c0c3e3072a 0x6bc16347f7804e 0xe542eb4803847a 0x1cd41d648058012) (w 0x1cd62f98221047a 0x20160428805072a 0x200a39ac6330e69 0xe8c284480d8442)))) (q (q (q (w 0xb1c3018191023a 0x1fcc2558803047a 0x60431f42c78442 0xb1c31485c70442) (w 0x21439a84c70862 0x2032163c0c9100a 0x19642f684c7072a 0x32404282c70c4a)) (q (w 0x1f0c1a442c7813e 0x1f0e35983a3068a 0x75c22989950df1 0x1b9436b80e70c1e) (w 0xd243ad87128fe7 0x6043f9475b8746 0x10c4489853b0eb6 0xd1418d875a8fe7))) (q (q (w 0x177a3adc1190cfe 0xe8c05e8603009a 0x6f403e8345014e 0xe543ad87f30636) (w 0x884050803b0f86 0x101434b852d0192 0x29e163809f010a 0x11d40fe80130dcd)) (q (w 0xc6c37981d703aa 0xd2437c87130062 0x14b433480a1068a 0x195433186530fc6) (w 0x2562053c2c7014e 0x14fa163c44f0912 0x1e2c4ac85890316 0x113c22a851d0422)))))) (q (q (q (q (q (w 0x39c30781d903ae 0x7ac0d0458989e2 0x6861f184d5080e 0x1c4c23584330825) (w 0xf8c0d0852d0c42 0x9c40eb80e70c2e 0x13543f283490df2 0x29e053860b0c12)) (q (w 0x22fa0d0c42f0c1d 0xd2c41941eb81ca 0x13404a80be880f 0xd1c16d82948dcf) (w 0x1bce25181bd0df2 0x66435486991355 0x1964286823d08c2 0x104c13f81ca8eb7))) (q (q (w 0xffc227849308d6 0x13141f1843307f6 0x39c09581290d52 0x17cc0eb830d01be) (w 0x28401e803b0de6 0x196435386970a62 0x135404284050cde 0x1bc030800a8257)) (q (w 0xf8c21987468397 0x37c07386c30f17 0x28401d86f303ae 0x19743398697080a) (w 0x17e23f1c0a70256 0x75c07384070fba 0x28401e803b0de6 0x1a5c2988387080a)))) (q (q (q (w 0xf420385ee8de7 0x14c41c386f30142 0x12e41a583388de7 0x14c41c384c70a16) (w 0x5a40b084968673 0x174c11083388fe7 0x29c09587e30de6 0xbb417383d68257)) (q (w 0x257408e84810836 0x185c231846102ba 0x13a427386870c1e 0x23fc255850b089e) (w 0x14c426a86090c16 0x18541c38607098e 0x4ac11080850c22 0x56420c40a7814e))) (q (q (w 0x1eb424d851908d6 0xc414a412b8746 0xb9e01a80a082b3 0x135414c8445027a) (w 0x119a19cc1f70236 0x106626a81f7120e 0x7dc48384370671 0xfc219cc0a709aa)) (q (w 0x6ec0ea4015802a 0x106e30380f487e3 0x106c30a87e5028d 0x106431081f70236) (w 0x185a053c0a70672 0xb044ae41478f16 0xe1c3cb877d07b6 0x135c3ea85088583))))) (q (q (q (q (w 0xac41264339896e 0xd0a135c26f04d6 0x562123c2470492 0x21c1a4871305ba) (w 0x1a3a124c3a30102 0x1b0a16ec34b0fba 0xcf44bd82550c5e 0x1fc4285844f0972)) (q (w 0x19743c98221072a 0x1fc3c284c705ba 0x9fc20942dd814e 0x1cac28c846b050e) (w 0x142c25c84d7067a 0x135411083950956 0xb741d184c700fe 0x10cc3f6427f814e))) (q (q (w 0x252c17682f10826 0x2ec05f835f05a2 0xe3c117808d0956 0x168439a408d8442) (w 0x1a9c3b58659010a 0x9fc26a8221011a 0x236053807f010a 0x2fc4c688030595)) (q (w 0x7dc2b8427f8442 0x2602168c63b0597 0xcf412f80250552 0x604311850f0972) (w 0x18ec05d80bf015e 0xb441ca8221098e 0x2143538221072a 0x23429880a700fe)))) (q (q (q (w 0xa1c461850e804b 0xcf4395897b0c46 0x1c4c188827108d6 0xe8c03f83450692) (w 0x88426a8395098e 0x2fc02685d6811b 0x4c424683c906c6 0xd2438980330be6)) (q (w 0x10c412487c30b42 0x234110814d0cb2 0x101404280250746 0x29c043851300fe) (w 0x18a403f82ca804b 0x21433783950442 0x142c13f8640811b 0xe541108531045e))) (q (q (w 0xb8408e8338829b 0x6042f7804f06ae 0x8840648249817e 0x5343398119072a) (w 0x21433786290e46 0x1d94124425f880a 0x534339811904be 0x10141108395011a)) (q (w 0x18a433780a700fe 0x9601280850e46 0x1e02046c07f0299 0x4661ca84e7063a) (w 0x12e419e82670bbd 0xb2c0c08623108e 0x8841ca8651098e 0x536053802500fe)))))))) (q (q (q (q (q (q (q (w 0xd141a383a102b1 0x536498814c82b3 0x252c01e83970eb5 0x14b41dd83bd0e6a) (w 0x106432c828111e2 0x53404286b30c66 0x24c433f414d804a 0x534042866f004a)) (q (w 0x53618c8344804b 0x12e419e82670bc9 0xb2c0c08623108e 0x29c03f83950442) (w 0x9430884c70c0e 0x39c0a34025810a 0x1fc3d940a781be 0x192439b81d8828f))) (q (q (w 0x134c2c6418181ce 0xdfc18e83348493 0x13040f8425f898e 0x51c317427f8966) (w 0x131c1ca890a828f 0xb2e12a862e8503 0xb4620089b30679 0x1b3216ec34b0ef9)) (q (w 0x11ac48f42e19262 0x171c03f803e85db 0xbc6442868a807f 0x132216ec38705b9) (w 0x94219cc0db01b2 0x12e410b83578562 0xe1c135893d0462 0x8c61ef85da842f)))) (q (q (q (w 0x48e09c81230c69 0x48a09cc26505a1 0x921bfc8ef08da 0x51c2e343db8592) (w 0x131c31e4147898e 0x66417684928833 0x13443308425047a 0x1c1422783910b1a)) (q (w 0xbb626386690e36 0x180a1c8c2210831 0x200c20cc7e911d2 0xe54328850d089e) (w 0xbb41c886e3098e 0x81411542ed8442 0x1ee2102c73d0f72 0xa7c39e859d0032))) (q (q (w 0x8ae26b88a68033 0x131c2fd86431005 0x142c26b87b907b6 0x131c1e5876506c6) (w 0xe4611082ed0746 0x190c06488030bf5 0x142c26b87b90c32 0x209c2cd820487b7)) (q (w 0x941ca83da8837 0xbb416483a3098e 0x1862176c3910442 0xbb417043918896) (w 0x1ee411588ee87b7 0x12dc25c81388457 0x131c477844f0a0e 0x4e40cc823c8273))))) (q (q (q (q (w 0x143423180250d8a 0x1b0c1ed822105da 0x113c33984b9028e 0xe543f882c90502) (w 0x4e617687930cba 0x814089856f0b2d 0x18d439e8275030e 0x211a0a3c46d0c96)) (q (w 0x2fc31185270efe 0x198401282c9812e 0x1e841ca8221028e 0x4e4263852d0cd2) (w 0x210a176c65f077e 0x14b436b43db912a 0x180c37385de88c7 0xe54255c8eb08cf))) (q (q (w 0x9cc38144b38442 0x25c11344c988de 0x132436f8025044f 0xbe41e680c90c06) (w 0x13a61ca8621098e 0x39c20c82270cfd 0x13c442183db08a6 0xe5437284c7010a)) (q (w 0x188425984e9029a 0x14b434c824705da 0xf32113c3bf0272 0x131c16440cf819e) (w 0xdfa164c221072a 0x9430c846d0ff2 0x131c1ca82210592 0x18bc043888e8967)))) (q (q (q (w 0xb1c1bf86770b12 0x21401283950442 0x167c164889b098e 0x13c442185830792) (w 0x12cc44d8247010a 0xb1e1768699044e 0x68c270853f0b85 0x125428c8377033a)) (q (w 0xb1c17c84730792 0x226c176808509e2 0xd12113c699044e 0xf2415d83ed093e) (w 0x53411382fd08a6 0x43c20d42278d32 0x11b42ce89531096 0xb2436b80250d9e))) (q (q (w 0x1b4429683950442 0xbb434c8247044e 0x89e26383bf0272 0x19fc07383db0955) (w 0x1b941ca82210592 0x13c429686a10c42 0xe741d083a3010a 0x4e411382ed0d32)) (q (w 0x89c1d18463077e 0x1b92113c3bf0272 0x1fc30742c79136 0x1cf40c382048593) (w 0x22f401242058b3a 0x137c3dc866105db 0x33c1e583cd0f52 0x198c32a808509e2)))))) (q (q (q (q (q (w 0x4e429687a10cd2 0x14b43d08979077e 0x1b921bbc3bf0272 0x5343d443db8a5a) (w 0x13c41ed82f90837 0x106a231c247010a 0xf34231889b019e 0x21427882470796)) (q (w 0x12aa067c3bf0272 0x1a841ca82211086 0x214278852d0c42 0xf6c1ce83a10746) (w 0xefc09c80cf0746 0x46427185de819f 0xe8c1cd852d0832 0xf3c15f84970332))) (q (q (w 0x33c159897905fa 0x10c41bb83bf0272 0xc1c03d40cf86ee 0x254c00c43778616) (w 0x1ee424d846d0dd6 0xbf442540198746 0x661d1846d0032 0x3241ca822108cd)) (q (w 0x4e429683db8c42 0x4142f24419877e 0x106e30c878b004a 0x942fd86e70bc5) (w 0x22f4110841b0192 0x91c26382210032 0x14b41138419058e 0xe5406783bf0272)))) (q (q (q (w 0x641d183da8033 0x33c1df81390a5a 0x25c128833c8033 0x941fc85cd0a0a) (w 0x109436d826507c6 0x10741df8139098e 0x6611380190dfa 0x254a067c2710f0d)) (q (w 0x6b410c422788da 0x21c04082288433 0x7240128390867b 0xf6e49886210fca) (w 0x1f9430587530721 0xf6c00c89310c42 0x10e413282908723 0x127c1a0840a87b7))) (q (q (w 0x16544a985848833 0x8da102c20508da 0x7dc20dc1b50442 0x814233c60308c7) (w 0xf344bc82f90602 0x24c400c8247058e 0x12410c8236848f 0xbdc3b285fb036a)) (q (w 0x91c32181f7079a 0x5210cc0250032 0x210a00ac79b01da 0x23c2123c39d0742) (w 0x88441242c78736 0xf3c12382bf092e 0x1a84372808509e2 0x106c30142478746))))) (q (q (q (q (w 0xb1c0fb82470602 0x1cc410c83a30032 0x10e43a342198032 0x112c2578602848f) (w 0x6449881f70442 0xb1e1c882190192 0xe6c1d188f108cd 0x119e0fb84ae8837)) (q (w 0x106c16384630bf5 0x8640648019004a 0x86600c87310722 0x942163c4250c31) (w 0x10942fd43918016 0x27c0648237036a 0xe54110857100fe 0x6410c82c703ee))) (q (q (w 0x35c06e82468837 0x6410c829d0836 0x13044cd81d68433 0x7d401241b98372) (w 0x6600c82190236 0xf520b9c17305a1 0x197c33481470736 0x197429883871262)) (q (w 0x1df410b41f58032 0x14c40fa826504be 0x6432e834b070e 0x85e00c861483eb) (w 0x138445a82030d45 0x11542298575040a 0xdfc32587c112a6 0x13241ef88e308da)))) (q (q (q (w 0x7d434486c70d86 0x80e09c8019084a 0x5a42df89330265 0xae439d87410b0a) (w 0x11b44a988ef092a 0x88437385e6840b 0x8140d385f70032 0x1b1c34484f111c6)) (q (w 0x1e0a10cc3e50032 0x86409c441b863a 0x85c1018395084a 0xd2c160413983ea) (w 0x1252101c1390a62 0x866236822b07a2 0x1f0410c81270141 0xe2c04c85df08da))) (q (q (w 0x7d426385c71262 0x1a3c03f8425070e 0x49e09c82030696 0x1b5c10284071001) (w 0x49c34686d11262 0xe1c0fa801909e2 0x14c421281390406 0x12e414041278272)) (q (w 0x7d629883870c72 0x178a093c139024e 0x1fc2e386770132 0xe1c33085310d1e) (w 0x1b1436d86cf0696 0x3ca09cc019024e 0x14c428384610efa 0xd2c132825f098e))))))) (q (q (q (q (q (q (w 0xe1c09c86390972 0x3ce00c81270d8a 0x6f429c41278f0a 0x145408984a50ad6) (w 0x8842b841138cca 0xc8a09cc63b00fe 0x8dc287897f0332 0x4e40ea8209054e)) (q (w 0xe540fb86c70242 0x22d428d849d09ae 0x3c29a86730226 0x1f041a082750bce) (w 0x238c23681470c96 0x1a2436183df024e 0x3cc0908019098e 0x51c1784113853a))) (q (q (w 0x1f241ea877d0736 0x24c41c38121098e 0x220a093c5310696 0x49c3be87970f92) (w 0x44c1c385310696 0x9d41a4411381e6 0x4e618d8344824f 0x25720a3c01905c1)) (q (w 0x97c25e80fd076e 0xd2c13284390c72 0x3cc10b8387098e 0xfa42f340fd8226) (w 0x12403485f68407 0x124417b83db019e 0x9c4101844f11de 0x11b413284390f62)))) (q (q (q (w 0x7d42128019028e 0x33e079811301fa 0x1b14079864301e9 0x6617680cf0032) (w 0x21ea067c53f0b01 0xc9a079c6d101ce 0xfac46d40fd8e92 0x114421684928227)) (q (w 0x59e2548166828f 0x7d625884b50fb1 0x1acc22787df0921 0x94256895f0a0e) (w 0xf5c352836105ee 0x139c1bd82e3015e 0x1aac01286a48407 0xdec1718203084a))) (q (q (w 0x51208cc11909ce 0x19c20a2c4a3037a 0xbea101c66f010a 0xec41ba4217894e) (w 0x6404285d68433 0x22c0d0865a8457 0x18dc35b86130532 0xb8c101844f010a)) (q (w 0xdec110850b098a 0x14c411784e70502 0x1e34164865884bf 0xd7c01282990176) (w 0x46435286330d52 0x113c10184c504be 0x88411782810a16 0x14c4273837b05c6))))) (q (q (q (q (w 0x2404227822e8233 0x80c12fc6ab01ce 0x6429882e3004a 0xa0600c866e84e3) (w 0x1964354838f04e1 0x9c629882990032 0x9c4262838f1215 0x10a410242718a62)) (q (w 0xf94278823d0332 0xa6432c86ad0d02 0x184435986ab0442 0xefc41d80250032) (w 0x81613884e50a62 0xa6432c825f0d51 0x81441d8281004a 0x18ca102c0190a62))) (q (q (w 0x1f5a102c2050032 0x6dc29e81f10962 0x87429881010472 0x7cc2c988930386) (w 0x7cc1fb84f10af6 0x87629884f1114a 0x10bc2e384c70119 0xe1c338865b0d6e)) (q (w 0x14c401f408d8a62 0x19bc1c786a9085e 0x87431b808d0cb2 0x814352403f840a) (w 0x97e29882dc811b 0x23fc25b84b902e5 0x9ac45d84610a0e 0x1314046838704be)))) (q (q (q (w 0x464298821d007e 0x18dc07a403f840a 0xfe01f8205011b 0x23601f80850119) (w 0x1fc045888d0ce1 0x14c441d40f5810a 0x17d401e80a08233 0x13141c782211006)) (q (w 0x196c31b81a10d6e 0x464117844f0ce2 0x234042861301ea 0x4c201fc531007e) (w 0x8402c408d8e9a 0x147a010c0bd0176 0x106a02cc3a508e6 0x99422e40bb8702))) (q (q (w 0x28c008809e817b 0x3d610684228023 0x103a08cc367053d 0xbe051802f0062) (w 0x1a9a0b9c3eb0921 0x105a102c0850032 0x80a10ec0d901ba 0x263a101c6710032)) (q (w 0x1c1c1d5422f857e 0x9c618b832684bf 0xa061b585910421 0xde41c283050561) (w 0x1f1a14cc3d507b2 0xed41d882b1070a 0x1e9a14cc52f0532 0xfec23480dd01ae)))))) (q (q (q (q (q (w 0xa9e06e80d702a6 0x12440c280cf0351 0x33e228820b092e 0x1c9414188d70c51) (w 0x13f427d820906de 0x191c31680d701b6 0x103446c840a8563 0x2411585e08583)) (q (w 0x175c267891a8593 0x2406d82010002 0x7e444f42dd81ae 0x1fc06b82dd0c4a) (w 0x18a421583e50c0e 0x18dc4ca834485c3 0x127c171c25b0b46 0x20541f983ef06de))) (q (q (w 0xb8a176c6470c5a 0x1f2c281849b06de 0x21c17681d10ef2 0x10ac22882e10116) (w 0xb2432686470c5a 0xd9c46742e18c0e 0x1bac3a1829f05c7 0xacc166897b0622)) (q (w 0x178c200844f08d2 0x1e2c26582650c6e 0x22c04380810bae 0x37406b800902a6) (w 0x1fc32686470c5a 0x36c266891a85db 0xbb431482f181ae 0x1fc30382e10c7e)))) (q (q (q (w 0x18ac27d42e18592 0xc9c195849b04aa 0xbb606e80d706da 0xbb42eb809705e1) (w 0x24164864d099a 0x134c4bb42ed85c2 0x13ec32884d70936 0x13dc0ea42f18ec2)) (q (w 0x67415842fb893a 0xfac248849305f2 0xbc41b382fb0f46 0xacc24182830c6e) (w 0x100422784690542 0x9942f185d3083a 0x1e2c26582470e8e 0x55c06e80d702a6))) (q (q (w 0xb84164864d0c5a 0x54e00482ed0be2 0x174c1e485c50d91 0x107421c82f90b46) (w 0x6c1fe86f704ba 0xc9c195831504aa 0x82c32380d70ed2 0x1ddc22b844f1032)) (q (w 0x17c40a9863306da 0x24170863f05da 0x1dda0a9c2c90c9a 0x25c16e42b186da) (w 0x2410080010bae 0xf942e981a10c52 0x54c21584510c0e 0x24164864d05c2))))) (q (q (q (q (w 0x6d40fb813682a7 0x2406c80d7001a 0x27a09bc03502a6 0xb8430381370192) (w 0x4de17086070142 0x54e20e82a70f69 0x246a153c7b5099a 0x42eb84cf012e)) (q (w 0x8ac06b80db054e 0xd12153c0090c6e 0x22c1b98319074e 0x1c10e42b38b76) (w 0x10940a98643094e 0x55c06e80d9083a 0x113c2658938800f 0x35c3e584fd0c7e))) (q (q (w 0x193432884d901ba 0x8ac00380010bae 0x6742ad40d78012 0x2840e881330df6) (w 0x17c409b86470146 0x1d206ec009054e 0x101c1e98235018a 0xf4006830d0696)) (q (w 0x17942e980dd006a 0x36406d894f03ee 0x35c1c4820b041a 0x175c32682a70be2) (w 0x2411580070002 0x1d632181370c76 0x25ac0c184490e19 0x11b43f085ff0736)))) (q (q (q (w 0x834105838900ea 0x1c00085d701ae 0x191c316865109b2 0xa9c2f881370c76) (w 0x1e004822b0c9a 0x4dc31d834b0531 0xce437e4075800e 0x1c03a86330002)) (q (w 0x189c2a684fc800f 0x1c2f04075889e 0xd8c27f40078012 0x35e18682588013) (w 0x105c20981930909 0x1e6206dc43701b3 0x16b416040dd89b2 0x17c10f41378b6a))) (q (q (w 0x10ac14d888282a7 0x13344414157883a 0x1f420abc42b02ae 0xe2431c419380fe) (w 0x94421880010bae 0xab415182a91176 0xd2c21e421d800e 0x24b40d085d700fe)) (q (w 0x8742ea8451049a 0x8ac2ec421d800e 0xa8c15488bb043a 0x68210ec007055a) (w 0x1fc2ea825988a2 0x93419a83370996 0x175c11585d904a2 0xaa445d84310002))))))))) (q (q (q (q (q (q (q (q (w 0xa6600382ad0546 0x130c0e381e90a45 0x13ec2ef84d709a6 0x3412882530ec2) (w 0x22ec11585d911d6 0x1c15682a30552 0xd1c01d878883d3 0x128c0de80a1068a)) (q (w 0x115c20080df03ae 0x10cc2f181e9089e 0x2d412c88830536 0x173c129807f0666) (w 0x8ac00085d70bb2 0x179414c8363049a 0x8744c088bb0862 0x1c15682a30552))) (q (q (w 0x11440738814816b 0xd8c05a833b0baa 0x8ac2ec82510532 0xaa445d80010bae) (w 0x10c400382ad0546 0x15e43aa85e2816b 0x227414d853b0866 0x126c44180870102)) (q (w 0x205417981d70932 0xd8c196885509f6 0x93412185cf04a6 0x2d42f280010bae) (w 0x8ac2ec84310506 0xab415182a91176 0x227443a41e9800e 0xfbc15d8081093e)))) (q (q (q (w 0x17543e78259102a 0x176412881e912f6 0x22ec00085d70456 0xaa415685e50862) (w 0x320f4c0070546 0x189c0b888eb00ee 0xd8c144828b08d2 0x132c4bd87470802)) (q (w 0x94c06f80e71106 0x26041158251049a 0x22ec00085d7043a 0x1c15682a30552) (w 0xa6605a85e50862 0x5b4144828b00ed 0x100414d810702ea 0x113c22888830996))) (q (q (w 0xa6437d81e9001a 0x4840e4824d04a6 0x42eb822b0bb2 0x2d42f284311176) (w 0x1c15182a9055a 0x13c0b6807683d3 0x1da027c2d10802 0x13c234862702e2)) (q (w 0x220c14d82890516 0xcbc2d98259001a 0x2d40f4807f0662 0x42ec85d70bca) (w 0x8744c0822b0862 0x94412682530242 0xa8c15482ad1176 0xa6a027c1c9000e))))) (q (q (q (q (w 0x132c05ac4390456 0x87c233417184a6 0x1c02785d3035a 0x7a61d08724835b) (w 0xf341b3819f034a 0xc0447582ff092e 0xd9c0f441a58192 0xf3c1e6818506de)) (q (w 0x27a0c2c491092e 0x5405180410102 0x1bd42f183df005e 0x124127824d05ee) (w 0x114414181a5001a 0x22ec215822b0bb2 0xaa415685cf0486 0x13c2e980070546))) (q (q (w 0x125c3ab8184802b 0xa0c12185cf002a 0x8ac2ec84510856 0xab415182a91176) (w 0x3ac1074015800e 0xd12017c7a3041a 0x1f2c281849b0786 0xbdc0d640eb88a2)) (q (w 0xbc07580cf030b 0x6940068049002a 0x10ac2ec84510506 0xd2c4c085e50456) (w 0xab445d82430b9e 0x174c00382a30552 0x1240c241ad809e 0x26040d2800d019e)))) (q (q (q (w 0x13c2e982430b9e 0x22ec01784510506 0x1c15682a30552 0x23bc2f140cf8856) (w 0x93417b806907ce 0x178a034c007049e 0x1a4248846d01b6 0xaa412985770bbe)) (q (w 0x93412780d7001a 0x174c067809f000e 0x362158451009e 0x1fc00687750f95) (w 0x12a426385d912ba 0x6b419a8337094e 0x94412681710baa 0xa8c15482ad1176))) (q (q (w 0x3602785d3000e 0xe2428180cf12b9 0x131c2ea85d908a2 0xa8c15482ad0996) (w 0x1a60068363000e 0x260400a80cf01d5 0xab415182a91176 0x1241874015800e)) (q (w 0x1752067c28d0526 0x17642f28439002a 0x93c12680cf0456 0xa8c15482ad1176) (w 0xe2402785d3000e 0x2d4441400d801a 0x94c034800d035a 0xaa415688bb049a)))))) (q (q (q (q (q (w 0x13c2e980070546 0x421281c0801b 0x175c02785d3049e 0xa8c156800d1176) (w 0x22c2006c0070552 0xaaa00ac4cf06c6 0x114440a850301be 0x133c14d804f8baa)) (q (w 0x42eb8251002a 0x93400685f102ae 0x22ec11585d904a6 0x1c15182a9055a) (w 0x1a421c804e80d3 0x133c2ec8251002a 0x8ac0ab80010bae 0xaa445d8253049a))) (q (q (w 0x17c400382ad0546 0x22f42f84015801a 0x22ec00085d7001a 0x1c15682a30552) (w 0x3600a85d30862 0x5618c82850685 0x13e265875f0801 0x1c42034c49b068d)) (q (w 0x14e205ac6c908e6 0x1e7439340cf8102 0x36e1b686e881af 0x1fda075c36f079d) (w 0x168c12d402b8056 0xe4c1c081ca82af 0xe4c1c0800a82e3 0xe141bc800a830b)))) (q (q (q (w 0x22f4359402b8056 0x177c07f86e2834b 0x71c2b941ad8d3e 0x7060fb811b0d7a) (w 0x1b3403785a10c05 0x2fc05b83890182 0x426334810902da 0x120430183ad032d)) (q (w 0x213c0ae85a1023a 0xe0405680c10d9a 0x2fc05b83890726 0x3dc08441978ca2) (w 0x5fc0ae81098206 0x150405b857d015a 0x19440078023004e 0x6ec0de86a10dca))) (q (q (w 0xc401a81d9041a 0x1ba40eb84a3068e 0x19fc05080df0032 0x422013c5df0d82) (w 0x1b7a00fc023003e 0x15a084c197103a 0x14ec084866903ee 0x7c0ae817f0af2)) (q (w 0x2b4125820d0416 0x8c05f80b706c6 0x1fc04080870bbe 0x1b9432881ad004e) (w 0x6437480df0d42 0x30a00fc67f0d82 0xd1c16d834f02fe 0x6ec37c821f09fa))))) (q (q (q (q (w 0x92c0e9849d0946 0x1ba406f86a10ca2 0x82433f86c10032 0x188435981a5003e) (w 0x8e24c8922803f 0x111a013c26f03fd 0x5840ec40578712 0xb0c2e4410982c6)) (q (w 0x19d20b0c35b05d2 0xaec4c740bd817a 0x6963dd8520832f 0x16b42c288c70425) (w 0x176c09b41ad8b56 0x11441bf4137902e 0x7a63e9821e8397 0x7fe29086950471))) (q (q (w 0x19ba107c1a71371 0x91a109c6710002 0xd8c3b3421d81fe 0x54c063422b8ce6) (w 0x18a40da81f7046e 0x8ac30580c90bde 0x584161839906ba 0x58638e86730406)) (q (w 0x58416183050651 0x132c1f1829a82c3 0x1ef420e869b04ca 0x58610182c302c2) (w 0x17ba0edc1db0a51 0xf3c30580c9060e 0xe241c086730b92 0x19bc161836305ee)))) (q (q (q (w 0x5860b086710002 0x2f622784510179 0x4da115c3df0f6d 0x5ec38841379072) (w 0x1bb437f81fd09f6 0x2542f8417b89b2 0x16c42cc85c08473 0x2e61c080b88487)) (q (w 0x1dca123c04d0be1 0x9460d783ad043e 0x33a129c2030cf9 0x43415a40cf810e) (w 0x79212dc1310926 0x133408083fb02f2 0x175c04285e082f3 0x93a137c3e30b9a))) (q (q (w 0x22b41fd42898b9a 0xc7c15284690536 0xf8c26a85370986 0x9be13784cd0386) (w 0x5e41ff80290499 0x13340e183e30202 0x93c15480d88053 0xa413783e309aa)) (q (w 0x1a0a014c3e30b9a 0xf8c014811d0512 0x1e541264029800e 0x41400640d987fe) (w 0xf8c26680d90203 0xa62198029000e 0x184a06cc0930019 0x196a082c611010a))))))) (q (q (q (q (q (q (w 0x77208ec659010a 0x7dc37841018202 0x1bb40c5871082f3 0x93e05680c6849b) (w 0x1b6a137c25100ed 0x14b41244289884a 0x25e04b82388493 0x86211cc34b0e2d)) (q (w 0x254013421989d6 0xa2e04087be804f 0x199a121c89b0485 0x1d4c14e428d8862) (w 0x1b7214cc0010527 0x50c14c42a3884a 0x50e003800d008e 0x63c222898b0019))) (q (q (w 0x107414e811b09aa 0x1e7c148418f800e 0x11c1f487510612 0x954000841d010a) (w 0x28418189508533 0x1c5418983270576 0x1c5414c809a854b 0x50c190818f00fe)) (q (w 0x1bda04dc1f70002 0xa94377800305b6 0x70414e400392a2 0x21400680470296) (w 0x26e04d8001083a 0xc9c15d83690005 0xa438e808b0e2a 0xa24146868707ca)))) (q (q (q (w 0x21404d8699044a 0x1e42001c0010626 0xa6277821f0162 0x2bc04dc00b0019) (w 0x50e04286a88163 0x52e219826907fd 0x63e04280190d55 0x1ae2112c35504bd)) (q (w 0xb6c3e6418f831e 0xb6416b87108513 0x61c0c584108533 0x62e1c48908830f) (w 0xa76057837d06c1 0xa9618e83790c71 0x28a153c0c90c01 0x16bc189874302b2))) (q (q (w 0x20c37783a1073a 0x1a74370809f0112 0x20e00186cb0626 0xa8c14680490381) (w 0x3243008001083a 0x187c00186cb0106 0x13ac05781da8107 0x6944b281b68113)) (q (w 0x2be11f823b02de 0x22420b7c0e50451 0x209c07541a58842 0xe7c1d0839d053e) (w 0xe8c1b3817a81d7 0x7061d1824c836f 0x6fe1e481bf0929 0x7d406380630f49))))) (q (q (q (q (w 0xe8c33f80ad042a 0xc0406483cd0736 0x53a031c6710bde 0x113c21983e30996) (w 0x6640a384930cea 0x207c20a414f8ca6 0x76e21983e30f16 0x8a42a780910d2d)) (q (w 0xb8c4578497104e 0x246335867908a2 0x4e404881db0ce9 0x13b426885290736) (w 0x410982030cfa 0x1c2411441f58ce2 0xf1c4138261013e 0x30c0bd8139092e))) (q (q (w 0x11d423981b70746 0x53c23581f50cfe 0x6d4329871d0426 0x19ac33c81fb00c6) (w 0x664101867d0ce2 0x16842f740638c16 0x16941d6814f8ca6 0x18e314860b00c6)) (q (w 0x8c0dbc5831021 0x1e6428180e909b6 0x8e228842d102a 0x10b40fac3210425) (w 0x4a443c80a4842b 0x21d404f428d81d2 0x1b241a142a984c2 0xfb43e7849f051a)))) (q (q (q (w 0x19c4130885f0552 0x1144335829705aa 0x125a14bc253085a 0x8a414f87c5051a) (w 0x19ac33c885f002a 0x984074821508a2 0x125a00ac253085a 0xa1409485850f8a)) (q (w 0xa542d581390146 0x19e4130801504f2 0x94c21684510cd6 0x560748215052e) (w 0x217c09c82850e01 0x20543e788950552 0x19e414b8261002a 0x19c41298451085a))) (q (q (w 0x1b9c0064015842a 0xd0a146c20904f3 0x1f2c392849b05aa 0xdbc1e1828d132e) (w 0x6740d1886d06c6 0xb8c216866b0cf2 0x3242f7825308a2 0x85433780150ce2)) (q (w 0x2441e28138851b 0x1144216828d092e 0x94c10a80150ce2 0x263c1a88344802b) (w 0x125c3e282d90046 0x10b43358679028e 0x19c4129801508a2 0x135c2bb4091842a)))))) (q (q (q (q (q (w 0x14bc11e82090f96 0x1474047428d89a2 0x68c146867f10ce 0x19e40488199033a) (w 0x5433982530cee 0xc3402b408f8c16 0x17bc1cd86730cde 0x182c00a8215034e)) (q (w 0x263c0114057811e 0x15c24b86c90f8a 0x85400a808f050a 0x10b433586790c16) (w 0x51a00ac25308a2 0x1722011c4510246 0x12e41da82130472 0x8643f385210a4a))) (q (q (w 0x21b202bc4d30a5e 0x1374450408f86de 0x11441718725036e 0x11443358679011e) (w 0x23c02b8672811f 0x38c074846b08de 0x19fc48087550046 0x114421681a50396)) (q (w 0x8e129801507be 0x239a02bc0f71291 0xe8c4b982430912 0xf34454836f06ce) (w 0x19f41d184d90cd6 0x19f433c817b004a 0x8f2047c3a3004a 0x18a4031853303d2)))) (q (q (q (w 0x19f44b9846b077e 0x3242f7867f004a 0x2452047c67f011e 0xa6c15082390056) (w 0xf8c3c582650866 0x194c00a86750996 0x17c200ac34b080a 0xae1a583891212)) (q (w 0x23c33980030cde 0x17c2047c60b0ce2 0x18a421b806500ae 0x15e0fb811b011e) (w 0x19602b80230ca5 0x18c08388510bdd 0x19cc0bb82c50df6 0xfe414d80df116e))) (q (q (w 0x194c132878b002a 0x84c26583e30406 0x15c03286750c16 0x9ac4b085c8802b) (w 0x10cc00a40638996 0x15c38e80650cea 0x57429b8544802b 0x14dc081806280af)) (q (w 0x25ca031c62909d6 0xd2c0c540658d26 0xf2415c84fa811f 0x184031409186de) (w 0x8c2d086750bde 0x2402031c4b70ca6 0x3dc0778675017a 0x57c0318121043a))))) (q (q (q (q (w 0x80c33e86290a6e 0x194a031c00f096e 0x5e40a740bd8b42 0x12ec2f8806300be) (w 0x540ca86771276 0x3c2f8406389a6 0xe6c09381390452 0x3ac33f856900c6)) (q (w 0x19e4338821300ca 0x1094101867d0cd6 0x1ca031c0150cee 0x17bc2e4805104a2) (w 0xbdc18083bb077a 0x1f841e683630cfe 0x19dc314839b0796 0x38e101867d002a))) (q (q (w 0x47a074c04d00dd 0x6d440581c7046a 0x3a40d981af075a 0x134c2f88629008a) (w 0x38c33880650cfe 0x3a600a82030cfa 0x45c0bc82170e65 0x25c05e81f703c2)) (q (w 0x3a42f788eb06c6 0x194133867f09a6 0x31c33882130be2 0x19f4314806301c6) (w 0x5433b84250406 0x17c123806e80c7 0x6d402484af043e 0x94205ec62903ee)))) (q (q (q (w 0x18a4037807102c2 0x31429b893a80df 0x40c037819500be 0x13402280270cfe) (w 0x19c410985f100ca 0x1094101867d0c52 0x8c33a80150cee 0x3242f780bd0ca6)) (q (w 0x2ba011c60b00c6 0x18e297843b05ca 0x5600a87bd03e9 0x19bc011802b0ce5) (w 0x8e1118015802a 0x50a015c2bb0ed9 0x94427940658032 0x93c1d6406f843e))) (q (q (w 0x1afc04186b0815f 0x31604a800c817b 0x25d2071c08b09e9 0xecc14e40e98116) (w 0x3de10585dc81df 0x35a08fc38907a9 0xb2c19b40d786c6 0x1c7a091c36309f2)) (q (w 0x14dc1034143870a 0xa4c34c414f82ba 0x5860f9801482bf 0x184a0bcc1bd0465) (w 0x1da20bdc6110006 0xc359418b8116 0x95449a41958d82 0x50e1a58142834b)))))))) (q (q (q (q (q (q (w 0x6ce35c80030d55 0x520e5c8e70329 0xa0c39241e1917a 0x7d60b481d883d3) (w 0x2f2101c20d11ce 0x81435a4207917a 0x19603286b68427 0x8560ea808112f9)) (q (w 0x2054307807f0245 0x35c0c0412381ce 0x60611480ea81af 0x175a100c2010029) (w 0x1142ef42198126 0x5361ce814c843b 0xbd20f4c7a303d1 0x21141e6422384f6))) (q (q (w 0xc2418283908467 0x2e0058356846b 0x8e61c6837d0135 0x30a11ec39d136d) (w 0xe5c04d424788e6 0xc2404d424f8706 0x9ae10d801484a7 0x9ee32d80190239)) (q (w 0xddc146c04d04dd 0x20411480370bda 0x2ec051809f006a 0x198c32a83c301d6) (w 0xd8c304800f0c4a 0xa3201bc36d0cb2 0x17b405d8377008a 0x174c3048037124e)))) (q (q (q (w 0x22f400a86250cb6 0x9ec333836d0cb2 0x57c437403786c6 0x77408080df0cbe) (w 0x5410d890303e6 0x86e407801483e7 0x182208ec9310239 0x199c32d81f301d2)) (q (w 0x54c13c411d823a 0x1894028825100e6 0x174a028c30b0726 0xef403080af09c6) (w 0x23ac2f6805100f6 0x47432c86090176 0xde3348625006e 0xf6438582eb0471))) (q (q (w 0x1962028c3b90a5e 0x14432d80030696 0xde33480370cba 0x612028c4a90c81) (w 0xddc137807100c2 0x11404a804d0172 0x1e8449385ed0ba6 0xdc28986250c12)) (q (w 0x1cc047865c80e7 0x8d41e940738ba6 0x1ee152834b0c72 0x47632c80010cb5) (w 0xa7a0a9c4a91011 0x60c24a41858bfe 0x219c10a41f388ea 0x13643d1820b0376))))) (q (q (q (q (w 0x1b8400c86ac842b 0x5a60b488ee846b 0x520efc1df0029 0x79400a41e383c6) (w 0x7760ee801483cb 0x52049c0930029 0x133c00a40998132 0x7e60fc80148473)) (q (w 0x5207dc0fb0029 0x72408341c38386 0x9463978014820f 0x520f6c1ed0029) (w 0x20c400a428d911a 0xa5628080148527 0x5214bc8d50029 0x95c00a429d8fd6))) (q (q (w 0x960e4802484af 0x5206cc0d90029 0x81c00a41018202 0x57e0af80148393) (w 0x52103c2190029 0xf8c0a540159092 0x151c19281e88297 0x116c26c84511322)) (q (w 0x1a9434286bb03d3 0x10ac0ca803f017a 0x7a621581e88433 0x17aa150c6fb0195) (w 0x97c12142a98da6 0xd44da86128557 0x86435b8439027a 0x1a9408881ab022e)))) (q (q (q (w 0x26d401c866c806b 0x82434286bb0116 0x18dc352821f02fe 0xab407081d8855b) (w 0xd432d86130116 0x18dc352821f0412 0xbec3d182ac856b 0x184c32d808b1032)) (q (w 0x1a9410482b503ee 0x26d2156c03f017a 0x1a140ea81450072 0xaf20a2c6a50116) (w 0xad61b4837109f2 0xc5c4ce849b0055 0x14ea15cc3270656 0xad42e281290b96))) (q (q (w 0x157401c803d0572 0x9640a2820b136a 0x1a1435d83bf0862 0x1a94045803f017a) (w 0x8dc0cc80b4828b 0x1f842ff835504be 0xb3c35c842508da 0x65410c84d90d6e)) (q (w 0x196c0fb8111006a 0x1aec1df808b028a 0xfc05e86a50d0a 0xaaa01ac613055a) (w 0x15dc249819508e6 0x7b414984a90332 0x70c34286bb0436 0x151c22d83bf02c2)))))) (q (q (q (q (q (w 0xd4228842b04d6 0x2d6352803f017a 0x8ec05a852f0395 0x2f4228826b0bc2) (w 0x2d601a8161007e 0x2d435b829d0bc1 0xd601a81c302c2 0x2d61c083930135)) (q (w 0xd92088c08708f9 0x124c14281fd0306 0x1c4438c88e71322 0x94a0a2c4d90bfe) (w 0x39446d41cb860a 0xfc35a41ed87d6 0x21404142198d7e 0x94e19080bc8107))) (q (q (w 0xc841b680350d69 0xa161f5845884bf 0x187a120c19d0481 0x3242fa429d854e) (w 0xa9e14e80190c26 0x90a005c31d0015 0xe8c3f042438122 0x27c130833c8557)) (q (w 0x9cc3d78342855b 0x60215ac3a108de 0xc1c04d40118022 0xae61d1844a8303) (w 0x146215ec03312fd 0x19741b68761090e 0x136432d811d0006 0x196401b827b0cce)))) (q (q (q (w 0x4940c5411d80e6 0x23dc22c41258116 0xda13dc46d03e6 0x474001865d0746) (w 0xde03986590cb6 0xb7a039c46d026d 0x47614c84770752 0x11e209bc537037d)) (q (w 0x1b020dfc5e90ff6 0x19214cc6b3010a 0x14b42c585c7098a 0x194124824e80cb) (w 0x22c08240658862 0x19649886a500ca 0x772082c13f006d 0x4ec01b413f84d6))) (q (q (w 0x7f60fe88b48277 0x93e2fa80030be5 0x81a11ac0830469 0x107c2644207812e) (w 0xa60ad80288583 0x52074c0e90105 0x109c3aa40158472 0x1ee003807a82b7)) (q (w 0x6da120c4270481 0x1340b841b7848a 0x91623a824682e3 0x472044c3bb0111) (w 0x10ac4b8411d84e6 0x1d62788074848f 0xda06bc12301ad 0x6ac01b41238362))))) (q (q (q (q (w 0x6c60da80368357 0xda0dac435006d 0x10dc01b42738872 0x7de0fb80368587) (w 0xda0fcc1f9006d 0x10c01b40498092 0x3ee07d80368087 0xda08bc117006d)) (q (w 0x3e401b411b8236 0x3fe07f803681f3 0xda023c047006d 0x4840854037827a) (w 0x5dc09081068217 0x682083c3ff07f2 0x87a090c0e7024a 0x132c2004125822e))) (q (q (w 0x5de10189d6827b 0x75a162c6350da9 0xb2604380a10026 0x8da165c1f7129d) (w 0x8e40f242cf8362 0x17e02f80c685a3 0xe941e081f30e49 0x592063c4d906de)) (q (w 0x1f6a134c0ff04d2 0x4fa16ac11b03ee 0x25bc09e4097812e 0x187c00c861085af) (w 0x35e22880d685b3 0xc9444a82b30af9 0x374433820b04b2 0x1b2c26c8451005e)))) (q (q (w 0x10bc36386b50426 0xc4050402f81ce 0xb7621780d685b7 0x6d41f180ff0f29) (w 0x5740e382ca85bf 0x46c01b81230356 0x81436542cb8586 0x51c0c4875c840b)) (q (w 0x82c1f84189833a 0x66c0b7829e85c3 0x3520b7c0c308ae 0x20432b40d589a6) (w 0xe8c0934005800a 0x40c1368152824f 0x26d88ca 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,15100207189),(2,2150098844208105591415719946510340),(3,163),(4,121504424476732),(5,117112150016204),(6,132),(8,2535563673064448459990437244059654),(10,990910679573217332),(11,68726724984883),(12,16980287575),(14,722987208043732522256977526788),(15,139649050722388),(16,8117486230121823289488),(17,103915527094324),(18,139103723774005),(19,8449568142649289932933),(20,14698373294),(21,68727664648261),(23,67704531826330298489315353),(26,15101231190),(27,8560118009300832550952),(31,2072801),(32,19948751844240868136501252),(33,79723788017704),(35,9195003944),(36,9731907624),(39,584376917884760123066152296498),(40,1130524467044843668),(41,7231902889799566033029),(43,631423173033954123608208277666),(44,69825498570814),(47,122057535996049),(49,1148553160010694818),(50,1148556998972186665),(52,8255103046),(55,8117418661831949516936),(57,21103644626026188186625784266485153824),(58,1067474067898998906),(60,103915861745684),(61,1031448024625938645),(65,8322211925),(66,16979255381),(68,140204243206363),(70,144297005627674727207321776929830883885060),(71,15101239429),(72,563017030140936269),(73,10000310324),(75,117110337732660),(76,117107988668468),(77,14631420108),(83,8523355057914252664856),(87,999896434928132238),(88,13826097307),(90,14832804046),(92,120410818642060),(93,17114554581),(94,16913170556),(97,37782953658532082238308398),(98,1745045),(99,172884213733463817585113272509252885757996),(102,95669055668379),(103,14499438108649850052614),(104,17114833134),(105,1148545463832322223),(106,140200283406502),(107,65289853135172510507507753),(108,1220660),(109,9372080965826292457557),(110,69827377799260),(113,4612122914324513988633),(116,436896998315434009),(117,123315045764145495862165536),(119,137454054760658),(120,10773348923201055662084),(121,1026879545892315177),(122,562979093835259945),(123,68725651234869),(124,125905692565544),(125,90718635196456),(126,414377898989232148),(127,125905155432488),(128,1031427681110097972),(130,8560118009300698333224),(131,604184865318429929678664278057),(132,29140346839060),(133,1026915284114505769),(136,238718270792998917),(137,1182081070102560481626322656797695643345895428),(138,30830043577577798159613956),(139,11745419304),(140,1010196854899879905402200621122),(141,15503515688),(142,572025879065714767),(143,1153045214564909269),(144,37782658488095159175290900),(145,11879686184),(146,103915057332264),(147,572013784035155975),(149,8560329672983143260247),(154,8275532636549074095612825636020290),(155,42374132269261815218502413365289812016),(156,6308945939),(157,8560118003803140194344),(158,8707894651364685938852),(159,101166076821556),(161,123709353992340),(162,38388006954238243437871170),(163,563010433339228201),(165,1099005318040682629),(166,6510305367),(167,77075957777940727406543002),(168,1806001728584532012),(169,1130533264211607716),(170,113809185407112),(171,1787975236655292420),(172,30831187460381592374026244),(173,56631425884201),(174,102266259734690),(175,15301681204),(176,1515572),(178,623991905946860888497117528197),(179,16443211963),(180,572013780746477605),(183,170159296342070071981092742894041241370630),(184,8154420244067006873733),(185,2190757759855712394223207185858604),(187,314474552821343049278430756884),(188,549493036447866899),(189,15101231128),(190,71333560125763488272449669),(192,119860794851473),(193,69827176046639),(194,8275532640175999137420350381998146),(195,468430990793498671),(196,4612154448317528793129),(197,414377898519330841),(199,16980426854),(201,972894630654484501),(202,139653077958782),(203,262472305979671137239970652226),(205,68723436593188),(208,486444288650321940),(210,1062977070776754213),(213,11879702568),(214,809651172998585131979917328450),(216,11879456808),(217,126458938425446),(218,128108608659496),(219,32039855012066195602448388),(220,8449599694786997428260),(223,5313157746368476160024),(224,572025878663061551),(225,1466420),(226,9445881522749001482414),(228,16912449588),(229,15101280465),(237,609138438938101369159712899113),(238,846777896022474804),(239,9002857885867223318580),(240,1744948),(241,9002839868169239298100),(242,9002857882567748780084),(243,69827176153135),(244,38388006936219995228094517),(245,727940178934488086356751859717),(246,9683608126280175465482835204486763244337032896530),(249,572024229865324591),(250,490925348289355796),(251,1515560),(252,12415565864),(254,69826370838587),(255,633902378359595182179011231928),(256,8412152194057900466201),(257,572025875709927444),(258,123153624596567),(259,9999908916),(263,468396903785242641),(265,16980377696),(266,314474551345585506233505488902),(267,16443179174),(268,8322285654),(269,9002857885867223064628),(270,139647708635262),(271,12685000866),(273,140203236384913),(274,2150173131189781296628164591108116),(275,69825901322327),(276,1842008532686258180),(277,68726389776452),(278,21341651007),(279,269902968640626434002379194434),(280,3837386693625053306912),(281,20605184110272661353157096541172285472),(282,8322375767),(284,16443416628),(286,563003285842878544),(288,56630217924649),(289,2576175541549400078894363407040573),(290,38388006958742391747002426),(291,68726255484964),(292,17114833103),(293,563000534983155748),(294,69827377741871),(295,123709286383632),(296,139100570034228),(297,16912449621),(299,1148513574035144756),(300,563005482315620372),(301,4990047236500343838250666148831240),(302,1459221259950268420),(303,68725718564949),(304,22542136057863),(305,972890232742617221),(308,76170886956377526894633000),(309,1548340),(310,1130529414310109317),(311,8117504230224869556360),(312,50583239294995),(313,15638241320),(315,1468220762757849094),(316,120960574783633),(317,572014334193565743),(318,15436726471),(319,14161477798),(320,20605184110272661390041570891260182572),(321,68726724976693),(322,2494993903910487432562519350542374),(324,69827377619015),(325,29139474259987),(326,16979755060),(327,972891881875234825),(329,12617908276),(330,7859141735599918301236),(331,1026922426577354792),(332,139654957006974),(333,76171329691790631067287748),(334,1134986279256858657),(335,15053020595190753755202),(336,87046496367388738797707289),(337,138553901154409),(338,125909182669013),(339,959345893789409313),(340,309517956887257701553426268201),(341,572025879065796695),(342,15089733919009629536281),(343,120958896783493),(344,563009333559468052),(345,8214690355266556165292223898001429),(346,468430992605634639),(347,102266125434927),(348,69825901371479),(350,32039153918680209994088487),(352,56631627538511),(353,15638257704),(354,9298185902041758228518),(355,15435898904),(356,29140413784069),(357,1040432679865090088),(359,103366442229800),(360,7859159749997756579892),(362,140203236147240),(363,71335072956957909446852756),(364,68175560081432),(365,39034340671495),(366,7969952775289411379241),(367,1040457422299242536),(368,68723436593172),(369,68726725288027),(371,9194119188),(375,139654017376430),(377,563000534513369133),(383,563003284902903825),(402,572024230133956655),(414,15089733919008555704326),(415,9261364524272049627284),(425,441403896880578610),(442,140754603163870),(447,572016533216993321),(470,102266460979345),(471,311992929939422362203222278210),(475,123709823844559),(496,4612172457768235868181),(501,33551491928950896100589612),(506,262472305868950137102397882384),(510,1062977070777794724),(513,1071984270166614182),(524,4058752127208572772435),(543,262474421489161483201370275844),(545,3837386691973973352455),(550,16778748082),(556,554003234286264358),(559,13429788191944442740780),(573,2150190453584401461496005454520324),(577,131407076245678),(578,139654017433774),(625,981896880765149317),(648,6778708053),(651,3837206520499544596488),(661,17114833121),(667,1148555905367113890),(669,1787965337157812228),(671,1751958533056086060),(672,1823994134176776196),(673,17593863905287),(677,69827377356839),(682,3318043),(683,3350811),(687,1153045214564941969),(688,3219749),(689,3252517),(690,495453140528324615),(694,3252519),(699,140204511772897),(700,1783483730447679532),(702,1819512527466643500),(703,1842030525603495980),(707,14794766178158820032578),(723,1643868844672458756),(724,1153024871183433873),(728,14942340130748496445506),(729,436871705521192977),(730,14610298737421724516418),(731,224307217989731),(732,222108194734179),(734,2576128492272046993798198600974340),(738,1783483730447704105),(744,32040297616812779986280454),(748,16912515196),(751,17046732926),(752,1081430),(755,15033466976),(767,563017031013433421),(770,463926292795170823),(782,4575269945379467411500),(792,5704802357),(802,15053034108739421585474),(807,17181941936),(818,468430992672546863),(822,2150098844208105591415721020260358),(829,468418345805676589),(843,22541666254855),(855,3837242549296160636935),(883,990909028627521669),(886,69827377741886),(892,6308945971),(893,468396903651024913),(895,69827377725500),(902,60480052396080),(903,12415467544),(904,69827377872990),(908,69827377872958),(912,5132068673494926748087891515539488),(914,262470492037476332793191841836),(916,6912925781),(918,15301681176),(924,69825498669118),(927,69825968529475),(928,307042076661112988414421516332),(929,123616465476733269268643844),(930,103366442475687),(933,563007133395296304),(934,2150190453584585897409895756611588),(935,76775866388575340004229286),(940,5839167529),(944,69827377856604),(945,1148553160882610271),(951,495453137709432877),(952,563006585048571945),(957,68725651431484),(965,127008962683044),(967,140204243271899),(968,137451571470490),(972,68727664844892),(977,68727664451629),(981,8560262142083107954821),(984,495453140528324678),(987,68726255534148),(988,69827176489054),(994,563007134804615245),(999,563007134804508708),(1007,1035944471051493460),(1015,9445881522744840306863),(1017,57179973722149),(1018,990895283188695173),(1021,79168125870104),(1022,1134986279256465449),(1023,954842291477291049),(1027,563005482785480745),(1034,4612172464368527310884),(1035,53332018831392),(1036,563000534983155732),(1038,3837386660635610390535),(1042,12617973809),(1043,15053020599039849799746),(1046,7181500464),(1051,53332421550148),(1056,495453140528029734),(1062,572025877991931983),(1065,114361021636741),(1070,7181500496),(1073,16913301571),(1074,16912310332),(1075,69827377799228),(1076,9298185950421410545724),(1079,4612154448320481894436),(1080,3984965149810598518789),(1081,8389484636),(1096,486445941273698372),(1098,468429892825489444),(1101,8523702366),(1120,936845489248256133),(1122,122408425186410819356295234),(1123,119688342092277903713206338),(1126,3984965149814424215629),(1129,139654017458350),(1139,69827377856572),(1140,486445940870610961),(1141,53332488167441),(1145,9076870068535266050214),(1147,57179973738535),(1149,69825297277007),(1152,59380540940324),(1158,7248584771),(1159,55529833930793),(1160,69825498636355),(1161,712771),(1166,140754603065569),(1171,53332622385169),(1172,69827377815614),(1176,17114833109),(1191,127005942497446),(1201,572010485164728400),(1207,1022438075987951764),(1209,572025879535558743),(1217,262470492037476332790507159556),(1223,262472305979671137239970709570),(1224,572024230133956687),(1226,119687567288493311217205314),(1232,563003285440184340),(1233,495452590369538065),(1234,572025878663061566),(1248,572024229798355023),(1259,477416199010238508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755311 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x134416a84bb0aed 0xee41a5811e85cb 0xba60b1867a823f 0x4da175c35106a5) (w 0x8dc0cc81230356 0x92411081fe826f 0x95a176c52d09ca 0x9ac11b81230356)) (q (w 0x18a12bc00703f2 0x13e40b9406383ee 0x2f20b9c36706de 0x9cc13442f185da) (w 0xdb43bd89a084d3 0x606185818085eb 0xbee36287290d69 0xaf407c80d5056d))) (q (q (w 0x103420583fd021a 0xac27d83eb089e 0x95424d849f062a 0xcac4d0820b041a) (w 0xda06ac36d05ea 0x6c402482cf024a 0x1e43f740f983ee 0x139412481c503fe)) (q (w 0x35405e84d30a5a 0x1c13986130116 0x1aec17d863103ee 0xc9a03cc0010d72) (w 0x21bc281849b03a2 0x412f879908a2 0x403c86b705e2 0x1e617d81f709a6)))) (q (q (q (w 0x109435c80e9058d 0xd203cc2fb00f2 0x95c03c80d58006 0x2042a1801080f3) (w 0x1844008c0c9013e 0x3e435885f30d4a 0x1a04356800705da 0x7dc26980790d4e)) (q (w 0x134c03140f984e6 0x3e600380f900c7 0xbf42818209026d 0xb8c00d81b706de) (w 0x11443db82b51202 0x7dc17686b10d4a 0x1ab400386a709a6 0x3e435483df084a))) (q (q (w 0x1c03180790d56 0x48c01b401b84ae 0x11fc0068057008e 0x85c13f84bf0806) (w 0xb0c0fb811b05aa 0x6e00d8037800e 0x3202bc08b0561 0x1c0314079808e)) (q (w 0x75c0d2832a80c7 0x6c042806481f3 0x127c18a81ec810b 0x2684138820d08ae) (w 0x38c02b818b05c2 0x2f41b686130116 0x1aec2188631010a 0x1d6435c801b0eb2))))) (q (q (q (q (w 0x38e06a82fb0036 0x1adc251843301f1 0x15c12c89a1089e 0x22c04280bd06da) (w 0x1d6407186b50c26 0x20da042c0d50036 0x5ac3a0845f0b4e 0x38e386849305f2)) (q (w 0xac4195848f0551 0x268418a843106da 0x1fd40f240f985f2 0x36408040938126) (w 0x184c10080d984d6 0x2143ac86b502c2 0x193a042c0d50036 0x92429684830322))) (q (q (w 0x214352802501a2 0x35615680ea81a3 0x55404d827d04c5 0x2240068045009a) (w 0xbdc429408989a6 0x11ac0148495075a 0x2c41dd878f00be 0x1e42080c4d30136)) (q (w 0xeb4060821f09da 0x1c603b8071035e 0x2dc0ae844f02f9 0x11ac10f80290922) (w 0xeec3c7805f0332 0xc2c04d80b10202 0x114026807105ee 0x17cc0448223001a)))) (q (q (q (w 0x34435880d50192 0x1c2698611069a 0x1a9c21886810d5a 0xa604286a50036) (w 0x4fa02fc26b0e89 0x8c11b407182c2 0x37c096819900be 0x7c4086820700e2)) (q (w 0x1c26981c302c2 0x21400d80290862 0x214358852b0047 0x17e04286108053) (w 0xdd42af84d70011 0x26011852f0052 0x2427682090b51 0x8c297800706ea))) (q (q (w 0x54c14383fa8013 0xbdc22780df07b2 0x125424986fb0d52 0x2423585f3028e) (w 0x15dc48e84a9096e 0x10c4269852f0772 0x6c04280230052 0xee4004402980be)) (q (w 0x8c00d80290ffe 0x3fc0824009810a 0x1c9200dc04704e6 0xf3a011c98f05e6) (w 0x7f430e40298466 0x1c6170817680bf 0x1aca03bc19f0929 0x10c037408581b6)))))) (q (q (q (q (q (w 0x10e00386e7009a 0x8600380cd0041 0x1be105820d0af1 0x9a2044c0ff02c9) (w 0x1c0ae40b1808e 0x3060038536816f 0xeb2066c007043d 0x1c14a40d1800e)) (q (w 0x3fe003826e81b7 0x53a057c007015d 0x1c1654101800e 0x4163a68284800f) (w 0x32092c2b30b71 0xf8c3a781ab0036 0x6e26a811b0586 0x19b2056c0ad016d))) (q (q (w 0x9344eb41378d2e 0xcfa09fc3a70dda 0x1e400341478952 0x3041368106829f) (w 0x6d420a40c18952 0x320a9c3e30236 0x6ac066408f811e 0x2da0aec23f0476)) (q (w 0x14bc08f41658246 0x10c0248170823f 0x10c00640498362 0x126024800c8087) (w 0x3dc061806909f5 0x1a61ce80d50786 0x5ae35980e90d99 0xdbc1e18139087d)))) (q (q (q (w 0x5de1f0881482e3 0xdbc1b389910b61 0x82c06e84510afa 0x58c3b7417d89b2) (w 0x11cc1d2851882c7 0x54e26a81528323 0x67e0ce851703cd 0x1b720d2c0490bf5)) (q (w 0x64032418f831e 0xb840c980f6835f 0x6c649886be8327 0x6d617487f303b1) (w 0x7620e2c6310d01 0x1ac20b4c10902d2 0xaf420641e5807e 0x12840dd81ed8816))) (q (q (w 0x7c20fec05f03aa 0xfc35f41ff822e 0x11b40b18168807f 0x15b40f5853a82d3) (w 0x71c0d5816483d7 0x5960fb81f1046e 0x275a0d5c20910d1 0xb844948203030e)) (q (w 0x5e00b81d483e3 0x4c2095c11b0255 0x60e26c81830a96 0x85e22089730d8d) (w 0x87e141822f01ed 0x5a111c9110d11 0x125a0fac20d03ea 0x13540b2422f904e))))) (q (q (q (q (w 0xc0403b42338236 0x163c10881d480ef 0x79c39c85b1093a 0x27a02cc14900b2) (w 0x23342484149878a 0x54c35b41e788a6 0x84608f820482a7 0x53e0c781f7029d)) (q (w 0x12740dd81910501 0xe408a419183b2 0x4cc096828b0076 0x3840a081a30862) (w 0x69c180806c822b 0x9e2036c03d0192 0x16cc2fa8221072a 0x12c03641418d4a))) (q (q (w 0x12e13c85f5017e 0x50403f8221072a 0x63c01282190d4a 0x52c2f0406d829e) (w 0x37c07386b7098a 0x75c0c8818a8283 0x1b40a0814b8116 0x1a140a78219022a)) (q (w 0x1b60c780250d76 0x1b401280650d81 0x3fa012c18f029e 0x2e40aa8181016a) (w 0x314006804d008a 0x2f44938601009b 0x19601286bf0746 0x194102808f0179)))) (q (q (q (w 0x1912032c0250d7e 0x23ac47482ad0742 0x180414e87fd124e 0x10c401286bf0d3a) (w 0x9405e804d029e 0x1ba435f80bd0422 0x7f2012c02500ca 0x196236842502d2)) (q (w 0x6b40c382db04ed 0x9ec17e82f900b2 0x1aec212816900ca 0x1960d886c080b3) (w 0xc040cc80510e41 0x17d4153823704ce 0xe541108043001a 0x1a14212805900fe))) (q (q (w 0x19401281f7098e 0xa6404580588087 0x1a1402180090d4a 0xae414c4043804a) (w 0x9402180190012 0x17d40d389a28087 0x11b41ca822104f2 0x9400c81af0d82)) (q (w 0x38c0ea40518086 0x205c05284a10252 0x22c236842900e6 0x38a02cc0e501ce) (w 0x17c0ce827b05fa 0x1ee202fc46d0852 0x75407e849d0786 0x39c072805900be))))))) (q (q (q (q (q (q (w 0x1a9404581690296 0x16615c81c50852 0xa6202fc2350d75 0x144004805f00b2) (w 0x792021c0250086 0x84c10c80030032 0x1afa021c0430033 0x14601280430572)) (q (w 0x144358808f0d95 0x14602182530086 0xa415d82bf1121 0x180414e830111d6) (w 0x2c402482b50daa 0x1b8434e800d012a 0x1ba400482a30106 0x9402886bf080a))) (q (q (w 0x47c36540298086 0x1ba4004802900b3 0x1762014c04300a2 0x7ec1c980d109c6) (w 0x19b4104861d04f2 0x2405d86e10d3a 0x14ec4ca834280bf 0x58c251803b0812)) (q (w 0x75c099812d05fa 0x4240da828b03b2 0x1b8434e805f01c2 0x180434b84050546) (w 0x37c09e405f8b66 0xf74096844f04ca 0x56c0ce8493058a 0xa8c02f810f08e2)))) (q (q (q (w 0x1aa02fc4050012 0xf406481a70602 0x1ae429800c80cb 0x194300818101a2) (w 0x15242be805d03f6 0x1b8434e80cf0a82 0x9a02ec081010e 0xa7406f86d5008a)) (q (w 0x98440e8605001a 0x125a022c4050546 0x209c2da83cf057e 0x68c099809d029a) (w 0x1b8415a805d01c2 0x21c040853b067a 0x1dc02d405d8d3a 0x43c238819d031a))) (q (q (w 0x165411682b500ba 0x2ec02280cf0a92 0x24151869d00be 0x9401486e9080a) (w 0x16402180510d7e 0x10c02886e90012 0x14cc0fb815c804b 0x144c1df84f10053)) (q (w 0x31c3b04043804a 0x1c643768739048a 0x7cc0a48710808b 0x14602289d708ea) (w 0x1aec10182e109b2 0x1ae401b86c080b3 0x440d2405b8086 0x3a436c86910d56))))) (q (q (q (q (w 0x7c0fb813a8023 0x3a408d8079006e 0x10c02d80110586 0x243594011804a) (w 0x109439f80588087 0x28a02cc0250022 0x9ec0c383c50062 0x14ec078819b13ae)) (q (w 0x231446384510ace 0x1e8c39f85ff028a 0x109423689290f72 0x164043808109b2) (w 0xc601280110d76 0xeba02cc08b0d49 0x249c35b83670462 0x2c406482ff11d6))) (q (q (w 0x12400685f5012a 0x13c43608009084a 0x9435d80310d0a 0xd9c37f40318022) (w 0xcf429d829f00de 0x1bb40488071010e 0x85c0e083a30272 0x136409389111382)) (q (w 0xdbc08c405b877e 0xd6409c80a880bb 0x17e1ce831909b6 0x17402f80c3045d) (w 0x14fc2aa85810352 0x752032c57f0afa 0xf1c0b988f71082 0x1b623882e1084a)))) (q (q (q (w 0xb24050807d0081 0x106447b840d0942 0x11c42b280c9078a 0x3c0064041884a) (w 0x10409c800f8a76 0x161c2da85530156 0x10942388565056a 0x4e400785508083)) (q (w 0x1594020839d00be 0x324032806d08e2 0x27c21282b505c2 0x115c17e8490801f) (w 0xad40328471001e 0x27c06482e1084a 0x7d401280110062 0x127c221400f804a))) (q (q (w 0xcf43a180a304ea 0x204043842501d6 0xf0c0b883488083 0x4d421f4073829a) (w 0x10942b287b1067a 0x1de0a68081010e 0x194061820d0a05 0x1cc07b807708e2)) (q (w 0x21c02080c9029a 0x109415a8025001e 0xc448980110062 0xabc09180ac801f) (w 0x5940068237022e 0x7dc1b1820909a6 0x3c43988650dca 0x44018805b09e2)))))) (q (q (q (q (q (w 0x47c360400f804a 0x1b02008c0430d6a 0x4419080318012 0x13c404780288083) (w 0x9400780410a26 0x9541b8832a80b7 0x234c1698291044a 0x1c40bf82ef090a)) (q (w 0x144c23587190e22 0xb0c020868502a6 0x1ae435281e905ce 0x104012868500b6) (w 0x3bc04d405b801e 0x50c1db81470016 0x1a94005c3890696 0x1fc045800f0d6a))) (q (q (w 0xb24078405b80b6 0x12842d581d70ac2 0xa2416d866504ee 0x24a40fa81f100e2) (w 0x1cfc236814508a2 0x1ad2020c041084a 0x3c0208059011e 0x179a020c05b004a)) (q (w 0x1b140fb8007008e 0x3c400980a0800f 0x115c42685b50ac6 0x7540ec88e70946) (w 0x19c050401383ea 0x160424b81a9013e 0xc944c7853f0f8a 0x114421580dd1322)))) (q (q (q (w 0x16e26c82e103ea 0x23c10482330d55 0xb8409f805b0026 0x712009c00303ea) (w 0x4e0038013011e 0x16e36280370d99 0x196001808f0085 0x6aa009c01300b6)) (q (w 0x1aac0fb82330036 0x13c428980070016 0x104009808b00fe 0x16a003c025001e) (w 0x1fc00380430016 0x3c02080130116 0xb2400e4007804a 0xcf42bf86650942))) (q (q (w 0x16d414f82150ac6 0x5142ff856508a2 0x89c23687a30e7e 0x47426c84251252) (w 0x8405981008027 0x59402a811703de 0x37c104802d00a6 0x1b0c2288901002e)) (q (w 0x11c13380950162 0x1b34269800d0092 0x4c394804309e2 0x4c3948043011e) (w 0x73c17581968037 0x1144115890102ee 0x2c436183df0582 0x1fc2788689001a))))) (q (q (q (q (w 0x10c03f800b084a 0x1c009801b0116 0x1e00780250082 0xbdc368842b10b9) (w 0xd8c1cd83d300f6 0x47c37288731136 0x1aec00186ad0696 0x3c01280070d8e)) (q (w 0x3e19e8184800f 0xd2005c07f0015 0x1342fa4013811e 0x14200dc6b50b66) (w 0x10c417081f50d76 0x6240be401d89b2 0x13643d18431100e 0xb64eb80448043))) (q (q (w 0xd8c06f844f05ad 0x10607b819b0506 0xe438885ff0b79 0x104016818308ea) (w 0x1ad401086b704ca 0x1e8c21886bb0d0a 0x1fc043808109b2 0x22c090401b8036)) (q (w 0x1ad402c801c808b 0x94003801b038a 0xec0f540138026 0x24a42db81790a82) (w 0x1c42be857f0af2 0x1e8c34b82e10862 0x17fc1fa401b89b2 0x11d40f983a9007a)))) (q (q (q (w 0x4fc00d824d033e 0x13643d1843105c2 0x10c406b800b0037 0x41a005c34b077e) (w 0x1e2c1f184330f56 0x10c439f8691003b 0x99415284cb0396 0x2c1a5890f0d1a)) (q (w 0x1ec21880f28017 0x21cc44d83630736 0x96400d400b8016 0x264409f80228037) (w 0x37410581cd112a 0x201c073818908a2 0x1e8c2188003077e 0x69c12d402389b2))) (q (q (w 0x13541f184330196 0x1f7c122803904c2 0x15e438c85590a76 0xefc09f89d70a7e) (w 0x12621880030d5a 0x1361d488fb1099 0x115c113812505d5 0x6ec07b8283043e)) (q (w 0x1460268003077e 0x11d401c85ff1305 0x14409f8049033e 0x21c04080230d52) (w 0x1ab40e283bf0036 0x13643d184310006 0xa82005c00b009a 0x14ec473826103a2)))))))) (q (q (q (q (q (q (q (w 0x14fc2bc80c30ab2 0x13426c87a30862 0x3a011c081010e 0x8c0cf84750072) (w 0x2c009400f827e 0x3a005c025000e 0xbc36182650082 0x13426c87a30862)) (q (w 0x85c03f87590d4e 0x88c10b801b0446 0x5bc24586ae801f 0x274141814d0692) (w 0x2694038802d0272 0x3540e089730746 0x1e8c2188217001e 0x2c111804d09b2))) (q (q (w 0x2e00380250026 0x4419080090329 0x55a007c3bf0016 0x5dc04380118576) (w 0x114412c87cf00de 0x10c440380e70312 0x1e2c08986b88027 0x115c1b384a1037a)) (q (w 0x20640ea80df01ca 0x7640fa82e1002e 0x5e21886850d76 0x10cc06980cd0095) (w 0x1d4250804e8037 0x1d341f58459081a 0xd9c4b7801b0d72 0x1a1435d836306de)))) (q (q (q (w 0x6e36082650862 0x37c3c581050d71 0x140c12584db08ae 0x1a1435d801b09fe) (w 0x1fc0208081010e 0x5e1328431002e 0x6e07a849d0f45 0x2bc4604017802e)) (q (w 0x2d403083bd0bc2 0x17d405d818104f2 0x8242d980238d82 0x74437d8022805b) (w 0x1adc00b8209005a 0x10c435d83210026 0x14fc12086b8802f 0xff407c859f0866))) (q (q (w 0x37c072825504ba 0xcac22784570d6e 0x15c022818b01ee 0x2435980850116) (w 0x3c35a801b002e 0x1c01284f10d76 0x2c032800f8016 0x8e004816a802f)) (q (w 0x1403f80410e99 0x1b1423d810f03aa 0x4c406f80e50f16 0x10c401e81a70df6) (w 0x1613286890036 0x1132016c18100d5 0xb406884ed038e 0x142fb802f8176))))) (q (q (q (q (w 0x1bec0e880a0800b 0x1401785f7007a 0x10c401186cd0d86 0x87401385de800b) (w 0x1b5c06a80c90c06 0x4c00286a1003e 0x1be2013c0230642 0xe60e9824b0786)) (q (w 0x1dc039848b0a05 0x39400d819d026e 0x4da01ec0d50072 0x35400d881900da) (w 0x12601785f8808b 0x5fc2fd80cd04f1 0x206409b804506c6 0x11606a80c90036))) (q (q (w 0x6c218803d0119 0xf606a803901ca 0xf4025c02f0bf5 0x1fc040809d0082) (w 0x1e2c13280c9008a 0x12406a803901be 0x1401380d50192 0x5c01183210026)) (q (w 0x94003800f0016 0x30a01cc00f1226 0x1742a984fb00be 0x12840ad857f02a2) (w 0x10c415a801b093a 0xa7c413874a807b 0x2ac18d807c808b 0x53402285570452)))) (q (q (q (w 0x4440eb80a10252 0x1a201ec2b5007a 0x174401983490742 0x4cc097819d0e9a) (w 0x21c04081d1013a 0x4cc0f585c48067 0xec0ac40458862 0xa2c0eb84a3008a)) (q (w 0x1e2c025403b8d2e 0xf4064803b01be 0xcc06a84310d2e 0x10c406a80c90092) (w 0xe400d820b004e 0x8c1908013000a 0x1c007800b002e 0x160078913004a))) (q (q (w 0x6642fe80bb0059 0x1b9442e882d0602 0x5c01180050d8e 0x1c218800b001e) (w 0x32003c613000b 0x1c3c479400b85be 0x1cb4228814508d6 0x186c306800b0c2e)) (q (w 0x1c00182d902f6 0x46c26a80050586 0x2c17286208017 0x19940f6400b800a) (w 0x132c1fc819307ba 0x114430b827304ca 0x11b43d18145089e 0x186c306892909b2)))))) (q (q (q (q (q (w 0xc16c817b0696 0x1400582c70c32 0x18c310400b800e 0x1430a80050016) (w 0x4ac01b86208017 0x2c00280070586 0xf242358762801f 0xdbc17e81e70056)) (q (w 0xfbc17180ed036e 0x186c1ef84510456 0x222009c4d3000a 0x9940068047012a) (w 0x13c4009861704e6 0x1ca430882c7056a 0x3c30c82ab0c42 0x2e00280070016))) (q (q (w 0x2c007c08305b1 0x72005c005000e 0xa940e584cb04ca 0x2c1a582dd0c2e) (w 0x18540bd8613001e 0xa3c0c34013800a 0x136449489d7033e 0x72c00d84310c36)) (q (w 0x185c1328193054a 0x2c309800f05ba 0x186430a817b0696 0x1882009c0050026) (w 0x18540bd8013023e 0x12344b14013800a 0x15fc235805d03b6 0x1340e089730c2e)))) (q (q (q (w 0x4c30d860d0042 0x1844053819b0036 0x3c00584310eb2 0x4200bc005000e) (w 0x91c03781a110e2 0x201c22887cf0312 0x1d64002800f0c36 0x460058431000e)) (q (w 0x30405b81b90899 0xfe40838103059a 0x132c3c580d30536 0x185c21983e304ca) (w 0x29c00b86210022 0x1d6430884f109aa 0x14003800f0016 0xb8403f80408023))) (q (q (w 0x1d643088265001e 0x5e002800b000e 0x23a4238823d0185 0x1fec2f481bf0602) (w 0xbc308401b8c1a 0x6c15586210eb2 0xad43b88617002e 0x1c00780110c32)) (q (w 0x1400580130862 0x140fc8096800b 0x2e00281e0800f 0x3e00283890029) (w 0x78a008c00503bd 0x140b04013800a 0x5e00281dc802b 0x8e200dc0050131))))) (q (q (q (q (w 0x140e1401d800a 0x8e00282508043 0xa4a012c0050519 0x141004027800a) (w 0xb600280da8057 0x86a017c005052d 0x140e44033800a 0xe6002815e806f)) (q (w 0x3ea01dc005040d 0x14168403d800a 0x11600280d88083 0x1842002c0050125) (w 0x5402240478016 0x6c01e8012808b 0x8c0064013803a 0xf400b402383ee))) (q (q (w 0xa200bc00d0036 0x184c35a802b0a26 0x1ad40158023008a 0x42a00dc0450c26) (w 0xb8c121402382da 0x218c215899110ce 0x114426c84f10746 0xec0124029808a)) (q (w 0x2c00d8083017a 0x1aa401c8000804b 0x2c0128029008a 0x144435340258036) (w 0x6c01286c30016 0x4c006401b808a 0x36022802f0042 0x6c001808f0d51)))) (q (q (q (w 0xefc00c80368027 0x1040ba810a8033 0x31400e80bf000a 0xfc00d4005808a) (w 0x5e0fb8016803b 0x14260834b001d 0x239c1b18209002e 0x114400d80350ec2)) (q (w 0x16022801d0d6e 0x1aa2007c0190035 0x1400d8003001a 0x4c002400d808a) (w 0x7dc4124013808a 0x8cc0d94019905a 0x640a2846d002e 0x10ac48688e70412))) (q (q (w 0x3c00d800d08a2 0x440118026801b 0x11400a80210066 0x434107824e8023) (w 0x9c4a7816701a2 0x2c0d980150022 0x8400d8003008e 0x824228837f0862)) (q (w 0x14006801310ce 0x840ff4003801e 0xb2002c4d303ee 0x2400281f70042) (w 0x10c00f8006800b 0x144401840078006 0xc36b80070642 0x10a002c005008a))))))) (q (w 0x1b5a003c0030016 0xc022800b0012 0x10bc00080308013 0xc00280070012) (w 0x16 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h56 h58 h59 h60 h64 h75 h78 h79 h91 h96 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u91 (R u79 (R u75 Z544 75) 79) 91)
  have u73 := (R u91 (R u79 (R u75 Z550 75) 79) 91)
  have u67 := (R u91 (R u79 (R u75 Z555 75) 79) 91)
  have u107 := (R u91 (R u79 (R u75 Z557 75) 79) 91)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755311 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1456 21),Z2592,Z3916⟩,⟨Z462,(R u100 Z1847 100),Z2851,Z4081⟩,⟨Z927,(R u56 Z2031 56),(R (R Z3183 u58 58) u190 190),Z927⟩,⟨(R u21 Z1130 21),(R u78 Z2362 78),Z3545,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z66 65),(R u96 (R u78 Z1542 78) 96),(R u60 Z2649 60),(R Z3939 u76 76)⟩,⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),(R u101 Z1889 101),(R u57 Z2927 57),Z4101⟩,⟨Z989,Z2117,(R Z3259 u95 95),Z989⟩,⟨Z1194,Z2387,Z3633,Z1194⟩⟩,⟨⟨(R Z164 u36 36),(R u96 (R Z1658 u80 80) 96),(R u37 (R u21 Z2716 21) 37),Z4003⟩,⟨(R u79 (R u75 Z761 75) 79),(R u101 Z1932 101),(R u121 Z2944 121),(R Z4132 u107 107)⟩,⟨(R u21 Z1044 21),Z2181,Z3325,(R u21 Z1044 21)⟩,⟨(R Z1256 u27 27),Z2437,Z3691,(R Z1256 u27 27)⟩⟩,⟨⟨(R u79 Z335 79),(R u100 Z1750 100),Z2796,Z4027⟩,⟨Z894,(R u37 Z1972 37),(R u57 Z3118 57),Z4158⟩,⟨(R u21 Z1077 21),Z2325,Z3489,(R u21 Z1077 21)⟩,⟨Z1337,Z2511,Z3854,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1500,Z2613,(R Z3922 u76 76)⟩,⟨Z474,(R u100 Z1861 100),(R u56 Z2862 56),Z4085⟩,⟨Z931,(R u100 Z2048 100),Z3206,Z931⟩,⟨(R u21 Z1142 21),(R u78 Z2368 78),Z3598,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u78 Z1546 78),(R u60 Z2656 60),Z3984⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u101 Z1894 101),(R u121 Z2931 121),Z4116⟩,⟨Z1001,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3263 u95 95),Z1001⟩,⟨(R Z1203 u32 32),Z2399,Z3641,(R Z1203 u32 32)⟩⟩,⟨⟨(R u100 Z186 100),(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2742 85) 101),Z4008⟩,⟨Z795,(R u101 Z1937 101),(R u121 Z2979 121),Z4136⟩,⟨(R u21 Z1050 21),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3384,(R u21 Z1050 21)⟩,⟨Z1288,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3749,Z1288⟩⟩,⟨⟨Z373,(R u100 Z1754 100),(R Z2803 u120 120),Z4033⟩,⟨Z899,(R u101 Z1986 101),(R u121 Z3138 121),Z4167⟩,⟨(R u21 Z1083 21),Z2335,Z3496,(R u21 Z1083 21)⟩,⟨(R u91 (R u75 Z1370 75) 91),Z2551,(R Z3895 u76 76),(R u91 (R u75 Z1370 75) 91)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1524 u14 14) u32 32),(R (R Z2619 u59 59) u179 179),(R Z3929 u76 76)⟩,⟨(R Z484 u14 14),(R u100 Z1867 100),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4089⟩,⟨Z946,Z2064,Z3210,Z946⟩,⟨(R u85 Z1159 85),Z2372,Z3604,(R u85 Z1159 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1643 96),(R u60 (R u56 Z2665 56) 60),Z3995⟩,⟨(R u78 Z654 78),(R u101 (R Z1904 u69 69) 101),(R u121 Z2935 121),Z4122⟩,⟨(R (R Z1014 u28 28) u148 148),Z2159,(R u96 Z3306 96),(R (R Z1014 u28 28) u148 148)⟩,⟨(R u96 Z1219 96),Z2411,Z3661,(R u96 Z1219 96)⟩⟩,⟨⟨(R u78 Z288 78),(R u101 (R u65 Z1703 65) 101),(R u56 Z2764 56),Z4016⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1941 101),(R u121 Z3036 121),Z4142⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z2281 37),Z3445,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1305,Z2482,Z3757,Z1305⟩⟩,⟨⟨(R Z401 u80 80),Z1765,(R u56 Z2813 56),(R Z4040 u107 107)⟩,⟨Z906,(R u101 Z1998 101),Z3158,Z906⟩,⟨(R u85 Z1106 85),Z2346,Z3505,(R u85 Z1106 85)⟩,⟨(R (R u91 Z1389 91) u95 95),(R (R Z2565 u58 58) u178 178),Z3905,(R (R u91 Z1389 91) u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u78 Z1536 78),Z2645,(R Z3933 u76 76)⟩,⟨Z505,(R u37 Z1875 37),(R u57 Z2923 57),Z4093⟩,⟨Z969,(R u57 Z2076 57),(R (R (R Z3232 u59 59) u64 64) u191 191),Z969⟩,⟨Z1182,Z2376,Z3611,Z1182⟩⟩,⟨⟨Z149,(R u96 (R Z1654 u95 95) 96),(R u100 Z2689 100),Z3999⟩,⟨(R (R u78 Z719 78) u80 80),(R u37 Z1908 37),(R u121 Z2940 121),(R Z4126 u107 107)⟩,⟨Z1037,Z2166,Z3319,Z1037⟩,⟨Z1235,(R u79 Z2418 79),Z3668,Z1235⟩⟩,⟨⟨(R Z296 u69 69),Z1732,(R u56 Z2768 56),Z4023⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1961 37),(R u57 Z3106 57),Z4148⟩,⟨(R u85 Z1068 85),(R Z2299 u173 173),Z3469,(R u85 Z1068 85)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2486 u80 80),Z3774,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z411 1),(R Z1788 u36 36),Z2824,Z4044⟩,⟨Z922,(R u56 Z2019 56),Z3178,Z922⟩,⟨(R u85 Z1111 85),Z2356,Z3521,(R u85 Z1111 85)⟩,⟨(R u96 Z1431 96),Z2588,Z3910,(R u96 Z1431 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1458 21),Z2593,Z3917⟩,⟨Z463,(R u100 Z1850 100),(R Z2855 u120 120),Z4082⟩,⟨Z928,(R Z2033 u36 36),(R (R (R Z3184 u58 58) u64 64) u190 190),Z928⟩,⟨(R u21 Z1131 21),(R u78 Z2365 78),Z3559,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u78 Z1543 78),Z2651,Z3981⟩,⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),(R u101 Z1890 101),(R u57 Z2928 57),Z4102⟩,⟨Z990,Z2135,(R Z3260 u95 95),Z990⟩,⟨(R u56 Z1195 56),Z2388,Z3635,(R u56 Z1195 56)⟩⟩,⟨⟨Z179,Z1659,(R u37 (R u21 Z2719 21) 37),Z4004⟩,⟨(R u79 (R u75 Z763 75) 79),(R u101 Z1933 101),(R u121 Z2945 121),Z4133⟩,⟨(R u21 Z1045 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3327,(R u21 Z1045 21)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2439,Z3742,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u100 Z1751 100),Z2797,Z4028⟩,⟨Z896,(R u37 Z1974 37),Z3129,Z4159⟩,⟨(R u21 Z1078 21),Z2329,Z3491,(R u21 Z1078 21)⟩,⟨Z1338,(R u121 Z2516 121),Z3866,Z1338⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1507,(R (R Z2615 u59 59) u179 179),(R Z3923 u76 76)⟩,⟨Z475,(R u100 Z1864 100),(R u56 Z2863 56),Z4086⟩,⟨Z932,(R u100 Z2050 100),Z3207,Z932⟩,⟨(R u21 Z1144 21),Z2369,Z3601,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1574 u15 15) u27 27) u32 32),(R u60 (R u56 Z2658 56) 60),Z3990⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1896 101),(R u121 Z2932 121),Z4117⟩,⟨Z1005,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3293,Z1005⟩,⟨(R u96 Z1213 96),(R Z2404 u15 15),Z3644,(R u96 Z1213 96)⟩⟩,⟨⟨Z247,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2745 85) 101),Z4013⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u101 Z1938 101),(R u121 Z2980 121),Z4139⟩,⟨(R u21 Z1052 21),(R u100 Z2260 100),Z3412,(R u21 Z1052 21)⟩,⟨Z1293,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3752,Z1293⟩⟩,⟨⟨(R Z378 u136 136),Z1755,Z2806,Z4036⟩,⟨Z901,(R u101 Z1987 101),(R u121 Z3143 121),Z901⟩,⟨(R u21 Z1085 21),Z2340,Z3500,(R u21 Z1085 21)⟩,⟨(R u91 (R u75 Z1375 75) 91),Z2560,Z3899,(R u91 (R u75 Z1375 75) 91)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u96 Z1527 96),Z2641,(R (R Z3930 u76 76) u107 107)⟩,⟨(R u78 Z502 78),(R u100 Z1868 100),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4090⟩,⟨(R Z957 u27 27),(R u57 Z2067 57),Z3211,(R Z957 u27 27)⟩,⟨(R u85 Z1168 85),(R u78 Z2373 78),Z3606,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1647 96),(R u100 Z2676 100),Z3996⟩,⟨(R u78 Z706 78),Z1905,(R u121 Z2937 121),Z4123⟩,⟨(R (R Z1015 u28 28) u148 148),Z2162,(R (R Z3311 u120 120) u124 124),(R (R Z1015 u28 28) u148 148)⟩,⟨(R u96 Z1222 96),(R u79 Z2412 79),Z3663,(R u96 Z1222 96)⟩⟩,⟨⟨(R u78 Z290 78),(R u101 (R u65 Z1704 65) 101),(R u56 Z2765 56),Z4017⟩,⟨(R u21 (R u1 Z847 1) 21),Z1958,(R u121 (R u91 Z3038 91) 121),Z4143⟩,⟨(R u85 Z1061 85),(R u37 Z2284 37),Z3446,(R u85 Z1061 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2483 u80 80),Z3765,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z403 u80 80),Z1782,(R u56 Z2814 56),Z4041⟩,⟨Z908,(R u101 Z2000 101),Z3166,Z908⟩,⟨(R u85 Z1107 85),(R Z2351 u14 14),Z3506,(R u85 Z1107 85)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z2567 u58 58) u178 178),Z3907,(R u96 (R u91 Z1421 91) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u96 (R u78 Z1538 78) 96),Z2646,(R Z3934 u76 76)⟩,⟨(R (R Z509 u73 73) u76 76),(R u37 Z1879 37),(R u57 Z2924 57),Z4094⟩,⟨(R u91 Z971 91),(R u57 Z2080 57),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u91 Z971 91)⟩,⟨Z1188,Z2382,Z3612,Z1188⟩⟩,⟨⟨Z155,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R (R Z2695 u120 120) u124 124),Z4000⟩,⟨(R (R u78 Z720 78) u80 80),(R u37 Z1910 37),(R u121 Z2941 121),(R Z4127 u107 107)⟩,⟨Z1039,Z2167,Z3321,Z1039⟩,⟨(R u57 Z1242 57),(R u79 Z2424 79),Z3670,(R u57 Z1242 57)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R Z1734 u36 36),Z2770,(R Z4024 u107 107)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1969 37),(R u57 Z3111 57),Z4149⟩,⟨(R u85 Z1069 85),(R u101 Z2304 101),Z3473,(R u85 Z1069 85)⟩,⟨Z1331,(R Z2487 u80 80),Z3816,Z1331⟩⟩,⟨⟨(R u1 Z414 1),(R u100 Z1797 100),Z2832,Z4045⟩,⟨Z923,(R u56 Z2021 56),(R (R (R Z3179 u58 58) u64 64) u190 190),Z923⟩,⟨(R u85 Z1112 85),Z2358,Z3522,(R u85 Z1112 85)⟩,⟨Z1447,Z2589,Z3911,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1462 21),Z2594,(R Z3920 u76 76)⟩,⟨Z469,(R u100 Z1852 100),(R Z2856 u120 120),(R Z4083 u107 107)⟩,⟨Z929,(R u100 Z2042 100),Z3198,Z929⟩,⟨(R u21 Z1133 21),Z2366,Z3560,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1544,(R u60 (R u56 Z2652 56) 60),Z3982⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 Z1891 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4114 u107 107)⟩,⟨Z992,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3261 u95 95),Z992⟩,⟨(R u56 Z1198 56),Z2390,Z3637,(R u56 Z1198 56)⟩⟩,⟨⟨(R u100 Z180 100),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2720 21) 37),Z4006⟩,⟨(R u79 (R u75 Z768 75) 79),(R u101 Z1934 101),(R u121 Z2977 121),Z4134⟩,⟨(R u21 Z1048 21),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3328,(R u21 Z1048 21)⟩,⟨(R u121 Z1268 121),Z2444,Z3746,(R u121 Z1268 121)⟩⟩,⟨⟨Z353,(R u100 Z1752 100),Z2798,Z4029⟩,⟨Z897,(R Z1983 u167 167),(R u121 Z3132 121),Z4160⟩,⟨(R u21 Z1080 21),Z2330,Z3493,(R u21 Z1080 21)⟩,⟨Z1339,Z2541,Z3868,Z1339⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z1518,(R (R Z2616 u59 59) u179 179),(R Z3926 u76 76)⟩,⟨Z479,(R u100 Z1865 100),(R u56 Z2869 56),Z4087⟩,⟨Z936,(R u100 Z2055 100),Z3208,Z936⟩,⟨(R Z1154 u151 151),(R u78 Z2370 78),Z3602,(R Z1154 u151 151)⟩⟩,⟨⟨Z87,(R (R (R Z1576 u15 15) u27 27) u32 32),(R u56 Z2660 56),Z3991⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1898 101),(R u121 Z2933 121),Z4118⟩,⟨(R (R Z1011 u28 28) u148 148),Z2155,(R u96 Z3294 96),(R (R Z1011 u28 28) u148 148)⟩,⟨Z1214,(R Z2406 u15 15),Z3645,Z1214⟩⟩,⟨⟨(R u78 Z284 78),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2746 85) 101),Z4014⟩,⟨Z830,(R u101 Z1939 101),(R u121 Z2981 121),Z4140⟩,⟨(R u21 Z1053 21),(R (R (R Z2272 u76 76) u107 107) u124 124),Z3415,(R u21 Z1053 21)⟩,⟨Z1294,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3754,Z1294⟩⟩,⟨⟨(R Z379 u136 136),Z1757,(R u56 Z2811 56),Z4037⟩,⟨Z903,(R u101 Z1995 101),(R u121 Z3144 121),Z903⟩,⟨(R u85 Z1103 85),Z2341,Z3501,(R u85 Z1103 85)⟩,⟨(R u91 (R u75 Z1377 75) 91),(R (R Z2562 u58 58) u178 178),Z3900,(R u91 (R u75 Z1377 75) 91)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u96 (R u78 Z1529 78) 96),Z2642,(R Z3931 u76 76)⟩,⟨(R u78 Z503 78),(R u100 Z1870 100),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4091⟩,⟨(R Z962 u27 27),(R u57 Z2070 57),Z3227,(R Z962 u27 27)⟩,⟨(R u85 Z1171 85),(R u78 Z2374 78),Z3608,(R u85 Z1171 85)⟩⟩,⟨⟨Z141,(R u96 Z1650 96),Z2677,(R Z3997 u107 107)⟩,⟨(R u78 Z716 78),(R u37 Z1906 37),(R u121 Z2938 121),(R Z4124 u107 107)⟩,⟨Z1022,Z2164,Z3317,Z1022⟩,⟨(R u96 Z1225 96),Z2416,Z3665,(R u96 Z1225 96)⟩⟩,⟨⟨(R u78 Z291 78),Z1712,(R u56 Z2766 56),Z4020⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1959 37),(R u121 (R u91 Z3040 91) 121),Z4146⟩,⟨(R u85 Z1064 85),(R u37 Z2287 37),Z3447,(R u85 Z1064 85)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2484 u80 80),Z3769,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z404 u80 80),Z1785,(R u56 Z2815 56),Z4042⟩,⟨Z920,Z2009,Z3167,Z920⟩,⟨(R u85 Z1108 85),(R Z2353 u14 14),Z3517,(R u85 Z1108 85)⟩,⟨(R u91 Z1422 91),Z2583,(R Z3908 u107 107),(R u91 Z1422 91)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u96 Z1539 96),Z2647,(R Z3935 u76 76)⟩,⟨Z576,(R u37 Z1882 37),(R u57 Z2925 57),Z4099⟩,⟨(R u91 Z980 91),(R u121 Z2096 121),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u91 Z980 91)⟩,⟨(R u56 Z1189 56),Z2383,Z3613,(R u56 Z1189 56)⟩⟩,⟨⟨Z158,(R u96 (R (R Z1656 u80 80) u95 95) 96),Z2700,Z4001⟩,⟨(R (R u78 Z721 78) u80 80),(R u37 Z1911 37),(R u121 Z2942 121),(R Z4128 u107 107)⟩,⟨Z1040,Z2168,Z3322,Z1040⟩,⟨(R u57 Z1245 57),(R u79 Z2428 79),Z3689,(R u57 Z1245 57)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z1735 u36 36),Z2771,Z4025⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1970 37),(R u57 Z3112 57),Z4152⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2311 101),Z3475,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1335,Z2488,Z3820,Z1335⟩⟩,⟨⟨(R (R Z429 u11 11) u137 137),(R (R Z1817 u67 67) u107 107),Z2849,Z4048⟩,⟨Z924,(R u56 Z2025 56),(R (R (R Z3180 u58 58) u64 64) u190 190),Z924⟩,⟨Z1128,(R u78 Z2359 78),Z3524,Z1128⟩,⟨(R u21 Z1449 21),Z2590,Z3912,(R u21 Z1449 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1496 u95 95),Z2610,(R Z3921 u76 76)⟩,⟨Z473,(R u100 Z1858 100),(R u56 Z2860 56),(R Z4084 u107 107)⟩,⟨Z930,(R u100 Z2044 100),Z3205,Z930⟩,⟨(R u21 Z1140 21),Z2367,Z3561,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u78 Z1545 78),(R u56 Z2654 56),Z3983⟩,⟨Z618,(R u101 Z1892 101),(R u121 Z2930 121),Z4115⟩,⟨Z995,(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3262 u95 95),Z995⟩,⟨(R u56 Z1201 56),Z2394,Z3639,(R u56 Z1201 56)⟩⟩,⟨⟨(R u100 Z183 100),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2736 85) 101),Z4007⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),(R u101 Z1936 101),(R u121 Z2978 121),Z4135⟩,⟨(R u21 Z1049 21),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3351,(R u21 Z1049 21)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2450,Z3747,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z370,(R u100 Z1753 100),(R Z2802 u120 120),Z4032⟩,⟨Z898,(R u101 Z1985 101),(R u121 Z3137 121),Z4161⟩,⟨(R u21 Z1081 21),Z2332,Z3495,(R u21 Z1081 21)⟩,⟨Z1340,Z2547,Z3872,Z1340⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1521 u14 14) u32 32),(R (R Z2618 u59 59) u179 179),(R Z3927 u76 76)⟩,⟨(R Z480 u14 14),(R u100 Z1866 100),(R u56 Z2875 56),Z4088⟩,⟨Z943,(R Z2061 u120 120),Z3209,Z943⟩,⟨(R u85 Z1156 85),(R u78 Z2371 78),Z3603,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1578 u15 15) u27 27) u32 32),(R u60 Z2662 60),Z3992⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1901 101),(R u121 Z2934 121),Z4119⟩,⟨(R (R Z1013 u28 28) u148 148),Z2156,(R u96 Z3300 96),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u96 Z1216 96),(R Z2408 u15 15),Z3651,(R u96 Z1216 96)⟩⟩,⟨⟨(R u78 Z287 78),(R u101 (R u65 Z1698 65) 101),Z2753,Z4015⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1940 101),(R u121 Z2982 121),Z4141⟩,⟨(R u21 Z1057 21),(R u37 Z2278 37),Z3420,(R u21 Z1057 21)⟩,⟨Z1296,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3756,Z1296⟩⟩,⟨⟨(R Z400 u80 80),Z1758,(R u56 Z2812 56),Z4039⟩,⟨Z904,(R u101 Z1996 101),(R u121 Z3150 121),Z904⟩,⟨(R u85 Z1104 85),Z2343,Z3503,(R u85 Z1104 85)⟩,⟨(R u91 (R u75 Z1381 75) 91),(R (R Z2563 u58 58) u178 178),Z3901,(R u91 (R u75 Z1381 75) 91)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u96 Z1530 96),Z2644,(R Z3932 u76 76)⟩,⟨(R u78 Z504 78),(R u37 Z1873 37),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4092⟩,⟨(R u91 Z967 91),(R u57 Z2074 57),Z3231,(R u91 Z967 91)⟩,⟨(R Z1180 u95 95),(R u78 Z2375 78),Z3610,(R Z1180 u95 95)⟩⟩,⟨⟨Z146,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u100 Z2683 100),(R Z3998 u107 107)⟩,⟨(R (R u78 Z718 78) u80 80),(R u37 Z1907 37),(R u121 Z2939 121),(R Z4125 u107 107)⟩,⟨Z1036,Z2165,Z3318,Z1036⟩,⟨(R Z1231 u120 120),(R u79 Z2417 79),Z3666,(R Z1231 u120 120)⟩⟩,⟨⟨(R u78 Z293 78),Z1729,(R u56 Z2767 56),Z4021⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1960 37),Z3105,Z4147⟩,⟨(R u85 Z1065 85),(R u37 Z2290 37),Z3449,(R u85 Z1065 85)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2485 u80 80),Z3773,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z405 u80 80),(R Z1787 u36 36),Z2823,Z4043⟩,⟨Z921,Z2011,Z3168,Z921⟩,⟨(R u85 Z1109 85),(R Z2354 u14 14),Z3519,(R u85 Z1109 85)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z2586,Z3909,(R u96 (R u91 Z1425 91) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u96 (R u78 Z1540 78) 96),(R u56 Z2648 56),(R Z3938 u76 76)⟩,⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),(R u37 (R Z1888 u5 5) 37),(R u57 Z2926 57),Z4100⟩,⟨(R Z985 u67 67),(R (R Z2112 u73 73) u107 107),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z985 u67 67)⟩,⟨(R u56 Z1192 56),Z2385,Z3632,(R u56 Z1192 56)⟩⟩,⟨⟨(R Z163 u36 36),(R u96 (R (R Z1657 u80 80) u95 95) 96),(R u37 (R u21 Z2710 21) 37),Z4002⟩,⟨(R (R u78 Z723 78) u80 80),(R u37 Z1913 37),(R u121 Z2943 121),(R Z4131 u107 107)⟩,⟨Z1041,Z2169,Z3323,Z1041⟩,⟨(R u57 Z1254 57),Z2435,Z3690,(R u57 Z1254 57)⟩⟩,⟨⟨(R u79 Z334 79),(R u100 Z1749 100),Z2778,Z4026⟩,⟨Z883,(R u37 Z1971 37),(R u57 Z3117 57),Z4153⟩,⟨Z1076,(R u101 Z2317 101),Z3488,Z1076⟩,⟨Z1336,(R u57 Z2490 57),Z3823,Z1336⟩⟩,⟨⟨Z459,(R u100 Z1846 100),Z2850,Z4049⟩,⟨Z925,Z2026,(R (R (R Z3181 u58 58) u64 64) u190 190),Z925⟩,⟨Z1129,Z2361,Z3525,Z1129⟩,⟨(R u21 Z1452 21),Z2591,Z3913,(R u21 Z1452 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
