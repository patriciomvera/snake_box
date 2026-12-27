import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2543215 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16644177936) (lf 57349) (lf 57349)) (lf 30239724216359) (lf 127008023109831) (lf 13577312605488510992432)) (node (node (lf 92919001325701) (lf 123157382692916) (lf 92919001325701) (lf 92919001325701)) (lf 15906250925) (lf 62128917192783) (lf 17249050873)) (node (node (lf 12147957909) (lf 16913358972) (lf 12147957909) (lf 12147957909)) (lf 3959873587) (lf 8255152219) (lf 3309863)) (node (lf 990879889287708812) (lf 139101174472877) (lf 127008828350631) (lf 3178845))) (node (node (node (lf 2483200005) (lf 16644243480) (lf 2483200005) (lf 2483200005)) (lf 127004935774343) (lf 1477237857751433224) (lf 811091)) (node (node (lf 918828891648401540) (lf 16644489270) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702695) (lf 1080987069898670284) (lf 141303956119745)) (node (lf 100615582834835) (lf 103366241173652) (lf 1843421) (lf 3309875)) (node (lf 1318945) (lf 12953575607) (lf 132506789404841) (lf 3309923))) (node (node (node (lf 4764803079) (lf 15033172003) (lf 4764803079) (lf 4764803079)) (lf 10920940892388331929608) (lf 7315529805) (lf 140754200363224)) (node (node (lf 97316511015053) (lf 15435874371) (lf 97316511015053) (lf 97316511015053)) (lf 62125695672361) (lf 14832836805) (lf 3547567)) (node (lf 1253401) (lf 104465886920854) (lf 1585320401457348640) (lf 3326271)) (node (lf 10805780625) (lf 1441187619047604256) (lf 68727060930637) (lf 3482023))) (node (node (node (lf 13745036271623) (lf 105564391079976) (lf 13745036271623) (lf 13745036271623)) (lf 1433773) (lf 5436465223) (lf 1711436585126035516)) (node (node (lf 7748434236364146507923) (lf 126458870415456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318390276241) (lf 118761685926038) (lf 3375385)) (node (lf 155037179535378) (lf 35738222026805) (lf 15906414757) (lf 3457353)) (node (lf 1351717) (lf 1859779) (lf 62129856897071) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 92369177608216) (lf 1335429) (lf 1335429)) (lf 56627600613383) (lf 1035945575865442498) (lf 13577312604388730732592)) (node (node (lf 756688309946753158) (lf 131953475846196) (lf 756688309946753158) (lf 756688309946753158)) (lf 12684992653) (lf 53331750395921) (lf 17249018097)) (node (lf 12147925125) (lf 12550840499) (lf 1810525) (lf 3424553)) (node (lf 990895282853150860) (lf 16980091053) (lf 1044962122311188646) (lf 3211615))) (node (node (node (lf 11074084997) (lf 12080021539) (lf 11074084997) (lf 11074084997)) (lf 127005875298439) (lf 1695949) (lf 2056419)) (node (node (lf 96216999387271) (lf 117660629778496) (lf 96216999387271) (lf 96216999387271)) (lf 11745419407) (lf 1728595) (lf 3187075)) (node (lf 14429659287) (lf 1499191) (lf 16980353229) (lf 3473717)) (node (lf 53330676293649) (lf 12819325111) (lf 16712016041) (lf 3506535))) (node (node (node (lf 4765048839) (lf 876579) (lf 4765048839) (lf 4765048839)) (lf 1044931881915957412) (lf 100344827939109294114897932) (lf 2072827)) (node (node (lf 7674638256168252850316) (lf 16107724912) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446953) (lf 118761350267028) (lf 3293455)) (node (lf 1261025489527685140) (lf 4094124083) (lf 123709622460577) (lf 3440961)) (node (lf 15100813457) (lf 1153027620231151776) (lf 16980517101) (lf 3391859))) (node (node (node (lf 1677795333) (lf 123156577386536) (lf 1677795333) (lf 1677795333)) (lf 1433763) (lf 6375989319) (lf 1153060609606779068)) (node (node (lf 1243006692703223812) (lf 16644833376) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 132503030833297) (lf 16711885015) (lf 3490073)) (node (lf 1794203) (lf 68723839311925) (lf 129757540286628) (lf 3195211)) (node (lf 10773132750418740527108) (lf 1679557) (lf 132507192058031) (lf 10939924496)))) (node (node (node (node (lf 1597575) (lf 10201096216) (lf 1597575) (lf 1597575)) (lf 88858040197222780681601030) (lf 5436399685) (lf 9445818464107210014928)) (node (node (lf 9731940485) (lf 12214362166) (lf 9731940485) (lf 9731940485)) (lf 1433647) (lf 62128917192721) (lf 17248952513)) (node (lf 30238247673863) (lf 6863008549520194945170) (lf 1567320846287716428) (lf 3162411)) (node (lf 10403111055) (lf 35738356211759) (lf 7584161895) (lf 3408225))) (node (node (node (lf 13221601413) (lf 12885426211) (lf 13221601413) (lf 13221601413)) (lf 8486322021408760414342) (lf 1695939) (lf 1859763)) (node (node (lf 11745222791) (lf 15772155968) (lf 11745222791) (lf 11745222791)) (lf 16040452239) (lf 1794259) (lf 3260675)) (node (lf 12282159251) (lf 1396146124410372118) (lf 53332690034775) (lf 3408183)) (node (lf 1581217) (lf 1564855) (lf 909419) (lf 3211631))) (node (node (node (lf 10134610055) (lf 16107044899) (lf 10134610055) (lf 10134610055)) (lf 1044931881915941000) (lf 14027432077) (lf 2056379)) (node (node (lf 1543675923) (lf 16913031292) (lf 1543675923) (lf 1543675923)) (lf 91882494582086001678942224) (lf 52232641372183) (lf 3358995)) (node (lf 119307280507017) (lf 12685107355) (lf 1153045214430625952) (lf 3547567)) (node (lf 303139) (lf 1597507) (lf 139104396091565) (lf 3187075))) (node (node (node (lf 2751602697) (lf 131952670539816) (lf 2751602697) (lf 2751602697)) (lf 1417261) (lf 14027448463) (lf 17249034431)) (node (node (lf 12147925139) (lf 131956831289446) (lf 12147925139) (lf 12147925139)) (lf 7084346957107568115856) (lf 16711950553) (lf 3211553)) (node (lf 10403094669) (lf 12953559227) (lf 61029808136231) (lf 3342667)) (node (lf 99517145063557) (lf 1630279) (lf 16040911023) (lf 105562780467216)))) (node (node (node (node (lf 1089541) (lf 126454038577176) (lf 1089541) (lf 1089541)) (lf 96218610196615) (lf 1477224662940811272) (lf 9445818463007429755056)) (node (node (lf 13758505101) (lf 126456051843126) (lf 13758505101) (lf 13758505101)) (lf 4228243495) (lf 132506252353741) (lf 141304224751809)) (node (lf 47832446984199) (lf 1387141674136125460) (lf 1810651) (lf 3309867)) (node (lf 104464343318678) (lf 12953575611) (lf 16175145191) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 1335363) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 22542605918217) (lf 1053962173398220994) (lf 140754200363224)) (node (node (lf 44533509398537) (lf 14362001475) (lf 44533509398537) (lf 44533509398537)) (lf 62125695688745) (lf 14698569875) (lf 3350935)) (node (lf 14429642887) (lf 100617327796375) (lf 1843297) (lf 3522871)) (node (lf 15100813465) (lf 35738356260897) (lf 1958123) (lf 3375473))) (node (node (node (lf 13355901063) (lf 16912449571) (lf 13355901063) (lf 13355901063)) (lf 876591) (lf 15906611405) (lf 68726792364093)) (node (node (lf 14161191059) (lf 15772336214) (lf 14161191059) (lf 14161191059)) (lf 106114751783057) (lf 1540282755446259734) (lf 3293461)) (node (lf 972865490711134356) (lf 12550824091) (lf 1892579) (lf 3342661)) (node (lf 1351843) (lf 811075) (lf 139104127393965) (lf 3416479))) (node (node (node (lf 92918464454791) (lf 105565196386356) (lf 92918464454791) (lf 92918464454791)) (lf 7315234853) (lf 1071971074416623758) (lf 140754267521214)) (node (node (lf 12147957909) (lf 16108052592) (lf 12147957909) (lf 12147957909)) (lf 1466419) (lf 1117015867454570648) (lf 3309861)) (node (lf 12684894357) (lf 106115557138605) (lf 13208364209916567142438) (lf 3424599)) (node (lf 11611185285) (lf 5839052807) (lf 1974385) (lf 123154966773776))))) (node (node (node (node (node (lf 155655) (lf 138548129792016) (lf 155655) (lf 155655)) (lf 56628003282983) (lf 118211393151111) (lf 111225344864161882050265136)) (node (node (lf 92919001391241) (lf 126455917625396) (lf 92919001391241) (lf 92919001391241)) (lf 12684992677) (lf 6510223437) (lf 17249050865)) (node (node (lf 12147925125) (lf 16644964464) (lf 12147925125) (lf 12147925125)) (lf 3691405331) (lf 6376087579) (lf 3326247)) (node (lf 990895282853200020) (lf 16980123837) (lf 131407143297191) (lf 3244381))) (node (node (node (lf 4630683653) (lf 138548666662936) (lf 4630683653) (lf 4630683653)) (lf 100617059360903) (lf 647245) (lf 811059)) (node (node (lf 1171471) (lf 138550679928886) (lf 1171471) (lf 1171471)) (lf 12819243183) (lf 1080978823360118928) (lf 141303419248833)) (node (lf 118207768879251) (lf 99517749035156) (lf 139103322218701) (lf 3375413)) (node (lf 35736342700049) (lf 12953575599) (lf 136904835915945) (lf 3359079))) (node (node (node (lf 2617368583) (lf 15033720928) (lf 2617368583) (lf 2617368583)) (lf 10920940892388331913224) (lf 6241755205) (lf 2056315)) (node (node (lf 6493974569610265067656) (lf 15436636262) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416605713) (lf 14564237461) (lf 3383707)) (node (lf 13745439023113) (lf 855784546461073558) (lf 1585320401457250336) (lf 3350935)) (node (lf 12953329817) (lf 1441187618913386528) (lf 68727060930605) (lf 3506545))) (node (node (node (lf 22541666164743) (lf 11274838056) (lf 22541666164743) (lf 22541666164743)) (lf 1417379) (lf 6376005711) (lf 141304224653501)) (node (node (lf 1220629) (lf 15033262176) (lf 1220629) (lf 1220629)) (lf 132503030833321) (lf 118761685827734) (lf 3408153)) (node (lf 155037179789339) (lf 68723839311931) (lf 129757943185604) (lf 3490121)) (node (lf 29140078370853) (lf 1613893) (lf 13503516619794991923246) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 98966247473176) (lf 1597573) (lf 1597573)) (lf 30239724199943) (lf 963883583311200390) (lf 141303419363565)) (node (node (lf 756688309946753156) (lf 16644472884) (lf 756688309946753156) (lf 756688309946753156)) (lf 15906349229) (lf 7584096337) (lf 17249018081)) (node (lf 1237015) (lf 12148170899) (lf 68725987057755) (lf 3457321)) (node (lf 12819112091) (lf 9298023808194401697964) (lf 1071984270166769830) (lf 3293535))) (node (node (node (lf 13221568645) (lf 12080930868) (lf 13221568645) (lf 13221568645)) (lf 6715398561535624495238) (lf 1679555) (lf 2056403)) (node (node (lf 113809185431687) (lf 123158187999296) (lf 113809185431687) (lf 113809185431687)) (lf 16040452263) (lf 6107619411) (lf 3195139)) (node (lf 100615582834823) (lf 34638307581975) (lf 1810637) (lf 3506485)) (node (lf 1297089473536073744) (lf 1564859) (lf 136905372803241) (lf 3539303))) (node (node (node (lf 10134560903) (lf 1925155) (lf 10134560903) (lf 10134560903)) (lf 8560081976655523119240) (lf 14027432133) (lf 16980599003)) (node (node (lf 7674638256168252850312) (lf 2031683) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695639569) (lf 120960373522580) (lf 3440913)) (node (lf 1261021641035644936) (lf 94905178124558541550665754) (lf 1153045214430691536) (lf 3473729)) (node (lf 15101075617) (lf 9445602264933595480224) (lf 16175177933) (lf 3506547))) (node (node (node (lf 2751537157) (lf 126455112319016) (lf 2751537157) (lf 2751537157)) (lf 1532079) (lf 7449862223) (lf 1139548160517701820)) (node (node (lf 1243022085866012676) (lf 138553498501216) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 106114751733905) (lf 14564384921) (lf 3522841)) (node (lf 14698111123) (lf 68723839311917) (lf 129757942939812) (lf 3244363)) (node (lf 99517413531813) (lf 13758931077) (lf 16175194319) (lf 92368640737296)))) (node (node (node (node (lf 1335443) (lf 13087473688) (lf 1335443) (lf 1335443)) (lf 88859811084653856798556166) (lf 4765294601) (lf 9445818464107210014896)) (node (node (lf 95117487743109) (lf 13087719478) (lf 95117487743109) (lf 95117487743109)) (lf 3288719399) (lf 132506252353743) (lf 17248821441)) (node (lf 47830433718279) (lf 1482805) (lf 15101305051) (lf 3195179)) (node (lf 12819030159) (lf 1432179870104240174) (lf 62129454243881) (lf 3440993))) (node (node (node (lf 11074183301) (lf 12886237248) (lf 11074183301) (lf 11074183301)) (lf 8486322024707295297670) (lf 1794255) (lf 1728691)) (node (node (lf 13892706439) (lf 131954281152576) (lf 13892706439) (lf 13892706439)) (lf 8781505959783715618958) (lf 1728659) (lf 3293443)) (node (lf 14429642899) (lf 1396149973036613654) (lf 53332690001999) (lf 3424567)) (node (lf 1843361) (lf 1564847) (lf 876643) (lf 3285391))) (node (node (node (lf 11208351879) (lf 16107462768) (lf 11208351879) (lf 11208351879)) (lf 385069) (lf 14832738501) (lf 16846119099)) (node (node (lf 82814444134824463330082835) (lf 123159664394326) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751783081) (lf 1540282755446358086) (lf 3178773)) (node (lf 119307280490633) (lf 16845873339) (lf 1153045214162190496) (lf 3178821)) (node (lf 319523) (lf 565315) (lf 16980484301) (lf 3219847))) (node (node (node (lf 2751668233) (lf 16644374568) (lf 2751668233) (lf 2751668233)) (lf 3288703013) (lf 16040714439) (lf 17248936127)) (node (node (lf 1220755) (lf 16644882534) (lf 1220755) (lf 1220755)) (lf 8855301943827497320616) (lf 15101272217) (lf 3178789)) (node (lf 12684845197) (lf 139101174472891) (lf 13208364209916567371846) (lf 3457357)) (node (lf 12148088997) (lf 5839118407) (lf 131407143362735) (lf 9664225296)))) (node (node (node (node (lf 1409359877) (lf 10201423896) (lf 1409359877) (lf 1409359877)) (lf 127005338443943) (lf 12101532530699875680264) (lf 1007715)) (node (node (lf 11610988677) (lf 12214689846) (lf 11610988677) (lf 11610988677)) (lf 7449468967) (lf 123709085556881) (lf 141304224686305)) (node (lf 10256632912558071889926) (lf 1387137825643986964) (lf 16980353243) (lf 3326251)) (node (lf 104464343318670) (lf 12953575611) (lf 16712016103) (lf 3539297))) (node (node (node (lf 1105927) (lf 1597603) (lf 1105927) (lf 1105927)) (lf 10920688686960707141640) (lf 1679437) (lf 17181909224)) (node (node (lf 82208726765350394861289480) (lf 14362894422) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 35737416622097) (lf 14564352197) (lf 3416479)) (node (lf 14429905047) (lf 104465887019174) (lf 53332690051153) (lf 3359035)) (node (lf 12953329809) (lf 35738356162593) (lf 1925347) (lf 3408241))) (node (node (node (lf 13356032135) (lf 16912769148) (lf 13356032135) (lf 13356032135)) (lf 483363) (lf 15906480269) (lf 1711436586065690716)) (node (node (lf 10403111059) (lf 131955757547606) (lf 10403111059) (lf 10403111059)) (lf 132504104607919) (lf 119311441748119) (lf 3326229)) (node (lf 972861642219094152) (lf 16845856923) (lf 15906709701) (lf 3375433)) (node (lf 1368227) (lf 1614019) (lf 9298240007368015970476) (lf 3441021))) (node (node (node (lf 92919001325703) (lf 12080144436) (lf 92919001325703) (lf 92919001325703)) (lf 11879686309) (lf 1712209) (lf 17181917374)) (node (node (lf 1253525) (lf 2031723) (lf 1253525) (lf 1253525)) (lf 3691421747) (lf 1794139) (lf 3326245)) (node (lf 12684796045) (lf 12953559221) (lf 13208364209366475784230) (lf 3473751)) (node (lf 12148056197) (lf 6912794631) (lf 62129856946257) (lf 126453501706256))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10200834072) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 30239321546759) (lf 127007486173319) (lf 13577312605488510795824)) (node (node (lf 756683911430455428) (lf 12080472116) (lf 756683911430455428) (lf 756683911430455428)) (lf 11611185293) (lf 7583965261) (lf 17249050849)) (node (node (lf 1220741) (lf 138554572243056) (lf 1220741) (lf 1220741)) (lf 92484965266054652776169490) (lf 14698569883) (lf 3375401)) (node (lf 990895282853200012) (lf 12685058221) (lf 1071984270166999238) (lf 3277149))) (node (node (node (lf 4630814725) (lf 11274616867) (lf 4630814725) (lf 4630814725)) (lf 127005875364007) (lf 745549) (lf 679987)) (node (node (lf 1216014783430647814) (lf 12885450816) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 16040468655) (lf 1080987069898670224) (lf 9482761497348356702400)) (node (lf 10268893319) (lf 846776247694688404) (lf 15101305037) (lf 3391797)) (node (lf 53328528744465) (lf 1581247) (lf 16712081641) (lf 3408231))) (node (node (node (lf 2617434119) (lf 15435874339) (lf 2617434119) (lf 2617434119)) (lf 97318121824421) (lf 7315497029) (lf 8389615707)) (node (node (lf 7674566190327676371080) (lf 1925187) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446957) (lf 120960776290500) (lf 3211529)) (node (lf 18143619751945) (lf 1531963) (lf 1585320401323032608) (lf 3375425)) (node (lf 15100813465) (lf 869299194305052832) (lf 68726792233005) (lf 3539313))) (node (node (node (lf 1677795335) (lf 13087604776) (lf 1677795335) (lf 1677795335)) (lf 1532077) (lf 7449747535) (lf 1153060609606910172)) (node (node (lf 29138736029715) (lf 15772418144) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766673) (lf 118211594469526) (lf 3424537)) (node (lf 1269907) (lf 68723570860085) (lf 129757943185572) (lf 3539273)) (node (lf 29139809902597) (lf 5167947781) (lf 16175194343) (lf 83572547584016)))) (node (node (node (node (lf 1204359) (lf 100065759117336) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 1035941177349128326) (lf 141303419363561)) (node (node (lf 1155085) (lf 138550545711156) (lf 1155085) (lf 1155085)) (lf 15906218125) (lf 6510223377) (lf 17249018049)) (node (lf 30238247673875) (lf 12550856883) (lf 68725987057741) (lf 3506473)) (node (lf 10805764239) (lf 1564735) (lf 1071983720075411622) (lf 3318163))) (node (node (node (lf 10000375941) (lf 12214255651) (lf 10000375941) (lf 10000375941)) (lf 8486322024707362447522) (lf 1794253) (lf 2056371)) (node (node (lf 11745239183) (lf 126456722931776) (lf 11745239183) (lf 11745239183)) (lf 12819226767) (lf 5839151123) (lf 3227907)) (node (lf 118207768879239) (lf 1396149973036711974) (lf 2072797) (lf 3522869)) (node (lf 1319065) (lf 12819292335) (lf 1117024664621465768) (lf 3178861))) (node (node (node (lf 11208302727) (lf 1335403) (lf 11208302727) (lf 11208302727)) (lf 1044928033423917192) (lf 14832771277) (lf 16980598971)) (node (node (lf 7674638256168252833928) (lf 2031811) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446929) (lf 120960776175764) (lf 3457297)) (node (lf 1261025489527685128) (lf 12819341499) (lf 1013430876934635680) (lf 3506497)) (node (lf 123708011454609) (lf 1153027620231053472) (lf 16175177901) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 11275165736) (lf 22541666230281) (lf 22541666230281)) (lf 1925295) (lf 14027448519) (lf 1153060608667254972)) (node (node (lf 10268876947) (lf 15435915366) (lf 10268876947) (lf 10268876947)) (lf 132504104607913) (lf 136904298930391) (lf 3244315)) (node (lf 14698111123) (lf 68723570810925) (lf 1892455) (lf 3260747)) (node (lf 95119098552453) (lf 13758931077) (lf 16175194287) (lf 98965710602256)))) (node (node (node (node (lf 1597587) (lf 117657945423896) (lf 1597587) (lf 1597587)) (lf 88859811120685952352403462) (lf 7047012361) (lf 8892402629997261095088)) (node (node (lf 112709673787525) (lf 117659958689846) (lf 112709673787525) (lf 112709673787525)) (lf 4228259887) (lf 123709085573265) (lf 141304224751857)) (node (lf 47832447000599) (lf 33538661720085) (lf 15101305051) (lf 3244331)) (node (lf 855771900466610318) (lf 1432179320012849198) (lf 7047274537) (lf 3473761))) (node (node (node (lf 13221666949) (lf 548899) (lf 13221666949) (lf 13221666949)) (lf 1384489) (lf 1925327) (lf 137454121795762)) (node (node (lf 13892968591) (lf 16644571200) (lf 13892968591) (lf 13892968591)) (lf 1450033) (lf 14698602707) (lf 3318163)) (node (lf 118209782145171) (lf 11437260579116744491030) (lf 1576312652513886286) (lf 3473719)) (node (lf 10805780625) (lf 1581121) (lf 1007723) (lf 3309935))) (node (node (node (lf 13355835527) (lf 2031651) (lf 13355835527) (lf 13355835527)) (lf 385059) (lf 15906480325) (lf 2072701)) (node (node (lf 10134659219) (lf 126458199326806) (lf 10134659219) (lf 10134659219)) (lf 97318524493969) (lf 1540282755446358038) (lf 3227925)) (node (lf 720660063086346376) (lf 12819325083) (lf 1859683) (lf 3227973)) (node (lf 417827) (lf 581699) (lf 16980484269) (lf 3375485))) (node (node (node (lf 79790579942186610048679940) (lf 138549740404776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4094042157) (lf 13893165199) (lf 16846282943)) (node (node (lf 12147925139) (lf 138553901154406) (lf 12147925139) (lf 12147925139)) (lf 8855234388183685070992) (lf 16711884953) (lf 3195173)) (node (lf 14832328845) (lf 12685107381) (lf 13208364209916567371814) (lf 3359063)) (node (lf 11342749829) (lf 6912860231) (lf 16040714415) (lf 13087408144)))) (node (node (node (node (lf 2483101701) (lf 15771828248) (lf 2483101701) (lf 2483101701)) (lf 100616656707719) (lf 1477237857080344584) (lf 1007699)) (node (node (lf 13758472325) (lf 15772074038) (lf 13758472325) (lf 13758472325)) (lf 4228243471) (lf 132505178579089) (lf 141303956250849)) (node (lf 10256777044238822162438) (lf 1387141674136010772) (lf 15101305037) (lf 3178801)) (node (lf 104464343285902) (lf 106115691372719) (lf 15638257833) (lf 3162467))) (node (node (node (lf 1543577607) (lf 14362001443) (lf 1543577607) (lf 1543577607)) (lf 10920940892388331929636) (lf 5436448837) (lf 17181909208)) (node (node (lf 82209907429036952849072136) (lf 15033172035) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446959) (lf 14564352149) (lf 3449251)) (node (lf 118209782145159) (lf 104465887019158) (lf 53332690051105) (lf 3211583)) (node (lf 15100813457) (lf 1441187619047702576) (lf 2056427) (lf 3441009))) (node (node (node (lf 7305658333200028598407) (lf 98967321215016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 876603) (lf 8707854109071898083468) (lf 1711436586065690684)) (node (node (lf 14161207443) (lf 16644751446) (lf 14161207443) (lf 14161207443)) (lf 132503030849681) (lf 119311441649815) (lf 3211543)) (node (lf 972865490711134344) (lf 9224227824150620029082) (lf 15906709669) (lf 3408201)) (node (lf 1466531) (lf 1630403) (lf 1957999) (lf 3473789))) (node (node (node (lf 84122371432581) (lf 13087703092) (lf 84122371432581) (lf 84122371432581)) (lf 12685025453) (lf 6510223439) (lf 17181819070)) (node (node (lf 99516071190661) (lf 2031851) (lf 99516071190661) (lf 99516071190661)) (lf 3959857203) (lf 6376104027) (lf 3211559)) (node (lf 14832607373) (lf 139101174472885) (lf 131407277777095) (lf 3490135)) (node (lf 6641602578041397330052) (lf 56630687948871) (lf 62129722499121) (lf 15771762704))))) (node (node (node (node (node (lf 1106053) (lf 10939990040) (lf 1106053) (lf 1106053)) (lf 56628540153895) (lf 127008023044231) (lf 13577312605488242360368)) (node (node (lf 756688309476966532) (lf 15772057652) (lf 756688309476966532) (lf 756688309476966532)) (lf 15906218149) (lf 62128917192781) (lf 17249050817)) (node (node (lf 1482901) (lf 16913465468) (lf 1482901) (lf 1482901)) (lf 12282405043) (lf 1126020867820241050) (lf 3408169)) (node (lf 990895282450497676) (lf 16980091061) (lf 1071984270166999206) (lf 3342685))) (node (node (node (lf 10000343173) (lf 11275624488) (lf 10000343173) (lf 10000343173)) (lf 127005338427527) (lf 12175328519692063703106) (lf 1666398938913718322)) (node (node (lf 9731956871) (lf 13087801408) (lf 9731956871) (lf 9731956871)) (lf 12819226791) (lf 1080987069898653840) (lf 3162371)) (node (lf 12282175639) (lf 103366241058964) (lf 16980386013) (lf 3424565)) (node (lf 53330676293657) (lf 12819325111) (lf 16175145129) (lf 3457383))) (node (node (node (lf 4764917767) (lf 15436374118) (lf 4764917767) (lf 4764917767)) (lf 792726454291169416) (lf 7315628109) (lf 8389615675)) (node (node (lf 7674638247921714299016) (lf 16107044931) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416572945) (lf 120960776290452) (lf 3293453)) (node (lf 10330320810210796666888) (lf 4228358203) (lf 141302345441489) (lf 3408193)) (node (lf 12953329809) (lf 1153027620231151792) (lf 13429734148749316948012) (lf 3359091))) (node (node (node (lf 22541666164741) (lf 117659019165736) (lf 22541666164741) (lf 22541666164741)) (lf 1925293) (lf 5436465167) (lf 1153060609606910140)) (node (node (lf 29138736029701) (lf 131956428636256) (lf 29138736029701) (lf 29138736029701)) (lf 132504104607917) (lf 15101272279) (lf 3473689)) (node (lf 1532059) (lf 35738221977645) (lf 127558517031076) (lf 3162443)) (node (lf 10773096719422698307588) (lf 1459208065340948484) (lf 132507192058063) (lf 9663963152)))) (node (node (node (node (lf 1335431) (lf 105563317338136) (lf 1335431) (lf 1335431)) (lf 56628540137479) (lf 1035945575395639430) (lf 141303419347121)) (node (node (lf 1206988890464952324) (lf 105565330604086) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 8707709976289488437388) (lf 7583965201) (lf 17248952545)) (node (lf 47830433718291) (lf 12282388627) (lf 1567305453124927564) (lf 3522857)) (node (lf 12819112087) (lf 35738356244535) (lf 1908841) (lf 3375457))) (node (node (node (lf 11074117765) (lf 12215148598) (lf 11074117765) (lf 11074117765)) (lf 8486285992611741450374) (lf 1925325) (lf 1859795)) (node (node (lf 13892722831) (lf 12885778496) (lf 13892722831) (lf 13892722831)) (lf 16040583343) (lf 1761491) (lf 3252619)) (node (lf 118209782161559) (lf 1396149973036711958) (lf 16980353229) (lf 3359031)) (node (lf 1319057) (lf 12819292335) (lf 893035) (lf 3309933))) (node (node (node (lf 13355786375) (lf 1925283) (lf 13355786375) (lf 13355786375)) (lf 1044931881915957384) (lf 15906513101) (lf 2056411)) (node (node (lf 1204243) (lf 16912449603) (lf 1204243) (lf 1204243)) (lf 91880723694654925561987088) (lf 1761367) (lf 3522833)) (node (lf 1261025489527668744) (lf 12685107379) (lf 1153045214430691488) (lf 3522881)) (node (lf 1335331) (lf 1153027620096835744) (lf 139104396091597) (lf 3449251))) (node (node (node (lf 1677860873) (lf 15771959336) (lf 1677860873) (lf 1677860873)) (lf 1053944579064430754) (lf 16040730831) (lf 17249034479)) (node (node (lf 10268876947) (lf 15772467302) (lf 10268876947) (lf 10268876947)) (lf 132503030800529) (lf 136903762043033) (lf 3293467)) (node (lf 10805797013) (lf 106115557187765) (lf 57731273252903) (lf 3293515)) (node (lf 11611218085) (lf 1613957) (lf 16040911055) (lf 100065222246416)))) (node (node (node (node (lf 873787397950718084) (lf 123155503644696) (lf 873787397950718084) (lf 873787397950718084)) (lf 100617059377319) (lf 1477237857751449668) (lf 9445818464106941382832)) (node (node (lf 11611021453) (lf 123157516910646) (lf 11611021453) (lf 11611021453)) (lf 7449485359) (lf 132505178595473) (lf 141304224751841)) (node (lf 47832446984211) (lf 1387141674136125476) (lf 16980353243) (lf 3260715)) (node (lf 87971266216078) (lf 106115691405495) (lf 7584161833) (lf 3490145))) (node (node (node (lf 13221798021) (lf 1597475) (lf 13221798021) (lf 13221798021)) (lf 26940786663461) (lf 1794243) (lf 141303956185305)) (node (node (lf 927837190414786694) (lf 138551351017536) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416622121) (lf 14430134419) (lf 3326211)) (node (lf 12282159239) (lf 105015642841255) (lf 1576312102422495310) (lf 3506487)) (node (lf 12953329817) (lf 35738356260913) (lf 1941739) (lf 3342703))) (node (node (node (lf 11208417415) (lf 2031779) (lf 11208417415) (lf 11208417415)) (lf 483375) (lf 13758931085) (lf 68727732019261)) (node (node (lf 10403094675) (lf 14362173526) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 1540278906820018198) (lf 3277077)) (node (lf 7969714099905612644488) (lf 16845889723) (lf 13060772241828601151522) (lf 3293509)) (node (lf 811043) (lf 680003) (lf 15906480301) (lf 3391869))) (node (node (node (lf 84122371432583) (lf 100067638165556) (lf 84122371432583) (lf 84122371432583)) (lf 7315267629) (lf 16040714383) (lf 17181917422)) (node (node (lf 10268876933) (lf 16107044971) (lf 10268876933) (lf 10268876933)) (lf 8855301943827497320592) (lf 136904298930329) (lf 3227941)) (node (lf 14832607387) (lf 16980091067) (lf 13208337187768711561254) (lf 3408215)) (node (lf 12148121765) (lf 6912925767) (lf 8855513644349823500462) (lf 117657408552976)))) (node (node (node (node (lf 4630585349) (lf 131951596797976) (lf 4630585349) (lf 4630585349)) (lf 127005875314855) (lf 1477237857751449608) (lf 1007667)) (node (node (lf 13758734477) (lf 131953610063926) (lf 13758734477) (lf 13758734477)) (lf 7449600047) (lf 132506252353681) (lf 141303956250817)) (node (lf 10268893331) (lf 103366241173668) (lf 16980386013) (lf 3211569)) (node (lf 104463940632718) (lf 12953575607) (lf 136905372803303) (lf 3228003))) (node (node (node (lf 2617319431) (lf 14362632278) (lf 2617319431) (lf 2617319431)) (lf 10920940888539839889416) (lf 6241787981) (lf 16712007896)) (node (node (lf 82209907429036952849055752) (lf 15033983072) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416605737) (lf 14161584277) (lf 3514795)) (node (lf 7896026202252887867526) (lf 100617260679318) (lf 1585320401457348688) (lf 3277119)) (node (lf 15101075617) (lf 1441187619047702560) (lf 1941613) (lf 3457393))) (node (node (node (lf 1122313) (lf 100066832859176) (lf 1122313) (lf 1122313)) (lf 10994736881380318609442) (lf 1695823) (lf 1711436586065559612)) (node (node (lf 12013756563) (lf 138552827412566) (lf 12013756563) (lf 12013756563)) (lf 106114751766697) (lf 118761685926086) (lf 3277079)) (node (lf 972865490711117960) (lf 1548349) (lf 15637979301) (lf 3424585)) (node (lf 1859747) (lf 1728707) (lf 62129856897103) (lf 3506557))) (node (node (node (lf 92918464454789) (lf 117659824472116) (lf 92918464454789) (lf 92918464454789)) (lf 11879686285) (lf 7583965263) (lf 16779165886)) (node (node (lf 10268876933) (lf 16912449643) (lf 10268876933) (lf 10268876933)) (lf 3557187603) (lf 6241869907) (lf 3227943)) (node (lf 846764701211852940) (lf 12953559213) (lf 128108608413863) (lf 3539287)) (node (lf 1368103) (lf 56630687883271) (lf 13577312605488510992464) (lf 131951059927056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x134a484c3f709a5 0x19aa485c3fd0a66 0x243e1af890d8a5a 0x244637287cf0f25) (w 0xc9a489c3070679 0x9ba48ac10303e2 0x13621cdc39b0746 0xe8e37086c30eea)) (q (w 0x115c0504917829a 0x246e3f187749233 0x247e26c891d8eb6 0x1b84490c7e30e5d) (w 0x248e17d8149065e 0x1e44492c7d90fad 0x24a63188586924f 0x5a495c62509a9))) (q (q (w 0x1314263803501e6 0x24be31584c6925b 0x192433249318cca 0x24d609484e09267) (w 0x24de08f8125002d 0x196c49cc9250f75 0x1a04499493b8bfe 0x24fe445888d127b)) (q (w 0x9324a0c1b702b9 0x1a1c334494383e6 0x40426349458c92 0x23a40df88b4928f) (w 0x252e3ec87469293 0x25363468681116d 0x19a24a7c7d30ed1 0x1f8c3c749518c92)))) (q (q (q (w 0x1b0c3e3862692a7 0x25561d9826e8f8f 0x1c9a4abc6810c71 0x1a1c45a49598f9e) (w 0x1dea4adc94d120e 0x1c8a4aec7a70f82 0xec41a0495f9242 0x258e1d8833c92c3)) (q (w 0x134c4a9c9530ee9 0x259e3cc879692cb 0x25ae2a189698e9a 0xc6a4b6c94b0e49) (w 0x199a4b7c6bb0e4a 0x1b7408d49718c92 0x1b7649087448237 0x65a4b9c2df04dd))) (q (q (w 0x1f8c3dc4975835a 0x172433649778f46 0x1c643c6876e92f3 0xc824bdc25f084e) (w 0x5a4bec0f50616 0xe941e6497f81ea 0x1ae438d4981836e 0x12bc263471b84be)) (q (w 0xe7c10e83409307 0x261e1d2819c930b 0x9ba4c4c3a10791 0x6b40ab498b8c9a) (w 0x263e29684c6931b 0x264628c852b0871 0x1c924c9c27b04dd 0x233400b49958fb2))))) (q (q (q (q (w 0x173c33648cd90ae 0x1caa4cbc52f0b9f 0xea413749998f32 0x266e4b683c28753) (w 0x9324cec6810c75 0x1e8a4cfc1d903b6 0x18cc19f49a18fc6 0x269632585069347)) (q (w 0x1ad438cc71904bd 0x88412746b584e2 0x12e40b58506934f 0x12e60df898682d7) (w 0x4a441f88bb126d 0x77419f882e926f 0x1b741df498783b6 0x26ae1f780169353))) (q (q (w 0x24b24acc9590fb5 0x256432f492d9322 0x26b6084897e9323 0x7844d7c5bf0ac9) (w 0x26ce04880c29363 0x158a4dac3ef0991 0x12844dbc44b089e 0x252e4a587d69373)) (q (w 0x26ee39287d90e0d 0x26f638487cf0e91 0xc5a4dfc4550bb5 0xe3433f49c19322) (w 0x271639789c3865a 0x102c496c4af1259 0x271e02d81db07ba 0x1de24e4c3e3082d)))) (q (q (q (w 0x15fc31f47798f9e 0x27360d7819c9397 0x1e4c4e7c7cf0ebd 0x150c4e9c41f13a3) (w 0x275e324867693ab 0x1f92399c7cf0e65 0x1f3435649d980e2 0x2776002871513b7)) (q (w 0x1d9c354875307cd 0xa1c2ed49df884e 0x9424f0c5630ace 0x278e2ed8281050e) (w 0x1ef4384c7cf0e11 0x279e28484ca93cb 0x109c00289db0ed5 0x27a6316867e93b7))) (q (q (w 0x18d4338c6710679 0x1f5c32f49eb861e 0x249c32f49ed8d76 0xcc24f8c54513df) (w 0x27824f9c6c30e5e 0x4c400b49f587de 0x27e609889ea93ef 0xda44fdc2fb062d)) (q (w 0x15940f081f31016 0x165c02f880913c6 0x1c8c3ad84170832 0x27841f1881f1046) (w 0x19444e249fd903a 0x7bc405826f05f6 0x19724ffc81d03e6 0x271435d86430fae)))))) (q (q (q (q (q (w 0x10641b482fb0eba 0x278c193805f1016 0x26bc2b285db0516 0x7fc0ed821b13fe) (w 0x20744f083e31046 0x207c24589fd0d86 0x784386823c938b 0x176c3b185650d7e)) (q (w 0x165c1648261082e 0x20344e288090456 0x130c25d801713f2 0xf744f089f507c6) (w 0x16c0ff81db07e2 0x20742c085830afe 0x1daa4e2c81f0916 0xc1c19149f98f9a))) (q (q (w 0x1a244e2880e93fb 0x10a431d86810d1a 0xf744e584e90816 0x158a4e2c57f00b6) (w 0xa042b249cb8b7e 0x28060b4850693ff 0x280e0b4851b0a0d 0xcb2502c5d30ac9)) (q (w 0x7dc18f4a0785f6 0xddc1c4826e9413 0x282e0f9856486ef 0x38235bc6b90d6d) (w 0x183c4df46b98616 0x159412885670502 0xa0c13749bf83e6 0x244c1918321074e)))) (q (q (q (w 0xc3431a43a7860e 0x194e25a8653141b 0x1f52507c39f0679 0x1e643be4a119236) (w 0x4fa509c7370efb 0xc341374a1581b6 0x28660f08566942f 0xc6a4e5c9cb0cb5)) (q (w 0x249c2a24a1b83c2 0x287e2bf863a943b 0x102a4b2c9650a81 0x25b41df4a2187ba) (w 0x1512512c3191447 0x27bc2a04a278916 0x185c14086109453 0x28b64a985409457))) (q (q (w 0x1972517c4e90c71 0x6bc06549af935e 0x28ce328826e9463 0xda41e1894b0cb9) (w 0x28de5098330946b 0x28e608a82fb09b2 0x1c3451dc7990ec5 0x28fe120841f147b)) (q (w 0x290616485970916 0x53c375c6c10dd5 0xf341bf839a9487 0x12522c1b1079e) (w 0xf1a523c6af0d5a 0x1512524c2a70542 0x59c0cc4a4b834a 0x293e222865a949b))))) (q (q (q (q (w 0x1d9c35487ad0b8d 0xcc4bf4a51884e 0x89450b833c92ff 0x27343f74a1783b6) (w 0x294e183831e939b 0x1ce2387c6c10e1d 0x274420c47398d82 0xc2c00b4a558a8a)) (q (w 0x9ba52bc321122a 0x165c20f4a598436 0x29760398a5b8916 0x1cb252fc1670309) (w 0x277412f472d8d82 0x29860fb8a5293bb 0x292a531c9d10a89 0x123452a4a4b8916))) (q (q (w 0x21e4520888894ab 0x122c20b4a6580e6 0x1c5638a825e94cf 0x109a534c0730839) (w 0xdbc1374a6b8ed6 0xe141ba826e94db 0x29ba52bca5714df 0x252c3304a719162)) (q (w 0x1efe3e087be9297 0x15143048a738f2a 0x122c5318a5a94eb 0x29e64e8841694ef) (w 0x29ee34086891209 0x53a53ec64f1401 0x1cc5204a7f80be 0x1c943ec86e29503)))) (q (q (q (w 0x1d94387823e9507 0x22cc039859714b6 0x6bc0664a8590c2 0x182436087c4950f) (w 0xcc19046c18e9e 0x2a2e01480869513 0x18ea546c2830641 0x1f043b04a8f8d2a)) (q (w 0xc42548c6e70ec3 0x2a440a740df81be 0x2a5604881889527 0x2a5e4478a8110bd) (w 0xf0254cc5d50cd5 0x1bc3f54a9b8e92 0x2a4c52d4a9d80e6 0x24442a24a9380e6))) (q (q (w 0x17542b24a9f829e 0x1aa435380049543 0x1aa60b281988d4f 0x29bc529897f0641) (w 0x1f04385497f860e 0x135a551c6e70e17 0x45417d8aa5946e 0x28ce2de8a32954f)) (q (w 0x25fe0ed822512fd 0x295e0ed8a570455 0x1b92554c1bb0789 0x2ab63a48aab8f9e) (w 0x38c0a44aaf8292 0x192433c4ab18216 0x2ad6541831a9567 0x2ade0738069029d))))))) (q (q (q (q (q (q (w 0x287a55cc2fb0661 0x14242634abb8d02 0x2a044334abd81c6 0x62255fc8a911b6) (w 0x236a560c097035e 0x13a44e34ac38916 0x295a562c401138f 0x18fc274840b086a)) (q (w 0x26b42bf821f0436 0x295e1ee81db00b6 0x76c1ee897f0455 0x5a4bfc86f00b6) (w 0x2b1e31a84b303f6 0x5340378a310fd5 0x1dd4518c6c30dc2 0x28c43974ac9822a))) (q (q (w 0x2b2426b86250662 0x2a2c3468861034e 0xf744d683f10646 0x11d44f4885f022a) (w 0x219c1ee840b08da 0x25fc15382a1044a 0x15fc0ff863f09d2 0x76c02d89c50b06)) (q (w 0xcc24bfca57143e 0x159a4f4c4d70c4a 0xc2c00b8a3187de 0x2b261ee89ad0646) (w 0x27a2565c62509ad 0x5324f4c72f0eea 0x1b0c3708acd80e6 0x2afc0d3811513d2)))) (q (q (q (w 0x7843468689150a 0x76c1f8863b1592 0x27142c0857f03fe 0x25fe02d897f14ae) (w 0x2b261f8868d152d 0x287c5648689113d 0x295c4e281ff12fe 0x13a4496497f844a)) (q (w 0x76c1ee897f0802 0x532496c26d00b6 0x2b261e1897f955a 0x2b1a567c9bd0475) (w 0x102c21a826f06a6 0x18fc190828309d2 0x24b4115830713fa 0x76c1ee89ad14ae))) (q (q (w 0x24b62c0857f00b6 0xc5a4d6c11513d1 0x1c8c3ea865d1362 0x2b1e1d8867e9363) (w 0x281a568c0e7029d 0x13a431f4ad39352 0x288256bc57f15ab 0x5940c14ad980b6)) (q (w 0xe3416689cc95b7 0x1afc3a683bf0786 0x150c26c87970216 0x5944fa8016939b) (w 0x1256ec89d033e 0x1dac35786ad156e 0x1e5c2a2850d084e 0x1d3435e86bf0dca))))) (q (q (q (q (w 0x2b741c683bf0e92 0x2244085810f0226 0xda40d3889b105a 0x1ab644f848b1146) (w 0x6bc04b82e10199 0x53402f806f0fde 0x9bc3a486bd0dca 0x22741c683ab077e)) (q (w 0x1bc1668ac88d5f 0x36c0cd81af0fde 0x1ab43578add027e 0xfc41ee89cd0a62) (w 0x22544518369034e 0x322356c89f0916 0x28cc0d786af812e 0xad4166867f0fde))) (q (q (w 0x1d141df83c3071a 0x69c35687750d86 0x1ab644f88a306d2 0x1f5c18c861f0cbd) (w 0x1ab235fc6bb0e4a 0x11b42008a970436 0xfc4214845f08ea 0x15fc02d81ff03b6)) (q (w 0x223c44f85810b06 0x1dae4e38ad88d5b 0x227434686890d5a 0x102a356cabb138a) (w 0x15fc02d83dd15aa 0x2a5e1b48ad2939b 0x15144d684011585 0x1f5c36186bb0f22)))) (q (q (q (w 0x26b61f8865f0faa 0x4544f486c31361 0x28ca4d8c36905f6 0x109c10d876f0d6a) (w 0x22e441e88d7157e 0x26b4286850b1362 0xe441c7867f0c86 0xfc43448a97071a)) (q (w 0x160c2bf81ff03b6 0xda44e281a70b02 0x1ab44e6840108be 0x1ba44cc83188d6b) (w 0x26b608583309333 0x26c655d89011589 0x278c06582450ac9 0x1bc43a8803035e))) (q (q (w 0x10a423a846d1502 0x1b840a6805f0ed6 0x237c08a89e90d86 0x240453d85f91362) (w 0x7fc1f881a70d6a 0x2aec4e285810afe 0x14344ed42458d5a 0x5342a280e700ca)) (q (w 0x286c2b246b58292 0xf8c2df8419028a 0x1ad429e89cb0cb6 0x1d6c3c787d50916) (w 0x27a436186e10e46 0x14c430e84ad0a66 0xfc45538a39022a 0x27142c0857f03fe)))))) (q (q (q (q (q (w 0x22bc452883105f6 0x22a235acabb116e 0x1a2445986b5158a 0x1a3435682451162) (w 0x13644a98542848b 0x1ad6548814c8d5b 0x3224d8c07314ba 0x26ac50c49cb85d2)) (q (w 0x66c0ce8a8501b6 0x6843b583b108ea 0x7fc0ed83f107ba 0x27142c0857f00b6) (w 0x26c23b5c21f1162 0x27ac00b49ab8216 0x10a450c89f50976 0xfc41ee840b150a))) (q (q (w 0x26ac31f86891162 0xfc434488b30ed6 0x15fc02d81ff03b6 0x218455d89c50b02) (w 0x2b14122821f0d1a 0x132a3b5c68d1162 0xfbc26649ab87de 0xfc45408a7a9363)) (q (w 0x21d44e2876b03fe 0x276e55d8245043e 0x2afa338c62d0ce1 0x16fc15a84d70c2a) (w 0xc6432e83c30c4a 0x1dd439287d70e92 0x1b9436186bb0d7a 0x42c0a486e10dc6)))) (q (q (q (w 0xed40ff83f10ce2 0x11b43218369034e 0x1dac4ed8ad715b2 0x160c4e28245043e) (w 0xfbc4fb46e58afe 0x18ac28484cb07ba 0x1fda392c6430cbe 0xc5c063862509ae)) (q (w 0x2e42b381e1005e 0xfbc26585090a8a 0x17c15a8131002e 0x1e44393814d0786) (w 0x1af43ba86e30e8e 0x1f5c3ed86c30d76 0xf7408587250faa 0x18ac1b481a707e2))) (q (q (w 0x11b437280e30ce2 0x16c0ed8ad908ea 0x271412285810afe 0x19c656b876b13b6) (w 0x18fc31a84bb13c1 0x132a19bc67f066e 0xcda35dc31901c6 0x16042bf86890ce2)) (q (w 0x10a421a8abb0b06 0xc3c31a4337848a 0x59407046718966 0x2992361c0f30d7b) (w 0xed419b885d0d12 0x24b44e283f103fe 0x1dac3468878866f 0x67219bc92d066e))))) (q (q (q (q (w 0xeac33f46e5942a 0x25c519826f0e4b 0x1bc3f681af018a 0x21e40d3814d00be) (w 0x27a43f186e10d1a 0x91443f8877022a 0x7fc19b821f0436 0x27142c183f103b6)) (q (w 0x11d42368435125a 0x9162bf863b0802 0x102a19bca430f35 0x16c12283dd15ae) (w 0x102e27a863e848b 0x91612287278afe 0x30c06580990941 0x1dd64b485448ed7))) (q (q (w 0x18fa3ebc48b0d59 0x1f4062492d89de 0x276e3f18704938b 0x5a40c1472f8e5e) (w 0x27ae0b2819493c7 0x5624fbc1ad02b1 0x288c18b4a158342 0x288e0d6819c9437)) (q (w 0x18d251cc4af09c1 0x1972521c35b06b2 0x14fa532c5c306da 0x253c3c44a8192a6) (w 0x271229bc537084e 0xd441c5494f8122 0x2a160c0827d138b 0x2da392c6510e49)))) (q (q (q (w 0x1d341e140b78552 0xf0a3cbc7970f32 0x284c26b4ab7858e 0xde45364335866a) (w 0x29b60fd83229427 0x27a43f187d5135d 0x2204455811506d2 0x26be40b889711a6)) (q (w 0xcca4afc95f0631 0x159255dc3c10dba 0x2b0e2b38abf88aa 0x902562ca3d0839) (w 0x15fc4f04ad393ca 0x10a434088e50b02 0x1e643b1841d07c6 0xb2403982410e1a))) (q (q (w 0x239c2cb868d1156 0xfc439388170d12 0x287c345824503fe 0x2abe55783c28ec7) (w 0x13223b1c7631399 0x7844d749cd895e 0xbec55383170c3a 0x1c8c455888106d2)) (q (w 0x205c08a89e90fc6 0x1c9c52b889711a6 0x16042bf83f103fe 0x87c34088eb0d1a) (w 0x287c345876310d2 0x23944e34581848a 0x287c2c084010d16 0x2a8c0a74581848a)))))))) (q (q (q (q (q (q (q (w 0x1c9e03985970482 0x165c3b1c0730481 0x284c530826e935f 0x27a63108572938f) (w 0x13b431e4a1f89ae 0x2986247841e94af 0x32a56bc0b50335 0x13c431e4add815a)) (q (w 0x2b862ac858895bf 0x25c0c44ae38b36 0x2b9e2f8826e95cb 0x2a261838a8914a5) (w 0x2332574c1fb1199 0x166c31d4aeb826a 0xdc41bf826e95db 0x2bbe1f1856886e3))) (q (q (w 0x51a578c5a51111 0x271a0a3c41f1522 0x271e19d8397073a 0x2bce02c805b067d) (w 0x15da57ac2850311 0x15642c34af78c42 0x1f3e3e787bc95f3 0x268c19e82a7045d)) (q (w 0x1340ae4afb8c66 0x57c014832295fb 0xb6c1e64aff81fa 0xf3c1ce83709603) (w 0x186c2b94b03879a 0xf3c173839a960b 0x1f043d34b078792 0x2c2609789868f4f)))) (q (q (q (w 0x13223d1c9db0f45 0xfc42c649db8abe 0x57401381589617 0x2c3e2cd863e961b) (w 0x2c3a588c59f0c81 0x1f3c3af4b1389ee 0x123c21086090ebf 0xfc42c447cf80e2)) (q (w 0x2bdc26b4b1583fe 0x2c661cb826e962f 0xcea58dc16706b9 0x139c51c4b1d8742) (w 0x2c7e0b381829473 0x199a590c5bf0ad1 0xfdc46d4b238b92 0x264e1518992964b))) (q (q (w 0x1322593c04f0b11 0x24e43044b298202 0x18a433c4b2b8cb6 0x2cbe318831e965b) (w 0x1082598c3e30841 0x18c41914b33891e 0x2cde2578b28966b 0x1259cc2a50cf1)) (q (w 0xa042b446b78d6e 0x2cf603884209677 0xea259fc0ad0339 0x177433c4b41875e) (w 0x2d16155833a9687 0xc1c48982a7067d 0x2a365468322968f 0x1ffa5a4c5dd0cfd))))) (q (q (q (q (w 0x1d3a5a5c2c9058e 0xaa40ce474f8ea2 0xd025a6c3ad0682 0x2d044894b4f8542) (w 0x2d4e017818896a3 0xe9a5aac27b05e5 0x169431d43a7968e 0x2d6602b833a96af)) (q (w 0x2c225adc48f0fc9 0xa945194b098652 0xe041b9826e96bb 0x2d7e316867886e7) (w 0xf325b0c5590b09 0x107a5a7c39d169e 0xac2644b63923a 0x2d9e1cf834096cb))) (q (q (w 0x2da63f882cb1165 0x28ca5b5c12702b1 0x2db633e867b0bda 0x27e621389f90ea9) (w 0xc1c5b7c12712c5 0x25564aa8b6c96e3 0x2dce1bc82e7079d 0x19ea5bac6290ad1)) (q (w 0x2dde519826f0756 0x2da48cc0311231 0x76c11840b780a6 0x8b60ed822c8463) (w 0x17da188c1dd0621 0xf7420445f78b72 0x10361ee840c8813 0x8ca115c1db0455)))) (q (q (q (w 0x76c117423383b6 0x103e1ee840e845f 0x7f22edc5b70bb5 0xd6406f41fd83b2) (w 0xd662758b3681bf 0x171a4c9c1d91325 0x74c10845c78b5e 0x8560e982148423)) (q (w 0xc12109c1d30425 0xf4c1f3430583aa 0x178e2d885e287cf 0x79a2abc5b30aad) (w 0x7440f441e783a2 0x261609b898483d3 0x253a538c83314e1 0xb2c3e7494f8382))) (q (q (w 0x1ace35980048f9f 0x12355c6ab0009 0x1b4406940058d62 0x1ac6388825e81a7) (w 0x97a368c71304bd 0x1c84182425f8e2e 0xd2e39d834a860b 0x109a388c767084d)) (q (w 0x1db421347138ed2 0x1c863b784268e2f 0x1122213c771084d 0x1e7c2ab44498ee6) (w 0x1d9e3d085568e77 0x189a2abc79d0aad 0x1f2c31347698f92 0x34e3f180d28c4f)))))) (q (q (q (q (q (w 0x1da21a5c7e30695 0x1f0436647698fb2 0x11263e084488d9b 0x1b3a374c7990dd1) (w 0x1f4435846cf8ea2 0x1c463e887108d63 0x1bd22abc7d10aad 0x1f4c35546f58fa6)) (q (w 0x1b463e986d08d57 0x1b52389c7d30e25 0x1f3437b46d58f9a 0x1bfe3e686fe8def) (w 0x1cea3a8c7cd0ea9 0x1ecc002473b8f9a 0x97e3d9825e800b 0x1b1a38bc7b30e2d))) (q (q (w 0x1e3436446c78f1a 0x1b663c686d88d93 0x1d5a377c78d0ddd 0x1e343c547558f1a) (w 0x1ace3c686b28eaf 0x1d02390c78d0e41 0x1d0c37d47418e86 0x1c0e3a187028df7)) (q (w 0x5a36dc7430db5 0xf7c00b44318862 0xf6e1ed801687bf 0x5a3a1c837002d) (w 0xf7400b43d187a2 0xf861f0801687bb 0x5a215c42b002d 0x219400b4437886e)))) (q (q (q (w 0x1dbe45380168edb 0x5a3b8c8d1002d 0x22ec00b47739192 0x1e3644980168f17) (w 0x5a3ccc8c3002d 0x22fc00b479d9026 0x1e8643e80168f3f 0x10e200bc7f5002d)) (q (w 0x20ec21c4015802a 0x2e00584388f67 0x1eca008c0110871 0x77406f4439909e) (w 0x1d0e0e7874281bf 0xf821e8c83907a1 0x75c3b343e183be 0x155e0eb85568ecf))) (q (q (w 0x1db239dc1d70e75 0x20cc3b7476d904e 0x1dc642d87708edf 0x1e2a3b9c8530ee5) (w 0x20bc3c6478b907e 0x1e6642387988f1b 0x1e7a3cec8070f39 0x20ac3d0479f9086)) (q (w 0x5e3f480168f43 0x1f3a3d9ca170681 0x16a44df47c18b2e 0x18bc59086608f93) (w 0x1f2e26684c90a12 0x1f3617f82fd13b9 0x1f3e18e831903ca 0x2c00880151199))))) (q (q (q (q (w 0x4841ed47d191fa 0x48446647d38256 0x87c2c447d98256 0x7cc18583228fc7) (w 0x1fd65a0833c8fd3 0x291a409c3f71105 0x135426c84ad07f2 0xc1c0f88322906f)) (q (w 0x2196249854a9077 0x251c43ec4b307b5 0x4843b64893899a 0x9f45ae48a78256) (w 0xf2433d867d1177 0x243a45fc3a5079a 0x266c18b48c38b7e 0xb641728b189193))) (q (q (w 0x289a468c3cf0792 0x122c210499b834e 0x285e5318420937f 0x19b433482811315) (w 0x298e274863c9317 0x2c66101820913b9 0x1802590c6490cf5 0xb641374b378bba)) (q (w 0x4345234b5d85ca 0x1204243842696f3 0x2df61848b1a96f7 0x2dfe0a6832b0481) (w 0xf0a5c0c5dd0ced 0x16c43004b838592 0x74411e4b858b5e 0x12d45014b8783a6)))) (q (q (q (w 0x4cc0704a038c96 0x3c40b2830b096e 0x23f45ae880081c3 0x1bac5bf4b8990ae) (w 0x1436f4b7f8e1e 0xc0c197411d823a 0x6725c5c10d0dbf 0xe945904b8d814e)) (q (w 0x1b5a5c8c687171f 0x6bc3f84005800a 0x2e4e10385768daf 0x1f425cac107098d) (w 0x19a422c8b978a2e 0x1dba5ccc64912e2 0x2e6e0058011002a 0x2c825cec2050661))) (q (q (w 0x25c0614b9f8d0e 0x15125d1c0a71743 0x4445bc4487890e 0x279e07189e696f3) (w 0x16bc2da865d11fd 0x2e9e1d083c4974b 0xd1c1c9825f0e7d 0x2ea62da865a8727)) (q (w 0x23325d5c6470cbd 0x2baa5d6c1330272 0x38c0a74aeb827a 0x2ec61838320975f) (w 0x2c825d9c68313ad 0xa4c1994bb58762 0x16bc5d44bb7852a 0x74c0e8823e9753))))))) (q (q (q (q (q (q (w 0x2eee13a86609773 0x3aa5dec3631755 0x11c2bb4005800a 0x11a4235857281d7) (w 0x3ae02280ea977f 0x19f25e0c073047d 0x12bc2654bc38bca 0x2f1e039841e978b)) (q (w 0x125e4c47d083d 0xdc1ed4bcb81a2 0x2eee13b8bba979b 0x19ec33f85e50d49) (w 0x2f461f18bc4979f 0x132a5e9c1090ee1 0x2f5e2578bd5820e 0x2e6a5e6c1d91799))) (q (q (w 0xfc42714b9b9162 0x190c33f4bd98216 0x2bc24b80c897b7 0x2f7e341895097bb) (w 0x6c45b682e70795 0x5325f0c691074a 0xafc38c4be39222 0x8942c342b7856e)) (q (w 0x443c54be58bd2 0x2f9e46c80150016 0x150c4e8c9d10841 0x1cfe39f839497d3) (w 0x2fae1e089bd0481 0x18a433f4bed8722 0x2fc625784e497df 0x2f124e9c9d30a89)))) (q (q (q (w 0x1e6c1f186eb175e 0xefa5d7c54317d2 0x53a5f9caab0e92 0x14bc5cb4bf5955a) (w 0x2fde326866a972f 0x2fe637387610841 0x2ec25fdc3a50cf9 0x3225fec37b020e)) (q (w 0x6bc0624bff8122 0x1072600c0af092e 0x18a42c34c0387c6 0x167c34485e50cee) (w 0x19dc3148584980b 0x167c60285e5048a 0x1ce43d54c058d12 0x30261d98b6c980f))) (q (q (w 0x131a605c38514de 0x258a606c4af09d2 0x1a044b84c0f8276 0x2a8e551814c92e3) (w 0x2dfc1e04c118482 0x150c3cd8c138e9e 0x11cc33f4c158592 0x306623684a0982f)) (q (w 0x9ba244c4890a89 0x19da16dc2e705b6 0x76418f42e78b7a 0x16e41734c1b83ba) (w 0x3076316832285cf 0x42c60fc3f109c9 0x53c48885429843 0x27464e8853e9847))))) (q (q (q (q (w 0x1dca612c37b064d 0x309e47c80150022 0x30a63a28921065d 0xdac2e1894b0785) (w 0x1614155822a9297 0x2aac54d4c2b8b12 0x30b607a84c89537 0xf7a617c2af0bed)) (q (w 0xc1c6074c31896e 0x9bc1d586789867 0x30d617482dd1466 0x32261bc0990311) (w 0xecc33c4c39815a 0xc8261ec5ed1877 0x30a61fc10714de 0x30d430b4c41814e))) (q (q (w 0x310e3448638986b 0x150a622c3f109bd 0x8341964c47977e 0x83c1984c498722) (w 0x1c543598b791897 0x11842b94c4d8e32 0x105a230cc4708ca 0xf0a232c3d507a6)) (q (w 0x16042c34c478586 0xda432e45818b0a 0x3146239840c989f 0x13bc31e457d8afa) (w 0x3156245853e98a7 0x315e0d2848d0a85 0x31660ff810b0681 0x1db262dc68b0c79)))) (q (q (q (w 0x199262ec11f024a 0xfdc4354c5f8d36 0x2c9e0268b2698c3 0x18f2631c4f718b5) (w 0x1340ad4c658d1a 0x187426a4c67867e 0x15044a984d498d3 0x31ae2ea866692a7)) (q (w 0x8ba636c61d1451 0x31be02d82ab0b06 0x57a638c6871565 0x1a6431e4c7380fa) (w 0x31de2d2863e98eb 0x1db2453c07d114d 0x31e608f812500fa 0x1dc0da812502b9))) (q (q (w 0x177c1fa857298f7 0x181c539854498fb 0x2dcc1cd83c894e7 0x564025815e98ff) (w 0x28a430e89529903 0x321634889809907 0x33250eca1d0cc1 0x25dc2bc4c87812e)) (q (w 0x2bde57b890892ef 0x32262e681f70ac9 0x18cc33585610995 0x161a645c3210c5a) (w 0x19ea646c585048a 0x15642b24c8f8766 0x324e3448b569923 0x325607b807d02a9)))))) (q (q (q (q (q (w 0x166c64bc5590ac5 0x326e1f185bf1933 0x327605682a10185 0x1db25a2c2af1689) (w 0x29b264fc131026e 0x8a45714ca18212 0xc1c5ac89129947 0x329634a8b5696b3)) (q (w 0x8ba653c3f709b1 0x7fc1a04ca980ae 0x166c2ac8c8c9957 0x43c08986b6995b) (w 0x32be5358427106e 0x1312658c95d0aed 0xa941b84cb387c6 0x6c41d283c90cfa))) (q (q (w 0xde45044cb5948a 0x6ec5ae83c486f3 0x32de346867a9413 0x287a4c1c4e71305) (w 0x8ba50fc91b1342 0x1d6c20f4cb98542 0x32f613e80c29977 0x142c29884ab12a5)) (q (w 0x289c493866092a7 0xf0a493c50d0b82 0x32fe1b58bbb9776 0x33060e981d50659) (w 0x1fca661c11509ad 0x6840e4814d00de 0x331e2ac8634998b 0x131a664c2fb0631)))) (q (q (q (w 0x52201ac4c5006a 0x1a2c2a74ccb834e 0x23045c98862999b 0x122c463859f0b56) (w 0xf4c1ea858f082e 0x333e3d3876107b2 0x153a668c4f50c79 0x177465641b98372)) (q (w 0xf5c1ea8cc299a7 0x335e2f6867c99ab 0x336633e82b10339 0xf424a3c4f3128d) (w 0x153206bc0d7020a 0x127c2a84cdb837a 0x337e05a819c99bb 0x19da670c1f3064d))) (q (q (w 0x13ac49a4ce38bca 0x17ac33e4ce5895e 0x5400583d099cf 0x7f2675c49319d3) (w 0x17bc2c64ced850e 0xf641ea8b9299df 0x33ae24c8cea99e3 0x175432483810ccd)) (q (w 0x33ce39683188703 0x25c267ac5d30cd5 0x323c13783770baa 0x1a04462883902ce) (w 0x1d3c1e14cf78c92 0x33de67b88ca99f3 0xf22320c5a90c81 0x13a42704cfb836e))))) (q (q (q (q (w 0x33fe2d4886299fb 0x1322680c6811641 0x1fca229c4c708a6 0xf5402f807d14aa) (w 0x6a43f94a5587a6 0x57a52ac07d14aa 0x35c52a8d03835a 0x295646584f507a2)) (q (w 0x26c2682c4f518c9 0x34144528a550a12 0x232c27a83d101ae 0xf4406b89b494ab) (w 0x78415a824a81af 0x2a9c18b83c303fe 0x18fa4dac2fb06d2 0xf5c661877b199e))) (q (q (w 0x35c25788b907aa 0x22444658a551022 0x2b8c46040d7917a 0x341e346863a954f) (w 0xf5c661877b199e 0x22f445c881107aa 0x1cb43a789b49a13 0x1dfc375814d00be)) (q (w 0x4541ea83d71986 0x9441508a6e936b 0x20e40f88915049a 0x26d443d41f1918a) (w 0x17c039886303e2 0x342445281a7029a 0x1dfc3bd86eb199e 0x13a445c81151986)))) (q (q (q (w 0xf4452a881101ae 0x22f446783d707aa 0x59444888cb19ee 0x7c62ca8cf081af) (w 0xda41e8cc29077d 0x231441c8954922b 0x295616383c092ab 0x33de2c88c93118d)) (q (w 0x33aa684c5dd0ae5 0xd5433d4ceb918a 0x1a2c31c435586b6 0x232c63180d686b7) (w 0x189e3be86269a17 0x1542686c59b0c71 0x166c4604d0f8396 0x344e345863a9a23))) (q (q (w 0x33c43d4877d1985 0x16a42cd88631182 0xf5c1ea8d130b1e 0x345452b88b89a2b) (w 0x35c68588110d16 0x138206bc8911196 0x344252bc4df00b2 0x10743ad89a119e2)) (q (w 0x22441e983d500e6 0x295a685ccff0b1e 0x342c40884ef095e 0xf545334d0b81ae) (w 0x13a452b4d1787a6 0x342c56a4d19895e 0x346e344863a9a17 0x159268ec13909c9))))))))) (q (q (q (q (q (q (q (q (w 0x175c0fe4d1f8b92 0x107448e8cc29a43 0x349631485809a47 0x69c2eb89b503f9) (w 0x12ec40885630ace 0x331c282801109ea 0x156465685ef0cde 0x1a3434088a5119e)) (q (w 0x18dc45c8007118a 0xc4c06f831315da 0x224406b8d0b161e 0x218c11089428a0b) (w 0x105c20c859700be 0x349e27a88109287 0x250e1e983d51285 0x1d6c48d8cc31a4d))) (q (q (w 0x1a24463848b1286 0xf5c1ea850510f6 0x342c57686371172 0x1416587889101ae) (w 0x2bb4282868b1179 0x13dc68a88108a0b 0x18e268ac8bd1287 0x1bc0a64d278ab6)) (q (w 0x34ae29088bc9a53 0x1dfc3758cc50a9d 0xf5c1ea81151986 0x33140dc8810998b) (w 0x345445e868b1a56 0x30bc33d41b99172 0x342c0dc4c2f8cee 0x9fc4aa41b99122)))) (q (q (q (w 0x6d406280cb06aa 0x20443f988c7014e 0x11ec246848b00be 0x1df420b841d19aa) (w 0x16540f887a91476 0x20421aac3d307aa 0x185a4aaccd519a2 0x17743f988c705de)) (q (w 0x15cc23d848d0916 0xf641e983d5082e 0x20440d389b48c2f 0x33dc30b49b590f6) (w 0x1dec3b087a7199e 0x35c1aa886312aa 0x23044488d0b1172 0x299a06bc1b90a0a))) (q (q (w 0x1d8434488c70b22 0xf5c1ea8cc30ef6 0x16a4205435587a6 0xd561aa88110c2f) (w 0x33c43d48a3b1a2d 0x218c34488c70b26 0x23040dc80d706aa 0x224468588b90a0a)) (q (w 0xe34051819c81af 0xd5620184e48373 0x13ac282c0fb131d 0x18ac52b4955895e) (w 0x35e06b88ca998b 0x131a667c01119d5 0x446744ceb8966 0x124c4628cce99d3))))) (q (q (q (q (w 0x33a64628ce8999f 0x159a678c28d0bb5 0x14842634d0b8ab2 0x34ae237867c9a2b) (w 0x176a696c1b30aa5 0x14542834d2f8516 0x232c3458d2c9a63 0x232c0d98ccc9a5b)) (q (w 0x16344604ccd8a2a 0x268412081f103fe 0x106c3b2875b0e1e 0x1fcc2cb82cb00e2) (w 0x1254237846d118e 0xf546668ce9199e 0x34b423d889107a6 0x7c40ff8aa6999b))) (q (q (w 0x1d6c38789a10482 0xb2c038841b0eca 0x11b446387f30b2e 0xf546748ccf092a) (w 0x34c2553c47b07a6 0x35c66686290c5e 0x22444658d2d154e 0x218c32088ca81af)) (q (w 0x168c31f40d781ae 0x232c34580d6954f 0x1ea451d846481af 0x7c464c88c08f53) (w 0x1c420d875b1342 0x333e4e78748999b 0x165c1e983d51999 0x232c448864110c6)))) (q (q (q (w 0x231c227844b08f6 0x35c24d87f30932 0x35e465868b1a5a 0x22e2320c68b15d9) (w 0x35c44884ed1286 0x7c468840d79196 0x1ea40f847f390c6 0x163c448859b1182)) (q (w 0x33fc06b88bd0916 0xb2430341f18c76 0x250e34681f08f53 0xc5a666c7bf0c09) (w 0x24742324ce986d2 0xf5c24589090b22 0x26842d487f299ff 0x1fce2c784650eb6))) (q (q (w 0x1fcc66a840b1021 0x224406b88bd0916 0x13d43e489b499ab 0x2304431863f0ab2) (w 0x10642c8859700be 0x33543bd8761082e 0x1a04467848b0fe6 0x23141ea8943114a)) (q (w 0x35c45e889107a6 0x1fcc56a41f183e2 0x122c0f888b91122 0x303206bc0d7117a) (w 0x346c46341f181f6 0x35c46385a501ae 0x127404c80cc81af 0x224620684de8fe7)))))) (q (q (q (q (q (w 0x138206bc0d71195 0x33b42b14943896a 0x232a4dac62f0ace 0x4ac6334cd58c7e) (w 0x319c0938afa98cf 0x35c41c84c90c66 0x33542d48b0f01f6 0x49c06b4afb9196)) (q (w 0x20e45a087b299ab 0x159a462c0d7118a 0x166c64c88c5050e 0x23162ac8cd51196) (w 0x19242e486830cc9 0x19fc305856299db 0x258c31686310cf6 0x34462d280d70762))) (q (q (w 0x26844b081ff0aed 0x34444638d170eb6 0x232c27b88bd19ee 0x2bec66a88c51182) (w 0x13de06b83d907aa 0x24ca462c6810c79 0x87c19f49338d0a 0x3356080832295f7)) (q (w 0x56267bc3ef0fa5 0x232c27a81ad01f6 0x13dc06b883919ee 0x2a3e2cf8a8e89ef) (w 0x85267bc1a102b9 0x7cc4fe4d118dfe 0x34b626185669a2f 0xcc2698c369077d)))) (q (q (q (w 0xeac5be4d339256 0x9bc5198a6f16fb 0x277269ac2e905ba 0x3124198838f01a2) (w 0xb4c4b949dd865a 0x111c27e842692e7 0x34e62f2858a9a6f 0x7f269dc4f10c71)) (q (w 0x158c1418037806e 0x25e433286290aca 0x8424bcc6950b92 0x34f62b985770536) (w 0xc8a3f1c5590fc5 0x164463e4d3f820e 0x1a4c0df88be98fb 0x9bc1bb8bf6917f))) (q (q (w 0x4400a879c97ef 0x1ae26a0c81d0016 0x2aca35cc4b301ea 0x24ac1974d439682) (w 0x351648d8921022a 0xa2c6a3c34d04dd 0x309a6a4c6690cca 0x34da613c8f90016)) (q (w 0xc6432e80210d6e 0x91a6a5c3170cbe 0xc626a6c033004e 0x4944c647cd8f9a) (w 0x353e2eb8568931b 0x79a3f1c59d0fc5 0x1acc37b8119173a 0x19826a8c7190e2a))))) (q (q (q (q (w 0x11dc2fb4d5384f2 0x354c18b4d558562 0x354e492899506da 0xb242bb87a3170d) (w 0x1694422885107ee 0x75c0e9858f0b36 0x13bc41e863b0f47 0x7440ea8ce89aaf)) (q (w 0x31ec5868c3099d3 0x24d62778129126a 0x2092618ca3d0841 0xb3416487e70106) (w 0x356607189f68fcf 0x1d0a6adc5a91049 0x1fa603d80810fd2 0x8ea6acc4f51ab1))) (q (q (w 0x20439a88250e16 0x47c41687430662 0x7440ea81d3024e 0x3576025805f0216) (w 0x35743f3868910a1 0x340a3f3c68d1062 0x38c6ac87e709ea 0x345e68b88248fcf)) (q (w 0x2a2419080d50e85 0xea60fb83a89513 0x35409b81030e85 0x2fce5f981489ab3) (w 0x21126aec68b15bd 0xd4c5064d5f8b36 0x8943a1826f01ba 0x2d6419d81fb0ab2)))) (q (q (q (w 0xefc2ca838d108a 0x1ba4385874d047e 0x74c039814d0dce 0x2a340e8884b039e) (w 0xd7c6ae8841034e 0x35644fe83070642 0x1d0e6ac8d170216 0x20c268bc48b13a5)) (q (w 0x15c544874306f6 0x212c0e789c7060e 0x1d0e3a18831060e 0x2d1c42581cf14dd) (w 0x73c1d449c78e86 0xc1c4e3831f1096 0x73e3a18913168e 0x75c0e983f70aed))) (q (q (w 0x26841d4cd5f063f 0x73c5b888048e87 0x271e27a8b28839f 0x2a260e881d31781) (w 0x2be20e7c1cf10a9 0xc7c4224af9844a 0x2d1e1648b869653 0xcc26acc6330645)) (q (w 0x16a431d4d5f822a 0x28de51b84d49ac3 0xcc439a870b1781 0x7440ea81d3022a) (w 0x18ec2c78d61104a 0xf3a5e0c1cf105a 0x358e15a837d036e 0xb24428859f1651))))))) (q (q (q (q (q (q (w 0x1e9c5c38d631062 0x358441287350e16 0x2f04402863b0b1e 0x355e6ab863c9653) (w 0x355c418837d19f5 0x20945948cc1071a 0x20140e7882d1ac2 0xe34559437d9782)) (q (w 0x26842ba8cc10bba 0x166c38288451242 0x314c40280731772 0x73c41681d703a6) (w 0x18ec2c78d61104a 0x2aca0ebc37d107a 0x268418f437d8bca 0x75e0eb88549653))) (q (q (w 0x20925dcc68110a9 0x2d1c4124bc19512 0x75e5dc81d699f7 0xb245c389e50c0d) (w 0x122c3034bb98916 0x324c5dc88509aaf 0x35962d4863e9ac7 0x16a456a4d6789de)) (q (w 0x358e6b188251ad3 0x358c6b5c58f15a9 0x19fc31584e49ac7 0x18dc31584e09adb) (w 0xe34085867d0cfe 0x1c144908cc10662 0x35a441282c9170e 0x74c6b185dd15aa)))) (q (q (q (w 0x35ac0e7882d03aa 0x330464988509983 0x358e2768c5a9983 0x33066b18cc11081) (w 0x3304418868d14c5 0x318c6af88049983 0x73c41681d503a6 0xea26b4ccc1107a)) (q (w 0x1cd43d38d130b1e 0x35a6660883d1ad2 0x163c39a87a70751 0x42c27a89409adf) (w 0x74c1988115100a 0x20f40e7882d03aa 0x1d0c3824d719982 0x35c402f823f0e87))) (q (q (w 0x20f40e881d31ade 0x20c26b7c58f1982 0x330441e8d6f0f46 0x74c6af47a39ab6) (w 0x2cd43e44d5b83aa 0x534071805f0c76 0x69c39b86e91996 0x1e8c0eb884b1ab6)) (q (w 0x4546b4884103e6 0x73c4168cc1107a 0x73c6838830839f 0x357e3d1840b100a) (w 0x1e8c6838bb91061 0x35a44208d5f104a 0x2d1c59487049773 0x20943d18d071062))))) (q (q (q (q (w 0x2ca6660883d1abe 0x17745948cad1089 0x2ca66b488411772 0x1f2440281530fd1) (w 0x18ec0e785590c7e 0x165c2c88825108a 0x20c459481d71096 0x18ea0a9c7a31a0e)) (q (w 0x1e8c68d41cf8d3e 0x54e42a815310a2 0x75e080837b19c1 0x2c023d1c48d0a89) (w 0x31fc5b98a130736 0x1fa62398a208f93 0x341442a484b8b0e 0x20a44ca8ce91062))) (q (q (w 0x6c44c44b0182a6 0x74418b868d06be 0x7540a98829132a 0x54c67488289313) (w 0x2ca44c488309653 0x341a4c4c855132a 0x2a244128b478b52 0xcc439a870b10aa)) (q (w 0x74e0ea81d3022a 0x21545b9c58f1a0d 0x20c44c4882d03a6 0x265458088051652) (w 0x20b64ca8b2883a7 0x102a4c4c70b1511 0x21540e987a50752 0x2c062cf8d1a8753)))) (q (q (q (w 0x74c3d2831f108a 0x1d042134bb990aa 0x249c28583950a66 0x69c4cd83bf0a86) (w 0x1d0641883691ab6 0x13c4420848b0d1a 0x96c12a863f0c76 0x54c4148849106a)) (q (w 0x20143c887310e8e 0x21545dc88510752 0x168c5e04bb983a6 0x20145dc831f108a) (w 0x74c3d287070752 0x163c68d431f90aa 0x1d021d4c855063e 0xea4428848b16e6))) (q (q (w 0x95431f84f11082 0x20a4424883504b6 0x1e44398874702a6 0xc7c2c7885503a6) (w 0x74c205880483a7 0x74e42a831f0b1e 0xc5a12ac5e50b01 0x14b4334425b8e5a)) (q (w 0x130464c431f86be 0x1d0631584ca8753 0x20d60e9899d10b1 0x25bc38348458b52) (w 0x211441282c9170e 0x18f442888310fce 0x75427a8c7718ea 0x21640a9882903a2)))))) (q (q (q (q (q (w 0x74e41a858f03a6 0x211441287431511 0x74c40288350b1e 0x1d0e1868b1a83a7) (w 0x9520e9c1d310a9 0x38c4c742558b3e 0x1a242d28a2e8fcf 0x2a2241ac1d3107a)) (q (w 0x211624580731862 0x131c1f185211082 0x20d442880e30992 0x74c41e84e9095e) (w 0x28bc18d88498b1e 0x74c41e81d103aa 0x21124b7c1531052 0x38c26483e30b2e))) (q (q (w 0x25bc35088410636 0x20d442881d103aa 0x74c41e84e9095e 0xc7a0eac1531052) (w 0x28bc424831d0c92 0x21640e9883d03a2 0x1a040a988291652 0x7544188b2910b2)) (q (w 0x54c4c4872882a7 0x54e41a88510b2e 0x16a40e98ad51079 0x14120a9c153104a) (w 0x74c41e84e9095e 0x33ea0e8c153100a 0x214441687070b52 0x74442c858f106a)))) (q (q (q (w 0x20c43468c5283a3 0x20140e9883d03a2 0x54c402840b02a6 0x746297866482a7) (w 0x21520e9c5d10cd9 0x13dc408415382a6 0xc7e1ec876683ab 0x155a27bc3d90e75)) (q (w 0x116c67843d987b2 0x155e2578cfc8a0b 0xdf21c0c6870701 0x1a3c432437d8d06) (w 0x1d9e2d78d368e77 0x1f22402c1011125 0xb144a547c98d22 0x224003808a9023))) (q (q (w 0x129c21484a48113 0x12962d289788117 0x2762253c1a71829 0x1a144eb482580e6) (w 0x20b63478cdc9053 0x20c6490891b1a65 0x20d6256810f09ad 0x16a4124483d87ee)) (q (w 0x15ce1fb85729083 0x842422c1150295 0x43c26a4211807e 0x1c4c3c485349093) (w 0x21561fb84d690a3 0x216608b83030661 0x31ca432c29b0bc5 0x17c42c5489381fa))))) (q (q (q (q (w 0x25be33786349297 0x1e7a4bcc5f10cfd 0x2b9a4c4c125023e 0x2a262c689d98b72) (w 0x1542573c68113ad 0x181a594c4990a4a 0x19ea149c2930536 0xdac32f4b73874a)) (q (w 0x2ee60d18c46970f 0xef256bc3b315ad 0xa246a34bc19852 0x25d40c08183055a) (w 0x1a145da42ad8332 0x30a62ea8664982b 0x1f3a618c62f0995 0x54c58c47cf82a6))) (q (q (w 0x1a9e0a986a69633 0x1ada355c1530d55 0x54c52346b782a6 0x1ace0a986b2948f) (w 0x1c6a38cc1530e31 0x54c38a471b82a6 0x1ac60a986b08e2b 0x97a368c1530da1)) (q (w 0x54c41b425f82a6 0x4760a9811c906f 0xada4bdc15312f5 0x54c00242b782a6) (w 0x2f2e0a98bca800b 0x2de21c9c1530725 0x54c6264b7982a6 0x31360a98cae988f)))) (q (q (q (w 0x1f324eec15313b9 0x54c6a547cd82a6 0x54e0a98d5098a7 0x13ae41084eb11b9) (w 0x13ac27484f51029 0x31ce27a881e89d7 0x31d607680f71199 0x31fe35987010425)) (q (w 0xc5a38bc7170f09 0x1acc38c478592da 0x32be1fd857692db 0x3306143827b0c29) (w 0x33760f386b30df1 0x1e7a670cae71145 0x239400a800b0022 0x33c635b842699d3))) (q (q (w 0xefc1e1838f056d 0x2d6e5ad881e99f7 0x33f6146828b0311 0x143a52cc1db14b1) (w 0x3372699c7110f02 0x337618b83190042 0x46a69bc3f309a5 0x97c39f411b8d56)) (q (w 0x14cc2988a6a84bf 0x351e07e8a6c8e7f 0x132a6a5cb410cfd 0x18c41ae4d518212) (w 0x7fc5854d5b8c52 0xbec08a832e9617 0x35a60ff858c9abf 0x90a6b7c36512f5)))))))) (q (q (q (q (q (q (q (w 0x13c5104d71947a 0x35d62cc85869ae7 0x16126bbc59d0ac9 0x16ec2dc858700b6) (w 0x34762038d1c9af3 0x281a6bdca210b19 0x7845774d7d840e 0x3464257889095df)) (q (w 0x36062e1897a9aff 0x19e26c1c6230ae5 0x32a419e4d858d1a 0x25744844ca98676) (w 0x362607d81549b0f 0x16e41d28d8511f9 0xfdc20b4d8b8b7a 0x2b541f188d91b1b))) (q (q (w 0x16ec2db85a90ac6 0x20c608a88309b1f 0x330a598c0731661 0x158a6c8c3310c4a) (w 0x16dc1338565006e 0x12b43b440378b76 0x365608b84d49b27 0x365e02c80551445)) (q (w 0x14e02b80531445 0x184257ec05715f9 0x3234472869d093e 0x23f42dd85b70b72) (w 0x362c13382f305e2 0x14842a842f184da 0xbcc2cc82f08c23 0xbc66c5826d04ce)))) (q (q (q (w 0x16dc505469d8b3a 0x323447e4a0b8b76 0x16ec2dc88e50d3a 0x366608183dc8d3b) (w 0x161458784ed1441 0x16e447e85a31af2 0x1a7417885bb086a 0x1a761c8897a85e3)) (q (w 0x24041b48a0b110d 0x35e66c588b1133a 0x273c24585911b1d 0x69c6bc83c30e92) (w 0x23bc15a840b103a 0x1a2447c88b105e2 0xbc647e8d8b0c76 0xbc4472868b0ced))) (q (q (w 0xbc647e85b90b7a 0x35e60c2802d0305 0x2fae0d3807317d5 0x2bda448ca571121) (w 0x46458b4af787ee 0x1a2433b4d9b87fe 0x99c17882f311fa 0x362c13685b90b7a)) (q (w 0x36760d383c085e3 0x23f42d485a505e5 0xbc46c5826d04ce 0xbc6039824284cf) (w 0xbce48d89a115ed 0x25ea57bc71b0f6d 0xc541e14d8b8bc2 0x16ec2db85649b3f))))) (q (q (q (q (w 0x26a64d48d5e9b43 0x16e42de83a51b09 0x368e48d88549b0b 0xfdc0398d71178d) (w 0x207456a88d90916 0x341c45882c90816 0x368443781e10b26 0x16e42c088ef1416)) (q (w 0x239434488f90b76 0x96a505c63b0d16 0x78431a876505f2 0xdc6d084bb1b1e) (w 0xda424585910ac6 0x16dc2de8a0b110e 0x26744808d071162 0x16ec2dc858111de))) (q (q (w 0x1a2447c868b11ca 0x1c0201bc63f0c76 0xc7212dcd3d0d66 0x14240f845b783c2) (w 0xdc2d288f883e3 0x221e07d84c88b77 0x21be01b85a910dd 0x1efc5e385711aad)) (q (w 0xf043a4874b139e 0x23bc33f838d17d6 0x163c2dc85bd0b36 0x16ec24582c9006e) (w 0x361445881a710de 0x3ec4e484cc91f3 0x14240f888d907ee 0x1d344e789670a8a)))) (q (q (q (w 0xf0401b858f0e92 0xb9c33f8637071a 0x21bc16485b90b7a 0x16ec2458d851162) (w 0x166c47788f9103a 0x2bf411741f1806e 0x49c33c89610c6e 0x9b42dc85bd0762)) (q (w 0x9b64378235006e 0x32c31b819302b9 0x290402f82e70cfe 0x128413385b90b7a) (w 0x14e42dd85f9085e 0x24d446c83f7086a 0x81c42781a90ffa 0x3614458826d113a))) (q (q (w 0x23e440e81f10342 0xdc2cd88ef10de 0x7c65fa83c2806f 0xdc472868b05cd) (w 0xf0c4de8242806f 0x9b602a840c84cf 0x33c2173c0e5188d 0xbf418b442f81ca)) (q (w 0x16e60118bca886b 0x1eb22ddc3f1178d 0x4c436145bd8d62 0x151233cc4b3061e) (w 0x1b0e24184210886 0x10823d6c5210995 0x81452347fd80e6 0xb241de481d8e2a)))))) (q (q (q (q (q (w 0x150c2858b7a909f 0x44c35b486f8a82 0xd9432e489d821e 0xb141de48b18c8e) (w 0x9dc2ff48d986d6 0x34c2477c60711cb 0xfe452348f9834e 0x10401f8d909203)) (q (w 0x1b4437e4041822a 0x26f609d8a38926b 0x133249ac9350425 0x4144d849c98056) (w 0x263603b898c9417 0xbca51cc61b0ae9 0x14342444afd840e 0x2fd614f86068913))) (q (q (w 0x1c526b8c119148d 0x83c6cd4d85871e 0x281c11b83169b1f 0x1d3c39c872d077a) (w 0x29560d48a549b37 0x181a01bc03711f9 0x90a235c46b08c6 0x94c10a406d80da)) (q (w 0x23f62ff88f684a7 0x6526d0c2c90481 0xb34304419582ce 0x16d462788ae9b4b) (w 0x1acc1824da78b5e 0x2f841bf8b6c860b 0x17c41d98ab286ff 0x3446688871497c3)))) (q (q (q (w 0x9ba6d4c2290b11 0xcfc1cb839d03b6 0x90a6d5c037067a 0x20b26d6c01b0042) (w 0x16cc3e3482d8392 0xd9c18e45b38b6a 0x75408d4daf83c6 0x36c6053805c8237)) (q (w 0xae4120829b0c05 0x16642f28b608537 0xb0415c87148c07 0x10d61b284349b67) (w 0x85208dc0d10235 0xfcc1fb84270e06 0x36d630f865a842b 0x36de0ce84770cfd))) (q (q (w 0x2dec21384450c11 0x2e7e1d08b9e9b73 0x36ee0ee81db0675 0x35d26dec11709ad) (w 0x19ea6bac5590bca 0x81c2bc4dbf8742 0x20a62f888289b83 0x1b7a6e1c5990ac5)) (q (w 0xb2430446df822e 0x370e2ac8dc29b8b 0x9ba1cdc0370735 0xdc4fa426f806e) (w 0x1ece01b87b293eb 0x29121d3c037074d 0xdc1bb4a45806e 0x29be01b8a6e86ef))))) (q (q (q (q (w 0x284a4f0c03713c1 0xdc1b84a13806e 0x2c0e01b8b0286e3 0x264a583c037160d) (w 0xdc5a04993806e 0xdce01b83729683 0x2d425bbc03716ed 0xdc3fa4b51806e)) (q (w 0x2e01b800a8feb 0x262a468c03711a1 0xdc5ae498b806e 0x4601b801096bb) (w 0x302a00ac0370029 0xdc61f4c0b806e 0xb6e01b82da987f 0x1f2261ac0371869))) (q (q (w 0xdc50447c9806e 0x32d601b8cb49413 0x350a6a4c0371a91 0xdc4b94d43806e) (w 0x34d601b8d3492e7 0xab25fbc03717ed 0xdc6a542ad806e 0xde01b8a589a97)) (q (w 0x21e23e3c3010f8d 0x47c3b84a599722 0x1f1e32387c69b8f 0xd026e4c00b0f41) (w 0xe4438c4dcb826e 0x2c00a878c9b9b 0x374600a87709b9f 0x2c00a80110f31)))) (q (q (q (w 0x375631486769ba7 0x372236bc1b10dad 0xe6a6e4c0150022 0x375e1e483cf05be) (w 0xec44b1862d0cf5 0x109429a4dd9824e 0x543b644258846 0xecc66b4ddb8016)) (q (w 0x37761d9826e99af 0xe2075c0eb1a79 0xda43304d3d8122 0x378630f83169bbf) (w 0x3742685c59d1a15 0x1c626e8c00b0022 0x197a1b0c36106ce 0x7641914de19bc2))) (q (q (w 0x35540ce4de383ba 0x33661d98cd89bcb 0x19f2635cc6b16ed 0xecc4bc4de78766) (w 0x37a62ee867c92f3 0x254266cccd916ed 0x7cc5294deb86ee 0x342e0f98d0a9bdb)) (q (w 0x6441bb82d50185 0x64604881810312 0x37aa6f7c0ad0185 0x1840a64df18d0a) (w 0x3b407b879e80c3 0x37d60b3826e9be7 0xddc0c48183012e 0x288e6aa8a229bef))))))) (q (q (q (q (q (q (w 0x19da6fcc6f303cd 0xa0c3364dfb88e6 0xab60b282ac9bfb 0x37fe07881030f39) (w 0x37c2700c3890cd5 0xe4450348299052 0x376a6f8c5e310ca 0x446e74ddb8022)) (q (w 0xe5e1cb826e9b9f 0x9ba701c5e10c0d 0x84a58fc377163e 0x216436f8e058532) (w 0x382610e8dca9c0f 0xe5a156c11f0559 0x4dc3cf4397873a 0x4c1564e0b8262))) (q (q (w 0x15462498550855b 0x38365a08a4d04dd 0xf2a707c43f082d 0x4c44664e1185b6) (w 0x212c2c44e13826e 0x215270ac5a31097 0x141401c495d92ba 0x1f645a84e178ad6)) (q (w 0x2d463408d608fb3 0x254270ccd550335 0x1a045da4e1b8d02 0x35ce6b9824e9c3b) (w 0x233270fc5a30c75 0x388e08f8e21824a 0x1f422f4c5e90b0d 0x126c3e84e258a2a)))) (q (q (q (w 0x28cc5be4e27892a 0x6a43d14b7d84de 0x32c66588cc28f47 0x1e325d1c0791745) (w 0x17c42c04e29823e 0x363c35b4e2b8b46 0x38be48584271c5b 0x38c62b284550bb5)) (q (w 0x29bc1934e338ace 0x1d3c3e24e3581f2 0xc240f5826e9c6f 0x29bc71cc321064e) (w 0x2e8e1708ba29c77 0x38be48d89a11c5d 0x1ab271ec0410299 0x1206299848107fa))) (q (q (w 0x360271fc68d1159 0x47c3d04d818b82 0x1bc4e78b329c83 0x38dc1e04e438f7a) (w 0x391e1ba83249c8b 0x1bc1668a9b0299 0x39262fa867e9537 0x392e3198a7d0fa2)) (q (w 0x107a5fccbf90299 0x1945b14e4d8ec2 0x2a6e0d18a9a9c9f 0x1f42604cc0916ed) (w 0x14947124e518bde 0x394e184826e9c4b 0x1ce43d38d83065d 0x177442a877f0ef6))))) (q (q (q (q (w 0x360e6808ae7071a 0x371a72ac0650295 0x22742134dc7824a 0x39660d188009caf) (w 0x396e0ce8d550cfd 0x27fe0f789ff0495 0x3852495c92b0631 0x397e2ac8e5d843e)) (q (w 0x397a730ccfd0bb5 0x38a272fc7e300b2 0x19cc4944e29824a 0x168c10f8afb0682) (w 0x934150823295f7 0x4dc3b8423384a2 0xa641c94e638262 0x399e6af83311ccb))) (q (q (w 0x24222dec5bd0b8d 0x17fa540c48b1502 0xeac5264c9b9936 0x1bc16681f0949b) (w 0x193c5b941f18346 0x154c2268d2b0fa2 0x154e1d281bf0a9e 0x60272ec1371cb9)) (q (w 0x5a40c042898512 0x39961b68e649cd3 0x1cfa735cb011131 0xff46784e6d8dfe) (w 0xb341e04e6f87fe 0x1b041de4e718352 0x39d605780ca9ce7 0x39c273bc75f0bfd)))) (q (q (q (w 0x39e624881a912d6 0x39ee1c7839112d9 0x275a6e6c38f1b99 0x192461449d78bde) (w 0x39f660a88e89853 0x323e3348c8f06ed 0x31aa73fc7b90bfd 0x31ae403864906ee)) (q (w 0x262a0dfc1bf1bad 0x262e52283c90546 0x2cca6ebcaed11c1 0xe041cd4b3380e2) (w 0x3a0e0388a5a9d03 0x355a3f4c7e91855 0x7fc5714e858f7e 0xaac1a04e8787e2))) (q (q (w 0x2e3e34c8b8e9d13 0x9ba745c5911159 0x1cbc1974e8d8162 0xdcc2f88c709d1f) (w 0x17c42c34c719d02 0x3a461cf8dba9d03 0x23ca749ca830639 0xdc7404e958b22)) (q (w 0x1744137403784de 0x3a5e1d5826e9d03 0x3a662e8827d0c25 0x9ba74dc2dd15b9) (w 0x17b46a14e9d8e86 0x377274fc3770712 0x2d040ce4ddd8756 0x32462cc8c909d43)))))) (q (q (q (q (q (w 0x572751cb410f65 0x2d0474e4ea5824e 0x74274ec66b0baa 0xe3468041d18ba6) (w 0x532754cd9d1d4f 0x166c4ce4eab80c6 0x69c0398c229d5b 0x3ac65f083769d5f)) (q (w 0x19a2549c1a71525 0xbf44bd4eb19d62 0x3ad62df8dc49d67 0x2a862ea8dfd1541) (w 0xd820b1c50302c5 0x28f44df4503857a 0x37aa51ec01b1b5a 0x17c457c4dfd8a4e))) (q (q (w 0x362e2ef8d8a9d6f 0xec40938de5158d 0x3ae604c845c9bcb 0x6a44b5c96b0785) (w 0x3af60f183169d77 0x233254ac0f71529 0x17745634ebf80ee 0x2c41588d7a9d83)) (q (w 0xc1c6a342b1816a 0x35ee0938e289a8f 0x35fa5b9c69316e5 0x29bc5be4d7f89d2) (w 0x38a66f18e3a96fb 0x38e2599c5971665 0x1a0c74f4e399836 0xe9e6f183a69c77)))) (q (q (q (w 0x39ba6c0c5af1b01 0x1a4c2a94de387aa 0x362e2d88d8a8aa7 0xdfa158c2a90561) (w 0xc703437f874a 0x8561fc82149c0f 0x36e2725c62d1c95 0x240c843d387a6)) (q (w 0xc9c2968c8a8323 0x2b7a645c387020e 0x6bc5d14adf8d2e 0x3b607682ac9747) (w 0x852156c69106fd 0xecc725421587aa 0x36e61bb8e9c86ff 0x6421e9cb8507a5))) (q (q (w 0x1cc4224191835e 0x2e160e0815e908b 0x23c2725c46d0b09 0x3a02737c5970b2a) (w 0xddc334866d0c9a 0x68c037814e8c9b 0x220c54788888cdb 0x3a062fa87d0951f)) (q (w 0x112274ec62d0685 0x335c326408f811e 0x2d0459f8e0c8893 0x2cfe60385768c9b) (w 0x8f2603c50919d9 0x27cc3704e9f8b26 0x2bde57b85e293e7 0xc6a761c1690331))))) (q (q (q (q (w 0x188c5524ec583ca 0x2df2658c1151962 0x39c26f3c8571bce 0x39c60d484910eea) (w 0x1f62724c3b31c91 0x215c1838d47151a 0x3b1e03e81568fb3 0x15642cd85ef0b01)) (q (w 0x246c5558e3c9d93 0x1d143a48e3d9242 0x1a5634a8b109d97 0x2c4616282bd0e35) (w 0x2d042e88e990ccd 0x1924341837d0bca 0x3a66318833c8ba3 0x76c0ef85e50b0d))) (q (q (w 0x39060928e409d9b 0x1af23aac7551b99 0xe8c0a446bd8966 0x34ee34b8d3a8747) (w 0x3b3e32486811d61 0x1a542e483a90949 0x227c53d8bb48753 0x3a1c39344a58caa)) (q (w 0x129416481a71526 0xfc460143a98752 0x34ec70e88968d2b 0x28321d4c59b0752) (w 0x16642e84c038962 0x13f410a45d190ae 0x266c3618eaf0526 0x165c549848b0e4e)))) (q (q (q (w 0x1e6c2e889030592 0x1b9c37587610f7e 0x23ec0d38073029e 0xea44508e7d1142) (w 0x145c2948dda8753 0x9bc6018dda8ba3 0x17443328aa10ba6 0x192475b8ec90d02)) (q (w 0x21cc413885f0b36 0x31aa1d4c5590752 0x20342cd8eb70d02 0x5221d4c3a91042) (w 0x253457645d19222 0x2512361c3a90caa 0x122c611491198e2 0xcc266494580e6))) (q (q (w 0x22d2550c3ef1462 0x1b0c45083a9173e 0xcde03983368753 0xcfa361c5ef0cfd) (w 0x9ba5cfc1dd03b6 0x140c1e04c03844a 0x2e7c7514503877e 0x2440828188973f)) (q (w 0x31ae057819c9847 0x31c62678e5f15f5 0x176433f8a7d1ca1 0x215c4bc8db88bb3) (w 0x14b44a88c710c92 0xa8c13749518752 0x198c2ac8d768547 0xd7c18e81e1176a)))))))))) (q (q (q (q (q (q (w 0x256a331c3a912a2 0x2bec0858149034e 0x9bc2ec8e0092a3 0xcfc4bc8633061a) (w 0x42c29686490762 0x215c45a81a70292 0x1cac3748bb512a2 0xea410f86550cc6)) (q (w 0x198e2d1899c8bb3 0x17661d485d911d2 0xea42ec86631115 0x145c2948dce8bb3) (w 0x338459085ef1a92 0x2f84324882f0caa 0x17662ec88a10d02 0x1bc2478e4d0dcd))) (q (q (w 0x168c69d49518cda 0xea42ec8c151142 0x267634c8e1e8bb3 0x13240158bcd048d) (w 0xc344b98d4d09f2 0xcec0988e130c66 0x87c4c2839f16ce 0x25ce4ce84cf10ae)) (q (w 0x267442b851f1221 0x2674450491192e6 0x17661d485d91222 0x28c20c8c07f0321) (w 0xc62488c55903ea 0x198c410497385fa 0x1e821d4c3a90bb2 0x3cc56d45d981e6)))) (q (q (q (w 0x20a642b88288cc7 0x149e293859d1a76 0x23a4421852d1d9d 0x9224c2c1151996) (w 0x16de15a83b70b6e 0x16dc1e188c30c09 0x122c33f85dd0b3a 0x69c324837d1206)) (q (w 0x1efc371899511d2 0xe34374874d0dce 0x248419881ff1abe 0x45429389850dc2) (w 0x10622dbc3a905f6 0x84c2a283f90886 0x1c544bd86ff0906 0xf0a461c5310a66))) (q (q (w 0x2b6e1b3831d04e6 0x402088c3106d 0x35c38a86ff0426 0x357a109c1150652) (w 0x1b8449085b71d4e 0x149e1d48527130a 0x20cc2dbc52d1d61 0x1954293895b0c92)) (q (w 0xacc6fa819a8a4f 0x2e4429348c388de 0xc0413a82128a4f 0x69c197833317e6) (w 0x1e6c37387611236 0x1b844908bb70dd6 0x2c82109c1151996 0x1a047548213071a))))) (q (q (q (q (w 0x220466586e90e9a 0x168c4ce8d3b10f2 0x8d4293888b110a 0x84e1d481150ada) (w 0x1082293c51f1051 0x122c234853107a6 0x1cc54989450b2e 0x1c6c48182c9034e)) (q (w 0xe341c7839106fa 0x1d843df8daf1abe 0x1b8437389951242 0x149c4748ccb0dc6) (w 0x45447d8873116a 0xdf610983a91d5a 0xdf2414c4f11a19 0x1d34754437d9722))) (q (q (w 0xb244408ccb0dd2 0x15b443c8a8f15be 0xdf442e888b022a 0x2962109c3a90426) (w 0x84e1be8213076a 0x381a1bec7b71be1 0xea638a86b30dfe 0x20a23dbc2131041)) (q (w 0x201c2db48298d2e 0x84c3db86810c92 0x1ede16382428427 0x10e4008801507b5) (w 0x134a4c2c3ef07d2 0xd021eac3d507ae 0xfe448b43d780b2 0x44c755499d80ca)))) (q (q (q (w 0x2676089899c94b3 0x14b432584b11401 0x54e0f181528c97 0x28062d18afb0c75) (w 0x1d34547cd9f0485 0x53437386e90e16 0xf8c3e04adf8592 0x30560d18d2895f7)) (q (w 0x54a638c5970ff9 0x54e19480d705f6 0x16da293c52711d1 0x5ac00a45b78c92) (w 0x265e71d899682d7 0xec419e8a0b1c25 0x133c27c898f0c66 0x149c29680e30a72))) (q (q (w 0xecc1594ce18426 0x17c410d82d5015a 0x261269dc1af1bee 0x2a6c1c6867f0bde) (w 0x1cc2cb8ade9a93 0x2b7c69d887295bf 0x4540d38d491002 0x215c48188a1116a)) (q (w 0x263c26684b119c2 0x14e407184cf09f2 0x149c5c8852d0c92 0x1a0c2db45278426) (w 0x2a3a293c52710ae 0x150a4c7c74f0e1e 0x1d943cd8a5d09a2 0x69c1648adf131e)))))) (q (q (q (q (q (w 0x2a3e2cb80730916 0x16da4c5c1b11315 0x17bc5734adf9086 0x3854547882699c3) (w 0x76c0ef883310a6 0x133c5c885b7001e 0x20a6414868115be 0x20a42cf8ecd0b6d)) (q (w 0x84e29382130d02 0x222a293c5291b91 0x20ac6f545298426 0x16dc28b85268b6f) (w 0x14a43408ce117c2 0x3a228bc8210426 0x149e0ea86a70da6 0x37da294c4ad1b29))) (q (q (w 0x12b426a45b7835e 0x28f208dc5270236 0x149a369c5970046 0xb244b540d181a2) (w 0x3ab428b48298916 0xb2416687ea8a2f 0x28f605380c492d7 0x388256fc3ef1199)) (q (w 0x2e72077c0ef01fe 0x842934b9d8232 0x338639c8d7c97c3 0x34ee0a48a831991) (w 0x24aa4ccc9990291 0x1b8c37089951236 0x316662c84d89257 0x5225b1cb6309b1)))) (q (q (q (w 0x18cc19d492b9256 0x353603788009a93 0x13326bbc4b10c69 0xec4188455b8ab6) (w 0x3a4c0a743ab8756 0x1ad635a841e9b2b 0x2a941988621167d 0x77c12a8846954b)) (q (w 0x32c43128aa4967f 0x367e2f88cac9963 0x11e26dcc3a519cd 0xc044b6440f881e) (w 0x32c608a8cb092db 0xfdc6584dcf840e 0x10142c64df1840e 0x33c22f9c5f3044e))) (q (q (w 0x215441e8c7d0956 0x287c1c68de89bef 0x257e4af8d5e9c03 0xf7a55acab51089) (w 0x16444354e218872 0x22ca726ce6f10e2 0x16546f84e519d16 0x39f602a819c9cbf)) (q (w 0x335e6738cd71d2d 0x9ba3dbc0710f6d 0x14a42934e8785ba 0x3a4e24687fe9d17) (w 0x20aa74bc2290675 0x4042654c1b9836 0xefc1628dcc9d47 0x1c5c2884ea98786))))) (q (q (q (w 0x1c5e03b81548a23 0x16b2755c0671139 0x7842b4856b0ab2 0x182412183e30b7e) (w 0x2cf61658071167a 0x1072757c6a70ea5 0x24241fb84a91966 0x3ac624184269967)) (q (w 0x291a6b8c1171ae1 0x16c447e4ecf807e 0x7c1f348fd8b5e 0x1cfa768c41f082e) (w 0x36f2769ced10ea2 0x1d436286ab095a 0x363c20b841f003e 0x3aa26c7c1d507ee))) (w 0x79a6dec72106c2 0x12ac2884ed58042 0x39c07286b69daf 0x1db3)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2435204416456364179460),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(26,120960776290437),(27,70126220951326327857029282),(32,103374594950219900188172295),(41,104464813072519),(48,10330320810210796642311),(54,89464347790445215033270289),(68,92369178460297),(69,131956429430928),(71,70620673229270291127007510141151084548),(91,113260906021007),(104,108099036849946628),(105,124824616366432827151122451),(107,1491011),(111,100067639189659),(112,14429888659),(117,7261830578286269596025549368918039),(118,120957017727123),(119,136349710737557),(141,846779399837937728217495420932),(142,25994340335139282386731012),(163,257515709270439689015296950280),(169,421967749017621098016838501415330152333316),(177,155037515333659),(181,1126020866947776659),(200,76472675419209087589687429),(202,855786744276238478),(220,87970997067791),(223,9445746381770938720418),(231,136905372795073),(232,140754468946125),(233,9445872508950931800237),(234,548888),(235,106115020169369),(243,1315075283132653572),(244,1315079681447600132),(248,4169256927621164466193),(254,810742502202318980),(264,10846928735012546469897),(265,76473081297118850762317849),(266,262470492369517728868474404903),(277,819750800968704134),(278,1035927981531660455),(279,1035923583082487942),(280,1035927981128999046),(281,70126183859670450447646854),(290,1121523314164293729),(297,10847144912193042309126),(298,136905372786914),(301,487301631484059930168359232224634370834436),(303,3910993502292410744876),(307,257511175429753319072771342344),(310,126457663250575),(311,102266259734690),(324,8117418667880270217364),(329,13577312602188096593959),(333,7464659628803211030386869069488136),(337,860289795288826018),(342,16174817442),(344,1040455773099253903),(347,14905446628855839596585),(365,1085473625552068770),(371,28317776302989068642130713966038496449290116964356),(376,10920940892388331913241),(377,15237479035876493942822),(386,163425616602537183589726994436),(392,837769598330101906),(399,27112816739),(410,215426352397781691466688806934),(411,1589793210597842964),(421,124826092160020613624643610),(426,968389382498336903),(428,118210654806169),(429,136904768757976),(432,14905446628856040955950),(440,106115557081250),(441,1139516821281816738),(443,139100905914530),(444,106115020243117),(446,1010252767903527032489553354805),(447,1117013667558613167),(448,16980123821),(457,3910998008641286946860),(459,869299743725289634),(461,106115691282594),(465,28412966809682178847457300),(467,100617461874836),(468,36997716954740925359774937684648262051865944965124),(469,105015441514642),(488,19647332235249081641074710),(489,8276134276314787336632057165553712),(490,188022797295683),(491,896320791733649543),(492,26106183779),(493,887298196832829572),(494,896305396087570564),(495,950348591616016516),(496,124804368744580),(499,178125984538628),(516,126458200178887),(517,16712007833),(518,126457663250566),(519,71939572733229025648033926),(530,192420978090061),(531,15053020595190753755202),(533,923326993851793540),(535,17614096554156082120614521895129235460),(536,932334193106534532),(538,1387177408666705956),(539,986377388634980484),(540,119860593524899),(548,1153060609002799266),(553,118761350340756),(560,886471457437845056170932953120),(562,180326886932547),(565,13577312602189103489072),(576,34155954870289456265691158),(579,12987016787981905797152),(580,12987070831176427241489),(594,1139547611029438518),(595,18777455051249496808386898365258080264),(604,123708011364494),(629,14563328024),(635,26643054691),(641,1000352269977598010409617891360),(642,138554573168781),(648,37480611536681379444654146),(651,1139537711398584407),(659,108097937136992260),(660,1540282755446136851),(667,32040039506532928642973762),(680,9445818456959310487712),(681,136354543108289),(683,16711868566),(685,1067481219557163156),(697,13208364209916567371863),(702,131407277514886),(704,1121527164670107874),(729,227056332455986),(731,9335043388883439091857),(732,2545947948336170573830),(733,12101960385859286278169),(734,33853944816841031409844268),(739,1639371844329504812),(743,9445872508950931939516),(744,1589788262325731348),(748,810729855536627764),(749,1135039063399170220),(753,1648378493358686254),(756,8892375605650314879142),(761,1040455772629491847),(763,1080995317645164718),(769,16175128774),(776,140752589553824),(779,16711491737),(787,1544801748974714930),(800,16711999713),(805,2072795),(806,6752283039184784113809),(809,1017933926738911415),(817,120958896832659),(822,1261043631469527057),(824,137454121574547),(828,1499283),(842,1477290092405784584),(846,17614096554156082120668585983862038572),(851,1751936540138848260),(852,104464343285907),(853,1769950938648330244),(854,29319919505397767626555414),(855,7674638263316085088398),(856,1751958533056086060),(857,1823994134176776196),(858,31435023104301719850500104),(859,1842008532686258180),(860,99516138307731),(861,93095405623582556569378866),(862,97866602414227),(863,15385147558008749203476),(864,11843318661460032880688),(865,137454457315518),(867,3318029),(868,3318031),(870,3481873),(871,3547409),(872,1769972931565568044),(873,4169401036213244305413),(874,3252501),(875,10805051408),(876,3318037),(877,3350805),(878,2629943),(879,1396163717401862163),(882,529895767505909956535632642182),(884,3514649),(885,3547417),(887,3318043),(890,3219749),(891,3252517),(893,3350821),(895,3252519),(897,3350823),(900,3449129),(901,3481897),(903,3547433),(904,14352044320389790793794),(905,14499618272979467206722),(906,1783483730447679532),(907,5903647236803349586055),(908,1819512527466643500),(909,1842030525603495980),(912,14942340130748496445506),(914,1949883),(915,34153925476212827893211156),(918,3547445),(919,2548009),(921,3449143),(924,3547447),(925,1085491220020134095),(927,119687567288493311217205314),(928,138003474841748),(929,1126004373065261239),(935,3547457),(936,3252549),(938,11990861065210066034732),(939,3318111),(943,3023177),(944,3481929),(945,10920940892388331929625),(947,15053034108739421585474),(948,1878068121400131634),(949,594278926303732231058777817224),(950,756685010740740136),(951,864771401797632064),(952,1134987379439861884),(953,1080944183911415920),(954,1445708812874547232),(956,3449175),(958,3514711),(962,1445688469291941924),(965,963850593599782998),(966,819735405523927094),(971,1589806406616612896),(972,1035908187637710950),(974,684627416702812184),(975,1008886589873487968),(976,810728206269186100),(977,1585320401322909713),(979,3481959),(980,111225344864159681416273961),(982,123709152592020),(985,1040435979809554582),(987,10920940901734180749329),(991,3481969),(992,508966136084504593),(995,15237573608719084118071),(996,1085473625216401568),(997,114855922739625310974615612),(998,51177427936563469212387987540404125700),(999,51177427936563469212387987541813526534),(1000,136354073264332),(1001,7268841412844082880644),(1003,34155733495849772264980502),(1004,1116993325049782420),(1009,127006882062505),(1011,139102718148629),(1012,591805464999363113123472277638),(1017,8892253978219376681096),(1018,824256599887724694),(1022,12101532530699741241369),(1026,66498889887485050399801476),(1032,4612194975767178092576),(1033,1035926876180766772),(1038,17613609726801645310645872814238875652),(1042,83572547723273),(1044,34155733495837676966060064),(1046,132506252443793),(1048,15237433991081509568537),(1050,1540278906014343187),(1051,119998505593084561080893444),(1053,824258248953725061),(1054,1540287703248216083),(1056,1121493075581255844),(1058,10330568524684251570196),(1060,12617996332616565071891),(1061,8560329705974331129990),(1063,11806425149670295044137),(1064,32040076422541273222185026),(1066,1540287703248683030),(1068,1396163716931960851),(1074,1648378493358686247),(1079,8276094665860639745236720700375072),(1086,950367834143244420),(1091,118761350267033),(1096,1035946675981140174),(1097,7969808679346279424133),(1102,15089828501747556081668),(1107,55314555042511816999641128),(1112,1711436585125765173),(1117,1130534910794539170),(1119,15101075618),(1121,4239536171769933726358021562695822),(1122,16980582616),(1124,19647258416744840498020384),(1126,136349240836228),(1128,77378373745326065200660625),(1132,11806479219254303899693),(1138,111225344864159681416142893),(1143,13577312605488242360365),(1148,96718677692073663508422681),(1150,1657456611449176144),(1152,14647106646730057334788),(1156,1540287703718486098),(1157,12618036870511105556559),(1158,139105000063164),(1159,139105000063037),(1160,127558852354181),(1161,104465887043734),(1162,309504657153557798708773650454),(1163,28412966809682178847457288),(1164,108313439240333),(1165,3383639),(1166,2810185),(1167,1481735960290443286),(1168,3383607),(1169,18740379584583234373206036),(1170,3416445),(1171,4612194978516762591264),(1172,1071984270166614182),(1173,232759023736076107084845989908),(1174,136904768675993),(1175,138003475005588),(1176,9445872506202152960148),(1177,139104060448988),(1178,262474118076930293647676858374),(1179,84122774044758),(1180,3121521),(1181,309521886228302930912586989648),(1182,139104932954332),(1183,1062970470419103796),(1184,972883632652992648),(1185,120411020517526),(1186,34155733495824480947347476),(1187,1013430876531761305),(1188,136350247157824),(1189,1044962120431952038),(1190,141303955292224),(1191,936832844864536709),(1192,34155991642168315493908497),(1193,4612122917624860639254),(1194,16980304025),(1195,139104932921560),(1196,3121461),(1197,17247993920),(1198,1616848896913981462),(1199,215420307399717210549720915988),(1200,12282282134),(1201,12282380438),(1202,29319919527919614859722784),(1203,3514721),(1204,2892097),(1205,756683909819277361),(1206,2150098842696874529921138170052612),(1207,1157556511042060466),(1208,139104932954300),(1209,1387141674538803220),(1210,84672664223886),(1211,13614192579538177277990),(1212,16779108527),(1213,262470492037476332793191841836),(1214,12617949331),(1215,1445673074249875464),(1216,140750441808025),(1217,123709823836308),(1218,14631420101),(1219,10939973686),(1220,1008890439305035872),(1221,9445872497404247769250),(1222,972861642084851847),(1223,8782540869556344792471200375939080),(1224,1391681012522254396),(1225,105015844151461),(1226,3416373),(1227,9445872508949925126306),(1228,18135842874288826065534996),(1229,12987016787981905698841),(1230,423386195876323335),(1231,127554691555464),(1232,3383655),(1233,116010759012502),(1234,1139531666702352538),(1235,8560329678483520290951),(1236,215421214167891416914290016281),(1237,120960373129349),(1238,1396198901304148006),(1239,10920981424784978264089),(1240,120960775782533),(1241,6493974569610265034885),(1242,8560239617486827618436),(1243,127558517137613),(1244,8855482114753982767310),(1245,2531625),(1246,15101255863),(1247,12101573076292473487368),(1248,37783433282875301464260644),(1249,11438107356452339728422),(1250,9298023808193998979227),(1251,1121511769090990233),(1252,990910675210543237),(1253,72845455256526777146785932),(1254,118761685811348),(1255,3449161),(1256,31435650401719606072344584),(1257,31435650392705809076453384),(1258,31435650401713008331194376),(1259,140754468790479),(1260,1076487317018214562),(1261,1049457474527338644),(1262,3456759802610970310560007358970267057571020804),(1263,32039854985043497856811012),(1264,9298240004618700030148),(1265,990912327162527892),(1266,3023145),(1267,115461875015701),(1268,13208364209916567248966),(1269,855771900198150286),(1270,1878069772278267964),(1271,1589839396126556220),(1272,37783433305410893599178784),(1273,1265541735216627734),(1274,9298240004618700030085),(1275,118757524684948),(1276,11990861078954968186946),(1277,1387141674270367780),(1278,100617461989524),(1279,8560307158836116242568),(1280,1121523313090568342),(1281,16980336855),(1282,1139538264241840292),(1283,1396149973036736550),(1284,7121298999747663904913),(1285,14765719685),(1286,1126024165750956215),(1287,106115154460822),(1288,3121495),(1289,869298644079460514),(1290,972861642219094049),(1291,31435650392705808942235656),(1292,127558517030949),(1293,19647332235247982129479712),(1294,37782916796576829731733536),(1295,124825649627337670324174870),(1296,117661570228358),(1297,8855513642148115456150),(1298,19647332235247982129446932),(1299,1585329197751697440),(1300,37783433305411993916112928),(1301,9445818464106941382829),(1302,1544788004811014176),(1303,140754200363223),(1304,127558516768901),(1305,138000387637410),(1306,37783433354935644281241632),(1307,28412966863738020437475350),(1308,13208422760010325221414),(1309,3514697),(1310,7674566190327542120583),(1311,31435023104310517017395208),(1312,34155733387751284634075144),(1313,124258908332187),(1314,140750441808034),(1315,1787965337157812228),(1316,1153027620096827559),(1317,12987016787981905371153),(1318,12550668438),(1319,14020088513049064480837),(1320,277331515939624790701357154348),(1321,103366375415972),(1322,11806353092076256960529),(1323,118761685926023),(1324,10330568516987066195975),(1325,12101573072442370629640),(1326,12101573072442370629657),(1327,990895284665188492),(1328,12101573076290661130248),(1329,17181909207),(1330,14020088513050473570349),(1331,12101573076292473503812),(1332,12101532525202183102489),(1333,14610298737421724516418),(1334,99517748904069),(1335,103915996954786),(1336,864795044452089920),(1337,279807698175895011507852148768),(1338,279807093712985204193264795680),(1339,34155733486833225215246344),(1340,1589827848435712068),(1341,141303955292272),(1342,14765744338),(1343,1261083214357930004),(1344,34155954870293305429254226),(1345,2531609),(1346,5111711971772919535662975979520140),(1347,936845489248239752),(1348,69823804902881143901438114),(1349,756695457309204614),(1350,99517749108884),(1351,279803768539647828825739567125),(1352,2695449),(1353,34155733387751284633968660),(1354,8117414157133347430533),(1355,37781330218940160975093792),(1356,1139548159443697837),(1357,4169256928720676110353),(1358,92368640614409),(1359,29319845686869884097691656),(1360,1044959373129613445),(1361,1337586683192983560),(1362,257522661221262924919569956886),(1363,136904701575337),(1364,869299194305052817),(1365,3449113),(1366,2629913),(1367,19647258394216945212899348),(1368,1261090918791118873),(1369,140754468847806),(1370,215418191521255943320585314324),(1371,11806208974137992675345),(1372,1396146124611698710),(1373,19647332212727234408218646),(1374,118761349423125),(1375,1044959372122824868),(1376,990895283725566097),(1377,127558517104804),(1378,1337626268631859208),(1379,16779165879),(1380,19647258394216945212899336),(1381,1540278906014556182),(1382,1261030437799796758),(1383,11843025890646184722440),(1384,10330415389651463372805),(1385,13614165527149926465544),(1386,16712007895),(1387,113811198836890),(1388,117661570228391),(1389,96725429056282854917668884),(1390,7674638264415596716168),(1391,136352663486598),(1392,127558852591782),(1393,136904701427878),(1394,8117414164280642797713),(1395,16980582638),(1396,1116992224464355462),(1397,1117010917370028164),(1398,17181909223),(1399,129757539246117),(1400,1121524412400402484),(1401,109413689344135),(1402,8117414164280978440340),(1403,33551602663459632861003820),(1404,1071984270166646959),(1405,887271256247050257),(1406,124825428261900238379737129),(1407,7969808689242353901701),(1408,16712081639),(1409,9445602261084499361952),(1410,13208422760010325221446),(1411,9445818439364976591008),(1412,118209782243481),(1413,1071983720074371111),(1414,972865490711134341),(1415,16711999704),(1416,15089945617330784911409),(1417,136904701649049),(1418,1044962122310148135),(1419,886468435123296013548869959702),(1420,2150190453584585897409895756611588),(1421,1126004373065261234),(1422,106115154460838),(1423,76472675441738631538278548),(1424,17181941950),(1425,1153060609606951100),(1426,1080981565830127687),(1427,1044962122310688903),(1428,1153054010859167904),(1429,309521886228293921513503588400),(1430,140753462124734),(1431,124807187701924),(1432,12101951378660031537177),(1433,1477242804748230673),(1434,124806717800596),(1435,13577880060690827116592),(1436,1153058956312453295),(1437,1017921279804940452),(1438,500950148459655933251004264184225405935633),(1439,136905372229734),(1440,105015642783906),(1441,140754267127919),(1442,131403921899695),(1443,16711688361),(1444,16778772591),(1445,1080943079768596521),(1446,100617059303574),(1447,9445602261084432236694),(1448,16980582569),(1449,8117414159882596286597),(1450,8855301943827497287845),(1451,17181909233),(1452,104465887043719),(1453,1080947483116970008),(1454,869296994543485073),(1455,140753461821619),(1456,130857454854342),(1457,31435539689723368682209288),(1458,972892978166177925),(1459,106115154362518),(1460,8855301925678172479529),(1461,972878135564640404),(1462,1153054008510087330),(1463,12282380441),(1464,12282405017),(1465,16779059393),(1466,138004548583588),(1467,140749166706850),(1468,14647012062339038109700),(1469,123314603042287727034376258),(1470,99517480665250),(1471,8782540868951955669640180626825224),(1472,17181917295),(1473,11806425149670160670752),(1474,972861642084851848),(1475,14020088513049064382509),(1476,1116998822943662096),(1477,1396149973036507155),(1478,855771900198133895),(1479,16980582593),(1480,2072769),(1481,108202698242201285109932073),(1482,120960776290485),(1483,139104865722574),(1484,1153060609472446652),(1485,981897982156210240),(1486,11437373169107428777991),(1487,127005875339414),(1488,6494033124651959435400),(1489,95119098388615),(1490,208924121587772),(1491,869298094457880736),(1492,208915598762076),(1493,1711436584052031547),(1494,136353871487108),(1495,4462662458455910608499607687340040),(1496,103366375415956),(1497,16980517102),(1498,17181941943),(1499,1396146124343336982),(1500,11806208974138261053457),(1501,940931148534558564588571697184),(1502,1711436584052072507),(1503,13208337187768711766095),(1504,19647332235249081641205782),(1505,140753663484094),(1506,120960709066900),(1507,12101532530699875459097),(1508,12101532540046328512520),(1509,2435204417556077133828),(1510,108312969494662),(1511,76171551124778208997146814),(1512,120960708673605),(1513,9297974246605583335548),(1514,120960373522613),(1515,120960709066933),(1516,118761684787223),(1517,15973466235),(1518,8892262985418631422092),(1519,139104395952316),(1520,166646381761675270),(1521,1589788262325731336),(1522,8892375605650314944687),(1523,981902380337037398),(1524,31435650401713008196976648),(1525,257520847020840731086673985561),(1526,2109531547609381942350203314241544),(1527,15973769406),(1528,14430027926),(1529,19647332235236435579551764),(1530,111225344837124888371527727),(1531,9335115471767049961634),(1532,31435023095294520595759112),(1533,17181819073),(1534,12953510069),(1535,7674638256168252850309),(1536,1085481319381696648),(1537,8523233532201361793186),(1538,136905372786785),(1539,16980516957),(1540,140753663000738),(1541,1153054008443052194),(1542,136903963369620),(1543,14429905074),(1544,257506036793998641153001570312),(1545,8782540869556418579447495214178312),(1546,1261043631469543441),(1547,137452846637246),(1548,1080987069898653895),(1549,12617801780),(1550,138000857333908),(1551,118211594076231),(1552,118211593429015),(1553,990895282853126277),(1554,106115020128404),(1555,1080983771162443888),(1556,140754468700333),(1557,70126220951332925597876358),(1558,972892981387763859),(1559,1153058959668330702),(1560,124809335308436),(1561,14429905077),(1562,77380144857964063808045201),(1563,8117490733720645304465),(1564,7674638264415596716172),(1565,140754267521199),(1566,140754267545775),(1567,99517749117090),(1568,6493974569610130817159),(1569,136905372795096),(1570,118761685925959),(1571,3456759802610970293228846808983953707041439748),(1572,11437445232199360462895),(1573,11437445226701466550279),(1574,56826646987983072070380302455355416580),(1575,14020088513050138124341),(1576,131407076188294),(1577,34714098371530974360876913147404806476809793323014),(1578,1585329197751713884),(1579,1585320401456799761),(1580,103370168164009218761343015),(1581,16711950552),(1582,756688860172288040),(1583,9335178533710866424028),(1584,1035920279111000104),(1585,16711950489),(1586,16711876801),(1587,7969817696441138839687),(1588,1540298698834763798),(1589,932349587208978577),(1590,37782510954696409440813088),(1591,131404995559591),(1592,12101573063096387575833),(1593,1121528263174127640),(1594,136349710721158),(1595,16712081624),(1596,6198795142532256833576),(1597,118757524643975),(1598,1612350795918622799),(1599,252559716987521837668862312452),(1600,972865490711117959),(1601,309514329740872988338164072470),(1602,132504104599705),(1603,7674638263316085088392),(1604,1085495068713197741),(1605,2072757),(1606,9187550532977523703905),(1607,1153060609606779042),(1608,132506990731428),(1609,2040049),(1610,720660063086321797),(1611,129757943226564),(1612,136905037242564),(1613,911199133069215622283706105925),(1614,6457112614906776092808),(1615,824251100920053800),(1616,12148162693),(1617,1121523314097315975),(1618,16980582641),(1619,1540287703718486038),(1620,8486358058452854882472),(1621,104465886789671),(1622,136905171460193),(1623,13208337187768711299079),(1624,31435871731111196889497625),(1625,6937396239613532035125733304754184),(1626,17181450402),(1627,137455665160382),(1628,1035925232349929606),(1629,1855540226450571272),(1630,57128128270896396512624776),(1631,114859759342597481028755488),(1632,8892402627796626940069),(1633,12617964804669589348377),(1634,138003206561927),(1635,137454457340082),(1636,1387141674270367764),(1637,10330613566177009647636),(1638,15680241429891399680048),(1639,2695489),(1640,17181909145),(1641,136904700715105),(1642,99517749035161),(1643,1153054009650938018),(1644,1153016073479782550),(1645,1013430876934635665),(1646,6247145584145743035067464222392326),(1647,932349588215693462),(1648,15975344272682642743337),(1649,140754267545831),(1650,1761433),(1651,140753663287486),(1652,1008926177124515936),(1653,120960775782547),(1654,16980517084),(1655,1040455772629680294),(1656,262470492037476332790507159556),(1657,1950091627557437460),(1658,1139548159443837116),(1659,972861642218995745),(1660,1950094376806252576),(1661,1000352269719158943043713048608),(1662,1067474069577007252),(1663,4169428084752600719427),(1664,16980582590),(1665,118757524668552),(1666,16711688345),(1667,16712007873),(1668,13208945174268498165830),(1669,127006747828393),(1670,140754200355032),(1671,1153045214430625985),(1672,262474118076966323544475885574),(1673,16712007905),(1674,123709555359892),(1675,34155991763780351859884040),(1676,16711868551),(1677,16712081640),(1678,127008023134343),(1679,1139543212446990500),(1680,8744680027829260558468),(1681,257517825333517032812936634376),(1682,1130540411641463015),(1683,1153058409711075525),(1684,1261025489527685137),(1685,140751515803838),(1686,1044959372927860885),(1687,1135039063399170237),(1688,11806479192865823432736),(1689,32040076413534073967444034),(1690,1085467027878199441),(1691,1540282755446358095),(1692,1085495069048881318),(1693,18135916674775919785852948),(1694,7231862348606625349765),(1695,12148162724),(1696,981897982155882520),(1697,9445872507299181199522),(1698,15237433991081979469849),(1699,100617461899397),(1700,116011228913830),(1701,1126030761008660642),(1702,136349105725449),(1703,1017926228882333860),(1704,990907379897245829),(1705,15385147558008279416877),(1706,131957436235919),(1707,13577312605488242499632),(1708,116010624778388),(1709,1022421581635739802),(1710,2040033),(1711,11437373172956055117849),(1712,17181909161),(1713,16711950551),(1714,16711876777),(1715,136903627448473),(1716,1071983720075411495),(1717,16711868521),(1718,1071974922103275670),(1719,20771337592410081520240228794185924652),(1720,14647106643980540108804),(1721,70125593671962976278880422),(1722,16175128742),(1723,137454121869490),(1724,990895282853200005),(1725,84122774044726),(1726,11437445230550093045801),(1727,136904634458318),(1728,309519165997544756919495245870),(1729,626472919348060115692547399702),(1730,119687567144360528807575596),(1731,1616848897383784530),(1732,87971199107208),(1733,279808000370424893023302664236),(1734,12101532543345400348740),(1735,487341180580491557492088282609732657807376),(1736,846844681832268992830538719254),(1737,15385134050510213890067),(1738,18135842811238431282331656),(1739,109414158901383),(1740,7342619381939397869702),(1741,1072075721353374567144484126761),(1742,11806353092076257017881),(1743,136904701239393),(1744,89464680084053315413131272),(1745,1860043276791988246),(1746,111225344855152482161532945),(1747,1711473419906539573),(1748,8560329705973257527431),(1749,869295345343234198),(1750,10920940892388331790341),(1751,11363487112520941248532),(1752,7305658333200229924999),(1753,14610330271413866733609),(1754,1711436585126035507),(1755,1126013719048093846),(1756,140753663287489),(1757,12752183459),(1758,3568273057008844520987282489614878585668354080),(1759,140754267152567),(1760,108202919607636518030991401),(1761,132506990731460),(1762,111225344855152482161532969),(1763,1134991228871409788),(1764,981897982156111924),(1765,104465886920839),(1766,14905446628856175190060),(1767,31435871731111196889522201),(1768,1135026966690889852),(1769,1035947774888738918),(1770,17181819107),(1771,1153058408837726304),(1772,17181368473),(1773,981897982156013608),(1774,12819202210),(1775,14020088505352482988085),(1776,114859316620739711664037924),(1777,262474421489161483201370275844),(1778,9224453027221464154265),(1779,1153057860022083756),(1780,17181425775),(1781,1153060607593136290),(1782,103366375415977),(1783,6494042131851214160008),(1784,3837386685925653028889),(1785,1008890439170834528),(1786,95669055668379),(1787,32704912716533145739903838081375520606483250200580),(1788,1747420847360221188),(1789,140754267267271),(1790,1153060607928680610),(1791,815235105438089240),(1792,1022615847539566129260517646358),(1793,111225344837137533896097839),(1794,10847144917140509089798),(1795,93702598165064096694992915),(1796,104465886945415),(1797,1008906931979452512),(1798,6752292051881731293334),(1799,12101532537847171039300),(1800,633898145016045481903791554720),(1801,136351724003460),(1802,75264155684703894810968198),(1803,623994323909180582197724250245),(1804,8855513642148115513498),(1805,139104932823228),(1806,16980582583),(1807,140754200354985),(1808,65894242622850078675615876),(1809,136349710737540),(1810,136354543149262),(1811,1117016417277452433),(1812,99517480640660),(1813,1121523315976298665),(1814,67964043233924354043150126101660057604),(1815,37726193094674034116331834788630563544042649567236),(1816,76171182117836390177013924),(1817,9298240004618699767972),(1818,815247201072857241),(1819,3023169),(1820,846776247426293908),(1821,1139543209560957090),(1822,1042470337879146586326182313991),(1823,1157562008867749952),(1824,810732055700734004),(1825,13614206090334710210577),(1826,1661864000788758560),(1827,842272648067317908),(1828,16778911919),(1829,8781695141208057848015),(1830,131956831748201),(1831,12654934852911161876487),(1832,1080990367291875392),(1833,815249950523097250),(1834,1261021641035644935),(1835,2150158273491163044391430960373764),(1836,1116971876787429401),(1837,9224453027221933916310),(1838,75264155684703895750516887),(1839,463918594066292761),(1840,76171182140351090248646804),(1841,1135007721545826428),(1842,37782842860965802996572199),(1843,421967749017635955110772473907013205827606),(1844,990912325283381388),(1845,1121528810581049398),(1846,89162190343223924555874370),(1847,131956831232041),(1848,4169401060404111065105),(1849,279807093712908628154984661040),(1850,7674777876553801015432),(1851,12138466567739165966416),(1852,4169401061503622692881),(1853,2150098845719631841347876782391300),(1854,896320790190014599),(1855,15200626083974951534672),(1856,1117024113858805935),(1857,12101573072442370629649),(1858,15680241429891131383856),(1859,8892168410377017901201),(1860,1076464776828543126),(1861,846779399837942231817122791428),(1862,837764099563708551),(1863,1337603177880895510),(1864,12953510051),(1865,1080943082923106385),(1866,136354877808745),(1867,1040435979809603719),(1868,124807321936022),(1869,8892267488468502978696),(1870,1130507972356915350),(1871,89464680079540369936924708),(1872,6752283039184784113806),(1873,990907379897245849),(1874,972878135564640392),(1875,16980582463),(1876,1000352269977598010409483690016),(1877,123615875086324775648419849),(1878,16980582631),(1879,1463706163987136516),(1880,123314344747334449559617602),(1881,2150158270771006118239079124811820),(1882,111229919670200760267186217),(1883,127558852468911),(1884,8707854109071898083473),(1885,29319919473864323226796049),(1886,11363464594523139973161),(1887,9150274191577006022788),(1888,16778715247),(1889,120409275236502),(1890,11363433067675876753413),(1891,65287897906426778783719557),(1892,16711999695),(1893,97019507005258390101475335),(1894,132506722295971),(1895,14647012053542475210756),(1896,12102523335812707876934),(1897,54500498020120385993879010974596907074),(1898,1315075283132653589),(1899,307041169708480352360638021698),(1900,15089733919008555704326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2543215,get4 s2543215 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2543215 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29a2224c6830891 0x12c453e4a6987ee 0x1acc6b88c4a94fb 0x312e1c78dcd0e2a) (w 0x212276dc0230839 0x20f412d4849895a 0xcac2bc425b87ee 0x1b276ec9a1143e)) (q (w 0x2b642c3406d8596 0x35c441b4ad98b0a 0x3b861f484ca9dbf 0x96e48d89a104b5) (w 0x150c03280690f1e 0x2a4a771c3f713aa 0x1ac438e4a8f951e 0x3b9608586b48e3b))) (q (q (w 0x17da681c05f1a05 0xaac2c18ee788e6 0x19f43158e9d09ca 0x122c47e42ab8cf6) (w 0x18ea774c8f711fb 0x3bae49483410ce6 0x2b52776c68d15d9 0x1efc47e4eef8b36)) (q (w 0x23fc47b8c4f0fba 0x31944628689115e 0x16d42d784e914c6 0x30cc44248fd9ad6) (w 0x23ec6b188e311fa 0x313a47ec8d71136 0x179c5b04a63924a 0x2076100881c96c3)))) (q (q (q (w 0x355a619c5bf189d 0x11142e34d6b8b2e 0x3bc60d485428b8f 0x39c40e8b790661) (w 0x1812779c2fb01ca 0x77c31a4e379c6e 0x16c1a14ef583ba 0x60c01680a09def)) (q (w 0x76c601402d830a 0x2f8a601c5590b1a 0x146453e4be380e6 0x36362c88d8c94fb) (w 0x3be62f784010b09 0x3bee09e813507b5 0x52277ec5c319b9 0x32c277fc14d0036))) (q (q (w 0x99a1ffc20f07fe 0x99e0d382bf06d6 0x2aac5c58eff0d6d 0x3c063a287491242) (w 0x1e3c0a680b90a85 0x3c0e08a8d450dc2 0xccc77f8ecf0299 0x1e6c39c86eb1716)) (q (w 0x3c0c29984270912 0xd8c15d87150e36 0x254c1df83c106d6 0xfc67842bb822a) (w 0x14cc77f814d0912 0x2aac4b38b8b0666 0x1d243a689211a8a 0x4544a982bb0e8a))))) (q (q (q (q (w 0x12266e68bc08577 0xbd2335c6490cd5 0x35d25e0c26504d6 0x1312678c60300b6) (w 0x3af2767c9850a3a 0x18cc2294ebd86da 0x46e745811a88a7 0x3a2e0fd8b351461)) (q (w 0x260a781c50b084d 0xf7c26f4983820e 0x123c59e4f0587ba 0x3c1e2cd8566967b) (w 0x27da67bc05f19ed 0x12344ea4f09824e 0x191c3228d809e17 0xef61b483bc9e1b))) (q (q (w 0x25de2c989771ad5 0xe84507862d196d 0x1f5e1fb87d69e1f 0x287a788cd8b0bfd) (w 0xdc41e44b819702 0x35be1b68d6e9e27 0x15aa78ac1a3156d 0xc640f0861f1866)) (q (w 0x257a619c369063a 0x145421c495f85f6 0x7640ee8cd48873 0x8cc04182f68a2b) (w 0x76400782630492 0x2772119c26903b6 0x90475e83190036 0x1ce4387872d07f6)))) (q (q (q (w 0x35ac10387c512ee 0x318c58788430f32 0x359c3b685970592 0x1e3417d884d1072) (w 0x4c00780091612 0x13bc462885b06d2 0x6c64987728037 0x6e009800f0012)) (q (w 0x9041e1893719ed 0x1ca44ca870b0e8e 0x17c49b815a84d3 0x24dc50a42f78012) (w 0x904385874b0786 0x9a418c80e305ee 0xb245878799040e 0x3c00480130b2e))) (q (q (w 0x8ca134c36905f6 0x209c2b682338b52 0x324c42984cf04d2 0x1e84584878d10b6) (w 0x1dbc27788c50a2a 0xbde00780090026 0xbdc42385a30b0d 0x324c4298269104e)) (q (w 0x216c3d0801b0bba 0x2c2446285150f1a 0x133c3b781df03b6 0x4c007800909de) (w 0x19542cd8e328037 0x9a60ef81d904c6 0xbde42b85a50815 0x17741de8ae710b5)))))) (q (q (q (q (q (w 0x1e9c3a283f70af2 0x20fc6be87351242 0x215c28a87a10036 0x1dbc1648593040e) (w 0x214c00780090026 0x35c45524a1585ee 0x8f475e81e50e2a 0x213441c87050e46)) (q (w 0xe3c1c8820705f6 0x37a42bc423d87ee 0x2caa584c3f71342 0x1ac6c08e2f0a1a) (w 0x122c4848a410a62 0x177c30d86211086 0x21642bc85770d16 0x248448d89a11612))) (q (q (w 0x340442d83f7047a 0x28541c68391071e 0x20e410385930592 0x20fc17b8853109a) (w 0x215c28a87a10036 0x24009876f100e 0x8cc413401b801e 0x15b417b83290036)) (q (w 0x1db200dc857100e 0x2dbc3c642338592 0x2400781dd0036 0x255a00dc8070026) (w 0x9a442d84f50b36 0x215c17b801b108e 0x12bc77a401b900e 0x9a62928438847b)))) (q (q (q (w 0x77c0ed800f1095 0x10e62218e0e85ef 0x159211ec6490479 0x33d228ac1df03b2) (w 0x11dc6b645258a5e 0x209a23bc19d08ea 0x341442b45778b52 0x1032403c01b100e)) (q (w 0x1a7c5ab4a1588da 0xd7c1b48c1a8d3f 0x77c0ec8ac29613 0x1ea460987c49587) (w 0x122c2bb80730592 0x163c1da801b034e 0x39146ab45778bba 0x159456185da96df))) (q (q (w 0x98c2d48ae71827 0x267a60dc1df03b2 0x42c35a805f0b52 0x261e1da801b130e) (w 0xb2452e8ccf0781 0x24466499f834e 0x2dba67ac00f0026 0x16446c142338466)) (q (w 0x15dc08a82f70f32 0x2ed477a878d0952 0x133c324868115ce 0x6c00780090026) (w 0x8f43c54577876a 0x2400988570aee 0x267c3b6423d801e 0x161c2c685a307e2))))) (q (q (q (q (w 0x76c00780090026 0x15de1da801b03be 0x4c2c785a30465 0x6c0d3800f0012) (w 0x2c241df4233876a 0x6c0d3879b0e9e 0x267e11e885b076a 0x2c260ec81dd1a7d)) (q (w 0xfdc5478987104d 0x215c0d3848b1abe 0x23e43a289210b22 0x8f442d83b50036) (w 0x155c5588c0c930f 0x1d2455589870f16 0x289c284885711f2 0xed400d81a7133e))) (q (q (w 0x4c004823d10b6 0x2c24415423d801e 0x25ba11ec23d130f 0x8cc17b8a2f095e) (w 0x8f442385770bba 0x7760ef81dd10ae 0x17e4680859b1825 0xe340ef81d904c6)) (q (w 0x8ce0ee8cf5108e 0x1d14523891b1079 0x1ad46de873f00d2 0xffc4a986ad0902) (w 0x213441c8391022a 0xda449383f70916 0x6c0d38591130e 0x33d4680885b076a)))) (q (q (q (w 0x8f611981dd071a 0x4c11e8dbb0f19 0x7741c6800f0012 0x1cc60d882683bb) (w 0x42c1f884730d6a 0x12bc2708d7f09be 0x6c0d3848b09d2 0x7743c58591076a)) (q (w 0x33d400780130012 0x776119856d0bf2 0x8ce0ee8e911065 0x1e3211ec3f309b1) (w 0x3c00480130466 0x7641318c128467 0x1c7416741df83be 0x137c2be8bfa84c7))) (q (q (w 0x12bc007868d09d2 0x24009878b119a 0x77c0ee8833001e 0x37c440342cf8bf2) (w 0x166c2d487990eda 0x2400982cf10ae 0x77c2c78233001e 0x2e3c42b41df8bf2)) (q (w 0x7760ee883303be 0xcbc0efc6dd1b39 0xb3e29084cc8467 0x7760ee8d5d1085) (w 0xf0a2a7c5210a9d 0x260a2bbc2cd0346 0x774466457d8a42 0x77600780130012))))))) (q (q (q (q (q (q (w 0x193238ec6931a1d 0xdac6e648398276 0xbec48a48479d52 0xf7427484de909b) (w 0x10dc21887d107be 0x25b242dc1dd0856 0x3bfc5c5832f00ca 0x24565558733029a)) (q (w 0x13224b6c5210989 0x264c1e7498389d2 0x17e44f043cf8792 0x77421583db07c2) (w 0x2ac62ed8568933f 0x1db2584c4e70989 0x22ec1e44bb59a16 0x30aa1e6c67d079a))) (q (q (w 0x25c0bf48bb8b36 0x2f562848bd497f7 0x16442cb8bb50f31 0x37da5dac1dd07b6) (w 0x267a609c91b1342 0x16a44f0499f8b52 0x267e645899e9837 0x22ea67acbfd1735)) (q (w 0x7744cf83dd07c2 0x33de5a28c029177 0x41c61f8a8d04d6 0x7741ee88bb060e) (w 0x2f544cd8cf484d7 0x107c3c687610f2a 0x9ac3cc83f71b9e 0x1cc6ae8ce90916)))) (q (q (q (w 0xf7c1ed89c70f3a 0x10ac218885b17ce 0x1db45da81dd086e 0x7f4558426b933e) (w 0x15a41418af49177 0x9ec59d499f99fa 0x17e432a8c1a938f 0x77421583db07c2)) (q (w 0x2ac45a887709563 0xf6c278896c9563 0x221a4b6c1dd07be 0x1a345af488789ea) (w 0x1e345cd83a10676 0x221c3ce8dcf151e 0x1e642fb822f07ee 0x278445d859b04c2))) (q (q (w 0xf6c1f085f90caa 0x25b4674859707be 0x2ac43b6885b17ce 0x10c4215826b0f42) (w 0x3402218c1dd086e 0x1dc432486350756 0xf7c1f0826b0862 0x271c1e5426b83ba)) (q (w 0xb3e27982ce8757 0x135a135c26b1199 0x16e40a744318c3a 0xc1c5364437829a) (w 0x1ae42598a428b73 0x216e3278d768d73 0x1bcc380825303d1 0x45408786a70d66))))) (q (q (q (q (w 0x53c0a680450042 0x165c03987630486 0x12ac3e341e98592 0x484095878a84a7) (w 0x1bce07286aa8257 0xc9a443c9250cc1 0x6a455b48bb93b6 0x26544928de092db)) (q (w 0x2ac630d865e94db 0x2ade7038e6d0a51 0x24c62668d271261 0x18fa57ac8bb0c7d) (w 0x96a59dc4cd0abe 0x269a12dc06900ca 0x2a8c12149a780f2 0x2d7e28685449547))) (q (q (w 0x10045b04bb58906 0x2ae61038ab896c3 0x30a55ac2fb1569 0x71c60dc0cd08e2) (w 0x33d65368790987f 0x2a0c0a64d0f944e 0x158a693c11513f6 0x359e2d28d3f8b96)) (q (w 0x3a7a6b6c2d906e1 0xda450d4d778592 0x12343ba896c9437 0x81c1fb8aa48eeb) (w 0x378616483bc9b07 0x196a161c2c31b99 0x11f43564df18862 0x27cc0a64df78a66)))) (q (q (q (w 0x15ea107c065041e 0x8cc31087a7052e 0x31241c883350e6a 0xe6a119c115041a) (w 0x260a14bc3c503de 0x14ac2624335895e 0x27ce23984e29307 0x383e03280450299)) (q (w 0x38be29585190015 0x30b2719c40109bd 0xd9440e4c2d8966 0x44c03082d09c8b) (w 0x1c6436886b30e3e 0xb461e183bf052a 0x60238fc29504bd 0x6b40764e6d82ca))) (q (q (w 0x6044e2818881db 0x8e44d68156938b 0x10f41f349ad80be 0x3a462ac8f06887b) (w 0x34f274fc519098d 0x3ec1674d3d87de 0x3c1e27a8158859f 0x9d613a82730639)) (q (w 0x23aa78bc5590b01 0x21f2462c8c518b6 0x32040af84c70056 0x7160e28521059e) (w 0x1362167c1ff1345 0x45448d8831162a 0x268e6ea858c90fb 0x2b9a58ac68119a1)))))) (q (q (q (q (q (w 0xddc28d8dc90bea 0x20ac49f897103a2 0x74644686810c92 0x340457382af16ed) (w 0x2234340882b0baa 0x383c21b41d183a2 0x1cc0d387fd0ec6 0x122c2cb887b1016)) (q (w 0x1c3c375885d0592 0x10de3de89cf0f8a 0x32d2136c47504d9 0x11d6415888b0d1a) (w 0x3232446c9ef0a7d 0xc0440e493f965a 0xcde19b8a2693df 0x2cb62cb82c10c11))) (q (q (w 0x23465818d6d11a1 0x370a581c16702fd 0x151262dc9850b96 0x37c28345d18ba2) (w 0x35b609d84e49a03 0x370e0348065148d 0x37263018cf11441 0xaea6eace190cfd)) (q (w 0x12bc26f42bb834e 0x17042e34e1989d2 0x1d4c5c3865b07ce 0x1acc353861b0f5e) (w 0x105c032806904b6 0x273c3c8892513a6 0x1e3c48d883d0f26 0x25ea2e3c1a70a8a)))) (q (q (q (w 0x1d4476847af9216 0x18cc19c84e4970f 0x2ece2f58bb28673 0x28f25b0c59916c1) (w 0x6bc41c4f1980ee 0x2d9607f8b649073 0x222a4e4c0ff1391 0x176278dc1290aae)) (q (w 0x3541ee45d9820a 0x3c7670c8d190aae 0x39a278fc75107cd 0x6946944e698a32) (w 0x107c21e841c9a53 0x32605380c8887b 0xb645ae837114bd 0x297e03786b485b3))) (q (q (w 0x2f12790c64f185d 0x1a445e14f2387de 0x323e3248c8e9787 0x13a401a8f1d1819) (w 0x14244458035895e 0x4e41aa482b9056 0x3c966e18a6a86ab 0xcea379c0e70de5)) (q (w 0x3ca633f8f278c5a 0xa8e1a6827d0545 0x6bc5ae83990329 0x9042ee8d68832b) (w 0x3aa1ccc2c90f52 0x246c26c84d30c42 0x305c51040eb9342 0xfac04a845c982f))))) (q (q (q (q (w 0xabe1578342812b 0xc826b4c22515f2 0x244a795c307069a 0x36606c8f2b01ba) (w 0xd5c5d880d51225 0x156406c863506a6 0x3c419240d9860e 0x7dc2b2828b01bb)) (q (w 0xc1c2ac822504de 0xcfa5d8c0d90026 0x2ec65d8830701aa 0x7dc2b2828b0649) (w 0x9bc0988d689e57 0x4c06c8bb11e56 0x233206cc3070ab2 0x215a5d8c60b0c76))) (q (q (w 0x426b4c60b0c76 0x18d425889851a7e 0x288402c834306ae 0x322413783070b06) (w 0x179c17b855917ca 0x2ba61148ae886af 0x2f962b38a3107b5 0x2f94305863b15d1)) (q (w 0x3641ab85890452 0x2f342b182f70ab2 0xd5c2c4822917ca 0xd5e17b80d90ab2) (w 0x8a41ee81fb17c9 0x3642ac85870b0a 0x9ac3b94ae985ee 0x34fe5f281fb0ee7)))) (q (q (q (w 0x7dc79584bf0acd 0xd0c33a8b410c6a 0x34fc114858900b2 0xbdc06c83070ab2) (w 0xd5e574835715d2 0xf742b18bb10b09 0x2f9469f81fb179a 0x161a06cc55901b2)) (q (w 0x77442985151ad2 0x3662ac80d903b6 0x36425fc4071b51 0x214a06cc55906ae) (w 0x2a345a041dd83ba 0x14564bf8b8286af 0x214e0ee830706ad 0xcfc42980d51b31))) (q (q (w 0x15fc183833b15e6 0x35606c859903ba 0x9bc6018225055d 0x3642cc81dd060e) (w 0xc1c35c8a8d01aa 0x9ba157c55901ea 0xd4e1a9857f99ee 0xc82157c131055d)) (q (w 0x156431a8a8d06a6 0x3642cc81dd060e 0xc1c2bf435381aa 0x35406c859903ba) (w 0xaf4162825e8aff 0x219c6d088da8d73 0x25fe0fb8d4e90a7 0x7741838b411d2d)))))))) (q (q (q (q (q (q (q (w 0x25fc06c859915d3 0x391a5d8c55907d2 0x15fc5d883df03f6 0x16640ee830706a6) (w 0xfa44bf82af01b2 0x2ba421543538ab2 0x16640ee83530212 0xfa44bf82af01b2)) (q (w 0x216c00843538ab2 0xd4c183857f8bde 0x3542ac82290b1a 0x1dcc08485b881ab) (w 0xabc06c859901aa 0x3665a58b6881ab 0xabe31a86750685 0x175c1a9c9850ac5))) (q (q (w 0x19d602c89608b73 0x3bac579485b8452 0x2ba602c82290b36 0x260a42dc85b0ee5) (w 0x101467749838c66 0x34847484af38452 0x166c2ac898506a6 0x116c22b8c9896d3)) (q (w 0xa54220897a88b7 0x2ef41e183bf0cc2 0x194401b4441997e 0x166c78b4bb18c52) (w 0x1c5e092871697cb 0x7ec190830b04d5 0x38141984c03864e 0x342433f4cf7865e)))) (q (q (q (w 0x66a684c6430c36 0x2cfc0ee4d2182ce 0x353e76681dc967f 0x24426b4c6911b71) (w 0x4bc09549118b3a 0x4be08385d88257 0x31aa2ecc1c11529 0x4247454a95837a)) (q (w 0x36663278dbe8213 0x29a269ec1051a79 0x77466c4a698b2a 0x19360d7864c99b3) (w 0x37da292c6490a49 0x71c16c4da187e6 0xf561ea883685b3 0x230a41bc5951b05))) (q (q (w 0x444107447188e2 0x96e039825a841f 0x11023bac1a90ee9 0x8d459e44419752) (w 0x141467e89c49187 0x1a3c3278ce2967b 0x2db65a08b6c9753 0x109a5dcc36b1771)) (q (w 0x45444e83050b66 0x9746278113021e 0x227421385af0b6a 0x28cc150858684bb) (w 0x2c3b943058c52 0x191427e865e8b67 0x62414180389b07 0x36a6226844b138a))))) (q (q (q (q (w 0xd261a48347065d 0x2142675c0f319d5 0x246c66184d508d2 0x30c42b34db9822a) (w 0x38160fa83ef1bef 0x266a723c3771219 0x15e25f1c1a717c6 0x3b0a14fc299053e)) (q (w 0x116464c4579835a 0x26bc39783329d17 0x3abe757843c8e5f 0x150a766c1a51005) (w 0x28846154eeb88fa 0x312e6248c4a9857 0x5a632781691ba9 0x24fe34485e5127d))) (q (q (w 0x1ada6eac64f0cf5 0x18c6084f1783ca 0x2bfa031c2090226 0x371c795cb650c66) (w 0x251a6e3c15902be 0x371a289c4b10a26 0xfc46774dc78202 0x2d940148d5899df)) (q (w 0x6b46e341018202 0x371c27a89069b8f 0x3cb60da87169b8f 0x53a797c307067d) (w 0x2d7a755c1491d56 0x14cc298842716f6 0x190c563486f90de 0x1784101857496bf)))) (q (q (q (w 0x8d421b8dc48aeb 0xfcc5e44b7b8916 0x29cc32c85149793 0x220424581a716f6) (w 0x2bb45f2868b0bba 0x2c0444485970592 0x11d443c81d10282 0x45472f888300e6)) (q (w 0xc041e84b7b90ee 0x3c04437430186c6 0x1d341058f0192ce 0x45415e8d9d1576) (w 0x3c043a6420b834e 0x24543c94abb822a 0xc0446c871b10de 0x21dc1058115034e))) (q (q (w 0x21ec0e8847510f2 0x38f455d4915910a 0x69c48a87450e92 0x21e40e8887b110a) (w 0x245643b811508ea 0xcba71ec1151d95 0x2b2e490891b1596 0x3a42765c3eb0999)) (q (w 0x7fc0f08ae30d2a 0x273c384824105e2 0x2d14654469580e6 0x3c0624786b49953) (w 0x274a743c2e91d0d 0x122c0d38be317b2 0x222478d880b00e6 0x2174415847510f2)))))) (q (q (q (q (q (w 0x163c6ae88811aca 0x2222415c63f0b4a 0x21e40d38c4314ee 0x1cc6ae888108ea) (w 0x7a4305888894ef 0x1bac3878cad1932 0xfdc20885450f36 0x21ec31c8a771026)) (q (w 0x21e443f83e3034e 0x3574440882b08ea 0x18e62cd881283d3 0x18e44e9848b15e1) (w 0x21fc0d381e90b1e 0x2204415847510f2 0x220a0f4c0731aba 0x14ec4448cb30b3e))) (q (q (w 0x246c284841f1526 0x53c37387610dc2 0x69c415887f00e6 0x11d443c8d5d1102) (w 0xe6444446398b1e 0xfc440984110b3e 0x1314317858f0c72 0x53c37387bf0e16)) (q (w 0x7a428484cd01c6 0x20ac43f807307c6 0x21e46ae8881034e 0x133408289b508ea) (w 0xf8c0f48509098a 0x359442e41e9846a 0x33e20f4c1e90733 0x1ff46e287650cb2)))) (q (q (q (w 0x217421b82c90b2e 0x69c0a081d11aca 0x122c0f4847510f2 0x2172208cd5d1102) (w 0x36344418c71154e 0x10445138793139e 0x21fc23a8879034e 0x220424581e91056)) (q (w 0x23a0f4c8891aba 0x1984363872106d6 0x1e543a78925108e 0x122c513879b0f22) (w 0x34a41c8838f1b02 0x12047c1a71dfe 0x194047850d156e 0x1ccc665814d1dfe))) (q (q (w 0x21ec44287791556 0x74408a89531b42 0x21e46ae8881034e 0x1434390408f88ea) (w 0x1d243c988471336 0x31dc0f44411834e 0x17c07d8b8483d3 0x202c1cc80710fda)) (q (w 0x25745c9439983d2 0x10de41b86230c4a 0x390442a84a916c9 0x6b40af81590216) (w 0x164420f875b1236 0x357444083990916 0x21fc58788131106 0x7a440580fb1056))))) (q (q (q (q (w 0xe66649888883d3 0x18744f641e983d2 0x3b246e4462f8f22 0x1b1e72e8a008c73) (w 0x13d40f4473390ee 0x19441a80048fdb 0x332c77f814d0826 0x10443bc8aab011e)) (q (w 0x2dec48a8da112a6 0x21ec4428329022a 0x357444081a703a2 0x1ef2047c47510f2) (w 0x32b42ee87a90d2a 0x104e2cb82c90916 0x2224047873310ba 0x11d443c888104aa))) (q (q (w 0x357443f856d1016 0x280426e87e2811f 0x7a4274808e84ab 0x11f41f989d4811f) (w 0x1fb42ac808e88fb 0x14c42558964811f 0x267429d86b489bb 0x1cce44e86b71b86)) (q (w 0x1a435586fd01d5 0x43c08a878f00e6 0x1f5c2a189d5133a 0x1e823f1c5910916) (w 0x142433c812f1c0a 0x21742e385a91c12 0x11d443c81d110f6 0x16446ae88810916)))) (q (q (q (w 0x1b4c5e5412f90ee 0xb2454986b500c6 0x164424581a700e6 0x21dc1d8812e80c7) (w 0x21e46ae888100c6 0x332a031c87b08ea 0x1de4555883d000a 0x245435a841100d2)) (q (w 0x18c194811507fe 0x14cc2c8848b110a 0x22040d387e30a62 0x74423a88791aba) (w 0x204c405839910f6 0x18e04788830fda 0x7a403184e910fd 0x23e04b89ca80c7))) (q (q (w 0x3662097c62b0cfd 0x28cc50641d18d26 0x4ec15541e984de 0x13942c1867e8557) (w 0x11d632486a48733 0x378a07bc0f71d8d 0x16b22c1c4d91dfe 0x1e862b1856903ea)) (q (w 0x2cb23f1c3910d61 0x215455b47ed8b86 0x202e6b886b7095a 0x196c409c3911b01) (w 0x189430e84ab065e 0x44472a482b977a 0x20d62908cda8223 0x98a42ec4331e41))))))) (q (q (q (q (q (q (w 0x98e2ff860704ee 0x370c0a183490e29 0x18c44542779716 0x5fc0b38a0880c7) (w 0x201679588048693 0x18a3e4c7c900c5 0x110c52748779426 0x21ee07a8bd290f3)) (q (w 0x322243fc8590009 0xc9a440c5590b32 0x3612441cb2f1a5a 0x1b6407486df0722) (w 0x840f386f90dee 0xdc416c8dee8db3 0x1b7e28c89e285b3 0x294237ccddd0335))) (q (q (w 0x3482442c97b057a 0xb965ae82e50736 0x27ba444c0d500c5 0xc1c66a43038606) (w 0x245608f87729117 0x257608280f30ee5 0x153a4dac3651991 0x2d3c789454f8396)) (q (w 0x8bc65c8dee9397 0x27b617f8d9293c7 0x4d609e81350ee5 0x27be026804b0681) (w 0x3a42500cbfd00c5 0x39aa506cb0f0986 0x6bc0c24a138ada 0x1fbc4b78a43069e)))) (q (q (q (w 0x225c0f88c8d006e 0x13d427884bd101a 0x32644f0850508b2 0xda4509889f0986) (w 0x15642d180e31146 0x223c5768b0f105e 0x7cc03181ef1dda 0x13d428b4037941a)) (q (w 0x2c3c50681f3006e 0x38c47484037912a 0x20be2cd855908b3 0x190444b49e183fa) (w 0x284e71b83c2941b 0x1e342598ee102d5 0xad416687ef134e 0x244450e85091426))) (q (q (w 0x12ec680896e82d7 0x16fc2b183530982 0x228c031836902d6 0x223c0d385dd1d5a) (w 0xdc27a880d168e 0x32343378ec909d2 0x227c245859b0ab2 0x5ae5878a0d1602)) (q (w 0x38e42b2828b105d 0x2c04715816b03e6 0x3ab42cd8559006e 0x10ba01bcb0f09d2) (w 0xdc576416b81ce 0x13d4209880c806f 0x341c4478b01113e 0x217c2cd8a0d161e))))) (q (q (q (q (w 0x326c4df4037806e 0x32342ee848b0b2e 0x328a145c59b0ab2 0x3a2a1ebc22907ae) (w 0x156455089f507de 0x39466e442f8b36 0x10bc3b944c18632 0x21d2217c5590ce2)) (q (w 0x2ba4651478d8826 0x269e5b48d40905f 0x52506c40b1045 0x19c43278ec916d2) (w 0x1dca527c0d50ab2 0x15643638a4f105e 0x33d42a0482f9602 0xabc12284e494a3))) (q (q (w 0x4d43b9830f096e 0x1564646882f097e 0xcf2122cb010b36 0x7a45a0863309b6) (w 0xabe2cd85591d6e 0x175c5808b0f03ba 0x136e12283ed1932 0x28d41e1861f0f09)) (q (w 0x1e160d3878d06d2 0x2d6c1b481a91425 0x25ac3c28a0d0fca 0x7842df8c8d0bba) (w 0x3540318e9103ea 0x166c1f68c9909ea 0x2c3c1228b010ab2 0x2d2c567896c8f0b)))) (q (q (q (w 0x21c43ff8369104a 0x7d40f08785120a 0x7fc06a80631d22 0x28842c483ed09ea) (w 0x15642cd80070852 0x2c3c12284db1602 0x31c0c6833c8f0b 0x2d543198785019a)) (q (w 0x162411281e91682 0x7d401484db1442 0x26e464c8e910bae 0x1564214845b07da) (w 0x7741da85390b36 0x31e12280071602 0x27d20c6c46f0941 0x2c042cd8559018e))) (q (q (w 0x95436340c7848a 0x31a0f4c5591aca 0x331a063c0371d5a 0x12fc5e6830f096e) (w 0x17fa112c59b0ab2 0x28642df823f13ca 0x16241f781ff1932 0x19c41eb8a210ede)) (q (w 0x166c2ac86730cde 0x2bb476485970bba 0x122c0f4886100e6 0x166c2ac8c8d1166) (w 0x193c2dc8b9a848b 0x133c12242559466 0x1d843df828a848b 0x914205880e8517)))))) (q (q (q (q (q (w 0x19bc11242458b36 0x255c21742258aca 0x12bc71985f104aa 0x91445484bf09d2) (w 0x166c2ac8c8d006e 0x3bb458081dd018e 0xa1c1578b0e818f 0x9160ee8c991d22)) (q (w 0x1cc2cb8ac5135d 0x239c45588170592 0xfc458784ed10d2 0x15642c3858503fe) (w 0xf8c776859b125a 0x156411242af848a 0x33a2112cd0d0b36 0x89422a835b1286))) (q (q (w 0x4ec15784e913e6 0xdc063859b048a 0x91630f8c4e844b 0x1dca157cd5d11d5) (w 0x15641f489f5149e 0x1ef4300435b8b36 0x32642df85970d2a 0xb242ee8ca306b6)) (q (w 0x3bb445588e710d2 0x7f40038a2087af 0x35464c8e91050e 0x19d41ad43ed9d92) (w 0x205c1eb8c6f07da 0x344c2cd85590b02 0xdc06382250b36 0xf5e27888d286b7)))) (q (q (q (w 0x1f4c3b9830f0679 0x102c1ad43ed83ba 0x145c1eb435b8b36 0x894587835b0816) (w 0xdc06380d50b36 0x3564ac8c4e818f 0x31a112c1b31389 0xde01b81e91602)) (q (w 0x252a063ca2d09b1 0x198c13541e98436 0x2404399435b9846 0x284a1ebc0e701ca) (w 0x11440c6442f859a 0x3c1c453815e897f 0x13b61b5871a89b7 0x189430e80d50631))) (q (q (w 0x91418c40d586d2 0x16e62688514848b 0x50c6e18da114d5 0x16fc4b8467181ca) (w 0x42c62286b48ceb 0x1a56245807309c2 0x1cc0d382c91545 0x48403e826a8d8f)) (q (w 0x704783815f1902 0x372a135c0fb09ea 0x29bc0c44733873e 0x1e360718a7e8f0b) (w 0x32f206ec30b01b9 0x131a3e9c9c5015e 0xf42412c4f51ab2 0x41c612482f9b9a))))) (q (q (q (q (w 0x2cd471548a780c6 0x35ca475c1071c52 0x86c0f48e4905aa 0x41c0f58e291762) (w 0x168c2b68b3f11d6 0x2406692867e83d3 0x59c31a834f0309 0xa1c59e826f097a)) (q (w 0x3a44685845b0a56 0x9544c28b9b06a6 0x15645808ec91c56 0x29f42d1856d167e) (w 0x21f42ee8e7e84ab 0x31321a7c037191a 0x145c12a423d847a 0x6840d287f103d2))) (q (q (w 0x952496c141099e 0x50418982130dae 0x9540f4806284ab 0x38520f4c7f1099e) (w 0x33dc0ff803b0ab2 0x8d42b682fb0662 0x95601b8115099e 0x23ae03181f311d5)) (q (w 0x2534437870304aa 0x1e6c60288b31c3e 0x34a437086eb1242 0xca406b892d03d2) (w 0x2a9c4578037022a 0xcc4732831883d3 0x45439b872b1abe 0x38bc765425585f6)))) (q (q (q (w 0x21bc168492d8016 0x2e941e182730e36 0x1ba44b38745062e 0x1cdc4908995124a) (w 0x39c07281a70e62 0x1d9c32f42d186d2 0x2e94218871b189e 0x9cc29989251236)) (q (w 0x2b2448b86e30dc2 0xfc024814d1a4e 0xe3c168833118fe 0x35c1b489a90722) (w 0xbec0d381150652 0x10ba01fc0e701ca 0x27140d788030916 0x16fc2eb85050a56))) (q (q (w 0x3b241a985dd1ba2 0x24fc482855917ca 0x168c4d4838d14fa 0x7a401f80e3034e) (w 0x84c2b68037046a 0x2f2217c1410626 0x248436683310086 0x373437086e70d66)) (q (w 0x35c0378a9b1a52 0x10e24581a70652 0x1acc0d7803b06b5 0x23fc19480d71b9a) (w 0x77e0ef8d5e8ecf 0x23fc3b380431005 0x1d9e2f789008087 0x3744482852b0085))))))))) (q (q (q (q (q (q (q (q (w 0xe3453e8767127e 0xdc17d811503be 0x10e0a083130426 0x14ac40181af186d) (w 0x1d9c4828dd1059a 0x61a0efca7d127e 0x14ac04f81890316 0x62e0578ba0830f)) (q (w 0x24141668803035e 0x37740c38dd1180a 0x15b459f8a7d03be 0x1ba40a6805f056a) (w 0x10c1db8d5f0e6e 0x168c217835f06ce 0x39407181a7022a 0x8d40f4803f01ce))) (q (q (w 0xc4c109856d006e 0x29f46e8403f8282 0x14cc29887210876 0x1bf467b80490746) (w 0x23fc6e686d10ece 0x8d419480d70ada 0xc4c10981a70b46 0xe3417d83310282)) (q (w 0x24846af838f0722 0xdc08a8ccb0dc2 0x61e1b48cc88087 0x26543a68adb0086) (w 0xfc66586e30dd2 0x7a40d38037022a 0x1c6c1c8820a807f 0x69c19480d710de)))) (q (q (q (w 0x24943a68bba8087 0x77e1b586e30dd2 0x7a65dc8aad1829 0x2aec4b3838f0085) (w 0xca406b874d1c7a 0xe3c18043b7834e 0x82c13b83be8603 0x5341db832901ae)) (q (w 0x10c3cd87390dd6 0x82e08a81a70602 0x82c1c883a91b99 0x246c0a68eff0082) (w 0x1e6c3c787390dd6 0xc0419480d70086 0x3aa213bc115034e 0xfc47543a986be))) (q (q (w 0xede3748254807f 0x56201fcb47007d 0x102c40f442f922a 0x3aea38dc5a31602) (w 0x3b7c38a4901859a 0xe441c782c50042 0xefc1e18319062e 0x1e3c3a7872d1236)) (q (w 0xca406b85430f36 0x1b6248ac48b05f6 0x13624a1c739058a 0xd2a4a5c11907f2) (w 0x22120b0c1610c8e 0xb143308bbd0b82 0x28940108d708697 0xca406b8a1b07a2))))) (q (q (q (q (w 0x3734442c36905f6 0x143429e873f0e42 0xca406b82c50696 0xd2e298853306d2) (w 0x1c0c36d8e0701d1 0x1efc1be86048e07 0x377c3ee89430e06 0x8439c850d0b82)) (q (w 0xbec3968319062e 0x1c0c213437d86d2 0x35c299853106fa 0xc5c01087390652) (w 0xda417d872d0632 0x142c322888c86fb 0x223640d89148e07 0x1e7403f8da90129))) (q (q (w 0x27140c08ba302ca 0x2562958099167a 0xe3404a87671a81 0x6844a18a7d077a) (w 0xdf448087e5111a 0x19542d182350ada 0x1d3c18b881b0bf2 0xc6407183130e36)) (q (w 0x203c1b482fb0e5a 0x122c01b803f168e 0x141a04ac03f0e36 0x12c466380df0a32) (w 0x15941a9866f03e6 0x16fc2ac8be51d92 0x387c2d180370652 0xd2c69b897a86fb)))) (q (q (q (w 0x142c30e82c5057a 0x19844588c4f0c0a 0x35c04a87c506fa 0xda424580370652) (w 0xdf4330850d19a6 0xda404a877f0fc2 0x2565a3880f1036 0x17c468584c31c51)) (q (w 0x18c553834b995a 0x168c56a8815012a 0x25655384f1102e 0x2a9c278834b102d) (w 0x208c04a871a8697 0x2b5440a834b0a2e 0x8435940958b46 0x168c20580948697))) (q (q (w 0xdf658088e6812b 0x205a1dec681191d 0xc0c19945078c82 0xc0e19480d7065e) (w 0x2b8a199c5ef0cf9 0x15646158d9700a6 0x19cc3b380370652 0x15b46eb859b17ca)) (q (w 0x2542838b0f09de 0x181617d8d9a89df 0x11b62f7846d1345 0x13be2838b1309dd) (w 0xca406b836d1c89 0x19be27a8b0e8a0f 0x15fe2bf842d16d1 0x203a38dc2650622)))))) (q (q (q (q (q (w 0x22362cd866f1a0e 0x30ac0038a7d134d 0xdc19483130bde 0x32b42cd8559012a) (w 0x29f46a0409589de 0x2df40fb85650bae 0xed400d85ef0be2 0x32b42cd8559111a)) (q (w 0x25604a806309de 0x3c62277c4b11d3d 0x394c4b7488d836a 0x2afc74849158be2) (w 0x25633780949287 0xdc19487e90b01 0x25ae19080628cdf 0x1ce43028b9d1cf5))) (q (q (w 0x25be17d832901ae 0x6d463d8893085d 0x2567778094885f 0x66a113c2271511) (w 0x2fea4b8c0ad0766 0x5944b88b7d14de 0x2c71040f181e2 0x268e6a783dc92e3)) (q (w 0xf0c5c188f7056d 0x21b47548870934f 0xdd411349a7934e 0x89e0078a6f070a) (w 0x219c438827710e9 0x2c9c51e427790da 0x254c34e82ba93cb 0x21d43f583011b42)))) (q (q (q (w 0xca406b886d10c2 0x1b8c422469d822a 0x16ce00885b293e7 0x15644a149f5802a) (w 0x13c41be49438b36 0x322c031437d961e 0xe1448a8580941b 0x18ec1938b351ab2)) (q (w 0x2c9c2828a3c870b 0x3b244dc83530cde 0x166c53e85f90ab2 0x14540d187f90342) (w 0x23ac434807306fa 0xdc27488d3022a 0x13c44558095141a 0xee47474581961e))) (q (q (w 0x78417c8aa305e2 0x16041af83270642 0x1cc2cb82c9020e 0x22ac03188eb10d2) (w 0x13c427488d3022a 0xdf401b8095161e 0x1cfa190c59b1a0e 0x150c437850d1016)) (q (w 0x248419480d70a8a 0x1c844d3437d9236 0x2b3414586e68773 0x3bb4459886100e6) (w 0xdc04a81150642 0x10c20888d88b03 0x1d34555832901ae 0x202e375879b0dd2))))) (q (q (q (q (w 0x202c774859710d9 0xdf246cc6e70f7e 0x1941b582c50f2e 0x53477f827710da) (w 0x122c46c8149159a 0xc044a98da1099e 0x37346ce437d822a 0x1c8467d82b706d6)) (q (w 0x1ba4613874d0876 0x21c4566876714fa 0x1604180837d11ee 0xca406b856d12a6) (w 0x24fc64581151b42 0x18dc1908095006e 0xade0318b0f15da 0x241445b85970d8d))) (q (q (w 0xe140f082b710ea 0xdc08a8eed127e 0x322c31b82f7020e 0x254267806315da) (w 0xee215bc321161e 0x16cc13b843b06d6 0x33c3b38a7d127e 0x1941808953000a)) (q (w 0x3bfc430886d10ea 0x1b840a48acd029a 0x368464582b70e8a 0x35c2b68aed0c6e) (w 0x45477680630652 0x2c3c04a84cf006e 0x367c53842778642 0x2e6c29580990312)))) (q (q (q (w 0x41c190876714fa 0x6943f881a100c6 0x2541908277034e 0x247c5e442779dda) (w 0x9da15bc53307e6 0xfc04a42778b36 0x9de13b832105ef 0xdf658784e910cd)) (q (w 0x236a1c2c4130129 0x2c3c1be838509d2 0x22a21bec2770642 0x9dc1be8b0f09d2) (w 0x167c49f42779dda 0x9de475832104ee 0x2bb2190ccad0641 0x9de19082770ce6))) (q (q (w 0x2762190c01112e1 0x20fc647437d868a 0x244461543858d2e 0x27d21dcc559000e) (w 0x1322209c51b0a5e 0x654065452f87c6 0x3343c68b3c832b 0x1cac3fb86e9035e)) (q (w 0x284c18b82b5059a 0x116c29585bf03c2 0x29f45f383531286 0x69c1da82fb0626) (w 0x166c76489b906d2 0x18e446d848b0ab2 0x3ab446f8cad0bba 0x234c01b809504ee))))))) (q (q (q (q (q (q (w 0x2f9a22dceef0c82 0x1fa46ea800716d2 0x3b243468b47074a 0x9dc18980370652) (w 0x234c656859b0ab2 0x3bbc22d88a90c82 0x19744ac8cc888b7 0x167e6e1814c8b03)) (q (w 0xda445786a1037d 0x31fa0dfc27706be 0x1ce437583311c1e 0x2e942c087e101ca) (w 0x964471886d037e 0xca406b856d0b6a 0xdc08a8ead05f6 0x96604a845b04ee))) (q (q (w 0x24d22d9c6451b71 0x1b8449083310532 0xc07289230292 0x11cc2bf400385f6) (w 0x2784132831115c6 0x9dc1898ead000e 0x133c2cd87e9001a 0xdc194855908b6)) (q (w 0xbde17b845a84cb 0x524513850d0ce1 0x1cdc3748967029a 0x32b413281ff0662) (w 0x35c4a982f710da 0x45413b82fb0652 0x25422d85f9006e 0xc46320886885ef)))) (q (q (q (w 0x33241be836d0da1 0x1bcc0a486e3132a 0x2c9c67b89ff0dfa 0xa6470a85870076) (w 0x15b46af833103fe 0x9dc17d832901ae 0x25422d8115099e 0xdf62ac85a3006e)) (q (w 0x2d1c2bfc6411155 0x10c453284c106d2 0x265417d8ae307e2 0x1943be8731124a) (w 0x1ba419480d7029a 0xbdc188837d0e6e 0x45413b85f903ba 0x19ce04a845b006e))) (q (q (w 0x94234bc4f11a29 0x22ac17581c7052e 0xda41af85a30ff2 0x12cc3b9429784ee) (w 0x77414b89110d2e 0x9c40f08458852f 0x88414b8cdd13f6 0x19407180e50ce6)) (q (w 0x5340a4805f00de 0x1cc439b89950dd2 0xbec19480d706fa 0x77401b81151d5a) (w 0x168c04a845b0bf2 0x156413b82f70622 0x6fc0738580852f 0x16bc2da88e304b2))))) (q (q (q (q (w 0xa5c04a8277006e 0x17e40ee82f70622 0x12b40b180d2837f 0x2ad40f2815307aa) (w 0x1c5438c8ef30dde 0x80448d832901ae 0xbec08a89210662 0x58e32088e281a7)) (q (w 0x94c28742599dd2 0x1adc3c1831f10de 0x17040728a470d66 0x22c469d81e50cbe) (w 0x34c1b284350c8e 0x1e6c75e8b9d04b2 0x265449289210f7e 0x1b8c37086e70dd6))) (q (q (w 0x6fc0398597029a 0xbec19480d70ada 0xdc04a845b022a 0x34ca0dfc2770bf2) (w 0x10f425589bf07e6 0xc7c3a987c707ce 0x170407286b30d4e 0x22c466481e50cbe)) (q (w 0x34c1b284350c8e 0x24843b08ebd173a 0x1b843738995124a 0xbec19480d70dc6) (w 0xf9a129c59700e6 0x1efc5998609088a 0xb2c24785970ec2 0x197c2e0850e84b3)))) (q (q (q (w 0x6ac12c87dd1162 0x24ea0d5c64706ca 0x178c535850d0b82 0x12ac0d5848b056e) (w 0x1e0c18f87530f8e 0x1acc35386f10f62 0x2e741c786f3148e 0xca406b89211abe)) (q (w 0x4542cb807305f6 0x94c42280e701ca 0x26fa0d5c64704ae 0x95e15b850b13be) (w 0x1acc26a831f0c4d 0x143c1fc84ab1b06 0x197c3a98781087a 0x2f1c2fe824084b3))) (q (q (w 0x96435383f9040a 0x22c432f85c104ae 0x6ac3ea87050eb6 0xca406b83650c8e) (w 0x4542cb807305f6 0x94c42280e701ca 0x291c1fc843c8357 0x1d6c1208db30ea2)) (q (w 0x35c069881d0e0a 0x8162cb80730652 0x78c75e89bb05e1 0x81212bc5970582) (w 0x6ac42280e701ca 0x6ae17d825704a6 0x122c1a7853d1275 0x58c0df845b012a)))))) (q (q (q (q (q (w 0x16d42d885590b36 0x15b42cb81ab0b5e 0x9dc22d8095006e 0x15c0ca4163837e) (w 0x99459380a71372 0x19bc76488610fd6 0x15642cd8cad007e 0x58c0d081dd099e)) (q (w 0x69c22d85390bf2 0x65604a81bf034a 0x2d1c68684f110d1 0x27943cf41ab8d1a) (w 0x175c29589c501e6 0x29f41a989f50a0a 0x19044dc87f91222 0x15fc0d18ec90622))) (q (q (w 0x6542ac859b0356 0x3ab413b831302c6 0x2540df81a10bf2 0x16042d9872282c7) (w 0xca406b80d51992 0x2784006871a81ab 0x65676483b91856 0x7fc198828b0e69)) (q (w 0xbec11a807304ca 0x17e401b811504ee 0xabc656845b012a 0x21d20d5cead02c6) (w 0x25422d81ab007e 0x58e7568163055e 0x34e17d8ebd01a5 0x3af46648ef30e29)))) (q (q (q (w 0x6ae17d832901ae 0xca42ac81951959 0x166c2678ead0626 0x25401f803704ee) (w 0x116c267863908b6 0x2c0468988e6806f 0xde0b1859b006e 0x138201fcdfb185d)) (q (w 0x35da04ac4b70266 0xe3c3f14163840e 0x2444f1833a832b 0x4dc64f8b411516) (w 0x209c4fe83a7151a 0x8ba0dfc307006e 0xc3c19e833f075a 0x6fa102cc9f0eda))) (q (q (w 0xdec03141bf835e 0x95e02b823084a7 0x3b4212cc8271969 0x1a3412c42658b82) (w 0x10cc25a889084b3 0xa2e1f789cc84ef 0x6c41d281330d51 0xb060828f22852f)) (q (w 0x2fd217bcbd500c5 0xf5c0a44311976e 0x18ac264431f913a 0x634015867f067f) (w 0x1a4073814a831b 0x30c0278a14869f 0xdee13680970d5e 0xdf661186630ed9))))) (q (q (q (q (w 0x11021dcce2f1e45 0x82c66543d59b06 0xdc439420b822a 0x110627888728867) (w 0x311c60984391021 0x202c2088eff139e 0x2efc2208869034e 0x136431286210956)) (q (w 0x20f41fb885507fe 0x218c219886b1c9a 0x219c08a887110da 0xe3c4d0891b1242) (w 0x143440844338722 0x1e6c42380430e42 0x69c37486eb0e9a 0xb140214441871e))) (q (q (w 0x122c3c787b90c12 0x3604267886d0866 0x69c08a89530902 0xe44438838f10d2) (w 0x12a4297443390c6 0x1de44e784d7082e 0x218c1fb848b0822 0x454240895310da)) (q (w 0x5240718433034e 0x21c44a984810882 0x69c08a886310da 0xfdc075441190d2) (w 0x10ce32389ec81d7 0x18a220c3ef0ed9 0x41c03144458afa 0x116e430836908b3)))) (q (q (q (w 0x12de21480371afd 0x245c02f8d35150d 0x69c0318827022a 0x217a297c25910c2) (w 0x1fac04c852f037e 0xfdc2458c5710e2 0xdc435854308f6 0x69c0a0845900c6)) (q (w 0x14be433825910c2 0x42c08a83a710bd 0x246c42485828afb 0x14bc3cd878f0dd6) (w 0x11642be895310da 0xdc43580630876 0x219c12c8861034e 0x15fe01b8c608a5f))) (q (q (w 0x6fc0c483a910bd 0x1ad454e8099035e 0x21ac436848b0b22 0x21840d38141006e) (w 0x21c20dfc52b04b2 0x14cc39081bf1926 0x15f44a9886d10c6 0x15fc12c8861034e)) (q (w 0x21d421d84590a5e 0x6fe25b886700c6 0x18fc2af852b0999 0x202427a845319aa) (w 0x116403181bf0753 0x11641d48062837f 0x368441e8f248753 0x69c2be8953029a)))))))) (q (q (q (q (q (q (w 0x1d2448d8aab0752 0x18c22c81bf0e8a 0x218443a886d10c6 0x12dc433843b04b2) (w 0x3b820dfc03710d6 0x114e42a83a98952 0x10742c783e91865 0x1b9c01289950ec2)) (q (w 0x39c5688d950dc6 0x109c535889d1b86 0xda421d886d10c6 0x14bc1d4890a8a5f) (w 0x96443081a708a6 0x21ac41e83f70a56 0x142c26e43a9806e 0x22746e18ad088a7))) (q (q (w 0x3baa2bfc42714d6 0x15fc2cf45818a66 0x1bac4b3858114d6 0x20f41d487e10fbe) (w 0x114c21d886d10c6 0x96443081a707ee 0x5321d4c03710d6 0x14ba2bfc1490ce2)) (q (w 0x1e3c2c0857f021e 0x1ddc48d86eb124a 0xfdc22983a90efe 0x21ac21d886d10c6) (w 0x96443081a7006e 0x14be4318dc28753 0x1fac04c81af1479 0x1cfc2a1847b0172)))) (q (q (q (w 0x10ec43688630a5e 0x97205cc05f021e 0x142c312801d1216 0x249435f8319063a) (w 0x1d143a3891b132a 0xbf438a425d86d2 0x1e6c396831904ea 0xf0c14a80b90a5e)) (q (w 0xdc435825d11f2 0x9644308369034e 0x43c431886d0876 0xbf414a87ae8173) (w 0x142c47c83c30c4a 0x246c3a6831915b6 0x1b8437489950d7e 0x9760d383690dc6))) (q (q (w 0x9740a480b9029d 0x38c08280f30eda 0x21b443181a70752 0x218421d803710d6) (w 0xfa426640b984b2 0x13d407d82758a56 0x6fc43380b91012 0x1e8a05cc4b710ea)) (q (w 0x3e403141bf92ce 0xea60828f1c81f3 0x244c03144b7904e 0x67c0b7819c8a5f) (w 0xec44d4885e82df 0x1db4059816f071a 0x11640d3810501e6 0x219c4308a7d1bb6))))) (q (q (q (q (w 0x1afa059c25908b6 0x3ce371825d0a1a 0x21ac436886308b2 0x116c4338861006e) (w 0x2ca0cfc25901c6 0x38c0cf81490216 0x12dc12c8861034e 0x2e443a80fb1012)) (q (w 0xc1c5468b6c8167 0x122c53c419f8d12 0x3464099844088b7 0xcd605983350aae) (w 0x2592185c30b00c5 0x13d457a444198da 0x15f4220880906be 0xfdc4b280c70952))) (q (q (w 0x31e031803710d6 0x13d4640880502bd 0x209c0d081a71012 0x12de031825910c2) (w 0x18c27a8b3b1049 0x69c12e814e8aff 0xc5c13981e68b03 0x1b6c37d80e905fe)) (q (w 0x319c42f4273884e 0x64010876d13f6 0xda4436886304e6 0x9ce404825910c2) (w 0xa5456d8eb30631 0x28a218bc3bf0786 0x9ca2c1c6450a16 0x1cb41e1831707ae)))) (q (q (q (w 0xf8c20b87650e9e 0x131c2668ceb0c66 0xfdc284825910c2 0x109c535803710d6) (w 0x21b428688630a16 0x1604034831e84e7 0x13d440483d704ba 0x21c4726848b04e6)) (q (w 0x964430803710d6 0x218c285842714d6 0x217a12ec86d0a1a 0x19f41c683b1110a) (w 0x29ac12e86890bd6 0x218c53e8ddb08be 0x142c12c886110da 0x39d212ec8670a1a))) (q (q (w 0x2a7423d81af1a6a 0x245c356887100be 0x9ce1fb88270fae 0x25c2388c9f04ad) (w 0x31ac06180cb0122 0xefc1e1838d056a 0x370c41e877f0e9e 0x21ac413886300be)) (q (w 0x2bc12c8861006e 0x17ac24b8c3484af 0x1ad42c78e4d0d12 0x21ac1fb882704ae) (w 0x67c42f4257806e 0x7a435a869d1c9a 0x21d441387eb153a 0xfdc059825910c2)))))) (q (q (q (q (q (w 0xcd4433803710d6 0x7a40d7825683d3 0x29f46ed82730a76 0x20242be8da114d6) (w 0x218c12e80630afe 0x2e401b886b10da 0x1424059833510ce 0x95e43a850d0a16)) (q (w 0x2df429d8ac103d1 0x25ec6ed829104e6 0x20242be8da114fa 0xdac1b180630afe) (w 0x218c12b835f06d2 0xdc435882710da 0x219c05c825910c2 0x142c28480b3066a))) (q (q (w 0x30a0f4c8750a1a 0xc43e94257950a 0x1db41be8ddb1392 0x3b44c684cd09de) (w 0x1fac404831309ea 0x6840d481a7096e 0x964430850903d2 0x95a0f4c0b30172)) (q (w 0xc4c3b689c90062 0x12dc07684cd06fa 0x202427a898d0342 0x21840d487eb034e) (w 0x30a12bc0b304b2 0x5dc13e897518f2 0x2d5469e425d812e 0x1db403e80c31802)))) (q (q (q (w 0x25c12e817f02ca 0x2bc12b898d04c2 0x69c40480b309ea 0x21840d487eb0342) (w 0x273c6c6417f84b2 0x197c43883e30fb6 0x190c16e847b0992 0x17d4159894f0c56)) (q (w 0x31ac1378c5d1c92 0xda40bf8ddd1a42 0x2bc0f4886b104e 0xcd4433898d0462) (w 0x2cc27a84db10ea 0x1fac0d081a71012 0xdc12c88610352 0x5644498c5c82ff))) (q (q (w 0x2cc27a817f00c6 0x20240d487eb0342 0x5fe12c8861034e 0x5fc6ed84f509dd) (w 0x96443081a71012 0x19fa0bfc0b30172 0x29f46ed42318c9e 0x2d64650820484af)) (q (w 0x1102102c037060e 0x218406383f706d2 0x31e01b886b04b2 0x57c0ac810118b9) (w 0x32fc36c425d80c6 0x1ce449286bf14da 0x15143cd87910e9e 0x217c0a0886d0906))))) (q (q (w 0x964430836916d6 0x9ce0d684f504ba 0x21c416ec68919cd 0xe346e6831f9022) (w 0x14c439f8721110a 0x21b443180c704e6 0x117c433825910c2 0x13d412e8b6b10be)) (q (w 0xc7c62540c7835a 0xe4407380e505a2 0x26a41808d3b071a 0x21b4431811505f6) (w 0x21841b4803710d6 0x95c063880904b2 0xcd443380b30172 0x9760bf887503d2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,144296672407940112621859237044169738469395),(2,2435204416456364179460),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(13,12886237208),(22,66498447197157976790220944),(26,136903963369634),(27,2040039),(31,1153058959668330695),(32,103374594950219900188172295),(33,479138344104290253687573979663012788011033),(41,104464813072519),(48,10330320810210796642311),(49,1474612),(54,89464680084040120937947153),(68,92369178460297),(69,131956429430928),(71,8892267487368991350926),(74,14497276051),(89,9298280501825806016552),(91,113260906021007),(92,9298280522168046198824),(99,338956798501016738165090350879020629164064),(100,7674638256168252833927),(104,108099036849946628),(105,68627642574071256218709179482255990809),(106,1393943594504892062658823270782897189606858772),(107,1491011),(108,1080969473349263401),(110,103366241058963),(111,100067639189659),(112,14429888659),(117,1022627332334852472087108829224),(118,14765203603),(119,136349710737557),(120,815240603734532241),(121,3133424859191373293143475735843297000618663956),(123,7969714099905612619909),(124,10268876852),(128,972877035583119493),(132,15570739333),(136,1261038133911388167),(141,103366625956763014963183620),(142,25994340335139282386731012),(149,824242854582845526),(151,15973638334),(154,1080982120351064196),(163,257515709270439689015296950280),(169,421967749017621098016838501415330152333316),(176,8377333402272549395711853521682450),(177,89464680079549716725309476),(180,1080990369104511136),(181,2150158270771006118239077379776518),(183,104463672189070),(191,9298280501822315888673),(195,11363757335096324431892),(197,7637744775168665985160),(198,4868332967303706669162068664459397),(200,76472675419209087589687429),(202,14352044306644888641580),(207,9187564016835014967444),(213,422001312795365075836505977658005979996185),(220,87970997067791),(223,1932097572630437905),(226,1013428674287050900),(231,136905372795073),(232,123709756547255),(233,9445872508950931800237),(234,548888),(235,106115020169369),(238,1966243),(239,10367633169960086642720),(243,1315075283132653572),(244,9298280501822316322856),(248,4169256927621164466193),(254,810742502202318980),(258,9187334333254019121192),(261,381137022431059976210122092724862566367257),(263,3800277004653611393031),(264,10846928735012546469897),(265,76473081297118850762317849),(266,262470492369517728868474404903),(274,623989789994617163968484114572),(275,8523413684433934786695),(277,819750800968704134),(278,1035927981531660455),(279,1035923583082487942),(280,15973703870),(281,2089328375840462830992616904319001),(286,56826646987983072070371289755791048708),(290,940927521757171778295085572116),(297,12953559092),(298,8681180827412480528035263201615892),(299,113263389245480),(300,136902151045160),(301,8376892688969767052951997208797193),(302,76171513870928412766806056),(303,3910993502292410744876),(305,500914421684389411279827512961182669799440),(306,812186593374793230412621152326),(307,2535558721303479567159450793091080),(308,123709890871459),(309,1121496922798039153),(310,15436669071),(311,102266259734690),(314,14497194132),(315,126458535805143),(324,8117418667880270217364),(325,118761685418117),(329,13577312602188096593959),(331,14429986963),(333,7464659628803211030386869069488136),(335,13208337187766832455727),(337,105016045478050),(341,1153053460432142519),(342,16174817442),(343,138555176222816),(344,1040455773099253903),(347,3837359664329499262984),(349,20771337609743961784390301034488209425),(352,14765711493),(353,122105418783589787157012497),(359,116010758881319),(364,544751954929962657785800917128),(365,1085473625552068770),(366,136905372590270),(370,7121240438657111957646),(371,28317776302989068642130713966038496449290116964356),(376,10920940892388331913241),(377,15237479035876493942822),(379,115461875015732),(384,4611978784842451255318),(385,767554863178799545422083964932),(386,75868876875959185482023074),(389,12013690932),(392,7464694291124163338986240199745558),(395,3568538477255042852988783921808678113652244500),(400,981900731069595794),(409,140752992198846),(410,9298280527665604337704),(411,34155733486817281692606484),(412,968382783818195111),(415,138003206406292),(420,477902286077293923822149443724),(421,14942159957622517809158),(423,1261037034399776773),(425,1062977070576648398),(426,118211594543239),(427,7047480494406606536852),(428,118210654806169),(429,8117414157132810469489),(432,14905446628856040955950),(440,106115557081250),(441,1139516821281816738),(443,139100905914530),(444,106115020243117),(445,8486398587000874860689),(447,1117013667558613167),(448,16980123821),(450,9335174021314072199254),(457,3910998008641286946860),(459,869299743725289634),(460,75566387090065758589608086),(461,106115691282594),(465,28412966809682178847457300),(467,100617461874836),(468,136903627391125),(469,633893611654915903385171763360),(475,5699666615675684975715017262571540),(476,118211325624453),(478,139104932823202),(486,9445863475361384513696),(487,9445602263833949544608),(488,19647332235249081641074710),(489,8276134276314787336632057165553712),(490,517282369375194297971451155817807286337568),(492,26106183779),(493,887298196832829572),(494,896305396087570564),(495,950348591616016516),(496,124804368744580),(499,178125984538628),(502,72542818049827336828797060),(511,3837386685925652897799),(516,126458200178887),(517,16712007833),(518,126457663250566),(519,71939572733229025648033926),(520,2676394344740759408053900387389415237148278809),(521,139104328851662),(530,192420978090061),(531,15053020595190753755202),(533,923326993851793540),(535,8855410032416167985297),(536,1540298698364862486),(537,126035128822244115048996883),(538,1387177408666705956),(539,31435871731111196889522198),(540,1477237858623922246),(542,12102523335812036231172),(544,309514329740872988338835390496),(546,15101255732),(548,139104395952290),(553,4612122917624860950560),(556,1220660),(557,13023910279977951084612),(560,886471457437845056170932953120),(562,180326886932547),(565,13577312602189103489072),(566,1153048512227303590),(570,9482756993748729331904),(571,968387732090126486),(574,31435650401716857225871368),(576,34155954870289456265691158),(579,12987016787981905797152),(580,8194355942810861777645007886712854),(594,1139547611029438518),(595,18777455051249496808386898365258080264),(604,123708011364494),(607,1080995317242536077),(608,6247145584145743035067464222449670),(622,3579082731498989207584),(629,14563328024),(630,123617277219031559224901678),(631,14698610836),(635,26643054691),(641,1000352269977598010409617891360),(642,138554573168781),(643,2535563662182935433296210846433284),(648,37480611536681379444654146),(649,123709756448921),(650,279794096136858633875023380488),(651,1139537711398584407),(658,16980222140),(659,108097937136992260),(660,1540282755446136851),(663,104465886789684),(667,32040039506532928642973762),(679,140752589619393),(680,9445818456959310487712),(681,136354543108289),(683,16711868566),(685,1067481219557163156),(697,13208364209916567371863),(698,108203030288100962167283753),(699,11806425149670160539665),(700,120409275179158),(702,54710092110151312855998487),(704,1393940871747516479141375800033539079272562696),(705,4612122919274396745760),(719,119996218070688392208891922),(731,9335043388883439091857),(732,18777272484797311280757845317650685960),(733,12101960385859286278169),(734,33853944816841031409844268),(739,11419141320610456567942295948704004635550242111513),(743,9445872508950931939516),(744,29319845686869884097708052),(748,990895282383364229),(749,1135039063399170220),(753,1648378493358686254),(756,8892375605650314879142),(761,1040455772629491847),(763,1080995317645164718),(769,16175128774),(770,130868618329269356340879401),(776,140752589553824),(779,16711491737),(791,1589839394113216572),(805,2072795),(806,824253300681654417),(809,1017933926738911415),(821,139104060407996),(822,1261043631469527057),(826,139104932561005),(828,1499283),(842,4381532852078428487447193244139545),(847,16712081601),(851,1751936540138848260),(852,104464343285907),(853,1769950938648330244),(854,29319919505397767626555414),(855,7674638263316085088398),(856,1751958533056086060),(857,1823994134176776196),(858,31435023104301719850500104),(859,1842008532686258180),(860,34156065406625514898505777),(861,93095405623582556569378866),(862,97866602414227),(863,15385147558008749203476),(864,11843318661460032880688),(865,137454457315518),(868,3318031),(870,3481873),(871,3547409),(872,1769972931565568044),(873,4169401036213244305413),(874,3252501),(875,10805051408),(876,51509734987504691061652396035407020053),(878,2629943),(879,120409141018772),(882,529895767505909956535632642182),(884,3514649),(885,3547417),(889,14499438108649850052614),(890,3219749),(891,3252517),(892,774708207088255118),(893,3350821),(895,3252519),(897,4612122919274396909628),(900,3449129),(901,3481897),(903,3547433),(904,14352044320389790793794),(905,14499618272979467206722),(906,1783483730447679532),(907,720660062952104071),(908,1819512527466643500),(910,123709823779009),(911,3910993502292410769452),(912,14942340130748496445506),(914,1949883),(915,34153925476212827893211156),(918,3547445),(919,279793189258058012312113192982),(921,106115154362503),(924,3547447),(925,1085491220020134095),(927,119687567288493311217205314),(928,138003474841748),(929,1126004373065261239),(935,3547457),(936,3252549),(938,11990861065210066034732),(939,3318111),(943,3023177),(944,3481929),(945,10920940892388331929625),(948,1878068121400131634),(949,594278926303732231058777817224),(951,864771401797632064),(952,1134987379439861884),(953,131951194325124),(954,3579082717203525869585),(956,3449175),(958,3514711),(962,66497598583874693809471628),(965,963850593599782998),(972,1035908187637710950),(974,684627416702812184),(976,74962256316238360481398917),(977,1585320401322909713),(979,3481959),(980,111225344864159681416273961),(982,123709152592020),(985,1040435979809554582),(987,10920940901734180749329),(991,3481969),(992,508966136084504593),(996,1085473623941316660),(997,114855922739625310974615612),(998,51177427936563469212387987540404125700),(999,51177427936563469212387987541813526534),(1000,136354073264332),(1003,34155954870293305093259286),(1004,1116993325049782420),(1011,139102718148629),(1014,13577366650331427348521),(1017,8892253978219376681096),(1018,824256599887724694),(1022,12101532530699741241369),(1027,1335320),(1032,4612194975767178092576),(1033,20771479616322655426023469253168414775),(1044,34155733495837676966060064),(1045,4237563558627279934818268636793717495949615126),(1046,132506252443793),(1047,8194355942810861777645007618179094),(1048,15237433991081509568537),(1050,123709555343505),(1051,3800421122591674408982),(1052,968374536742650001),(1053,824258248953725061),(1054,1540287703248216083),(1056,1121493075581255844),(1058,10330568524684251570196),(1060,1540282755445891091),(1061,8560329705974331129990),(1062,37781330218940160975044630),(1063,11806425149670295044137),(1064,32040076422541273222185026),(1065,6004187518583481351833409825325064),(1066,1540287703248683030),(1068,1396163716931960851),(1069,8855477596308196442244),(1070,140753596367067),(1074,1648378493358686247),(1079,8276094665860639745236720230613024),(1083,869298643609600052),(1084,1711436586065436741),(1085,1135006621899997308),(1086,1022608598670675382811293573145),(1087,6287762398648158887289042533138436),(1088,132506654777517),(1089,1044954423179518116),(1091,1878069771338743868),(1092,15503646772),(1093,100617461989529),(1094,936832844864520327),(1096,1035946675981140174),(1097,7969808679346279424133),(1102,15089828501747556081668),(1107,12953354292),(1112,1711436585125765173),(1117,8597155631329501946004),(1119,15101075618),(1121,7464738912279247242942081120149521),(1122,136903694188640),(1124,19647258416744840498020384),(1126,136349240836228),(1128,9445602261083559821457),(1138,111225344864159681416142893),(1143,13577312605488242360365),(1148,96718677692073663508422681),(1150,7181353014),(1152,34155733495845923638968337),(1156,1540287703718486098),(1158,139105000063164),(1159,139105000063037),(1163,28412966809682178847457288),(1164,108313439240333),(1165,3383639),(1166,2810185),(1168,3383607),(1170,3416445),(1171,4612194978516762591264),(1172,1071984270166614182),(1173,232759023736076107084845989908),(1174,981903479848206469),(1175,138003475005588),(1176,9445872513348978540692),(1177,139104060448988),(1179,84122774044758),(1180,3121521),(1182,139104932954332),(1184,972883632652992648),(1186,34155733495824480947347476),(1187,1013430876531761305),(1188,136350247157824),(1189,1540282755446136839),(1190,141303955292224),(1191,936832844864536709),(1192,34155991642168315493908497),(1193,4612122917624860639254),(1194,16980304025),(1195,139104932921560),(1197,17247993920),(1198,16107348102),(1199,26296424243129542303227924),(1200,12282282134),(1201,12282380438),(1203,3514721),(1204,2892097),(1205,103366039601204),(1206,11806353092076122742801),(1207,589386673542740154712599896617036934168580),(1209,1387141674538803220),(1211,279807698139001511263657599014),(1212,16779108527),(1213,262470492037476332793191841836),(1214,12617949331),(1215,1017926228882399405),(1216,140750441808025),(1217,118761014722739),(1218,14631420101),(1219,1335348),(1220,1008890439305035872),(1221,9445872497404247769250),(1222,972861642084851847),(1223,8782540869556344792471200375939080),(1224,1391681012522254396),(1225,105015844151461),(1226,3416373),(1227,9445872508949925126306),(1228,18135842874288826065534996),(1229,12987016787981905698841),(1230,423386195876323335),(1231,8338919220998489505940),(1232,3383655),(1233,8560329691126360490116),(1234,1139531666702352538),(1236,215421214167891416914290016281),(1237,120960373129349),(1238,51511966233326938280240015013868511241),(1239,10920981424784978264089),(1240,120960775782533),(1241,6493974569610265034885),(1242,11363757331797789548564),(1243,127558517137613),(1246,15101255863),(1248,37783433282875301464260644),(1249,11438107356452339728422),(1250,623988277804270929959900577932),(1251,124257968726189),(1253,77378373754333264455401622),(1254,118761685811348),(1255,3449161),(1256,31435650401719606072344584),(1257,31435650392705809076453384),(1258,31435650401713008331194376),(1259,140754468790479),(1261,1049457474527338644),(1262,3456759802610970310560007358970267057571020804),(1267,115461875015701),(1268,13208364209916567248966),(1269,855771900198150286),(1271,104465886683271),(1272,37783433305410893599178784),(1273,15348082912733249609748),(1274,131956026753228),(1275,118757524684948),(1276,11990861078954968186946),(1277,1387141674270367780),(1278,100617461989524),(1280,12953509940),(1281,16980336855),(1282,1139538264241840292),(1283,1396149973036736550),(1284,7121298999747663904913),(1285,14765719685),(1286,2072628),(1287,106115154460822),(1288,3121495),(1291,31435650392705808942235656),(1293,37781330218939061262123040),(1294,37782916796576829731733536),(1295,124825649627337670324174870),(1296,117661570228358),(1297,8855513642148115456150),(1298,19647332235247982129446932),(1299,1585329197751697440),(1301,9445818464106941382829),(1303,140754200363223),(1304,127558516768901),(1305,138000387637410),(1307,28412966863738020437475350),(1308,13208422760010325221414),(1309,3514697),(1310,7674566190327542120583),(1311,31435023104310517017395208),(1312,34155733387751284634075144),(1313,124258908332187),(1314,140750441808034),(1315,1787965337157812228),(1316,1153027620096827559),(1317,12987016787981905371153),(1318,12550668438),(1320,309514329740872973494287368224),(1321,103366375415972),(1322,11806353092076256960529),(1323,118761685926023),(1324,10330568516987066195975),(1325,12101573072442370629640),(1326,12101573072442370629657),(1327,31435023104301719850500113),(1328,12101573076290661130248),(1329,15385147574504644943925),(1331,12101573076292473503812),(1332,12101528030948404568089),(1333,14610298737421724516418),(1334,15385147558008749203492),(1335,103915996954786),(1337,279807698175895011507852148768),(1338,279807093712985204193264795680),(1341,141303955292272),(1342,219),(1344,34155954870293305429254226),(1345,2531609),(1350,99517749108884),(1351,279803768539670353421751623705),(1352,2695449),(1353,34155733387751284633968660),(1354,1013423728363749521),(1355,37781330218940160975093792),(1356,1139548159443697837),(1359,29319845686869884097691656),(1361,257506036793989633953746829320),(1362,257522661221262924919569956886),(1364,869299194305052817),(1365,3449113),(1366,2629913),(1367,19647258394216945212899348),(1368,1711436584522055740),(1369,140754468847806),(1372,11437445226701668032534),(1374,118761349423125),(1377,15570935971),(1379,16779165879),(1380,19647258394216945212899336),(1381,15237402456538739040278),(1382,1261030437799796758),(1384,10330415389651463372805),(1385,13614165527149926465544),(1386,16712007895),(1387,113811198836890),(1388,8781695141208057888974),(1389,96725429056282854917668884),(1390,7674638264415596716168),(1391,136352663486598),(1392,127558852591782),(1394,8117414164280642797713),(1395,16980582638),(1397,1117010917370028164),(1399,129757539246117),(1401,1040455772629557383),(1403,33551602663459632861003820),(1404,1071984270166646959),(1405,887271256247050257),(1406,124825428261900238379737129),(1407,7969808689242353901701),(1409,846779545021481100),(1410,13208422760010325221446),(1411,9445818439364976591008),(1412,1013430876867543236),(1413,1071983720074371111),(1414,972865490711134341),(1416,15089945617330784911409),(1418,16980582553),(1419,886468435123296013548869959702),(1420,2150190453584585897409895756611588),(1421,1126004373065261234),(1422,106115154460838),(1423,76472675441738631538278548),(1424,17181941950),(1425,1153060609606951100),(1426,1080981565830127687),(1427,1044962122310688903),(1428,1153054010859167904),(1429,309521886228293921513503588400),(1432,12101951378660031537177),(1434,124806717800596),(1435,13577880060690827116592),(1436,1153058956312453295),(1438,623994324093756124721187127444),(1440,105015642783906),(1441,140754267127919),(1442,131403921899695),(1443,16711688361),(1444,16778772591),(1446,100617059303574),(1448,16980582569),(1449,8117414159882596286597),(1451,17181909233),(1452,104465887043719),(1455,15973408891),(1456,132506655056079),(1457,31435539689723368682209288),(1459,106115154362518),(1461,972878135564640404),(1462,1153054008040325282),(1463,279807698175894996663237214240),(1464,12282405017),(1465,16779059393),(1466,138004548583588),(1467,140749166706850),(1468,14647012062339038109700),(1470,99517480665250),(1471,8782540868951955669640180626825224),(1472,1022615852926019911180568018966),(1473,11806425149670160670752),(1475,14648192032383135481926),(1476,1116998822943662096),(1478,855771900198133895),(1479,16980582593),(1480,2072769),(1481,108202698242201285109932073),(1482,120960776290485),(1483,139104865722574),(1484,1153060609472446652),(1486,11437373169107428777991),(1487,127005875339414),(1491,869298094457880736),(1492,132506655138011),(1493,1711436584052031547),(1494,136353871487108),(1495,4462662458455910608499607687340040),(1497,16980517071),(1498,1585335794821341216),(1500,11806479192864682352657),(1504,1080966726785761424),(1505,132506654875838),(1506,120960709066900),(1507,12101532530699875459097),(1508,12101532540046865457160),(1509,2435204417556077133828),(1510,108312969494662),(1511,76171551124778208997146814),(1512,120960708673605),(1515,120960709066933),(1517,15973466235),(1518,8892262985418631422092),(1519,139104395952316),(1520,166646381761675270),(1521,34155733486830476436119574),(1524,31435650401713008196976648),(1525,257520847020840731086673985561),(1526,2109531547609381942350203314241544),(1527,15973769406),(1528,14430027926),(1529,19647332235236435579551764),(1531,9335115471767049961634),(1532,31435023095294520595759112),(1535,7674638256168252850309),(1536,1085481319381696648),(1537,846776245681176689),(1539,16980516957),(1540,140753663000738),(1541,1153054008443052194),(1542,136903963369620),(1543,14429905074),(1544,257506036793998641153001570312),(1546,1261043631469543441),(1547,1126017567943016582),(1548,1080987069898653895),(1549,7637744768020833730696),(1550,138000857333908),(1551,118211594076231),(1552,118211593429015),(1553,990895282853126277),(1556,140754468700333),(1558,118760410620051),(1559,1153058959668330702),(1560,124809335308436),(1563,8117490733720645304465),(1564,7674638264415596716172),(1565,140754267521199),(1566,140754267545775),(1567,7637821338010592051336),(1568,6493974569610130817159),(1569,136905372795096),(1571,3456759802610970293228846808983953707041439748),(1572,11437445232199360462895),(1574,56826646987983072070380302455355416580),(1575,14020088513050138124341),(1576,131407076188294),(1577,34714098371530974360876913147404806476809793323014),(1578,1585329197751713884),(1579,1585320401456799761),(1580,103370168164009218761343015),(1581,1085494518420717773),(1583,9335178533710866424028),(1585,16711950489),(1586,16711876801),(1587,7969817696441138839687),(1588,1540298698834763798),(1589,932349587208978577),(1592,12101573063096387575833),(1593,1121528263174127640),(1594,136349710721158),(1595,16712081624),(1598,1612350795918622799),(1599,252559716987521837668862312452),(1600,972865490711117959),(1601,309514329740872988338164072470),(1602,132504104599705),(1603,7674638263316085088392),(1604,1085495068713197741),(1608,132506990731428),(1609,2040049),(1610,720660063086321797),(1611,129757943226564),(1614,6457112614906776092808),(1616,12148162693),(1618,16980582641),(1619,1540287703718486038),(1620,8818579599613347905704),(1621,104465886789671),(1623,13208337187768711299079),(1624,31435871731111196889497625),(1626,17181450402),(1627,137455665160382),(1629,1855540226450571272),(1631,114859759342597481028755488),(1632,8892402627796626940069),(1633,12617964804669589348377),(1634,138003206561927),(1635,137454457340082),(1636,1387141674270367764),(1637,10330613566177009647636),(1638,15680241429891399680048),(1639,2695489),(1640,17181909145),(1643,1153054009650938018),(1644,1153053457546215574),(1646,6247145584145743035067464222392326),(1647,932349588215693462),(1648,15975344272682642743337),(1649,140754267545831),(1650,1761433),(1651,140753663287486),(1653,14765719699),(1654,16980517084),(1655,1040455772629418055),(1656,16175128711),(1657,1950091627557437460),(1659,767611684168060962188527058950),(1661,1000352269719158943043713048608),(1662,1067474069577007252),(1663,4169428084752600719427),(1665,118757524668425),(1666,16711688345),(1667,16712007873),(1668,13208724508332184625222),(1671,309519165554831896453243502624),(1672,262474118076966323544475885574),(1675,34155991763780351859884040),(1676,16711868551),(1677,16712081640),(1678,127008023134343),(1679,1139543212446990500),(1680,104466155307150),(1681,257517825333517032812936634376),(1684,1261061223655587857),(1685,140751515803838),(1687,1135039063399170237),(1688,11806479192865823432736),(1689,32040076413534073967444034),(1690,1085467027878199441),(1692,1085495069048881318),(1693,18135916674775919785852948),(1694,90169685377157),(1695,72544109484040984175198342),(1697,9445872507299181199522),(1698,15237433991081979469849),(1699,100617461899397),(1700,116011228913830),(1701,1126030761008660642),(1702,136349105725449),(1703,15571148963),(1704,990907379897245829),(1705,15385147558008279416877),(1706,131957436235919),(1707,13577312605488242499632),(1708,116010624778388),(1709,1022421581635739802),(1710,2040033),(1711,11437373172956055117849),(1712,17181909161),(1713,16711950551),(1714,16711876777),(1715,1121528813534683332),(1716,16174932161),(1717,13577312605487772336169),(1718,118211594469559),(1719,2535563670948496279326199803977774),(1720,14647106643980540108804),(1722,16175128742),(1724,990895282853200005),(1725,84122774044726),(1726,11437445230550093045801),(1728,309519165997544756919495245870),(1729,1711436584253612092),(1731,1616848897383784530),(1732,87971199107208),(1733,279808000370424893023302664236),(1734,12101573075742046683204),(1735,487341180580491557492088282609732657807376),(1736,846844681832268992830538719254),(1738,18135842811238431282331656),(1744,436896997912608790),(1745,1860043276791988246),(1746,111225344855152482161532945),(1747,1711473419906539573),(1748,41874921398445464383484466132451131525),(1749,869295345343234198),(1750,10920940892388331790341),(1751,11363487112520941248532),(1752,7305658333200229924999),(1753,14610330271413866733609),(1754,1711436585126035507),(1755,1126013719048093846),(1757,12752183459),(1758,3568273057008844520987282489614878585668354080),(1759,140754267152567),(1760,108202919607636518030991401),(1761,1787965337627672585),(1762,111225344855152482161532969),(1763,138550613057660),(1764,132506655047886),(1766,14905446628856175190060),(1767,31435871731111196889522201),(1769,1035947774888738918),(1770,17181663422),(1772,17181368473),(1774,12819202210),(1775,14020088505352482988085),(1776,96718677764131257546350633),(1778,9224453027221464154265),(1779,1153057860022083756),(1780,17181425775),(1781,1153060607593136290),(1782,103366375415977),(1783,6494042131851214160008),(1784,940937797626638517488289628182),(1785,1008890439170834528),(1786,95669055668379),(1787,1044956072983691412),(1788,1747420847360221188),(1790,1153060607928680610),(1791,815235105438089240),(1792,1022615847539566129260517646358),(1793,111225344837137533896097839),(1795,93702598165064096694992915),(1797,1008906931979452512),(1798,6752292051881731293334),(1800,633898145016045481903791554720),(1801,136351724003460),(1803,623994323909180582197724250245),(1804,16711868614),(1805,139104932823228),(1806,16980582583),(1809,136349710737540),(1810,136354543149262),(1811,1117016417277452433),(1814,67964043233924354043150126101660057604),(1815,14832746629),(1817,1040450275608510671),(1818,815247201072857241),(1821,1139543209560957090),(1822,11843201538727830822919),(1823,1157562008867749952),(1825,13614206090334710210577),(1827,1139548160517324962),(1828,16778911919),(1829,8781695141208057848015),(1830,131956831748201),(1831,12654934852911161876487),(1832,1080990367291875392),(1835,2150158273491163044391430960373764),(1836,1116971876787429401),(1837,9224453027221933916310),(1839,463918594066292761),(1840,76171182140351090248646804),(1841,1135007721545826428),(1843,421967749017635955110772473907013205827606),(1844,120407261872268),(1846,990879888885047436),(1847,131956831232041),(1848,4169401060404111065105),(1849,279807093712908628154984661040),(1851,12138466567739165966416),(1852,4169401061503622692881),(1853,2150098845719631841347876782391300),(1854,896320790190014599),(1856,1117024113858805935),(1857,12101573072442370629649),(1858,15680241429891131383856),(1859,1085469776657268881),(1860,1076464776828543126),(1862,837764099563708551),(1865,1080943082923106385),(1866,136354877808745),(1867,1040435979809603719),(1868,124807321936022),(1869,8892267488468502978696),(1870,1130507972356915350),(1872,6752283039184784113806),(1873,990907379897245849),(1874,972878135564640392),(1875,16980582463),(1876,1000352269977598010409483690016),(1877,1012719580152844817852717539348),(1879,812120100425360858483253100548),(1880,123314344747334449559617602),(1882,111229919670200760267186217),(1883,127558852468911),(1884,8707854109071898083473),(1886,11363757328498919055401),(1887,9150274191577006022788),(1888,16778715247),(1889,120409275236502),(1890,11363433067675876753413),(1894,9297807599672186118169),(1895,8302016736649415344333),(1896,12102523335812707876934),(1897,54500498020120385993879010974596907074),(1898,1315075283132653589),(1899,307041169708480352360638021698),(1900,15089733919008555704326),(1901,12101532525199028715525),(1902,1022571721747150195295640870967),(1904,120960373596308),(1905,1159778962943774404862602389623164982641557529),(1906,45640786973546038176194568),(1907,1080995317645107374),(1908,1657456611449176161),(1912,12986944728737795022865),(1914,16778936483),(1915,7342659925882862485639),(1916,1044962122311327951),(1917,7932987261437885997188),(1918,419248647526212502388084480795719975976966),(1919,1261025489527685125),(1920,279805883532494221738529398792),(1921,1010196854899879905402200621122),(1922,7969961802832651796612),(1923,1121484278414360724),(1924,118759537975444),(1925,31435650401707508222795784),(1926,37783470270965980770877486),(1927,136902151168150),(1928,500914421643819640010504582637496452988972),(1930,11806208974137992618001),(1931,123615100264526885496700934),(1935,218258158952452),(1937,120960708673669),(1939,138001461469350),(1940,130854635888806),(1942,84122572824711),(1943,100617462005910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2543215 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39341fb848b0b8d 0x217c1d882dd10e2 0xdc435886304ba 0x31c404825910c2) (w 0x7a40bf80b904ae 0xcd443388750166 0xc1c1ab820484bb 0x15bc43f4205904e)) (q (w 0x20ac66184110082 0x332c105814d1dfe 0x1ce437589251236 0x10c3cd87910f1e) (w 0x2044102885f0602 0x964430886d10c6 0x15f401b886b0a72 0x97422f85f900c6))) (q (q (w 0x2e412b80c71012 0x2cc43a81e902fe 0x2f72020c33510ce 0x1fac13d8285035e) (w 0x217c31682bb064a 0x19dc605838d1bba 0x17ac34482dd033e 0x2184413886d10c6)) (q (w 0x18c020887104b2 0x95c063880904ba 0x2cc19a88670172 0x1060bf81e910ea) (w 0x1082021c1070f09 0x18a059c879090a 0xc8c03140b983d6 0x41e1b78062818f)))) (q (q (q (w 0x18a0bfc32500c5 0x40c031419f864e 0x3d607a80628207 0x18a07ec0fd00c5) (w 0xc2403141e9860e 0x8161ba806283d7 0x18a0f9c1f300c5 0x7ec03141f783ee)) (q (w 0x7f618981fc83f7 0x18a105c3130715 0x294c0314257870e 0x9761d3806284b3) (w 0x18a139ca6f00c5 0xc4c06f42bb93fa 0xb465b8806281bf 0x18a16ec35900c5))) (q (q (w 0x2bfc0314307951a 0xc7e59a80628613 0x18a070c0e100c5 0x2d64031432397ae) (w 0xc9e4a38062864b 0x18a19acca100c5 0x75c03143579a6a 0xd66449806283af)) (q (w 0x18a1b5cd5100c5 0x37fc031436f9a8e 0xdf65be806286eb 0x18a1c3cded00c5) (w 0x1f64031438b9c6a 0xf5e6f38062874f 0x18a109c3130425 0xc4c28b41098212))))) (q (q (q (q (w 0x105e18989c48823 0x18a238c8bb00c5 0x30b403144b79d46 0x145e4be806289b7) (w 0x18a2b7cd3f00c5 0x3224031457d92fe 0x166e1898da88aff 0x2cf22d1cc0300c5)) (q (w 0x144c03145b38626 0x16d679780628a27 0x18a2e3cdc700c5 0x356403145fd983a) (w 0x18e641d80628c4f 0x18a080c10100c5 0x220c03146419116 0x37606e80628cc7))) (q (q (w 0x892337c87b00c5 0x220403142258626 0x10be21780628627 0x18a078c0f100c5) (w 0x2e540314227844e 0xde61bc80628ce3 0x141a021c04300c5 0x2c2c20f406383ca)) (q (w 0x4c43c545078482 0x14ac4fa4673826e 0x39c76246978a32 0x1b1e41f8cb48d3b) (w 0x19f236dc0af1365 0x352a23ac67f08ea 0x7ac31a46ef8bba 0x2b941be46358ca2)))) (q (q (q (w 0x59421546f184e6 0x6740cc87d1014e 0xec4709816918d6 0x8140bf416983ba) (w 0xc7c2b3420583d6 0x71627981c48857 0xf021b1c36309d9 0x26c20dcc0bd0372)) (q (w 0x249412244ed81fe 0x6cc5944245932a 0x1d9e01b88b48e37 0x1f2a3b6c12909c9) (w 0x3e412e478183c2 0x1e1663188dc8f07 0x37e230bc61711b9 0x39241bb4195832a))) (q (q (w 0x192433286670826 0xb340d48b6e8ccb 0x1e3670e88dc8ccf 0xcc41c6810b1cb5) (w 0x35ac3e28739140e 0x81c0d6878511a6 0x225417d803711aa 0xb2446e86490f1a)) (q (w 0x1e5e30b886711b6 0x122c1af86750c11 0x24843df8745109e 0x2acc1c68d7d0e6a) (w 0x236c16487970bba 0x1e14469803711aa 0x1e3444a861710ce 0x184a33ac8dd0d02)))))) (q (q (q (q (q (w 0xdda309cab30546 0x16942e486130bda 0x1a04324883f1646 0x23722e4c8dd0cea) (w 0x50427545ed9926 0x214c4d681628c27 0x81c0d687310e0e 0xdc46a861710ce)) (q (w 0x290233ac8db11ba 0x81c4d689dd07f6 0x55a3c6c2c90da6 0x1c2c429805f126e) (w 0x1f2c1f7878d0e6a 0x33244fd8ebd03c2 0x3ec33a8995124a 0x6b445c88d70c26))) (q (q (w 0x237c1b4878511a6 0xdc46a82070b92 0x17b446d82fb11ba 0x2daa2e4c61710ce) (w 0x6b40a084eb01f6 0x23542ca85c9112a 0x185c43388dd006e 0x17b62f688da8b93)) (q (w 0xcc41af86dd12d9 0xbe42d187f70216 0xc2407e8359161a 0x17b42e481ad000e) (w 0x219c103878511a6 0x185c46e803711aa 0x24dc07c815885f3 0x22542e481ad05f2)))) (q (q (q (w 0xdbc17cc14109d6 0x4ac3c143098b92 0x4ae2e482f90612 0x1a3409586c71151) (w 0x4ae46e812b1152 0x1af217cc3ef06d5 0xa9433f43098616 0x15a41468038854b)) (q (w 0x15d43e641f983f2 0xc640f181e50c46 0xae4701428d863a 0x15d64d0857a86b3) (w 0xc822bdcecd1045 0x34ea190c4b30962 0x16477b44b1822a 0x17340fb856a8b93))) (q (q (w 0x184e50088b48bdb 0x198432f85fb1609 0x3aac52c8ed88c2f 0x134a35ec86f0ceb) (w 0xff448d89a113d2 0x339a1fec5330bbe 0x123477844d38d1e 0xd5c0488bdc8d8f)) (q (w 0x26403e859a8dbb 0x1e0e2958c368b37 0x21ca3c2c10b17e1 0x14b41de478d9aba) (w 0x21a443988270082 0x11fc2ff40418f1a 0x1e5e1498a388f1b 0x1e7e23188e508d5))))) (q (q (q (q (w 0xf56231836907a9 0x2372291c5230b9d 0xdc6e945cf994e 0x11bc72547af8fa2) (w 0xe8e08a83a28f63 0x23ca3e3c0ed1199 0x132c41b862b12f2 0x95c1f7804105f6)) (q (w 0x14b42db85d90322 0x388c08580fb10ae 0xee20c8c1271142 0x64446e43b9820a) (w 0x2af432f41918252 0xe1e1c380408fa7 0x7941468b19195d 0xc7431182fd05fe))) (q (q (w 0x82a146c5950632 0x17746ab42ff869a 0x39c0338d94869b 0x7ce0f9804080cf) (w 0x20fc1c1852d1315 0x14241de47d98d32 0x2b9c24585dd14e6 0xdc46a8593107e)) (q (w 0x329446d80410592 0x22a40958815034e 0x3a1437347d98fb2 0x2a4c393814f0ae2) (w 0x69c164859300e6 0x234c28f83848ae3 0x36921c2cb510fb2 0x94402047d9891e)))) (q (q (q (w 0x3f40fd819e84a3 0x1f7e2458e9281fb 0x48e091812d1199 0x3a6c1ab8c8706f9) (w 0x23347118b8c825b 0x9bc15283c48fc7 0x215c1cd81c310ae 0x2332152c96b0c5a)) (q (w 0xa9228bc7170a2e 0x9ec0eb85171782 0x6dc3e483a5078a 0x3f607e819f03b2) (w 0x3f20ebc62d12d5 0x7ac0cf83cf0d1a 0x2ce41e340fd92d6 0x3f20ecc39b04de))) (q (q (w 0x359402040fd836e 0x57c014877284f7 0x325c47942a59902 0x8ec12182070b1e) (w 0x3f612980fc8477 0x3f203dc07b0081 0xf3465b40fd81f2 0x2d1c02043c78d1a)) (q (w 0xf3e1038a3e879b 0x2dac75289ef1be5 0x332228bc4f5112e 0x1c5e4ca89250fa6) (w 0x7123d7cecf0f5d 0x16a402041c581f6 0x93612680408b53 0x161c1f881ff1b21))))))) (q (q (q (q (q (q (w 0x3423e4c1150b0a 0x2ab456640d18042 0x9ca3e9c1a70786 0x7a46dd833b042e) (w 0x2440148c9c8fd3 0xaec183879d06fa 0x14bc19d83750262 0x1f941d881e9064a)) (q (w 0x6c0d081a905a2 0x32a433e401b876a 0x40c410868b0c72 0x4dc3ce83b103d2) (w 0x14bc00d88170262 0x258a00dc2d10762 0x7a419a42d183d2 0x2e412c43259c16))) (q (q (w 0x36ec19d821706fa 0x9661d881e90fd2 0x127c13480870259 0x5c3b984d3105a) (w 0x4c419a82590762 0xb4419281e9026e 0x6c0a081a3034e 0x1fe200bc8890342)) (q (w 0x205a00dc7e5034e 0x2bba043c1a30352 0x1a6c29141318aaa 0x9a60e08c9484b3) (w 0x2332168c68f0a95 0x160a192c7730b4a 0x183c42043759b06 0x15941ed81db1ac2)))) (q (q (q (w 0x2f341f087730b4a 0x190c531875c83b7 0x12ec3c58ef514d2 0x20cc3448c43145e) (w 0x1e6440383e30d3e 0x16fc68f8771006e 0xf843b985a50aca 0x76c02083db179a)) (q (w 0x76e46683db130e 0x84a1edc0371c7d 0x4ec33942138282 0x6e043801a893f) (w 0x1542043c1c101ed 0x41449640f78d1e 0x148e2148c5a8977 0x2bda297c1c711a1))) (q (q (w 0x16bc2de454b8b62 0xd662c983588aa3 0x15ba2aac037179d 0x165457e456f83ba) (w 0xd6e0d7835a8b5f 0x11f2172c1b105c9 0x4c078447d8a66 0x11d601b847481e3)) (q (w 0xb62122c3690489 0x124448041bb8376 0x124600486dc85b3 0x19922d8c1af0de1) (w 0x7940a945bd83ba 0xd260d7834882a7 0x102244c2fb0911 0xb7c02045ab8b56))))) (q (q (q (q (w 0xb86170804085bf 0x102171c2e30081 0x2e402041ed83da 0xb4e16980408173) (w 0x102175c2eb0081 0x169c02042ed85da 0x16762ce80408b4f 0x1022d0c5a10081)) (q (w 0xb5c02042ef85de 0xb5616a804085af 0x102041c0830081 0x1fc02040818102) (w 0x1e603c804080ff 0x10210bc2170081 0x86c02042198432 0x88611080408437))) (q (q (w 0x10210fc21f0081 0x7d402041ef83de 0x87610e804083eb 0x102124c2490081) (w 0x93c0204247848e 0x1061258040849f 0x8aa116c2350459 0x8d4117422b846a)) (q (w 0x7f611a81fc845f 0xbd2044c2350111 0x8d42d6424b846a 0x21611a808485eb) (w 0x3ca001c10d0005 0x17e446140f386d2 0x16b60f98566846b 0x233431d86890ee5)))) (q (q (q (w 0xa1c0fe4325864a 0x1622143c5630ace 0x8743b7460f843e 0x279c18e4639911e) (w 0x187c35d463b94da 0x16fc330865d0a12 0x249431d81e10ad2 0xa9e153822a8c3f)) (q (w 0x1612143c5a5050d 0x1dcc2f28d4f07ba 0xf763b985a107c2 0xf840ed82870ee5) (w 0xf862d58d1a850f 0x2872143c773050e 0x1616241850d0b8a 0x16ae35984271b9a))) (q (q (w 0x1eb2143c2871199 0xd3c63f463b8966 0xc6a024c04907ee 0x76073814b003a) (w 0x24c170807f0199 0x19ce10e83248ccb 0x11d2345c21f12c1 0x23b234dc3b30be2)) (q (w 0x22b234fc8fb006e 0x1aee01b88191a0a 0xb5e17182d704dd 0x240c335848b1d69) (w 0x9b43b646dd91d2 0x4a472d819d0c56 0x11c73d4129835a 0x265a378c331140e)))))) (q (q (q (q (q (w 0x414265476d8d06 0x10a45cb84af07d6 0x1dc610f8b1c8edf 0x1e2e2e583e90ad5) (w 0x18623ccc4af1611 0xdc23d6c2ed0d46 0x72c0c48ad90be2 0x1e64561842901c6)) (q (w 0x158c2e985050a3a 0x148c2c783e90ab2 0xbac06647e9885a 0x52c0d0805f1a9a) (w 0xc6c39586e90292 0x1eca3f5c2fb022a 0x183c1cb8a2100b2 0x22843f487ea8f67))) (q (q (w 0x237456184290f66 0x13cc410851d0f32 0x7842eb8505136e 0x240c2cb856703e6) (w 0x158c2e9842d0a46 0x13c41f4858f0ab2 0x313c20a84308fd3 0x1ba43f080e30296)) (q (w 0x1cac39682251236 0x208408a89fb0e46 0x216a402c90706d2 0x201e3078a21001a) (w 0x1fa43b388051142 0x175c0f081f503e6 0x165c2df85d30a0a 0x156448185630ace)))) (q (q (q (w 0x163c21684290a46 0x14741f4879911ba 0x20022b1c4f109e6 0x1ba433687678132) (w 0x22d41b4831d0e56 0x1eb418ec0e31042 0x18a46188c5f120e 0x11740f081f306a6)) (q (w 0x240c24c878b0b96 0x158c4798e950b2a 0xfa421684290b1e 0x158e27884f30a3a) (w 0xbb435185a70c31 0x20046a68a608c33 0x1474228871c8f5b 0x2016227871c8fd3))) (q (q (w 0x33642ee810b143d 0x201422e85470cfa 0x215c29c89490736 0x17e41da88f307ee) (w 0x2dd42a38c2e9013 0x20242eb81ef08ba 0x10a42fc87ad0eb6 0x1862404c8f307ee)) (q (w 0x117230cc4990b96 0x1fa61f4851d0fd2 0x1fa471384511011 0x13cc4108563085a) (w 0x14741f4879911ba 0x201427886191206 0x9c6fb46198a3a 0x147440240278052))))) (q (q (q (q (w 0x1c3c0f0806c8053 0x1eb417a87650ad6 0x2802036c8010bf2 0x38423f4c02f03fa) (w 0x72c0bd81711ab6 0xe5c3f485691862 0x126422e809f0d46 0x215c2b1806d1206)) (q (w 0x186472f88a107ee 0x237447984f31042 0x13c428e83e90f32 0x126c75c409f8052) (w 0x14741f48029013e 0x14741f48eb88053 0x94757409f8936 0x20f43b182430412))) (q (q (w 0x1cc1fb87790e12 0x4143a0417194d2 0x18042ee8ac702d2 0x5c20bdc1c91206) (w 0x1ef40bd4171939e 0x172c48182c902e2 0x232c2b1809f0b7e 0x397c4508029116a)) (q (w 0x237447984f31042 0x13c428e83e90f32 0x1b42df87d8813f 0x22d446e88f307ee) (w 0xec052406d9002 0x274364863b064a 0x2ee41b4871908b2 0xd1c14e8259120e)))) (q (q (q (w 0x23ec78a83c106be 0x2fc23382c70346 0x172c22e808d0176 0x1ef403689030932) (w 0xb1c0b887490d96 0x1cc04f88010346 0x13cc41088cb0ac6 0xfa43cc88dd11e6)) (q (w 0x13c401488b50a3a 0x317c18e890680db 0x18a461881e103e6 0x169c22e83530ad6) (w 0x10b421484990b96 0x13c428e83e909e6 0x1d9a046c06d0052 0x333c2bb409f92a2))) (q (q (w 0x264052c8010f5a 0xfdc41081f306d2 0x30c4071809e8177 0x20842b180bb0ad2) (w 0x237447983f709e6 0x234481806d116a 0xa428e83e90f32 0x6e204fc4f1120e)) (q (w 0x1d94085874f0d9e 0x1eb40d182cd0d6a 0x152471388011a9a 0x24cc04f40bb88f6) (w 0x23448180bb08ba 0x23cc1fb8029116a 0x1e6446e84f31042 0x13c42b1851d07d2)))))))) (q (q (q (q (q (q (q (w 0x177c3c6409f885a 0x5ee31384ca817f 0x191462781f308b2 0x2284085864c8373) (w 0x330c42a87ad04b3 0x1f543ed891b139e 0x208442b84ab0372 0x1e6446e83f709e6)) (q (w 0x3b6c21e41b989e2 0x29ac3a88dc3029e 0x273c3df883d017e 0x1f6c3ee86eb1236) (w 0xa761fb87e10faa 0x29ac3ac847f1da1 0x1a40328dc30d6e 0xd1e22c8188863b))) (q (q (w 0xe5e3308ddf06be 0xc7420f847f1a66 0x23ec29c87ad0392 0x7241cb43c19196) (w 0x1f6405f88011a66 0xe5e46588fb0a72 0x246c4e7883d0781 0xe5e1cb87b90f7a)) (q (w 0x232c47d81b9053a 0x23741fb84f31042 0x13c448388b50f32 0xa761fb83968373) (w 0x42c08a864d1141 0x1d4421e80230296 0xc7405f841d14d6 0x246c4e787bf107a)))) (q (q (q (w 0x1f543ed87dd0dd6 0x215c47d829d0fc2 0x2152011c3f71196 0xfdc42b8cc304b2) (w 0x10c16a8c3884b3 0x9643bb8925189e 0x200401186450956 0x241c0dc81a10346)) (q (w 0x16fc2e985050bae 0x10b421d80bb013e 0x13cc41088570ac6 0x22d446e88f307ee) (w 0x13c4046890300da 0xa428e83e90f32 0x87470983408047 0x156421488068053))) (q (q (w 0x38c11240438b3a 0xda41da88210962 0x10c450406d920e 0x14142eb81f500da) (w 0xd4c2d685670ba6 0x156446e84290b3a 0x10b4291851d0f32 0xfa427884f30046)) (q (w 0x187c16787628087 0x4544ca87091142 0x14543a387490216 0x84c48383691706) (w 0xb2441080730ab2 0xd7c22c819e80db 0x4545518ac903c2 0xb2403688891142))))) (q (q (q (q (w 0x23742b1804300e6 0x208428e83e90f32 0x8c291890309e6 0x22fa021c4f1085a) (w 0xeac137406d90ae 0x19f432885f106e2 0x2361d085591b7e 0x13c4021806d1169)) (q (w 0xfc41f38d228087 0x88435b85890eb2 0x12a425983df0076 0x51407380e50996) (w 0xda406a406d81c6 0x23ec03687eb116a 0x1b646588dd10ae 0x15445a80c51cb1))) (q (q (w 0x183c3d98a21009e 0x7d4483806d1142 0x174c28285d703c2 0x26dc2d685670b7e) (w 0x10ec214859d06a6 0x10b4291885707d2 0x384a02ac1a10ab2 0x175c2d98b9f020a)) (q (w 0x200424d809908ba 0x10b429188b50346 0x208410980430342 0xfa43cc88dd09e6) (w 0x1b601184f10a3a 0x27e036851d0e39 0x1b404f85470119 0xfa402181a110ae)))) (q (q (q (w 0x34a036c4f10046 0x1c1c3828995086a 0x15a416581e10476 0x10b4713844f1002) (w 0x7f2046c07311f6 0x15a422e8285005e 0x2ee38e85b2813f 0x1b844ca89b501a5)) (q (w 0x2ec07188450dc6 0x1b4450808d013e 0x237447d8213120e 0x10b429189030ab2) (w 0x8c02180550342 0x14741f487990ac6 0x13c427988210a72 0x28f472c88b480ab))) (q (q (w 0xc94593818904a6 0x5ec25981fb0aba 0x174c28284590996 0x10c0d0842d0a46) (w 0x1542ac84f31042 0x14741f484f10046 0x68c38e88b480db 0x208402180991002)) (q (w 0x1b422e84f109e6 0xd1a036c3e90a3a 0x20040d188b504a6 0x1540368e2708a2) (w 0x10b441080430342 0x10e27884f30a3a 0xbf421a8ed50631 0x15637a86d106ca)))))) (q (q (q (q (q (w 0x174c50281ef17ed 0x49408f832480db 0x4cc1f78f04811b 0x210c52b83a9139a) (w 0x27e4748557095e 0x255c296855b1279 0x122205dc0fb055e 0x29ac06ac7211ae2)) (q (w 0x197c33086450b82 0xe3c0a9417b86d2 0x90410385168373 0x6841c6815f00be) (w 0x1d1c3838b831bc2 0xb2407d803711c2 0x7f668288ab06d2 0x106c3db83e30f01))) (q (q (w 0x84e03889cf0e12 0x37840d0838d0a2d 0x123c10987491706 0x3ec44b826b0ff2) (w 0x249468288ab06d2 0xfbc192421383fa 0x5640f087cb023e 0x84c0d689fb1902)) (q (w 0xda40fe8995124a 0x3ec01b88e107ee 0x7f64748d051156 0x32040af81010109) (w 0x21607d81ad085e 0x18cc2598c670649 0x31240dc81628203 0x2484385832d10b2)))) (q (q (q (w 0x81c17d87230e52 0x1f845588b9282c7 0x6e6391872d1342 0x2e4c2ee86231385) (w 0x81c49089a11b82 0x8961f782dc8427 0x16742ac81f51461 0xa161f88e188477)) (q (w 0x3e4320810113b5 0x102a14ec36f0c7e 0x1ec6f942cf8b52 0x57a0aec15902ba) (w 0x4944c48df30102 0x9ba092c1ad02ba 0x2d041868341042e 0xc3c339415d8fea))) (q (q (w 0x49210bc96312c2 0x3a34192412589ea 0x6640ce816502ce 0x492186cddd05bb) (w 0x21627a8c77010a 0x4942ca81fd1189 0x31dc473803711c2 0x3444fd41fd89ea)) (q (w 0xcb61b4831d830e 0x46419684f50175 0x21417d8163106e 0x238c27a8c7711ce) (w 0x22ac01b88e10282 0x197a042c1251a0a 0x7f414e40bb9a12 0x216042889709ea))))) (q (q (q (q (w 0xaea080ca0b0201 0x214474412583e6 0x7f61878a0e810b 0xd6a14ec0d11991) (w 0xd944b942bb8d2e 0x10d478b8426861f 0x17fa196cd810b82 0x7f21a3c7ed0a96)) (q (w 0x167457041218242 0x186c32e41fd843e 0xe5e03c8c4086df 0xc941d5c2e1012e) (w 0xf060d786790c9a 0xcee19d82a30491 0x9421efc40d17e1 0x864026826f0172))) (q (q (w 0x26142958bc4809b 0x102e1d28bc28433 0x10362d0821b0bd1 0x2c00880150649) (w 0x460e98b6c8017 0x562d381f30ad5 0x19442f882df04dd 0x74e33d867d0796)) (q (w 0x106e47a8e5f1145 0x126424804909b1 0x10b61998dd513e9 0xa1a026c04d0491) (w 0x10f60098009001e 0x1894255869d1899 0x1734648445d9212 0x7bc2b2446783de)))) (q (q (q (w 0x20414345178baa 0x1e4123407b80f6 0x4f42da451d843a 0x2144694547843a) (w 0xaae1d882aa810b 0x6522a4cb11084d 0xdec6ee454b8042 0x331462884de8ab7)) (q (w 0x157633d867d0c56 0x2a2b1c7f30015 0x19fa2b5c4771d86 0x18a46048ddd0c16) (w 0x169c2d680150bda 0x26405589f4802b 0x27d2055c0c90196 0x326055849b092a))) (q (q (w 0xc922c4c0af0015 0x260098009001e 0x1572007c21d1d39 0x2445f4013874a) (w 0x355c5198b488abb 0xf1415a82df05a6 0x143432c8f108b6b 0x146c00845cb8a16)) (q (w 0x2ecc3b68e3b0016 0x7fc12340118d06 0xe346ee8a0705c2 0x1a941554247887a) (w 0x15e4635800a887b 0x268405d451b836a 0xbac02040bb924a 0x17361758aa88af3))))))) (q (q (q (q (q (q (w 0x306c147844f0941 0x205a147c097019a 0xb84147444f810a 0x17a65a485fe8baf) (w 0x17b63b886310c1d 0xd042f680591095 0x1dc4318821f0742 0x57c08f807a8bdb)) (q (w 0xb84066460182b2 0x25e2305c1af012e 0x62a206c40d0c52 0xb54159418b85c2) (w 0x86c1d9860f815a 0x115469746198be2 0xebc7448d4a8c3f 0x3b9c19c43af84c2))) (q (q (w 0xebc1a0833d0cfe 0x175437785fe8673 0xce2312c6490b7e 0xfc410943398c5a) (w 0x42c27084e30c56 0xaa411742139572 0x49c74e819d00a6 0x18cc1cc42a99bca)) (q (w 0x303c09d862d12c2 0x138e2e989328733 0x5fa31ac63504dd 0x2a081c10316a6) (w 0x18ee315864f1c66 0xc1a243c50d090d 0x3b5a31fc6770c5a 0x190648d890907fa)))) (q (q (q (w 0x8541b285310e05 0xfdc24582931a22 0x10cc353421587f2 0xf9c3a986b107b2) (w 0x26bc11f82b903ca 0x122c3f68073042a 0xd1a10ac3f907ee 0x8542e088b10536)) (q (w 0x29743fe8bc907ee 0x856492848b00e6 0x60008dad0f9d 0xa6e6ba8cf1054d) (w 0x2eaa153c2fb1d79 0xda44e0434786ca 0x15441b7846087b3 0xda40d5436f92f6))) (q (q (w 0xe441c7872d0e72 0x10ce093851a8357 0x1186248807d0ac5 0xd6a28dc3690c09) (w 0x12bc724837706aa 0x19f22a8c52d0c92 0xd361c683bb069a 0x11bc6ee82e10d5d)) (q (w 0x30bc33d8677015e 0x1fc3b943bb83ba 0x2e42eb446f80f2 0x7741d98ddd04e6) (w 0x4d460f84388173 0x23f425781050a22 0x1f3209ac4cf0652 0x59414341dd86c2))))) (q (q (q (q (w 0x26403c807f0302 0x60617787f30a56 0x2c1928099072d 0xfbc19f42878772) (w 0x561f7801486c3 0x12c0f985a70081 0x15e20184e500ae 0x1daa143c1af050d)) (q (w 0x1b6a025c0510096 0xce419e440388de 0x7d469e43398012 0x27d42e983528ac7) (w 0x331c06f89a506a7 0x37e2ac86490826 0x1fc04982e10185 0x4cc23c83dd0116))) (q (q (w 0xd540c781931bba 0x2420084e50bde 0x1c94233826e831f 0x86c31a43dd881a) (w 0x246ba85590626 0x6ae0d5851a8437 0xab2200c46b0a6d 0xdec6b644138012)) (q (w 0xebc1cc822e86f7 0x303c4b0862d00b6 0x16e1d8813b1ada 0x2c2ac857d0c69) (w 0x11dc13680ad130a 0x2425784e5033a 0x6bc24883b88733 0x13942ad8398875f)))) (q (q (q (w 0xebc1928d1d0272 0x3842578357035e 0x2f121ccc00914fa 0x7043f943af930a) (w 0x1fb42e5828c8383 0x2a146c30f0916 0x162406542198432 0xbbc065c1af0fe6)) (q (w 0x125c005430f8106 0xbbc3f980cb08cf 0x2bc0478ea088ef 0x240d7813b092e) (w 0xef600483bc8923 0x25c186455b8a12 0x2b6a186c0090122 0x11da2bec74f0e5a))) (q (q (w 0x200402f8477835e 0x20022c4c66d029e 0xc3e23d848d061e 0x280c4bc806d0fa1) (w 0x242ac8ef90c92 0x9bc32989f48b97 0x3be428b8eb700da 0x2eba036c0090ab2)) (q (w 0x145e4008d4d091a 0xa1a291c5230fa1 0x199c5b78801056a 0xe340b783ae850f) (w 0xf7c136800d050e 0x27d43b78bad17e2 0x69c47985df14fa 0x117c4aa88211206)))))) (q (q (q (q (q (w 0x27d42e98e46801b 0xed40068a7d0d36 0x2422f86490a72 0x163c2e58e94801b) (w 0x19542848511001a 0x301c48188cb11f6 0x156477c80de801b 0x200472187d881bf)) (q (w 0x208453e89f50aa2 0xa1e004890312aa 0xa1c2c780df1d29 0x37e48184af0652) (w 0x2f147918efb17e1 0x142421c813507e2 0x243a09ac0090846 0x1d3c3e183bf0c4a))) (q (q (w 0x195409a87651476 0x2432489031196 0xe343e185e8850f 0x195409a82871476) (w 0x111c32489031196 0x110c22380df1142 0x240c245800d0876 0x255441081a7180e)) (q (w 0x163c0368e94826b 0x111c06f88a1026a 0x1424006843b0886 0x91a006cc071206) (w 0x293403c83971326 0x2eb404c83df1cb6 0x15440d783b913ea 0x2432489031142)))) (q (q (q (w 0x2a403c876a80db 0x391c4ae817905aa 0x10a42e983af0cd6 0x2a600486490a72) (w 0x240c054855113e9 0x255441081a70a2e 0x25742db40a98012 0x2425786191a3a)) (q (w 0x4d62f7847481bf 0x3a542ac8ef906a5 0x13ec27e80a90b1e 0x301c4818509001a) (w 0x116c2a1400d8ab6 0x4cc19240a98916 0x5e62c888188267 0x1622123cce51041))) (q (q (w 0xeba143c1871506 0x39c5238a6b08be 0x29f414380e501c6 0x23ec45082fb041e) (w 0x69c285850d1196 0x34483824711e6 0x117c1ef43538a12 0x39408e85370076)) (q (w 0x16246948ad118ae 0x1d943b086eb0f2a 0x12345e283e30832 0x5bc0d788011a9a) (w 0x35b41f8826d033a 0x133c53e83b10276 0x69c25788cb11f6 0x142c28683530652))))) (q (q (q (q (w 0x14240068907048e 0x91c2f283dc848f 0x3ec26342478012 0x133c136c82109d6) (w 0x17bc1d74353895e 0x63c1d743b98cfa 0x14e468e895d0772 0xeba0c7ca7d095e)) (q (w 0x29f45f8816f08e6 0x257479143af9aaa 0x19f41d78139175a 0x1c5477e88b08273) (w 0x2de41068995124a 0x9c43a380e701ca 0x34c4512884d152e 0x83c09c838d1bba))) (q (q (w 0x228417d818f11e6 0xda446588fb0556 0x241a981a71206 0x63e2ce85648273) (w 0x241c12386a50271 0x3429c83b50a12 0x14240048034801b 0xb1401082e6806b)) (q (w 0x31244fd8187071e 0x1ce439688f90786 0x4e617d83690e9e 0x582006c0350019) (w 0x24845bc8c470dda 0x1d140868021041a 0x213450d8a97144a 0x5861b482fb1a62)))) (q (q (q (w 0x11c14980e50659 0x1d8c0a7860908d6 0x1c2455587bf14b6 0x1d243a58995139e) (w 0x14545c188290e8e 0xda42cb82c90916 0x16a123c1a700e6 0x2d84291405b8012)) (q (w 0xdbc0f1826685cf 0xe3c3cd87ab0fc2 0x81c54b81ab0722 0x228417388f30b2a) (w 0x12bc1b48a7d00b6 0x91c48181a700e6 0x133c13688fb1196 0x14342858035095e))) (q (q (w 0x206202dc509001a 0x263c3cd41ab81f6 0x1cc4a2854304cf 0x240c2cb82c90916) (w 0x2002136c1a719da 0x16dc5e285bf15f6 0x240c34d895d1c8e 0x14e41da84490c92)) (q (w 0x23cc00484af1a3a 0x16c483800d0a12 0x2f143b28b30865b 0xb242b880e3131e) (w 0x112413689030a76 0x16c48381a70a12 0x24006859500e6 0x594192426d865a))))))))) (q (q (q (q (q (q (q (q (w 0x1e543df86dc86a7 0x14e4414854306be 0xdbe481848b0b2e 0x29341bb8a9904dd) (w 0xebe00486490d36 0xee602d8c07120d 0x2a621eec3b30251 0x4a41ee8ddd06ee)) (q (w 0x241c28480090c92 0x15b4136882100b6 0x23d2094c3b9065a 0x4a401b805b0ab6) (w 0x14240718c0c84db 0x15c4411432d8252 0xef44828c0d01f6 0x16c006832d0a12))) (q (q (w 0x8b2006c26d0252 0x29ec5ab422d8542 0x16c094800d0bf2 0xc94019828e801b) (w 0x6141cb816508de 0xe2413081af0b6e 0xce004809705c2 0x6bc25a837b1071)) (q (w 0x2b40b7405b8012 0x293420b826f1bba 0x2a094c009035e 0x131a0c2c4950936) (w 0x18ec671426192ba 0xb4434788910932 0x142452b82610e76 0xd447484e7095e)))) (q (q (q (w 0x244192400d801a 0x11bc0e48c1b0192 0x33404c800a8193 0x11bc0e48e270192) (w 0x1a3c38d800a8193 0x9da066c1b301ee 0x1cec24c800b1752 0xb546f740f785a2)) (q (w 0x19a45248f268393 0x1a641c18deb073a 0x8bc58e42618012 0x19f409e862d168a) (w 0x1a3401b83391b7e 0x2465a413d8742 0x9b61aa8324845f 0xc92012c02507cd))) (q (q (w 0x12bc68e82778476 0x24403f81ba8543 0x6ee00481b11846 0xb464008d4d1e15) (w 0x2fc2196c5090581 0x6c45d683251cfa 0xcb419cc3a5052e 0x3601a800d116a)) (q (w 0x141a01ac2c10671 0x1b9c160c70b0ec2 0x362c3cb897a865b 0x170c4d087bf18fa) (w 0x1e5430d86450c8e 0x249c4f88a1d0f1e 0x232c47d848b144e 0x24403f8c3e86ab))))) (q (q (q (q (w 0x6c4057819d175a 0x1efc2da437b85d6 0xd54513835f0f2a 0x2448183a50362) (w 0xdec34b4383801a 0x20041d283390376 0x240c74a8383034a 0x23a45c8890711e6)) (q (w 0xa5c150437b9042 0x2644664429786f6 0x14ac28c800a8543 0x35342468a9e86f7) (w 0xab414b43839002 0x37d401642978012 0xdb438a402d8012 0x2f743e8438986ca))) (q (q (w 0x1acc6e68502873b 0x53c088810d00d2 0x122c0d385d10afa 0x266c3cd86eb0e9e) (w 0xcac1b386f0821b 0x39c460a85770832 0x122c17d88011a9a 0x1e6c37587390e9e)) (q (w 0x39c4cd8793139e 0x22d4481810d01ca 0x1b2088c8fb1196 0x1b62968a0301be) (w 0x1b42968bd10221 0x1e6c39c80e30652 0x22d4481810d1336 0x3447d88cb11d2)))) (q (q (q (w 0x343c0ca88f880db 0x1b448383691022 0x1e6c3a7810d01ce 0x232c47d800d1336) (w 0x23a445a8903034e 0x1a92036c2971042 0xaac2b583c10ede 0x37e00483b1035e)) (q (w 0x69c1c185d10216 0x23a445a89030916 0x9dc74a410d801a 0x5340238d170cf2) (w 0x2002023c03b00ca 0x4ec08e80df1a52 0x228447488cb099e 0x43407380e5008e))) (q (q (w 0x1e6c37588a1034e 0x23a445a89031336 0x208414b806d001a 0x1b62968cec808f) (w 0x1afc3718a7d0b11 0xf542a240df86d2 0x24943a6879b0a82 0x43637186e90dd6)) (q (w 0x2c5d6830d17b9 0x6bc065818100fe 0x200423d82ef14fa 0x1fe00687a30a8a) (w 0x155447940cb834e 0xe341c88643188e 0x354c47c83470cbe 0x1e443a78739124a)))))) (q (q (q (q (q (w 0x39c07280cb0f36 0x241c1b480df01c6 0x232c47d800d00da 0xbec47488b5034e) (w 0x11ec30588388197 0x53c3c8805f0a8a 0x4341b483830d7e 0x2400688cb034e)) (q (w 0xd1c65f871e81bf 0x1d3c49288f90786 0x3403f879b0f22 0x241c1b481a711f6) (w 0x38c00488a10022 0x22d4008890701be 0x2406588a111d2 0x464108297008e))) (q (q (w 0xbc40598f1f1b65 0xc543878925139e 0x1e6c3c8879306ca 0x289c50b89f101ce) (w 0x122c03988fb066e 0x1e1456640478b2e 0x345c3cd83f10dd6 0x165c039800d144e)) (q (w 0xb940bb83c480ff 0xd434b80af0336 0x6840d28801074a 0x44474882100fe) (w 0xd645a80091206 0x1cc4cd859704cd 0x1fe16481a7066e 0x23a40088903006a)))) (q (q (q (w 0xab401ac00d1042 0x241a059c8b50012 0x53c08680cb80da 0x69c465800d00e6) (w 0x4447488210166 0xab445a40b3806a 0x2f7410c40df8012 0x29f41868a4d1d0e)) (q (w 0x1dd40858801035e 0x241c0868369159a 0x69c465800d00da 0x2cc07180df0012) (w 0xd400888e91042 0xd6004826e8023 0x2912059c0090735 0x2451941118012))) (q (q (w 0x5de0048376823b 0x21da0c0c00904e5 0x241b842678012 0x9ce0048b0684df) (w 0xdca13bc0091681 0x245bb42978012 0xab600482da8557 0x350a16dc0091411)) (q (w 0x241ab42ef8012 0xc56004837c85e3 0x3832195c0090715 0x246fe43378012) (w 0xdc60048b1e86af 0x38ea1b9c0090c99 0x242db43778012 0xe0e004852e86fb))))) (q (q (q (q (w 0xa8a1c5c0091bb9 0x2418242a38012 0xe6e0048e86860b 0xd221dcc0091c8d) (w 0x2417243498012 0xf5600486f885cb 0x16c20e2c0090389 0x244e543dd8012)) (q (w 0xf1e00483c687bf 0x4b20ecc00903b1 0x2466b412d8012 0xb7600482dc8833) (w 0xea21e0c0090781 0x240e943a98012 0xb5e00482d683a7 0xcea026c0090099))) (q (q (w 0x240ae433b8012 0x26004801482bb 0x12bc2638a5712b9 0x56008852109ce) (w 0x44273852101ed 0xf22008cce5002a 0x9a446640158166 0x2c0c01a40b39e5a)) (q (w 0x1f1a07bc1c902ee 0x306c250859b089a 0x31d4170830d0c16 0x8d63df823482ef) (w 0x29cc3ca85dd0581 0x122c03881a90f46 0x52134c2c90b2e 0x5608881b105be)))) (q (q (q (w 0xd6415c820315a5 0x16f42ea838a8407 0x8ba15cc6811642 0x13a400843598d1a) (w 0x108c13d80108847 0x1136082828a8893 0x1afc536854b077d 0x15143cd87910e9e)) (q (w 0x1e7222dc3691022 0x25468c83a90516 0x1d841428a5c812b 0x346409942858dce) (w 0x42c0a580e30516 0x4ce03982850aae 0x227a009c68d0025 0x2484459813d0426))) (q (q (w 0x1cc0a786e1021a 0x4f6463803711e2 0xdc0d380131165 0xdc737813c8027) (w 0x2b3209ec013120a 0xfc4085841d1522 0x13241f184df0aae 0x39bc009813d01c6)) (q (w 0x4cc2578073006e 0x3422480950572 0x377a006c4230022 0x1f846248c7d1e1a) (w 0x1cb430d87310f4a 0xbec0c382a10d7e 0x108c04f401386d2 0x33940088d63001a))))))) (q (q (q (q (q (q (w 0x16c1748372801b 0x44649800c80b7 0x10fc73b8438801b 0x22c40694011888e) (w 0x1d743ad872d124a 0x110c21f8c710eca 0x13dc1c44095888e 0x384c0b38d78813f)) (q (w 0xf1416f8337006a 0x1f42099c39f04de 0xbc20b413d8086 0x16cc1f78569133e) (w 0x1eba017c95d0ee6 0x165c5e3414f827a 0x1ea40b887bc8427 0x13440a542858592))) (q (q (w 0x90c01284208517 0x1f143de870f139e 0x2e4448340258c0e 0xfe435a42b9916a) (w 0x109c0728ed91b86 0x14f46d0873f0962 0x9ba16fc1150916 0x72c0e9867d0be2)) (q (w 0xec42541d38d26 0x109c2c78ed90ab2 0x14f46d082df0962 0x45448188fb1196) (w 0x53a19bc00d11ba 0x375433d814f8c56 0xcdc47486930666 0xcc46af81ff071a)))) (q (q (q (w 0x228408a82fb11e6 0x74a19bc00d11ba 0xdce47481d3874a 0xe2629e859f0e7d) (w 0xdcc23484630425 0x332407283891a66 0x1cdc4ca87610dd2 0x232c19b87310e6a)) (q (w 0x454479890311f6 0x84e00688dd1142 0x84c286809506e5 0x2284479890311f6) (w 0x12204ac00d11ba 0x20c43df86e90622 0x1ca439589211236 0x454664895f0e46))) (q (q (w 0x252c48e8a668093 0x51415b421387f2 0x84c76c84271b42 0x12407184cd07c6) (w 0x15e2109c48b022a 0x884593880103c2 0x1c8c3b98d2913f6 0x8ec43e8ceb0dc2)) (q (w 0x13e4109858f0ab2 0x240c47d88cb0a72 0x208445081150a12 0x3b62109c00d11ba) (w 0x1e1c26c80491c9e 0x34cc28783f308fe 0x228408a88fb1196 0x3982024c00d11ba))))) (q (q (q (q (w 0x159c2b281cb07d2 0x33244fd80e303c2 0x163c2ac887d0e46 0x237410988e90092) (w 0x142432a800d1206 0x2112109c8211142 0x1dcc01d8ed9076e 0x13e42138ceb1416)) (q (w 0x1cc08a8539056e 0x11fc5b1403b8b2e 0x165c01d8d3307e6 0x23ec465821300e6) (w 0x142415c88b51206 0x237441088a1022a 0x1df4634403b801a 0x357c3ea87370cba))) (q (q (w 0x1a4c216838d1a8a 0x10ec223850d11d2 0xae445a80950076 0x2084450811511e6) (w 0x399a01dc00d11ba 0xa04ac11505f6 0x1cdc37483890cea 0x14f42998427012a)) (q (w 0xdb41b281150a1a 0xc2ae88e88007 0x22d446e88fb1196 0xec00688a11042) (w 0x7411e40038572 0x1cdc4ca86e90efa 0x143400ec0950e62 0x84e1b6811505f6)))) (q (q (q (w 0x7608a82fb0039 0x10ec11ec3a50859 0x84c4748693003a 0x228401d836d0006) (w 0x22d446e88fb1196 0x23cc15c8821001a 0x4cc2f88f288007 0x760d883a1043e)) (q (w 0x3a5c3e889851305 0x29f433c877315e6 0x14e427c85591416 0xee1d08509001a) (w 0x1a4c21680430aa5 0xe8401d821391d2 0x6945f4403b916a 0x13144008d4d07c6))) (q (q (w 0x17b4319858f0b9a 0x67215bc3a10ee2 0x308c1ad80a71c26 0xc460d883a11206) (w 0xe479803b0005 0x38c19bc04304e9 0xa64216809f1992 0x1cb43b48d5f071a)) (q (w 0x13543bf87770e72 0x228417d8115146e 0x23cc00688dd11f6 0x25743a0409f8d26) (w 0x1c74316844b1d2e 0x1a4c1d0842d16e6 0x23a401d809e8533 0x142c32284fd09fe)))))) (q (q (q (q (q (w 0xae441088b50006 0x10c216400391e6 0x36fa01dc54f074a 0x1774131409f829e) (w 0x52c33f84150526 0x190c32384310662 0x1cc437187770f76 0x34ec35f82a1034a)) (q (w 0x53e245811505f6 0x17bc0c484570fa1 0x24bc4bc867f04de 0x6c453e83a5099a) (w 0x1f242c7842084c7 0x1cc43ae8777028a 0xcfc38b89f107c6 0x19fc5f7862b0c86))) (q (q (w 0x38c13186970bde 0xe9445089030916 0x53a149c00d11ba 0xe9414986bf13e6) (w 0x22d448188dd11f6 0x23a427c88a1001a 0x208400188f30572 0x1a4c01d414f801a)) (q (w 0xee47988b5029e 0x29342f7804b0575 0xa3c08e80350cfe 0x784175861900be) (w 0xbec18d88450296 0x12e0d883a5022a 0x1a5c2f7872505b5 0x12c0718263023b)))) (q (q (q (w 0x26543748d291002 0x2541d287310e6e 0x240c47d88e909f2 0x20844508115116a) (w 0xdb41af800d11ba 0x2654069404b8572 0x74c42286e30dc2 0x228400688dd11f6)) (q (w 0x624228823c81a7 0x72c38e80d301c6 0x22d402586930a42 0xae41b2835f1042) (w 0x173201dc03b11e6 0x12e1d0861904de 0x12c039828b14b9 0x1d743c88a4b1002))) (q (q (w 0x3446e86bf0dc6 0xcfc5798ade8097 0x1a5c2f7867f17de 0x12c071867904c6) (w 0x3448188e909f2 0x27a025c3a11042 0x12c34981d10666 0x1a5a025c3a111e6)) (q (w 0x87c00e8f290bde 0x474188401d8742 0x195c53a409f8742 0x20040d282cb008e) (w 0x122c00e8597013e 0xd7c410890311d2 0x10b4021854e803b 0x23cc025801d0d26))))) (q (q (q (q (w 0x165c10a401d8742 0x1354085868b0087 0x273c3df865f0c3a 0x1e5438789251236) (w 0x1e6c3c8878f0f26 0x23ec465848b0a7e 0x240c410800d11ba 0x11e1d082130652)) (q (w 0x173434b8cef0f59 0x17b415b86310b1e 0x122c1d0821f0ee2 0x273c3df80431206) (w 0x1e443c987950e1e 0x13e4245853f0f36 0x237447d88cb11d2 0xca4410800d1206))) (q (q (w 0xa62021c04706be 0x23cc00e80430a42 0xc15c88b50076 0x14346b782de8007) (w 0x10c200ec5330a62 0x45415082550efa 0x1704443875c8077 0x3b640a28427083e)) (q (w 0x23ec46583550076 0x3446e83ff07ee 0x37c201dc48b0b22 0x1cc439b89250efa) (w 0xd941b680951b02 0x14c4299801d0076 0x83408a88fb1196 0x3446e83f71962)))) (q (q (q (w 0x5cc1cb403b8b22 0x36c09f83cb0f5a 0x12e40cd82d30eb6 0x17746aa85f7143e) (w 0xe9438e867d1a56 0x16441fb856d1292 0x228472f81151206 0x3446e80031042)) (q (w 0x148445a88e90d26 0xc450803b11d2 0xee41089030572 0x1f5c20f814504a9) (w 0x4542c883f70916 0x10e428080488087 0x39477e86610cba 0x1a4c1e5835f1992))) (q (q (w 0xbac0e3804311d2 0x1d846af87ad071a 0x1df439c872d124a 0x173c3bf87770ef6) (w 0x22d447d88cb0076 0x45417d83f70572 0x3446e83ff1cbe 0xc2c888211142)) (q (w 0x6ec0b4403b9206 0x11e0d88d4d00e6 0x38c50f892f1d81 0x11c20f81470eb6) (w 0xfdc2b685090a7a 0x11e481848b0b22 0xb94061818d17fd 0x4140488429015e)))))))) (q (q (q (q (q (q (w 0x6c41d081690976 0x2d34099404994fa 0x142402386bd0216 0x1d844e986eb0f2a) (w 0x35343d681a50eca 0x232c0d880491002 0x16441fb856d11f6 0x237447489030916)) (q (w 0x6941684047801a 0x15b4024404b9002 0x1644474804b09f2 0x3446e83f71206) (w 0x3427c80471042 0x8c25140479042 0x153c3088e271a56 0x1a4c1d0856d0396))) (q (q (w 0xae4001804703a2 0x2b22001c03b116a 0x36842a48a6b1b86 0x39408a81a7124e) (w 0xda418089531a76 0x23ec4658411120e 0x45400181a71206 0x3446e88211142)) (q (w 0x4bc3f38cca8047 0x443b285dd0dd6 0xee08a85110872 0x287c1be85dd0c1d) (w 0x266c2e8878f01c6 0x14b4019838b0076 0x14c46588d4d03fe 0x1f5c41b83f70d6a)))) (q (q (q (w 0x23ec46584f90916 0x23cc24082fb0a72 0xc0d388a1022a 0x241c74a88dd1042) (w 0xee0118903001a 0x39474a8e2d10dd 0x1dfc3cd87ab01ce 0xec1b481391a76)) (q (w 0x228408a802311e6 0x237448188fb1196 0x208400181a7001a 0x24bc74b895c8047) (w 0xee1d8867b0c5a 0x36842138ed91255 0x142401d4047933a 0x1262ac818e8077))) (q (q (w 0x343c50e81e10b7e 0x13e4245803b00fe 0x1a9401181a71206 0x241c1b48539076a) (w 0xc00688dd0822 0x4201dc8f31042 0x14cc56385110bba 0x110c32040118a62)) (q (w 0x442a180a90f1e 0x3a540d388fb1196 0x23741fb848b0ada 0x464838649001a) (w 0x188412c852d0065 0x1e3c6a6891b04b6 0x241c008899b13a6 0xca40d385391196))))) (q (q (q (q (w 0x2a3c245856d1d2a 0x3446e890307ee 0x3b6407981488023 0x368435a842700ca) (w 0x12e1fb81a708a6 0x109c6e18ed90b01 0x69c22985330e7e 0x188c679407f87ee)) (q (w 0x2754771879b0286 0x44c087807f0a86 0x441b489270096 0x232c24583f7151e) (w 0x69c00688dd11f6 0x15b44818e950652 0xc41080230076 0x1f844b781948023))) (q (q (w 0x13f46c183d91022 0x1f4422f88510c8a 0x237447d88cb066e 0xda417d88e9001a) (w 0x1bcc71e8ea88047 0x8a01dc7890eae 0x39c071884d084a 0x4544cc803b01ca)) (q (w 0x2374450836905f6 0x8e46588fb001a 0x2b24490807319ed 0x1c0475482c50e8a) (w 0x267452386b30e2a 0x39c07283910046 0x232c1808999109a 0x228408a82fb11f6)))) (q (q (q (w 0xee1b4800d11ba 0xd6c105827d0d5d 0x2bc3928479080a 0x61441a813d0bde) (w 0x240c01d81a31002 0x23a429081b311e6 0x441da890714fa 0xc41088f30822)) (q (w 0x3a0201dc00d11ba 0x19f41ab84e314fa 0x1a1428f8c290716 0x1dfc3a78ea8812b) (w 0x3942e7809f8d66 0x232c4cc802301ce 0xda408a82fb11f6 0x228400688dd07fe))) (q (q (w 0x2152011c56d1d2a 0x2a62558d831422 0x4c122875d0871 0x21443c485c10de6) (w 0xda408a80a90a6a 0xf9a009c3f707fe 0x354c20e87590872 0x27ec0ca81451db2)) (q (w 0x1d846af834f1992 0x1dec39c86eb0e5a 0x4c2e7877f0eee 0x6142a6813d08be) (w 0xfdc01181a31002 0xbec47d88cb1cbe 0x15b474a83ff022a 0xda40d985211206)))))) (q (q (q (q (q (w 0x3446e88a1120e 0xec04a8a7d11d2 0x4447480031042 0x4404a88e88047) (w 0x2abc17e86b88077 0x1f4204ac99917e6 0x156419b802f15e6 0x32440040d38a42)) (q (w 0x32648182b5059a 0x19e40d98a7d01a5 0x47604a80db81c6 0x34c09b80a702dd) (w 0xec1da8559005e 0x23a429081a10762 0x29f401186790022 0xc41081a31002))) (q (q (w 0x240c47d811d01a7 0x4447483b51042 0x241c1b480230652 0x47647980030076) (w 0x7f41648cab0e4d 0x2a540ce80a71442 0x240c0f88801037a 0x241c1b4800d1042)) (q (w 0x8c1d880030076 0x36c069801111d2 0x444748003076a 0x474085803b0046) (w 0x10e442840d391e6 0x173c218865f1b06 0x1d2448d8925139e 0x23ec46587450e8e)))) (q (q (q (w 0xf0a06dc8dd07ee 0x117c06d8b830192 0x25407183370fa2 0x3a541b488e911f6) (w 0x25600689030ada 0x4141f78c31005d 0x68c4008169000e 0x19e40d98a7d012a)) (q (w 0x241c19483b50a42 0xba04ac8e90ada 0x389431480a70cf2 0x42c54a8e5b033a) (w 0x6f401183b1012a 0x3a5446e83f7014a 0x241c1b480d30ada 0xc00683b50076))) (q (q (w 0x4447488211206 0x4636083c28007 0x8e45a84130005 0xbe0d8826f0789) (w 0x16aa01dc1a500c1 0x39c0728ed91b42 0xa1c08a884d041e 0x29f41b4800305f6)) (q (w 0x23740d383f708a6 0x8c46588fb001a 0x3a030c8f31042 0xcfc1f781db1c26) (w 0x9d43e885eb158e 0x3e33c83b114fa 0x25602f84771a99 0x1f444f885eb16bd))))) (w 0x1fc21d850d0906 0xc46e88fb1196 0x29f41b481a7001a 0x64c8210046)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3434717672510530833112377367758066559683469317),(1,136355549216821),(2,2435204416456364179460),(4,132500077051944),(5,14631420108),(6,1761333),(7,9150670546829671825448),(8,279807093712908628154850344992),(9,93546427826572506369415572007813907079294842699161625),(10,140750441906216),(11,100609676443681),(13,1008889889078911009),(14,11419241678048401534725865210908538918223942631449),(17,136349642915893),(18,6571780519281317035800425362956296),(19,1044956072983470213),(20,9150440845103512715304),(22,66498447197159077107204240),(23,106115624206510),(25,76473413536707950306009128),(26,12483674284),(27,2040039),(29,10330613544186575724551),(31,1153058959668330695),(32,8560081975006121230376),(33,39098826290974173040243937756438713761702124888089),(35,1182071540700742933386845876225243530068697110),(36,129757875568680),(37,11419163622717781588658078043660166617554735013910),(38,70124560519167615516966952),(41,104464813072519),(42,973113962778582651645198696488),(43,596752086446922431666479071272),(45,72846267120461842346066065),(48,614087778328549659218641592360),(49,2535563662182935433296210846588946),(51,18135842833758628912242693),(54,2072817),(60,79723788034088),(61,689131016530862120),(63,11419163621355655159412665086303890478336007356422),(64,84121834528808),(65,84122371432488),(66,123159664861280),(67,972861642219069573),(68,83572548509737),(69,131956429430928),(70,10268893316),(71,8892267487368991350926),(74,9150670547919585878025),(79,466886184911066879527975888547949901299716),(82,614061784984487316507129774105),(84,37782732320128344095424534),(85,594277112988789785409853915271),(89,9150274193776230678673),(91,113260906021007),(92,594278925750257843006511415336),(93,8458787400623784877037375919276092),(95,13577312604388730921039),(99,97867541938228),(100,41209779926661414990790342525101162502),(101,16644972668),(102,132506252443866),(104,166646381895917574),(106,297080352262427933156668006664191605575200020611039236),(107,1491011),(108,1080969473349263401),(110,103365100068916),(111,16644972608),(112,14429610036),(117,1022627332334852472087108829224),(118,14765203603),(119,136349710737557),(120,87970796412980),(121,382498151756759435198178190410558245904404),(122,10000425012),(123,626449649592270564209365942312),(124,10268876852),(126,12953264180),(128,8117540285962473644180),(129,8117414167029421744180),(131,106115557187636),(132,15570346036),(134,695760084589329389408634708000),(136,17181450416),(141,103366625956763014963183620),(144,106115154256019),(145,1117010915356762244),(146,100615246479400),(148,623988277804234889067247009845),(149,14362550358),(150,8892267480221159063604),(152,129749016420389),(154,8855477610053702779070),(156,4828281495442836010299105454340272617519579161),(169,51509734987502575441508606129801043986),(174,100616857894952),(176,1393940871747374450277343894731671087844950041),(177,6267544374017579297857590547357737),(181,2150158270771006118239077379776518),(184,1042376948950021300462459101209),(187,188591443206755395842961478705314386353932641885397032),(188,1035911484763086872),(189,284361177800778518173198787046958210091618364102639620),(191,846774597487591476),(192,12685000756),(195,11363757335096324431892),(197,7637731257221951586344),(200,1139547055435473041),(207,103365100077108),(213,126453837250584),(220,6267574083974059259697620790468649),(223,1932097572630437905),(224,8892253978218906919048),(226,1843353),(228,6457081081462711713832),(231,136905372795073),(234,548888),(235,138001326964788),(236,9445858971761623122092),(238,549947482372173121937183028115564302221316),(239,10367633169960086642720),(243,1315075283132653572),(244,12282388532),(245,12550823988),(246,95118829854760),(247,11611185192),(248,4169256927621164466193),(249,11073388584),(250,11074052136),(251,11611185204),(252,8338811121961370976389),(253,11074052148),(257,34155991790795351010910216),(258,102815344263220),(261,9298023808194401632309),(263,3800277004653611393031),(264,10846928735012546469897),(267,100615381352488),(268,119861197521044),(269,1085494517882585128),(270,100616522227752),(271,127005875298344),(272,127004801294376),(274,118207768731700),(275,8523413684433934409780),(277,819750800901324841),(278,1035927981732978729),(279,2097345),(280,15973703870),(281,2089328375840462830992616904319001),(282,1052348176231371079729610563601),(285,15503237160),(286,1153053461505999041),(291,20771479608897131253217370973187416089),(292,1044931881714614312),(293,8855234388183684874281),(294,1044926384022028328),(295,1044931881714384936),(296,1044931881580167208),(297,12953559092),(299,16980090932),(302,100615381483572),(303,3910993502292410744876),(304,1139547609687924919),(305,9150625513034636337300),(306,812186593374793230412621152326),(307,106115557081140),(308,571996606628054973955877183505),(309,1121496922798039153),(310,968389382498304132),(311,12953559214),(313,1153054008711544992),(314,14497194132),(315,12819292332),(317,16711876648),(322,18777576763040999609820875888265601049),(324,8117418667880270217364),(326,275402997032959603723732355320020881688228911336726548),(331,139101174472878),(333,1085494516608581673),(334,762589200116469028006358343686),(335,13208337187766832455727),(337,12819341489),(338,72543518913499502723891346),(339,11363757329598632009769),(340,72544035534936202129121321),(341,17181294764),(342,132504104681649),(343,138555176222816),(344,1040455773099253903),(348,16644014144),(352,8620613410834464250672930269503496),(353,122105418783589787157012497),(359,16711360552),(361,106114751782952),(362,97318524297256),(363,132503634845736),(364,4169401061503622676497),(365,869299194305134737),(366,855778497939030148),(368,97318390079528),(369,132503030833192),(370,106114751537294),(371,1117025214242963671),(374,132504104607784),(375,1153060608801169580),(376,132503030603828),(377,15237479035876493942822),(378,1117024664621465641),(379,115461875015732),(380,120960373006388),(383,9298023809294114586677),(384,4611978784842451255318),(385,767554863178799545422083964932),(386,9261337509272361509036),(387,97868145918004),(388,82473305399348),(389,12013690932),(390,87970997739661),(391,74962293128619374752178216),(393,132506654711860),(394,11678351412),(395,3568538477255042852988783921808678113652244500),(398,6247291662581794261398165586632710),(399,124805576818740),(400,14161658060),(401,120960709066804),(402,9798992004),(403,1013430876531531828),(405,95668518723636),(406,5699946427908623709624526084317192),(409,140752992198846),(410,11946467380),(411,15101173908),(412,136353871831172),(413,70124671231164953828556840),(415,138003206406292),(419,1711436584052023349),(420,7121298999745113628812),(421,14942159957622517809158),(422,911201244335927806943218360353),(423,1261037034399776773),(425,10402971780),(428,2040001),(429,990895281846403185),(432,138003206013061),(433,15089999660526313381934),(437,990907379896852532),(439,5132063720527024347046032489914400),(440,9335043388884110278804),(442,14020088499305101885472),(443,139104395698359),(444,106114818875444),(445,1810638),(446,1139531663681945745),(447,1117013667558613167),(448,16980123821),(449,140750441865361),(450,139104932773974),(451,103366374359080),(453,1564844),(457,3910998008641286946860),(459,6493974569610130808872),(460,132505580740660),(461,132503634845841),(462,614091105309879644986851598476),(465,28412966809694823700963348),(467,1116993323170693172),(469,779210706197209128),(471,626470203950983986178948333718),(476,139105000063150),(477,77380476908363487101722664),(478,16980582620),(480,824241204912750632),(483,136902151225504),(486,16711688232),(487,257522660963008507887502041096),(488,19647332235249081641074710),(489,8276134276314787336632057165553712),(490,94568738668686),(491,1153057860022009908),(493,141303955112000),(494,990887585466425396),(495,9445602264933259804822),(496,16712081448),(499,178125984538628),(502,72542818049827336828797060),(510,124825760307802113252712527),(511,3837386685925652897799),(512,61146779980866066697430374704826826800),(513,594273787262122159171592822824),(516,126458200178887),(517,16175128769),(518,132506654728232),(519,71939572733229025648033926),(520,1139537709519003701),(521,1974465),(523,623988277804234894565006475317),(524,140753663287468),(525,76170812957718852141391897),(531,15053020595190753755202),(533,1044942876696543284),(534,1153053461505999038),(535,8855410017022669627444),(536,1540298698364862486),(537,918838789870395537),(538,1387177408666705956),(539,31435871731111196889522198),(542,76171477301769268245299383),(544,309514329740872988338835390496),(546,15101255732),(550,14497276037),(551,123159664394264),(553,4612122917624860950560),(556,1220660),(557,170159960956085299831336121654830084456480),(558,3813846674439143418487930540430831094952435737),(560,596752991886696863799912210484),(562,180326886932547),(563,1085487370991141009),(565,13577312602189103489072),(566,1153048512227303590),(567,1080944184649654312),(568,8597155631329501675572),(571,1085487366695616552),(574,3837359664329499344904),(579,12987070839973862809632),(580,8194355942810861777646657154154518),(584,1085485721589309585),(591,100615448461398),(594,1139547611029438518),(595,18777455051249496808386898365258080264),(600,26296350433634148407255060),(603,990907379897016372),(607,1080995317242536077),(608,6247145584145743035067464222449670),(617,132506252337342),(621,118760410341428),(622,3579082731498989207584),(629,14563328024),(630,120960775823493),(631,14698610836),(641,1000352269977598010409617891360),(642,138554573168781),(648,37480611536681379444654146),(649,123709756219444),(653,130870831952070099880812585),(654,6752301054681798467624),(658,16980222140),(659,108097937136992260),(660,1540282755446136851),(667,32040039506532928642973762),(675,968374534258720808),(682,9298285040065083605182),(689,79723720908840),(695,8855482114748747661364),(696,34155954870277359087591444),(697,13208364209916567371863),(698,15237506057474526461990),(699,11806425149670160539665),(701,9297843639466133823521),(703,1085495068713132084),(704,1393940871747516479141375800033539079272562696),(705,4612122919274396745760),(706,4612122909926467412000),(708,5679688780127776972275093625577492),(718,15638257704),(720,132506789404712),(721,846758102799622196),(723,16175145000),(724,16712015912),(726,1044959371517657128),(727,15237474527328594223145),(732,18777272484797311280757845317650685960),(733,12101960385859286278169),(739,138548733771828),(740,896320791733747847),(748,990895282383364229),(749,1135039063399170220),(753,1648378493358686254),(761,1040455772629491847),(766,137999716352052),(768,7969714099905477648424),(769,16175128774),(773,936843839980765224),(777,136351723290676),(779,63145591211940777074078479154420432956),(783,1135039063399112893),(787,116009483796532),(791,1589839394113216572),(796,58034601211620937035071528),(799,1153052358101598260),(805,2072795),(817,1044954423179378740),(818,7674624745369370665000),(823,1134989028707237940),(824,120960776290356),(828,1499283),(842,4381532852078428487447193244139545),(843,16107937998),(845,1080990919195885743),(846,11363433067675876794373),(847,876646),(852,104464343285907),(853,1769950938648330244),(854,29319919505397767626555414),(857,1823994134176776196),(858,31435023104301719850500104),(859,1842008532686258180),(861,136896043286552),(862,3925312291963820732886496538083335138504343577),(863,15385147558008749203476),(865,137454457315518),(867,1585320401457127441),(870,3481873),(873,4169401036213244305413),(874,3252501),(875,10805051408),(876,51509734987504691061652396035407020053),(879,120409141018772),(882,529895767505909956535632642182),(885,3547417),(891,3252517),(893,3350821),(895,3252519),(897,4612122919274396909628),(900,3449129),(903,3547433),(904,14352044320389790793794),(905,14499618272979467206722),(906,1783483730447679532),(910,123709823779009),(912,14942340130748496445506),(914,1949883),(918,3547445),(919,279793189258058012312113192982),(921,106115154362503),(924,3547447),(927,119687567288493311217205314),(928,138003474841748),(929,1126004373065261239),(935,3547457),(936,3252549),(938,11990861065210066034732),(943,3023177),(944,3481929),(953,131951194325124),(954,3579082717203525869585),(958,3514711),(961,923341288442593425),(962,14430027799),(965,132506722082980),(975,111225344864159682423021613),(976,74962256316238360481398917),(979,3481959),(984,1044962122311278799),(987,10920940901734180749329),(991,3481969),(992,508966136084504593),(1000,136354073264332),(1001,29318849472626708401299478),(1003,34155954870293305093259286),(1007,131951059804241),(1009,74960411299515081279283332),(1014,13577366650331427348521),(1017,8892253978219376681096),(1033,20771479616322655426023469253168414775),(1044,34155733495837676966060064),(1047,8194355942810861777645007618179094),(1051,3800421122591674408982),(1054,1540287703248216083),(1062,37781330218940160975044630),(1064,32040076422541273222185026),(1066,1540287703248683030),(1070,140753596367067),(1074,1648378493358686247),(1092,15503646772),(1094,936832844864520327),(1102,15089828501747556081668),(1107,12953354292),(1124,19647258416744840498020384),(1126,136349240836228),(1143,13577312605488242360365),(1148,96718677692073663508422681),(1156,1540287703718486098),(1158,139105000063164),(1159,139105000063037),(1163,28412966809682178847457288),(1164,108313439240333),(1165,3383639),(1168,3383607),(1170,3416445),(1171,4612194978516762591264),(1172,1071984270166614182),(1175,138003475005588),(1176,9445872513348978540692),(1180,3121521),(1182,139104932954332),(1184,972883632652992648),(1189,1540282755446136839),(1190,141303955292224),(1191,936832844864536709),(1193,4612122917624860639254),(1197,17247993920),(1198,16107348102),(1200,12282282134),(1201,12282380438),(1203,3514721),(1204,2892097),(1205,103366039601204),(1206,11806353092076122742801),(1211,279807698139001511263657599014),(1212,16779108527),(1213,262470492037476332793191841836),(1216,140750441808025),(1218,14631420101),(1222,972861642084851847),(1223,8782540869556344792471200375939080),(1226,3416373),(1229,12987016787981905698841),(1230,423386195876323335),(1232,3383655),(1233,8560329691126360490116),(1236,215421214167891416914290016281),(1237,120960373129349),(1239,10920981424784978264089),(1246,15101255863),(1251,124257968726189),(1255,3449161),(1256,31435650401719606072344584),(1257,31435650392705809076453384),(1258,31435650401713008331194376),(1259,140754468790479),(1269,855771900198150286),(1271,104465886683271),(1272,37783433305410893599178784),(1275,118757524684948),(1276,11990861078954968186946),(1277,1387141674270367780),(1286,2072628),(1287,106115154460822),(1294,37782916796576829731733536),(1295,124825649627337670324174870),(1297,8855513642148115456150),(1301,9445818464106941382829),(1304,127558516768901),(1309,3514697),(1312,34155733387751284634075144),(1313,124258908332187),(1315,1787965337157812228),(1318,12550668438),(1320,309514329740872973494287368224),(1322,11806353092076256960529),(1325,12101573072442370629640),(1326,12101573072442370629657),(1327,31435023104301719850500113),(1331,12101573076292473503812),(1332,12101528030948404568089),(1333,14610298737421724516418),(1334,15385147558008749203492),(1338,279807093712985204193264795680),(1341,141303955292272),(1342,219),(1344,34155954870293305429254226),(1351,279803768539670353421751623705),(1355,37781330218940160975093792),(1361,257506036793989633953746829320),(1362,257522661221262924919569956886),(1365,3449113),(1379,16779165879),(1380,19647258394216945212899336),(1381,15237402456538739040278),(1382,1261030437799796758),(1386,16712007895),(1387,113811198836890),(1390,7674638264415596716168),(1397,1117010917370028164),(1404,1071984270166646959),(1418,16980582553),(1419,886468435123296013548869959702),(1421,1126004373065261234),(1426,1080981565830127687),(1427,1044962122310688903),(1429,309521886228293921513503588400),(1435,13577880060690827116592),(1441,140754267127919),(1459,106115154362518),(1466,138004548583588),(1471,8782540868951955669640180626825224),(1472,1022615852926019911180568018966),(1473,11806425149670160670752),(1475,14648192032383135481926),(1476,1116998822943662096),(1479,16980582593),(1480,2072769),(1484,1153060609472446652),(1486,11437373169107428777991),(1491,869298094457880736),(1494,136353871487108),(1498,1585335794821341216),(1506,120960709066900),(1507,12101532530699875459097),(1508,12101532540046865457160),(1509,2435204417556077133828),(1517,15973466235),(1518,8892262985418631422092),(1519,139104395952316),(1520,166646381761675270),(1521,34155733486830476436119574),(1525,257520847020840731086673985561),(1526,2109531547609381942350203314241544),(1527,15973769406),(1528,14430027926),(1532,31435023095294520595759112),(1536,1085481319381696648),(1544,257506036793998641153001570312),(1546,1261043631469543441),(1547,1126017567943016582),(1548,1080987069898653895),(1549,7637744768020833730696),(1552,118211593429015),(1556,140754468700333),(1560,124809335308436),(1565,140754267521199),(1566,140754267545775),(1572,11437445232199360462895),(1575,14020088513050138124341),(1577,34714098371530974360876913147404806476809793323014),(1578,1585329197751713884),(1580,103370168164009218761343015),(1586,16711876801),(1589,932349587208978577),(1593,1121528263174127640),(1594,136349710721158),(1595,16712081624),(1601,309514329740872988338164072470),(1602,132504104599705),(1609,2040049),(1624,31435871731111196889497625),(1629,1855540226450571272),(1632,8892402627796626940069),(1638,15680241429891399680048),(1640,17181909145),(1644,1153053457546215574),(1646,6247145584145743035067464222392326),(1647,932349588215693462),(1648,15975344272682642743337),(1653,14765719699),(1656,16175128711),(1661,1000352269719158943043713048608),(1662,1067474069577007252),(1663,4169428084752600719427),(1665,118757524668425),(1666,16711688345),(1667,16712007873),(1675,34155991763780351859884040),(1676,16711868551),(1678,127008023134343),(1680,104466155307150),(1687,1135039063399170237),(1688,11806479192865823432736),(1689,32040076413534073967444034),(1692,1085495069048881318),(1694,90169685377157),(1700,116011228913830),(1702,136349105725449),(1705,15385147558008279416877),(1706,131957436235919),(1710,2040033),(1715,1121528813534683332),(1716,16174932161),(1717,13577312605487772336169),(1718,118211594469559),(1720,14647106643980540108804),(1725,84122774044726),(1728,309519165997544756919495245870),(1729,1711436584253612092),(1731,1616848897383784530),(1732,87971199107208),(1734,12101573075742046683204),(1735,487341180580491557492088282609732657807376),(1744,436896997912608790),(1745,1860043276791988246),(1747,1711473419906539573),(1749,869295345343234198),(1751,11363487112520941248532),(1752,7305658333200229924999),(1754,1711436585126035507),(1755,1126013719048093846),(1758,3568273057008844520987282489614878585668354080),(1762,111225344855152482161532969),(1764,132506655047886),(1766,14905446628856175190060),(1767,31435871731111196889522201),(1772,17181368473),(1775,14020088505352482988085),(1776,96718677764131257546350633),(1778,9224453027221464154265),(1780,17181425775),(1792,1022615847539566129260517646358),(1795,93702598165064096694992915),(1801,136351724003460),(1803,623994323909180582197724250245),(1805,139104932823228),(1806,16980582583),(1809,136349710737540),(1811,1117016417277452433),(1815,14832746629),(1822,11843201538727830822919),(1828,16778911919),(1832,1080990367291875392),(1835,2150158273491163044391430960373764),(1839,463918594066292761),(1841,1135007721545826428),(1844,120407261872268),(1846,990879888885047436),(1847,131956831232041),(1849,279807093712908628154984661040),(1852,4169401061503622692881),(1857,12101573072442370629649),(1866,136354877808745),(1868,124807321936022),(1875,16980582463),(1876,1000352269977598010409483690016),(1880,123314344747334449559617602),(1887,9150274191577006022788),(1896,12102523335812707876934),(1897,54500498020120385993879010974596907074),(1898,1315075283132653589),(1900,15089733919008555704326),(1902,1022571721747150195295640870967),(1904,120960373596308),(1906,45640786973546038176194568),(1908,1657456611449176161),(1919,1261025489527685125),(1920,279805883532494221738529398792),(1921,1010196854899879905402200621122),(1923,1121484278414360724),(1924,118759537975444),(1927,136902151168150),(1937,120960708673669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2543215 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ec46580f30b11 0x69c006800311ba 0x3a069c0231042 0x18445080d301c6) (w 0x13e400180cb14fa 0x3e00688f311d2 0x534390850d0219 0x228408a884d1b9a)) (q (w 0x3446e88fb1196 0x1860118821034e 0x87c1d88bef0b0d 0x1c9401a827100c2) (w 0x16842988533081a 0x3446e8411120e 0x11a065c0030bca 0x228408a8c830a1a))) (q (q (w 0x160c46e88fb1196 0x340118369034e 0x18a460b40d39042 0x34e42c389290b92) (w 0x32c069821f0762 0x16842f28a7d012a 0x237420889070006 0x23a40078821001a)) (q (w 0x14b41bb8bde801f 0x23cc72f88a10197 0xc46e89070822 0x36e0078821001a) (w 0x2b3435a853b0219 0x322071c073034e 0xfdc0718113021e 0x23a472f88a10b2a)))) (q (q (q (w 0x8c06d800d11ba 0x326465800f1042 0x2754241816b0b01 0x114c23e80c9133a) (w 0x232c47983f70b2a 0x69c00688dd11f6 0x36c410800f00e6 0x2b22064c02311d2)) (q (w 0x22840308115057e 0x8c1b48821034e 0x3446e85330a62 0x23346608a308047) (w 0x8c57c8679006a 0x33c46e487250f62 0x156400185990bca 0x3c03980db0192))) (q (q (w 0x3e410800d11d2 0x233460b810506c1 0x19e43018cf10762 0x13e4001800f01a6) (w 0x3447480db0192 0x148453e80cc801f 0xe00780030047 0xc92007c3ad19bd)) (q (w 0xa5c1e440618cf2 0x26040db83a505a6 0x57a064c9070d0e 0x3360db894101de) (w 0x34e17d82071549 0x44400a82d304dd 0x5d41ae8034802b 0x18c46188e4902fa))))) (q (q (q (q (w 0x2745ba87a10fa2 0xfbc01c85050136 0x5547118a7d03ea 0x26e32a800301f6) (w 0xc03d811f0d51 0xd204dc09b013b 0x290c158856703de 0x6640ce84bd0986)) (q (w 0x8ec2ac8e2302aa 0x18a415840db8b3a 0x36c06640ef92f2 0x341d28003036e) (w 0x6dc04d809d116a 0x22d415c8003074a 0x9942ef89f88137 0xa04ec6090c0e))) (q (q (w 0x22d404d82ed190a 0x8dc11c82c08137 0x1ce4396833113f6 0x190c32f87e10fba) (w 0x2282066c2fb0cfe 0xaa41fb80db81a6 0xc00688dd11e6 0xd2079c9030b2e)) (q (w 0x18cc4bc826f1636 0x4461d284cb0e82 0x142434b85ef0199 0x388c1f781f90222) (w 0x15642cb80fb02aa 0x6dc1d280f31206 0x336481848b0006 0x33445081271b11)))) (q (q (q (w 0x622066c003036e 0x9bc017803504fe 0x5440ce8a4d01de 0x3ec1d281b704c6) (w 0x674077822a805f 0xcfc0298151141e 0x10841f883e30b1a 0x197c3ed89cf14b6)) (q (w 0x2fbc33f862d0c86 0xbc28486970bde 0x240c2cb848b01f6 0x14e02f83a5036e) (w 0x6dc00680f3019a 0xae404d83a50006 0x376406d40cd916a 0x23cc34883f70b2a))) (q (q (w 0xc00688dd0816 0x33645a809b019a 0x362206dc07b02a9 0x6dc0cc816500f6) (w 0x2a0203dc3a50006 0x3be245853f0c5e 0x33445a810b00f5 0x174c2ea80a080f7)) (q (w 0x1a1c1c08cd88143 0x8043238152823b 0x2494120824318a6 0x1d7439c870f0e5a) (w 0x14cc2688e830eca 0x165c08c811705f6 0x2612097c2cb00e2 0x28c42b3877302da)))))) (q (q (q (q (q (w 0x6e45f789fb03c2 0x165c47982f51aaa 0x16bc65d41339206 0x123403883f70b2a) (w 0xc0db811c827b 0x241c066810b116a 0x1cb414e823e8287 0x81c20f87650e1e)) (q (w 0x23ca0a3c11907ee 0x55402f8147005e 0x42c0a0850901f6 0xc0db85970916) (w 0xbe00688dd1206 0x20040538c6b0265 0x3bc0978199033a 0x23ec46588f307ee))) (q (q (w 0x3446e89030216 0x794536875c825f 0x1cfc3a88d711da2 0x14c0aa413389a2) (w 0x6dc085812f01f6 0xbc00683a50006 0x50c03d80cd116a 0x27bc01583ec805f)) (q (w 0x70c07d81550996 0x283c31983a10a12 0xac71784ca80a7 0x8a43b980ff02aa) (w 0x4840db8db71bca 0x18cc31683a116ce 0xc01788a1141e 0xae066810b116a)))) (q (q (q (w 0x9cc15683510331 0x6dc3488c85074a 0x2752017c10b0006 0xbca03dc3f70b2a) (w 0xbc01540ff8b2a 0xb72015c0cd116a 0x42c079402f9c46 0x6dc1d289d7023a)) (q (w 0x2e6400180c90006 0x241c015835f12b6 0x256c5cc8d69116a 0xac1af88b5120e) (w 0x360410083308193 0xb2c1608b2b0e6a 0x1f8a066c59700e2 0x90a08ec0ed0bb2))) (q (q (w 0x1d94387824100c6 0x165c03882cb1d06 0x904100815280c7 0x165c03882cb0486) (w 0xf8c4e3824a8243 0x19644bd87c10522 0x240c47d88cb0a1a 0x442097c5591002)) (q (w 0x4460c4827f1232 0xdec2f78bdb0199 0x156409780fb0222 0xdb41b288cb1002) (w 0x14cc29889030916 0x3cc17d835f078a 0xac06481c3074a 0x3446e8003116a))))) (q (q (q (q (w 0x31d41a440cd8136 0xb9452680510182 0x70c1d283c505b6 0x45c268806280a3) (w 0x26c48188fb019a 0x3446e80511002 0x22d4015835f0192 0x18b46db40638006)) (q (w 0xd04507819d016e 0x14403188a1024e 0xac0e1835f074a 0x4ba031c003116a) (w 0x14a409040b78a16 0x1e3c39c870f1236 0x1d7c5e440cd8f36 0x315432c80b70c12))) (q (q (w 0x1c409e88f3019a 0xdb41b288fb1002 0x3446e802b0192 0x240c04d85970916) (w 0xf1402882b500c6 0xac0e1835f074a 0x132a028c003116a 0xf8c6db80fb0d2e)) (q (w 0x283c4e8862d0c66 0x122c0e1812700a6 0x165c03883a11206 0x19443a140539206) (w 0xe845d380531712 0x26c03180511142 0x22d401581c306be 0xae45a84130006)))) (q (q (q (w 0x49c0d6867901b5 0x123403d405181f6 0x25a44b6405380e2 0x1f475f40638d8e) (w 0x26e600837a80f7 0x105c17487f30739 0x2de00180fb1cd2 0x2da064c52d06f9)) (q (w 0x26e01583b50136 0x1282029c1a900a5 0x7b460d803907d6 0xe617086650126) (w 0x3372049c48b08b5 0x183412840b7932a 0x37645638a2305c6 0xec419e862d02ba))) (q (q (w 0x7b40938961043e 0x49c10b815d0102 0x1f440c88c6a8103 0x1c84166843b1002) (w 0x23ec4658ea90786 0x4d447940cd835a 0x10ec22187d11b1a 0x273c4b385450a22)) (q (w 0x23ec46587490e9a 0x14c4481848b0a72 0x17d420740db8a66 0xdc4003823b016a) (w 0x33f405087d10116 0x243c0c48525023a 0xed406d80cd06be 0x14cc29881ad0a72))))))) (q (q (q (q (q (q (w 0xac325852d0caa 0x3ec32488dd1206 0xee2003c003001a 0x1c1c583b319fa) (w 0x6b4296864901f6 0x121c6de40078006 0x287c1c887450f1e 0xfdc0ce810b07a2)) (q (w 0x232c4798e951aaa 0x22840d682fb11f6 0x14cc29880031206 0xac1b4800d11ba) (w 0x3b843e8408b8bba 0x18ac53e80fb06f6 0x22c2aa85ef016b 0x14e435280030cfa))) (q (q (w 0x22e0158907076a 0x1d1c0228117016d 0x34c454b884d04e2 0xda4045838d0716) (w 0xbec4658007120e 0x3446e802b1142 0x3ec18680f6800f 0x6b429681910066)) (q (w 0x72401a40338106 0x388c022c0390122 0x20c0d68d21033a 0xfac19240b781f6) (w 0x1f442aa80ed0e82 0x29c0578d5506f6 0x19f453e80fb016e 0x2de01983b50d4a)))) (q (q (q (w 0x33601580030a72 0xe5c061819302ed 0x30e1c5809705c2 0x20040418033019a) (w 0xed429c80070352 0x1e001802b035a 0x62435980190141 0xd7c1b3890f1b9a)) (q (w 0x232c40082d91cf2 0x240c01581ad11f6 0x14b446e894b0a52 0xc00680fb0c92) (w 0xc45085390066 0xd2c75440a1800e 0x241c1b4818713f6 0x246c294894b0142))) (q (q (w 0x1e6c3c7874f0e5a 0x237447d88cb0a86 0x2284481848b001a 0x2002003c0070056) (w 0xac00381a9016e 0xed406180030a72 0x20040198083035a 0x14e401580070352)) (q (w 0x1e00180810006 0x36f453a84430f81 0x295448783910b7e 0x122c47d88cb12da) (w 0x192448185970592 0x14b41b785330a62 0x3446e802b000e 0x273c38482348067))))) (q (q (q (q (w 0x165c01987490e96 0x2ca019c903000e 0x3b401988010322 0x228400180fb0a5a) (w 0xecc05689ea8067 0x20040c880c90166 0xac0d680330352 0x3792019c00301f6)) (q (w 0x14e40d68127075e 0xc01986490a5a 0xc0a019c02b076a 0x29ac1c689211ae2) (w 0x1d142e085c303ca 0x232429885330116 0x232c4148b830022 0xb2424588dd11f6))) (q (q (w 0xda448180070b2e 0x340158033120e 0x5ea040c8a105f6 0x24946a983910002) (w 0x1eec387872d0a36 0xbec1b482c90f8a 0x1c8409984888003 0x46e287ed0b82)) (q (w 0x122c29885330a7a 0x61b485970592 0x373429486d30d65 0x246c5ce82a7030e) (w 0x1ee439c872d0a36 0x22e17d82c90f8a 0x24844ca831d065d 0x1dfc3a287471296)))) (q (q (q (w 0xbec1b4851b1bc2 0x4045834d0143 0xc0a088fb1196 0xed429c86a50b2e) (w 0x1c4508033120e 0x3446e89030056 0x37a46b540818102 0x2e0c3a587bf0762)) (q (w 0x2d433d40b78592 0x20041d8812718d6 0x20405b81a10352 0xcc48386a506d2) (w 0xed40018903000e 0xf0a003c5390056 0xce1b48d310586 0x3a425688551c0d))) (q (q (w 0x61c4fd80211ae2 0x1d1c490891b132a 0x1b5437f80330e8a 0x14c41b4873f0e42) (w 0x1b6453640218a66 0x1e442e287390d7e 0x14345da8a1d0f36 0x20c23b403386d2)) (q (w 0x14a44a58be08103 0x246c0c389fb0107 0x150c3cd878f0e5a 0xcc04088010042) (w 0x23ec4658a7d061e 0xda400380030282 0x86015800d11ba 0x78c0f280d50e7d)))))) (q (q (q (q (q (w 0xb1c3ba88c90a1a 0x14cc298836905f6 0x27ec068882e8067 0x26545ce82a7030e) (w 0x33ec3a287471242 0xba040c36905f6 0x146c4a7808f071a 0x1f443cd8497015e)) (q (w 0x2004390843b176a 0x232c29885330066 0x840408a7d035a 0x2284003806d120e) (w 0x237400181410056 0x2ca017c8fb001a 0xdec08580991cda 0x6b422f8da10fa2))) (q (q (w 0x34435f403381f6 0x320c52887910232 0xcc390850d176a 0xbc03185831002) (w 0x23ec4658a7d0102 0x841b480030282 0x2374003806d120e 0x8601588a1001a)) (q (w 0x3b41cd8bdd06f5 0x3ec18680b3149a 0x1f4048809a805f 0x6a440081a10006) (w 0xce003802b00da 0xc0198e23005d 0x6a440081a1000e 0x144010c02b0042)))) (q (q (q (w 0x28c05e402f8006 0x25b43a5819d0d9a 0x146038848d058e 0x10cc03d80990135) (w 0x49c33c80511002 0xda400181ad0762 0x1c01080cb120e 0x182017c02b005e)) (q (w 0x127404c888d0066 0x1c01083b10866 0xac01781a91002 0xfdc1e740078006) (w 0x23a40e280028043 0x16540104003800e 0x26844e78d8e800f 0x79403340219236))) (q (q (w 0x206c68288ae8057 0x208c68288b6805f 0x14609588148067 0x1864598d05103d) (w 0x52033c38511bd 0x23d445680158d32 0xe2c5a1406d806e 0x122c5c087b90bfe)) (q (w 0x223a03dc64907ee 0x1ec085811502ba 0x1ec668880e80f7 0x14b449e8c290b7e) (w 0xf3445588b71ca2 0x19c01b806d129a 0x23d2036c00d0006 0x1ee0018037171e))))) (q (q (q (q (w 0x6c42bd8ee507bd 0x1cc1d2894d0706 0xabc24583f70836 0x39bc00680671722) (w 0xc682803700da 0x2e44019406d80f6 0xef2019c00300da 0xcc45b806d8a5a)) (q (w 0x98444f40338006 0x241429680151cbe 0xcc47888b300c2 0x340018067006e) (w 0xdc03688f4802b 0xd7c75383d08067 0x1ee70d82fb022a 0x2aa036c06d0005))) (q (q (w 0xb540e4867d097e 0x82c155838b06b6 0x132a03ec1af14fa 0xe5c005895d0896) (w 0x25c30582e11836 0xeec315865100fa 0xaca03ec1af14fa 0xb540e480ab097e)) (q (w 0x6bc1c58d21006a 0x23e0d783ab014e 0x133401880390251 0x6bc6758325027e) (w 0x304690403192ba 0xa0c20b820b012f 0x18dc1c6824d049e 0xd6c1af80311352)))) (q (q (q (w 0x6bc03e808f12ba 0x17c0378a7d1006 0x45465886b503fe 0xed40a080371146) (w 0x122c2c883f7034e 0x3403380150066 0x266001806d055e 0x105a04dce630781)) (q (w 0x414051c0910072 0x200c0d7809b0157 0xed435a805f00de 0xcc2c883f7034e) (w 0x122c0068067002a 0x264001806d055e 0x41431989aa8137 0x26c085821712c6))) (q (q (w 0x5d460d40998132 0x6bc1c682b50336 0x1adc28183d3015e 0x200c41e8a670d66) (w 0x1d3c48d89cf0f7e 0x17c032806900de 0x1e6c3c787930f2a 0x266c68b84dd08be)) (q (w 0x164404c85090d2e 0x23fc15781a707ee 0x19c019806d119e 0xce00a800d0006) (w 0x3634256801f0d55 0x3ac4e789090dfa 0xf43c787931236 0x16441fb89d50a86)))))))) (q (q (q (q (q (q (q (w 0x6b430040698916 0x3ec04dc4f50133 0xcc03688230167 0xfdc54740338006) (w 0xdc03688f5016b 0xcc006800300ce 0x1ee459b40b7802a 0x30a45c085bf05de)) (q (w 0x225c3248681127a 0x23842c983f71cbe 0x3403382c9006e 0x2f600182af0a5a) (w 0x45444b8e1d055d 0x3403380b7017a 0x2de00a80330006 0x2f608581ad1e0d))) (q (q (w 0x149c3598daf03b9 0x58c4bb806b0bc2 0x81c08c8007022e 0x122c1fb81d50592) (w 0x34c78488a28183 0xfdc27a80fb0b26 0x3ec05e803711ea 0xcc05b806d1046)) (q (w 0xce006800300ce 0x12940d3807b1209 0x241429688e7002a 0x3400180670066) (w 0x1b607d8100802b 0x31cc07d8a7b1261 0x24142968015103e 0xc6ae80030066)))) (q (q (q (w 0xc1e688a8802b 0x9c70b4033801a 0x9e08281f507de 0x22b203dc21d0e65) (w 0x297a05bc037079a 0xa2410540bd834a 0x11bc4ae835b02ca 0xeec03e865100f2)) (q (w 0x11bc047803080fb 0x105a018ca7d19d6 0xd6c17f8035012e 0x23c16a82e112ba) (w 0x130204bca7d049e 0x1d741af872d1aa6 0x1e420f835b0eca 0xc431b809700be))) (q (q (w 0x195401b800d00fa 0xc06b8141002a 0xe2c37283d48063 0x1e6057808f0316) (w 0x1d6c0cd838d1595 0x17c237841f02ca 0x1e619480af00f2 0x22bc00e86970061)) (q (w 0x8343f886d700f2 0x122c55280bd03fe 0x394453e83ff07ee 0xbec08a80d7079a) (w 0x50401b800d0652 0xcc00a8003016e 0x14242d48026803b 0x1e60d883c68063))))) (q (q (q (q (w 0x2f2061c3a50006 0x6410b40c987ee 0x109c064810b113a 0x69403789d30a1a) (w 0x28a00cc3f7002a 0x223c10e863912ba 0x18dc26340a388de 0x3524047809712ba)) (q (w 0xec401b807d0146 0x223c33c846f14fa 0xd40ba81c880fb 0x2bc0c5819b1a42) (w 0x1b5c237807d0d2e 0xec433c80190fe2 0x22944578e51111e 0x2dc32a80370186))) (q (q (w 0x14cc2988003002a 0x66245801d0066 0x1d843df8ee90085 0x45426c877b0efa) (w 0x1f5a00ec59107ee 0xf34001404380d2 0x3154284807c80d3 0x1f632a891b0f1e)) (q (w 0x85c047c1050071 0x1f426c810b02ba 0x6943f8867908de 0x74021888f0342) (w 0x6467f806907ee 0xc00a8033016e 0x641e688aa8033 0x1d540b040198006)))) (q (q (q (w 0x177c05f879f04ca 0x1f14285853707ea 0x22e409c80930eca 0x249c245859111ae) (w 0x100200ec1a706d2 0x1d2c49287bf06ea 0x69c16685770e8e 0x1a624f82168067)) (q (w 0xcc3fb846f0ac6 0x164446b88b90cf2 0x22540d38369124e 0x6401b88d5003a) (w 0x76001800d002a 0x11bc1a281050089 0xb1433c825f00d2 0x23e41e18895052a))) (q (q (w 0x1e6c3a78139035e 0x7416c85430fee 0x22e446b88d50916 0x541b48003006e) (w 0x760068019034e 0x12c47548e3d1db1 0x2aac01d403386d2 0x39c76c8749113a)) (q (w 0xc9201dc1f10aee 0x1a610b8045826e 0xec3fd846f0ac6 0x109c01988990cf2) (w 0x230447689270e42 0x541b48003006e 0x14cc2988019034e 0x44c03f4033803a)))))) (q (q (q (q (q (w 0x3ba201dc04b021e 0x266a025cda71272 0x1a43ca80270a12 0x119433c87610b52) (w 0x249c025803b01ae 0x195400185910916 0x69c00a8369076a 0xce00c801d0066)) (q (w 0x85c0d7846f011d 0x45444c867902ba 0x23b43fd80470216 0x7400180371182) (w 0xcc2c182d9124e 0x5400c8369034e 0x1f5c08a80428077 0x1a423780aa8087))) (q (q (w 0x5432a81af0cf2 0xec67f804280fb 0x640d3801d0066 0x1acc3a28ea8803b) (w 0x177c07380e51dba 0x4c25889a907fe 0xfdc47188bd06d2 0xce01b88e10b22)) (q (w 0x117c0348697004d 0x238c45e88510cf2 0xfbc74c8566804f 0x2a4034810b03ea) (w 0x16a401386790762 0x234c01988970caa 0xc01b88e1001a 0x7400a801906d2)))) (q (q (q (w 0x2c2018068804f 0x1fe453e8679035e 0x170400882b5059a 0x225c013843b090a) (w 0x5400c83690066 0x23842c8800d11a6 0x9e0018037003a 0x1d6c0c38145083d)) (q (w 0x11fc2ef8a1f0e46 0x16441fb81150026 0x72469080348027 0x41401c8091015e) (w 0xec403e80690d2e 0xce44b867908de 0x9c0d0801b0026 0x5400c83b50282))) (q (q (w 0x22f4001803711c2 0x7400688d311c6 0x39c072809e8027 0x22f408a84b109b2) (w 0x42c48b402791c6 0x159c70b8e9900be 0x4142d481f507de 0x19e41d880690073)) (q (w 0x267401388970caa 0xdc47083f70026 0x541b4800d11a6 0x9e001801d0032) (w 0x10743ac848507cd 0x61c0a28ed9083e 0x1bac3968761069e 0xffc26c877f0ef6))))) (q (q (q (q (w 0xcc2c883f7022a 0x4c01381a10036 0x5400c83b50282 0x22f4001803711c2) (w 0x4e006801d11a6 0x36843568ed91d61 0xbec08a83a3041e 0x6e1e688b28033)) (q (w 0x291c03f85850e29 0x8cc18080e701ca 0xbec08a84b1041e 0x43200ec1a706d2) (w 0x231c32a814d0062 0x158c3ff4027834e 0x9e013805f00de 0x1e3c2ee861b0ae9))) (q (q (w 0x120c5da8ac713e2 0x1fc0ff862d0a1a 0x43c089896112c6 0x19e403480270216) (w 0x69c1b4801d113e 0x23dc00a8b250036 0x236c001803711e2 0x85a00ec8c7001a)) (q (w 0x11c08583b10072 0x110400c850d113e 0xda40d38453003a 0x5432a8b250036) (w 0xdc47888f7118e 0x239c00688db0006 0x1f841ba40138026 0xb242b88247131e)))) (q (q (q (w 0x30c4548369034e 0x235c45c801500e6 0xc01b88d50b26 0xf6c1174019801a) (w 0x6e0018037115a 0x69c54785b91051 0x54039801b06d2 0x1a740898a468037)) (q (w 0x360432d8db50862 0x1af429e83470e2a 0xe7c03c401d8a62 0x7406b88a5004f) (w 0x3154286845c803b 0x3ba43f6801d19fe 0xff43e18795107a 0x1bac39689251236))) (q (q (w 0x1d743ad8a3b0ec2 0x2d452e82030eca 0x39bc1fb848b00e6 0x54001801b006e) (w 0x3c0200cc0130032 0xf1c08587f90342 0x1a341d08f0f0706 0x225c03983f70b26)) (q (w 0x6e01b88e11cbe 0x214424285c11b89 0x1f6c3de8d8308d6 0x22ac1b482c902e2) (w 0x164c47188bd0036 0x26ba00dc03711c2 0x1d6c387891b18b2 0x123c1658bc70eca))))))) (q (q (q (q (q (q (w 0x1a341d083830ff2 0x397c44b83f70b26 0x117200ec03711c2 0x177c2e0872d1236) (w 0xa146e287650eb6 0x5c43de83f7178e 0x15ca018c5930592 0x1e9c1218a690262)) (q (w 0x1dfc3bd870f0ec2 0x313c48485bf0bf6 0x1cc2c986450956 0x18746c340338592) (w 0xcc699865f0c2e 0x1f6c018847f090a 0x22ac1b482c902e2 0x22f41fb801b003a))) (q (q (w 0xdc470859311c6 0x54006801911a6 0x274a00cc0130006 0x44c03f850d0906) (w 0x22cc0d380e3021e 0x1cc47b88c7004e 0xdc4788dcf113e 0x1f7c08580bc8037)) (q (w 0x1a341c183df0ffe 0x373c44f81b1073e 0x7601b88f11cde 0x11f448b850d1cad) (w 0x69c2c1802b0882 0x6c00e88b306d2 0x545928e6f00e6 0xdc47888f7118e)))) (q (q (q (w 0x239c00688db0006 0x26a009c0130032 0x6601b88190356 0x2cc00dc359101d) (w 0xd1c4bd401d8006 0x1ce44928d531892 0x1d4476887650eba 0xfdc29985310e7e)) (q (w 0x843ed402785f6 0x9c2e08ddf0faa 0x10d2010c48b03aa 0xa7c1ca82c51daa) (w 0xefc1e18ea9062e 0x1d6c3a7872d1342 0xda41fb8ed10eca 0x1d44389873d0e42))) (q (q (w 0x14c4493873f0dee 0x9e24583690a66 0x29b46ef82791da9 0x3b443ae89250d7e) (w 0xda439f86f70ea2 0x84401e8b168057 0x15436286fd00ea 0x18241f282bd058a)) (q (w 0x273c3df8a67083e 0x1f74396891b1342 0x377c3f087d50fb6 0x14f4010802b0b82) (w 0xfdc24580270352 0x1644025859103aa 0x741da80030032 0x4c0068051089e))))) (q (q (q (q (w 0xf344074019802a 0x27ec0418318803b 0x1d943ad872d1236 0x79c4fd402185f6) (w 0x177c39187b911de 0x1d6438886fb07fa 0x107c768801f0ea6 0x1f4406802114ce)) (q (w 0xed41fb881b03aa 0x1434284848b0e06 0xb643f2881901de 0xdc0bc801d06d2) (w 0x3422780510032 0x4c00184f5002a 0x6413d80028033 0xbec06088368033))) (q (q (w 0x1cfc4e78b86803f 0x2e0c49387490043 0x2ec3ad40278916 0x24e46ef402b8eba) (w 0xac76985c11b8a 0xfdc24580270a7a 0xff4388402786d2 0x3b4404e87530f72)) (q (w 0x46a015c3f70916 0x1f0c14682090da6 0x1cb448d89a101fe 0xac3b2875b1476) (w 0x9c38180ef0a1a 0xda424581d50762 0x206c00f880d0592 0x13d440c801b0057)))) (q (q (q (w 0x540288003006e 0x640068013089e 0xc009801a8063 0xe4c67087648037) (w 0x51c52d820306da 0x20dc085815700be 0x6b4784888f05f6 0xfdc2458d05005e)) (q (w 0x14400d80fb0d76 0x34009844f002a 0xdc00c8e6f0062 0x1c84040401b8006) (w 0x3c2444c8001124e 0x20641b481d50a62 0xe3c4094001806e 0x226404580a11b8a))) (q (q (w 0x18c38187fb04d6 0x9d4005845f0002 0x20640d584ef0916 0x61b481d5006e) (w 0x39bc006802b00a1 0xae00a8003006e 0x39cc3a485c10041 0x122c16483691bc2)) (q (w 0x841c680268043 0x26343f7402187ee 0x131c276806d064a 0x14c077850919d6) (w 0xda40ea801f0042 0x12c000802b01f6 0xdc7378031076a 0x6c001801500a2)))))) (q (q (q (q (q (w 0x4c006844f0032 0x3ec63980988003 0x4c0008003103e 0x21c1a981968033) (w 0x51c3ef898d015e 0x55c13a805f0016 0xbec41b810b035a 0x6e40f80fb06d2)) (q (w 0x39bc00d8f09113d 0x14401b88f10032 0x34227801500c2 0x31cc40f80fb09de) (w 0x600980030002 0xa006c1c5101d 0xc64980011aba 0x2c4c28d668003))) (q (q (w 0x17ac51582768007 0x3804565401389a6 0xe3148002802b 0x86200ccd1d0649) (w 0xa6a00dc49100b6 0x166424983330026 0x9b2009c68f1b92 0x7e25789851e46)) (q (w 0x3c0a010c2d515b9 0x1e0c00540278a1a 0x95c486402b8dbe 0x644186402f8002) (w 0x3e429682570312 0xb2018c001036a 0xc43e885d51c92 0x14b412b81ad0a4a)))) (q (q (q (w 0x43248a7d005e 0xb600085c7162a 0x409d88890035 0x86c25989a28037) (w 0x33c430185a70476 0xcd4731402f8002 0xc600081e912c6 0xce1108b270081)) (q (w 0x18cc72483070629 0xee3c1823c8073 0x49419a80f50649 0xf600081e90a8e) (w 0x6625783ef0031 0x1724021c0e10649 0x9dc25783ef1ada 0x2412023c00103d2))) (q (q (w 0x22dc0d38c770d2a 0xabc0168823095e 0x9ec01b88f50b2a 0x11c2025c90709d2) (w 0x12bc56a825308b2 0x12c000890709d2 0x3042025c001141a 0x1cc1038a411842)) (q (w 0x14e2cb82c9034e 0x78420387851545 0x156000819f0b46 0x16e0008a0d120d) (w 0x49419d821d0cdd 0x16a40f981e9070e 0x17c12640638002 0xfdc65886b503fe))))) (q (q (q (q (w 0x324c482848b0b22 0xabc01b88f5034e 0x408a85a903e6 0x1a41e688b680d3) (w 0x12c03380631146 0x18e02d802d1046 0x12c03380310835 0x16c01b802d1046)) (q (w 0xb60008a0d00c6 0x34f2018c0010611 0x159a025c00103f6 0x19542ce80490c3e) (w 0x16e00081f3005a 0x39244c2837b096d 0x17f43138a7d0656 0x7cc031c00101f2))) (q (q (w 0x70423340678002 0xc41928077025a 0x3e41788461011a 0x1a60008a7d035a) (w 0x6043a085f11875 0x29f4015898506f6 0x48c270406d8002 0x14427584af044a)) (q (w 0xb1c003406f8002 0x200203ac48d00e2 0x3f445a807500d2 0x7ec51840698002) (w 0xc446640778002 0x33c42cc80771c46 0x3e403488f30ab2 0x1a600084cf010a)))) (q (q (q (w 0x55203ccc191b61 0x200402f804b1c46 0x6b407c8075000e 0xb2426780850916) (w 0x407e88b51206 0x21945f685e280fb 0x1c843a887b5004a 0x11f4286850b14d6)) (q (w 0x35c03881a904d2 0x122c16485970652 0x17bc31f83d6804b 0x1564012880100da) (w 0x240c0d6807d11e6 0x195404280690d4a 0x22d447d80f9005a 0x1a600084cf01fa))) (q (q (w 0x1484193892f0071 0x1f4400084f301f2 0x1bc0348513066e 0xe600080f900ce) (w 0x3c41ee846f0041 0x40de84590a42 0x4fc02c82268043 0x2b44bc819d03ae)) (q (w 0x148407883dd0766 0x16600081bd08b2 0x73422c82530075 0x208201dc0010d26) (w 0x37400c40398072 0x31a00cc05b0b5a 0x62033c30b01ea 0x229a00cc5590b3a))))))))) (q (q (q (q (q (q (q (w 0x18c42bf40698002 0x233402b87d080db 0xb5c070800914fa 0x1e2c2578459040a) (w 0x240c00081f30b4e 0x33640d780a48013 0x18b40bf830706be 0x42c5f883f1007e)) (q (w 0xed4352803903e6 0x11642fc802d0caa 0xfe00080091d2a 0x2eb405380b90339) (w 0x158c06788cd035e 0x17c0328d4d000a 0x35c0a681491dfe 0x69c01f85f90652))) (q (q (w 0x447480090072 0xc8c070801e800b 0x1bac3cd899b0a12 0xe4474885d000a) (w 0xb432a83b50d4a 0x422c80090bf2 0x40f98018800b 0x1600485f9000a)) (q (w 0x14004c0691169 0x2374222800103e6 0x14240ef40058002 0x2ed4254897b0ce2) (w 0x2b2c3cd84d70722 0x53437086eb1236 0x35c22c84ef012a 0x133c27c88fb0652)))) (q (q (q (w 0x36844a983010282 0x44748115034e 0x240c01788f307ee 0x6601c8005005a) (w 0x1d6c3c78bb51da5 0x23cc1fb87d7002a 0x23ec19480d71d2a 0xcc46640158916)) (q (w 0x11542ed80dd0502 0x12411d805b0b5a 0x1a9400a85590b3a 0xed40d380190bf2) (w 0x4540f9802d0caa 0x44748039000a 0x660008066802b 0x40f980150011))) (q (q (w 0x2fe200fc023002b 0xf8c4008d4d091e 0x18c41bf856907ba 0x19540c4817f0a0a) (w 0x422c8903005a 0x8671380208047 0x6cc011835f014a 0x1164290833714fa)) (q (w 0xfdc00a811503e6 0x240c74a80050072 0x8e00088f3003e 0x123c16685dd1999) (w 0x534400858b0dce 0x10402f846f009e 0x374140856f0442 0x16b42df84550bb6))))) (q (q (q (q (w 0x15642ce804900b6 0x7cc01686550046 0x240c0028039022a 0x82002c001003e) (w 0x140d1880114fa 0x2400a8039003e 0x1392002c00103e6 0x2dfc08587650b76)) (q (w 0x12341638c1117d6 0x81c2ca83991002 0x69c257800500e6 0x401c844511d2) (w 0x179414d82308013 0xca400488f305ce 0x602004c0df000a 0x14c47980550d36))) (q (q (w 0x1cc1da81a70592 0x165c01c8459095e 0x23a40048903000a 0x5fa00ac001088a) (w 0xce40fd8a310c62 0x1164002856d05ea 0x5445a82530012 0x18b436140098002)) (q (w 0x7ec791817f06f6 0x2447983a50672 0x116400a88b504a6 0x1852004c8dd0002) (w 0x6426d83050ac2 0xa6c3d889a3182e 0x179c03b8cf10c06 0x156419483130b32)))) (q (q (q (w 0x2c0028e5f11e6 0x14e427c827509de 0xe40a08009099e 0x200200ac00108b2) (w 0x9434d850907ba 0x45447d83b517c6 0x397c47989030a72 0x5942b7401f8002)) (q (w 0xc542af85f315ae 0x18b419f830702fe 0x94c0d883a50cfe 0x542f7801f116a) (w 0x13e413a84ef0016 0x133c0a0802d0a72 0x2472f88f30ab2 0x422c80050072))) (q (q (w 0x23a42678012802b 0x2472f88f3002a 0xcb2009c0050072 0x2c2478c150bde) (w 0xb2402c8a7d1002 0x133c03981410652 0x165c72f88f3022a 0x7fc397401f9206)) (q (w 0x128c236838d0596 0xec38e842d1002 0x240c00f88b50d26 0x23a429083370026) (w 0x156408a8459002a 0xe40048e5f11e6 0x27ba002c001000a 0x874124824d0546)))))) (q (q (q (q (q (w 0x88c09b83428013 0x172009c00103d2 0x2c4204802b0112 0x59c01a800f0446) (w 0x6cc29084590306 0xe9a007c001026e 0x400288a101f2 0xa8c28e40159042)) (q (w 0x22d448180a50052 0x2403d858f0b4e 0x23741af88cd07ee 0xf41c38019066a) (w 0x222447981e903e6 0x400a80051142 0x200417b87748013 0x5fc1af801b008e))) (q (q (w 0x26f447484af0012 0x1445081e9060e 0x1c3200fc00108b2 0x2f143db8509037e) (w 0x78400d80471002 0x7a422c8307003e 0x222447980090b2a 0x1445089bd11d2)) (q (w 0x6e48188dd0002 0xed400d85f90879 0x23744de802d0caa 0x2baa00dc0051142) (w 0x22d41bc8dab066a 0x22840f488dd0036 0x233200dc001000a 0x1f440098e4906c2)))) (q (q (q (w 0x9d42778679062a 0xec40f48459060e 0x13e400080051142 0x540a084cf0a72) (w 0x40c46640138036 0x19e429081e9001e 0xbe2007c0010366 0x148466f82dd0642)) (q (w 0x422c83370366 0x1b842548da2803f 0x384c0a683ef06d6 0x3c0c0801f0216) (w 0x1164183852104ee 0x50444488f303d2 0x6c267800900e6 0x144508017002a))) (q (q (w 0x26000801311d2 0x3e0008459060d 0x1445080090c25 0x346402140058002) (w 0x260008005089a 0x22009c4eb00a2 0x12004c00509d2 0x31dc002401584f6)) (q (w 0x1b4c1fd8bca802f 0x6e2b88a411822 0x164c16481a700e6 0x1401b88d511b6) (w 0x3574469401f8002 0x541038017003e 0x2446a889501ae 0x7e00280370026))))) (q (q (q (q (w 0x1592010c3e10009 0x10ac18f83e91a5e 0x1164000802d0caa 0x9633180210047) (w 0x1400f81f30b52 0x1b400740298002 0x3e00080050b4a 0xc5420c80031879)) (q (w 0x143448a7d001e 0xb2400d40038002 0x1cc2ca800311b6 0x234c0d38029040e) (w 0x225446a801f09e2 0x35c00280370012 0x132007c0010026 0x4e083826705a6))) (q (q (w 0x25ac0eb81eb03b1 0x1164453825303ee 0x6e00080050d1a 0x2600780091152) (w 0x16a400a81f30049 0x1ffa007c001000a 0x290200fc001085e 0xfdc103801f1a06)) (q (w 0x8b403c401f80ea 0xdc1868c1b018a 0x10da012c0af035e 0x94192402987ee) (w 0x2904018805f0096 0x7c005881f0fca 0x81c22c827509de 0x42c03a83f70a72)))) (q (q (q (w 0x3c00b8e6f0052 0x40048005006e 0x113c6ae8004803f 0x7e00484cf003e) (w 0x18c0ac811f0549 0x7c40c80f9035a 0x40028037002e 0x31542d7878e803f)) (q (w 0x10ec012800a8057 0xc94013802b0e7e 0x1adc22c8a7d0062 0x1ac2ef804b1ae2) (w 0xb24520897700be 0x46408b800318e6 0x1d401487e50216 0x113c1fb8595040e))) (q (q (w 0x13d4278881b1032 0x133c06b802d003e 0x3c00280370012 0xd8c008400b8002) (w 0x2a008c53b004e 0x7e00780091cbe 0x129c32c82010021 0x122c3e98da11822)) (q (w 0x69c737807317c6 0x24005811501ae 0x23c400782c90d3e 0xc0028037003e) (w 0x3574470400b805a 0x1401b801f0016 0x35ec0fd80628017 0x203427a80f913ee))))))) (q (q (q (q (w 0x46000800b000a 0x1b4c35a889d004d 0x15c4245847d13a6 0x164c164807307ee) (w 0x2406b802d034e 0xdc44c889b001e 0xc44f8011000a 0x357444b40038016)) (q (w 0xe002800b0006 0x5c68384f5101d 0x2e00280030b4a 0x3e00282cf0039) (w 0x56c06c805f000d 0x319440780f9085e 0x203a003c0010d76 0x42c00384f50036))) (q (q (w 0x3c2c9848b0052 0x2435d800b00c2 0x22b2003c003000a 0x16940108e5f039e) (w 0x1c0018005006e 0x8c331400b8012 0x140f985a9002a 0x1a005c0010016)) (q (w 0x1e00580091cbe 0xdc003801b1159 0x32003c003000a 0x1422784f118ca) (w 0x4c455400b899e 0x198c08484f1064a 0x7cc2d480150032 0x18f2006c001000a)))) (q (q (w 0x2a007c4f10d42 0x1c00680091cbe 0x3c47040098006 0xdc0038009115a) (w 0x223a002c003000a 0xe00180050036 0x116433c804504b9 0x400181e9066a)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h28 h36 h44 h58 h59 h64 h78 h79 h92 h100 h106 h111 h114 h122 h123 h127 h188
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
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2543215 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3915 u60 60),(R u1 Z3 1),(R u1 Z3 1)⟩,Z941,Z1808,(R Z2881 u64 64)⟩,⟨⟨Z181,Z4041,Z181,Z181⟩,(R u85 Z1106 85),Z2019,(R u127 Z3291 127)⟩,⟨⟨(R u106 Z501 106),Z4159,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u57 Z1248 57),(R u37 Z2284 37),Z3505⟩,⟨(R u78 Z719 78),Z1541,Z2636,Z3742⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3937 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,Z972,(R (R u36 Z1844 36) u44 44),(R u57 Z2926 57)⟩,⟨⟨(R Z296 u69 69),(R Z4062 u60 60),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1156 85),(R Z2058 u100 100),Z3309⟩,⟨Z541,(R (R Z1337 u92 92) u122 122),(R u106 (R u78 Z2368 78) 106),Z3560⟩,⟨Z777,(R u127 Z1586 127),Z2680,Z3773⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3999,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1014 u28 28),(R u37 Z1908 37),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z382,Z4089,Z382,Z382⟩,Z1195,(R u106 Z2154 106),Z3339⟩,⟨Z565,(R (R Z1392 u92 92) u123 123),(R (R Z2458 u44 44) u64 64),Z3612⟩,⟨(R u78 Z814 78),(R (R Z1631 u28 28) u64 64),Z2767,Z3830⟩⟩,⟨⟨⟨Z146,Z4019,Z146,Z146⟩,(R u85 Z1060 85),(R u37 Z1959 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z455,Z4134,Z455,Z455⟩,Z1220,(R (R Z2219 u111 111) u123 123),Z3432⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1501,(R u114 Z2586 114),Z3656⟩,⟨Z883,(R u101 (R u65 Z1704 65) 101),Z2813,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3922,(R u65 Z22 65),(R u65 Z22 65)⟩,Z946,(R Z1812 u100 100),(R Z2885 u64 64)⟩,⟨⟨(R Z192 u100 100),Z4046,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1110 85),Z2026,(R u127 Z3295 127)⟩,⟨(R u106 Z505 106),(R u121 Z1268 121),Z2329,Z3510⟩,⟨(R u78 Z723 78),(R u78 Z1546 78),(R Z2644 u123 123),Z3752⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3983,(R u65 Z64 65),(R u65 Z64 65)⟩,Z982,(R u101 Z1889 101),(R u121 Z2939 121)⟩,⟨⟨Z332,Z4069,Z332,Z332⟩,(R u85 Z1167 85),Z2064,Z3318⟩,⟨(R u79 Z545 79),Z1341,(R u106 Z2372 106),Z3568⟩,⟨Z797,(R u127 Z1592 127),(R u114 Z2688 114),Z3791⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4005,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1037 u92 92),Z1931,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z403,Z4096,Z403,Z403⟩,Z1200,(R (R u106 Z2167 106) u122 122),Z3388⟩,⟨(R (R Z588 u28 28) u44 44),(R u21 Z1452 21),Z2479,Z3616⟩,⟨(R u78 Z818 78),(R Z1655 u92 92),(R u114 Z2790 114),Z3835⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4025,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1065 85),(R u37 Z1969 37),(R Z3207 u122 122)⟩,⟨⟨(R (R Z481 u14 14) u42 42),(R Z4138 u60 60),(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,Z1224,(R u106 Z2252 106),Z3437⟩,⟨(R u79 (R u78 Z648 78) 79),Z1513,(R (R u114 Z2592 114) u122 122),Z3663⟩,⟨(R Z908 u50 50),(R u114 (R u106 Z1755 106) 114),Z2839,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3926,(R u65 Z27 65),(R u65 Z27 65)⟩,Z957,(R u36 Z1819 36),Z2906⟩,⟨⟨(R u78 Z284 78),Z4051,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1129,Z2031,(R u127 Z3299 127)⟩,⟨Z520,Z1282,(R (R Z2354 u14 14) u42 42),Z3517⟩,⟨(R u79 Z761 79),Z1558,(R u36 Z2653 36),Z3759⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3987,(R u65 Z68 65),(R u65 Z68 65)⟩,Z986,(R u101 Z1894 101),(R u121 Z2943 121)⟩,⟨⟨(R u79 Z343 79),Z4074,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1171 85),(R u121 (R u106 Z2096 106) 121),Z3323⟩,⟨(R u79 Z550 79),(R (R Z1365 u28 28) u59 59),Z2383,Z3574⟩,⟨(R u79 (R u78 Z806 78) 79),(R u127 (R u79 Z1598 79) 127),(R u37 (R u21 Z2716 21) 37),Z3820⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4009,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1041 u92 92),(R u101 Z1935 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u1 Z408 1),Z4100,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1205,Z2188,Z3401⟩,⟨Z600,(R u85 Z1481 85),(R Z2485 u111 111),Z3620⟩,⟨(R u21 (R u1 Z836 1) 21),Z1659,Z2794,Z3866⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4030,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1076,(R u101 Z1988 101),(R u127 Z3241 127)⟩,⟨⟨(R u78 Z491 78),Z4150,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1229,(R u106 Z2261 106),Z3470⟩,⟨(R u78 Z702 78),(R u78 Z1529 78),Z2613,Z3670⟩,⟨Z923,Z1765,(R u127 Z2850 127),Z3903⟩⟩⟩,⟨⟨⟨⟨Z35,Z3933,Z35,Z35⟩,Z968,(R (R u36 Z1840 36) u44 44),Z2911⟩,⟨⟨(R u78 Z288 78),Z4058,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u21 Z1140 21),Z2051,Z3303⟩,⟨Z532,(R (R Z1311 u28 28) u58 58),(R u106 (R u78 Z2362 78) 106),Z3524⟩,⟨(R (R u79 Z773 79) u111 111),(R u79 Z1582 79),(R u114 Z2674 114),Z3763⟩⟩,⟨⟨⟨Z87,Z3991,Z87,Z87⟩,Z992,(R u101 (R Z1904 u69 69) 101),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z372,Z4083,Z372,Z372⟩,Z1189,(R u121 Z2109 121),Z3328⟩,⟨(R u79 Z556 79),Z1381,Z2435,Z3579⟩,⟨(R u79 Z810 79),Z1609,(R u101 (R u85 Z2742 85) 101),Z3826⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4013,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1052 21),(R u101 Z1939 101),Z3178⟩,⟨⟨(R u65 Z441 65),Z4128,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1216,(R (R Z2195 u44 44) u59 59),Z3418⟩,⟨(R Z614 u92 92),(R u85 Z1490 85),(R u121 (R u114 Z2516 114) 121),Z3641⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1678 1) 37),Z2799,Z3875⟩⟩,⟨⟨⟨Z173,Z4035,Z173,Z173⟩,(R u21 Z1083 21),(R Z2009 u111 111),(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨(R u78 Z497 78),Z4155,(R u78 Z497 78),(R u78 Z497 78)⟩,Z1235,(R Z2274 u100 100),Z3495⟩,⟨(R u78 Z709 78),Z1537,(R Z2619 u59 59),Z3719⟩,⟨(R u114 Z928 114),(R u36 Z1774 36),Z2859,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3916,(R u1 Z9 1),(R u1 Z9 1)⟩,Z943,Z1809,Z2882⟩,⟨⟨Z184,Z4043,Z184,Z184⟩,(R u85 Z1107 85),(R u36 Z2022 36),(R u127 Z3292 127)⟩,⟨⟨(R u78 Z502 78),(R Z4162 u60 60),(R u78 Z502 78),(R u78 Z502 78)⟩,(R u57 Z1251 57),(R u37 Z2291 37),Z3506⟩,⟨(R u78 Z720 78),(R u78 Z1542 78),Z2639,Z3745⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3938,(R u1 Z44 1),(R u1 Z44 1)⟩,Z979,(R u37 Z1873 37),(R u57 Z2927 57)⟩,⟨⟨Z300,Z4063,Z300,Z300⟩,(R u85 Z1157 85),(R Z2060 u100 100),Z3310⟩,⟨Z542,(R (R Z1338 u92 92) u122 122),Z2369,Z3563⟩,⟨Z794,(R u127 Z1588 127),Z2682,Z3784⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4000,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1015 u28 28),(R u37 Z1910 37),Z3105⟩,⟨⟨Z400,Z4090,Z400,Z400⟩,Z1196,(R u106 Z2158 106),Z3341⟩,⟨Z567,(R Z1393 u123 123),(R (R Z2460 u44 44) u64 64),Z3613⟩,⟨(R u78 Z815 78),(R (R Z1632 u28 28) u64 64),Z2768,Z3831⟩⟩,⟨⟨⟨Z149,Z4020,Z149,Z149⟩,(R u85 Z1061 85),(R u37 Z1960 37),Z3199⟩,⟨⟨Z459,Z4135,Z459,Z459⟩,Z1221,(R (R Z2221 u111 111) u123 123),Z3433⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1504,(R (R u114 Z2588 114) u122 122),Z3658⟩,⟨Z894,Z1712,(R Z2832 u63 63),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3923,(R u65 Z23 65),(R u65 Z23 65)⟩,Z953,(R Z1813 u100 100),Z2887⟩,⟨⟨(R Z193 u100 100),(R Z4047 u60 60),(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1111 85),(R u36 Z2028 36),(R u127 Z3296 127)⟩,⟨Z512,(R u121 Z1271 121),Z2332,Z3512⟩,⟨(R u79 Z753 79),Z1548,(R Z2645 u123 123),Z3755⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3984,(R u65 Z65 65),(R u65 Z65 65)⟩,Z983,(R u101 Z1890 101),(R u121 Z2940 121)⟩,⟨⟨Z333,Z4070,Z333,Z333⟩,(R u85 Z1168 85),(R u57 Z2076 57),Z3319⟩,⟨Z546,Z1358,(R u106 (R u78 Z2373 78) 106),Z3569⟩,⟨(R (R Z801 u14 14) u15 15),(R u127 (R u79 Z1595 79) 127),Z2691,Z3792⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4006,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1038,(R u101 Z1932 101),(R u121 Z3137 121)⟩,⟨⟨Z404,(R Z4097 u60 60),Z404,Z404⟩,Z1201,(R (R u106 Z2168 106) u122 122),Z3394⟩,⟨(R (R Z589 u28 28) u44 44),Z1470,(R Z2482 u111 111),Z3617⟩,⟨(R u78 Z819 78),Z1656,(R u114 Z2791 114),Z3840⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4027,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1066 85),(R u37 Z1972 37),(R Z3209 u122 122)⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z4139,(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,Z1225,(R u106 Z2253 106),Z3439⟩,⟨(R u78 Z651 78),Z1515,(R (R u114 Z2593 114) u122 122),Z3665⟩,⟨Z920,(R u106 Z1756 106),(R u127 Z2840 127),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3927,(R u65 Z31 65),(R u65 Z31 65)⟩,Z959,(R u36 Z1822 36),Z2907⟩,⟨⟨Z285,Z4052,Z285,Z285⟩,(R u21 Z1130 21),Z2045,(R u127 Z3300 127)⟩,⟨Z521,Z1288,(R u106 Z2356 106),Z3519⟩,⟨(R u79 Z767 79),(R (R Z1577 u15 15) u63 63),Z2654,Z3760⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3988,(R u65 Z69 65),(R u65 Z69 65)⟩,Z988,(R u101 Z1895 101),(R u121 Z2944 121)⟩,⟨⟨(R u79 Z344 79),Z4075,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1180,(R u121 (R u106 Z2100 106) 121),Z3325⟩,⟨(R u79 Z551 79),(R (R Z1366 u28 28) u59 59),Z2387,Z3575⟩,⟨(R u79 (R u78 Z807 78) 79),(R u127 (R u79 Z1599 79) 127),(R u37 (R u21 Z2719 21) 37),Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4010,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1044 21),(R u101 Z1936 101),(R u121 Z3150 121)⟩,⟨⟨Z429,Z4124,Z429,Z429⟩,Z1213,(R (R Z2191 u44 44) u59 59),Z3412⟩,⟨Z606,(R u85 Z1482 85),(R Z2486 u111 111),Z3632⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1666 1) 37),(R u114 Z2796 114),Z3868⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4031 u60 60),(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1077 21),(R u101 Z1996 101),(R u127 Z3246 127)⟩,⟨⟨(R u106 (R u78 Z492 78) 106),(R Z4151 u60 60),(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,Z1230,(R u106 Z2262 106),Z3488⟩,⟨(R u78 Z705 78),Z1530,(R Z2615 u59 59),Z3675⟩,⟨(R u114 Z924 114),(R u36 Z1770 36),Z2851,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3934,(R u1 Z37 1),(R u1 Z37 1)⟩,Z969,(R u36 Z1841 36),(R u57 Z2923 57)⟩,⟨⟨(R u78 Z290 78),Z4059,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u21 Z1142 21),Z2052,Z3304⟩,⟨(R Z533 u15 15),(R (R Z1312 u28 28) u58 58),(R u78 Z2365 78),Z3525⟩,⟨(R (R u79 Z774 79) u111 111),(R u127 Z1583 127),(R u114 Z2675 114),Z3764⟩⟩,⟨⟨⟨Z88,Z3992,Z88,Z88⟩,(R Z1010 u28 28),Z1905,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z374,Z4084,Z374,Z374⟩,Z1190,(R u106 Z2145 106),Z3331⟩,⟨(R u79 Z557 79),(R (R Z1389 u92 92) u123 123),Z2437,Z3589⟩,⟨(R u79 Z811 79),Z1614,(R u101 (R u85 Z2745 85) 101),Z3827⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4014,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1053 21),(R u101 Z1941 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4129,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1217,Z2200,Z3420⟩,⟨(R Z615 u92 92),(R u85 Z1493 85),(R u114 Z2579 114),Z3652⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1692 65) 101),Z2803,Z3876⟩⟩,⟨⟨⟨Z175,Z4036,Z175,Z175⟩,(R u85 Z1103 85),Z2011,(R u127 (R (R Z3260 u111 111) u123 123) 127)⟩,⟨⟨(R u106 (R u78 Z498 78) 106),(R Z4156 u60 60),(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,(R u57 Z1239 57),Z2276,Z3496⟩,⟨(R u78 Z714 78),(R u78 Z1538 78),(R Z2620 u59 59),Z3721⟩,⟨(R u114 Z929 114),(R u36 Z1775 36),Z2862,Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3920,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z944,Z1810,(R Z2883 u64 64)⟩,⟨⟨(R Z190 u100 100),Z4044,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1108 85),(R u36 Z2023 36),(R u127 Z3293 127)⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4163,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,Z1256,(R u101 Z2320 101),Z3508⟩,⟨(R u78 Z721 78),(R u78 Z1543 78),(R Z2641 u123 123),Z3746⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3981,(R u1 Z45 1),(R u1 Z45 1)⟩,Z980,(R u37 Z1875 37),(R u57 Z2928 57)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4065,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1159 85),(R Z2062 u100 100),Z3316⟩,⟨(R u79 Z543 79),(R Z1339 u122 122),(R u78 Z2370 78),Z3564⟩,⟨Z795,(R u127 (R u79 Z1589 79) 127),(R u114 Z2684 114),Z3786⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4003,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1016,(R u37 Z1911 37),(R u57 Z3111 57)⟩,⟨⟨Z401,Z4092,Z401,Z401⟩,Z1197,(R (R u106 Z2164 106) u122 122),Z3352⟩,⟨Z576,Z1447,(R (R Z2461 u44 44) u64 64),Z3614⟩,⟨(R u78 Z816 78),(R Z1653 u92 92),Z2773,Z3832⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4021,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1062 85),(R u37 Z1961 37),(R Z3205 u122 122)⟩,⟨⟨Z462,Z4136,Z462,Z462⟩,Z1222,(R (R Z2222 u111 111) u123 123),Z3434⟩,⟨(R u79 (R u78 Z645 78) 79),Z1507,(R (R u114 Z2589 114) u122 122),Z3660⟩,⟨Z897,(R u36 Z1725 36),(R u127 Z2837 127),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3924,(R u65 Z25 65),(R u65 Z25 65)⟩,Z954,(R Z1814 u100 100),Z2890⟩,⟨⟨Z247,Z4048,Z247,Z247⟩,(R u85 Z1112 85),(R u36 Z2029 36),(R u127 Z3297 127)⟩,⟨Z515,(R u121 Z1274 121),Z2343,Z3514⟩,⟨(R u79 Z755 79),Z1553,(R Z2646 u123 123),Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3985,(R u65 Z66 65),(R u65 Z66 65)⟩,Z984,(R u101 Z1891 101),(R u121 Z2941 121)⟩,⟨⟨(R u79 Z334 79),Z4072,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1169 85),(R u57 Z2080 57),Z3321⟩,⟨Z547,(R (R Z1363 u28 28) u59 59),(R u106 (R u78 Z2374 78) 106),Z3570⟩,⟨(R u79 (R u78 Z804 78) 79),(R u79 Z1596 79),(R Z2698 u100 100),Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4007,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1039 u92 92),(R u101 Z1933 101),(R u121 Z3138 121)⟩,⟨⟨Z405,(R Z4098 u60 60),Z405,Z405⟩,Z1202,(R (R u106 Z2169 106) u122 122),Z3395⟩,⟨(R (R Z590 u28 28) u44 44),(R u85 Z1475 85),(R Z2483 u111 111),Z3618⟩,⟨Z823,(R Z1657 u92 92),(R u114 Z2792 114),Z3854⟩⟩,⟨⟨⟨Z158,Z4028,Z158,Z158⟩,(R u85 Z1068 85),(R u101 Z1985 101),(R Z3210 u122 122)⟩,⟨⟨(R u78 Z486 78),Z4148,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1226,Z2255,Z3445⟩,⟨(R u79 Z657 79),Z1518,Z2594,Z3666⟩,⟨Z921,(R u114 Z1757 114),(R u127 Z2841 127),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3930,(R u65 Z32 65),(R u65 Z32 65)⟩,Z962,(R u36 Z1828 36),Z2908⟩,⟨⟨Z286,Z4055,Z286,Z286⟩,(R u21 Z1131 21),Z2046,Z3301⟩,⟨Z522,Z1305,(R u78 Z2359 78),Z3521⟩,⟨(R u79 Z771 79),(R (R Z1579 u15 15) u63 63),(R u36 Z2657 36),Z3761⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3989,(R u65 Z70 65),(R u65 Z70 65)⟩,Z989,(R u101 Z1896 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u79 Z346 79),(R Z4076 u60 60),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1182,(R u121 Z2102 121),Z3326⟩,⟨Z554,(R Z1367 u59 59),(R (R Z2406 u15 15) u63 63),Z3577⟩,⟨(R u79 Z808 79),Z1606,(R u37 (R u21 Z2720 21) 37),Z3824⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4011 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1049 21),(R u101 Z1937 101),Z3158⟩,⟨⟨(R u65 Z434 65),Z4126,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1214,(R (R Z2193 u44 44) u59 59),Z3415⟩,⟨(R Z612 u92 92),(R u85 Z1487 85),Z2488,Z3635⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1672 1) 37),(R u114 Z2797 114),Z3873⟩⟩,⟨⟨⟨Z162,Z4032,Z162,Z162⟩,(R u21 Z1078 21),(R u101 Z1997 101),(R u127 Z3252 127)⟩,⟨⟨(R u106 Z495 106),Z4152,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1231,(R u106 Z2265 106),Z3489⟩,⟨(R u78 Z706 78),(R u78 Z1532 78),(R Z2616 u59 59),Z3716⟩,⟨(R u114 Z925 114),(R u36 Z1771 36),(R u127 Z2852 127),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3935,(R u1 Z38 1),(R u1 Z38 1)⟩,Z970,(R (R u36 Z1842 36) u44 44),(R u57 Z2924 57)⟩,⟨⟨(R u78 Z291 78),Z4060,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u21 Z1143 21),Z2053,Z3307⟩,⟨(R Z538 u15 15),(R (R Z1314 u28 28) u58 58),(R u106 Z2366 106),Z3545⟩,⟨(R (R u79 Z775 79) u111 111),Z1584,(R u114 Z2677 114),Z3765⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3997,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1011 u28 28),(R u37 Z1906 37),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z378,Z4085,Z378,Z378⟩,Z1191,(R u106 Z2147 106),Z3333⟩,⟨Z558,(R (R Z1390 u92 92) u123 123),Z2439,Z3608⟩,⟨(R u79 Z812 79),(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2746 85) 101),Z3828⟩⟩,⟨⟨⟨Z139,Z4017,Z139,Z139⟩,(R u21 Z1057 21),Z1957,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z447 65),(R Z4130 u60 60),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1218,Z2205,Z3424⟩,⟨(R Z616 u92 92),Z1496,(R u114 Z2580 114),Z3653⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1698 65) 101),Z2806,Z3877⟩⟩,⟨⟨⟨Z178,Z4037,Z178,Z178⟩,(R u85 Z1104 85),(R u36 Z2016 36),(R u127 (R (R Z3262 u111 111) u123 123) 127)⟩,⟨⟨Z499,(R Z4157 u60 60),Z499,Z499⟩,(R u57 Z1242 57),(R u37 Z2278 37),Z3500⟩,⟨(R u78 Z717 78),Z1539,Z2626,Z3722⟩,⟨Z930,Z1782,Z2875,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3921,(R u65 Z19 65),(R u65 Z19 65)⟩,Z945,Z1811,(R Z2884 u64 64)⟩,⟨⟨(R Z191 u100 100),Z4045,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1109 85),Z2025,(R u127 Z3294 127)⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R Z4165 u60 60),(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,(R u121 Z1265 121),(R Z2325 u111 111),Z3509⟩,⟨(R u78 Z722 78),(R u78 Z1545 78),(R Z2642 u123 123),Z3749⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3982,(R u65 Z63 65),(R u65 Z63 65)⟩,Z981,(R u37 (R Z1888 u5 5) 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z331 79),Z4066,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1166 85),(R Z2063 u100 100),Z3317⟩,⟨(R u79 Z544 79),(R (R Z1340 u92 92) u122 122),(R u78 Z2371 78),Z3566⟩,⟨Z796,(R u79 Z1591 79),(R u114 Z2686 114),Z3789⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4004,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1036 u92 92),(R u37 Z1913 37),(R u57 Z3112 57)⟩,⟨⟨Z402,Z4095,Z402,Z402⟩,Z1199,(R (R u106 Z2166 106) u122 122),Z3378⟩,⟨(R Z587 u44 44),(R u21 Z1449 21),Z2478,Z3615⟩,⟨(R u78 Z817 78),(R Z1654 u92 92),(R Z2776 u50 50),Z3833⟩⟩,⟨⟨⟨Z155,Z4024,Z155,Z155⟩,(R u85 Z1064 85),(R u37 Z1962 37),(R Z3206 u122 122)⟩,⟨⟨Z473,Z4137,Z473,Z473⟩,Z1223,(R u106 Z2250 106),Z3436⟩,⟨(R u79 (R u78 Z647 78) 79),Z1511,(R (R u114 Z2591 114) u122 122),Z3661⟩,⟨(R Z906 u50 50),(R (R Z1737 u42 42) u50 50),Z2838,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3925,(R u65 Z26 65),(R u65 Z26 65)⟩,Z956,(R Z1815 u100 100),Z2900⟩,⟨⟨(R (R Z268 u5 5) u14 14),Z4050,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,Z1128,(R u36 Z2030 36),(R u127 Z3298 127)⟩,⟨Z516,(R u121 Z1277 121),(R (R Z2351 u14 14) u42 42),Z3515⟩,⟨(R u79 Z756 79),Z1554,Z2647,Z3758⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3986,(R u65 Z67 65),(R u65 Z67 65)⟩,Z985,(R u101 Z1892 101),(R u121 Z2942 121)⟩,⟨⟨(R u79 Z335 79),Z4073,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1170 85),(R u121 (R u106 Z2093 106) 121),Z3322⟩,⟨Z548,(R (R Z1364 u28 28) u59 59),(R u78 Z2375 78),Z3572⟩,⟨(R u79 (R u78 Z805 78) 79),(R u127 Z1597 127),(R u37 (R u21 Z2710 21) 37),Z3816⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4008,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1040 u92 92),(R u101 Z1934 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z406,Z4099,Z406,Z406⟩,Z1203,Z2170,Z3399⟩,⟨(R (R Z591 u28 28) u44 44),(R u85 Z1478 85),(R Z2484 u111 111),Z3619⟩,⟨Z830,(R Z1658 u92 92),Z2793,Z3861⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4029,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),(R u127 Z3239 127)⟩,⟨⟨(R u106 Z489 106),Z4149,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1227,Z2259,Z3447⟩,⟨(R u78 Z698 78),Z1527,Z2604,Z3668⟩,⟨(R u114 Z922 114),(R u114 (R u106 Z1758 106) 114),(R u127 Z2849 127),Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3931,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z967,(R (R u36 Z1839 36) u44 44),Z2910⟩,⟨⟨(R u78 Z287 78),Z4056,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u21 Z1133 21),Z2047,Z3302⟩,⟨Z528,(R (R Z1310 u28 28) u58 58),(R u106 Z2361 106),Z3522⟩,⟨(R (R u79 Z772 79) u111 111),Z1580,(R u36 Z2666 36),Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3990,(R u65 Z71 65),(R u65 Z71 65)⟩,Z990,(R u101 Z1898 101),Z3095⟩,⟨⟨(R Z349 u69 69),Z4077,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1187,(R u121 Z2106 121),Z3327⟩,⟨(R u79 Z555 79),Z1378,(R (R Z2408 u15 15) u63 63),Z3578⟩,⟨(R u79 Z809 79),Z1608,(R u101 (R u85 Z2736 85) 101),Z3825⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4012 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1050 21),(R u101 Z1938 101),Z3167⟩,⟨⟨(R u65 Z437 65),Z4127,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1215,(R (R Z2194 u44 44) u59 59),Z3417⟩,⟨Z613,(R u85 Z1488 85),(R Z2511 u50 50),Z3639⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1677 1) 37),(R u114 Z2798 114),Z3874⟩⟩,⟨⟨⟨Z172,Z4034,Z172,Z172⟩,(R u21 Z1080 21),(R u101 Z2000 101),(R u127 (R (R Z3258 u111 111) u123 123) 127)⟩,⟨⟨(R u78 Z496 78),Z4154,(R u78 Z496 78),(R u78 Z496 78)⟩,Z1232,Z2268,Z3491⟩,⟨(R u78 Z707 78),(R u78 Z1536 78),(R Z2618 u59 59),Z3718⟩,⟨(R u114 Z927 114),(R u36 Z1773 36),Z2855,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3936,(R u1 Z39 1),(R u1 Z39 1)⟩,Z971,(R (R u36 Z1843 36) u44 44),(R u57 Z2925 57)⟩,⟨⟨(R u78 Z293 78),Z4061,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u21 Z1144 21),Z2057,Z3308⟩,⟨(R u79 Z539 79),(R (R Z1336 u92 92) u122 122),(R u106 Z2367 106),Z3546⟩,⟨(R (R u79 Z776 79) u111 111),(R u79 Z1585 79),Z2678,Z3769⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3998,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1013 u28 28),(R u37 Z1907 37),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z379,Z4086,Z379,Z379⟩,Z1193,(R u106 Z2152 106),Z3337⟩,⟨Z562,(R (R Z1391 u92 92) u123 123),(R (R Z2456 u44 44) u64 64),Z3610⟩,⟨(R u79 Z813 79),(R (R Z1629 u28 28) u64 64),Z2753,Z3829⟩⟩,⟨⟨⟨Z141,Z4018,Z141,Z141⟩,(R u21 (R Z1059 u5 5) 21),Z1958,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4131,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1219,(R (R Z2217 u111 111) u123 123),Z3427⟩,⟨(R Z617 u92 92),Z1500,(R u114 Z2583 114),Z3654⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1703 65) 101),Z2812,Z3878⟩⟩,⟨⟨⟨Z179,Z4040,Z179,Z179⟩,(R u85 Z1105 85),(R u36 Z2017 36),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨(R u106 Z500 106),Z4158,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u57 Z1245 57),(R u37 Z2281 37),Z3501⟩,⟨(R u78 Z718 78),(R u78 Z1540 78),Z2630,Z3724⟩,⟨Z936,Z1785,(R Z2880 u64 64),Z3914⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
