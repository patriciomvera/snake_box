import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2570249 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1376363) (lf 57349) (lf 57349)) (lf 132503030849705) (lf 53332555702301) (lf 141304359002337)) (node (node (lf 7674638247921714299016) (lf 139652339056726) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1135011022429913260) (lf 53332690051105) (lf 3473717)) (node (lf 1302559) (lf 7047012421) (lf 136355080077480) (lf 3359079)) (node (lf 11342766215) (lf 132505178595473) (lf 8892402629997261095088) (lf 10200834072))) (node (node (node (lf 13221568645) (lf 136351522422836) (lf 13221568645) (lf 13221568645)) (lf 3557187621) (lf 123709890928797) (lf 3227907)) (node (node (lf 46731190509573) (lf 16643981419) (lf 46731190509573) (lf 46731190509573)) (lf 12819226783) (lf 9445746397716005126304) (lf 3547567)) (node (lf 35736342749213) (lf 1053962173398220994) (lf 62129722466349) (lf 3457393)) (node (lf 1433773) (lf 14698586323) (lf 1728691) (lf 86871887822876))) (node (node (node (lf 1122313) (lf 14228676692) (lf 1122313) (lf 1122313)) (lf 12752142502) (lf 53332690001951) (lf 3277079)) (node (lf 1677910025) (lf 680003) (lf 128108474179749) (lf 3359055)) (node (lf 88521357631641) (lf 8707854109071898083468) (lf 9298226494919463764140) (lf 3375485)) (node (lf 12684992677) (lf 120960574963908) (lf 16980599003) (lf 98966650126366))) (node (node (node (lf 95117487743109) (lf 117661971955796) (lf 95117487743109) (lf 95117487743109)) (lf 35738221977645) (lf 123710025162911) (lf 3211559)) (node (lf 120407194837147) (lf 117111747289221) (lf 1908841) (lf 3277149)) (node (lf 55528894341157) (lf 16040845519) (lf 62129856716849) (lf 86871082516496)) (node (lf 12819226791) (lf 14967087323) (lf 1153060608667254972) (lf 1597475)))) (node (node (node (node (lf 1597573) (lf 16912810108) (lf 1597573) (lf 1597573)) (lf 132503030800529) (lf 68725718556701) (lf 141304224751857)) (node (node (lf 1204243) (lf 131956428636256) (lf 1204243) (lf 1204243)) (lf 69823350956091) (lf 12986944728738600452128) (lf 3440955)) (node (lf 86441664369572614550798358) (lf 1477224662940811272) (lf 876643) (lf 3506535)) (node (lf 128104447402149) (lf 1080987069898670284) (lf 1007715) (lf 10201096216))) (node (node (node (lf 1543577607) (lf 1597504) (lf 1543577607) (lf 1543577607)) (lf 4094074901) (lf 139103053717709) (lf 3326211)) (node (node (lf 83418980732527781374738436) (lf 17046683755) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1144019321196232862) (lf 827491) (lf 3375433)) (node (lf 35736342749201) (lf 6241755205) (lf 110016824881924623630434348) (lf 3359091)) (node (lf 1925295) (lf 14698569875) (lf 17181909224) (lf 10469531676))) (node (node (node (lf 1677795333) (lf 15301640259) (lf 1677795333) (lf 1677795333)) (lf 8120705049) (lf 69825364451415) (lf 3162395)) (node (lf 1310873) (lf 1728707) (lf 1044961022799544484) (lf 3424597)) (node (lf 123705863954585) (lf 6375989319) (lf 7584210991) (lf 3473789)) (node (lf 15906349229) (lf 1540282755446358086) (lf 2072701) (lf 117658348077086))) (node (node (node (lf 112711552966797) (lf 15772319828) (lf 112711552966797) (lf 112711552966797)) (lf 68723839311901) (lf 140202699612375) (lf 3162411)) (node (lf 981886983952621714) (lf 1026937276495052932) (lf 8121098345) (lf 3408225)) (node (lf 99517413531813) (lf 7583965263) (lf 13577312605488242360368) (lf 9664225296)) (node (lf 16040583343) (lf 9224371956933029675162) (lf 1720444884831944766) (lf 1925155)))) (node (node (node (node (lf 106662426886276) (lf 13087703092) (lf 106662426886276) (lf 106662426886276)) (lf 3959840787) (lf 123709890978005) (lf 1157564759124410608)) (node (node (lf 46730922074131) (lf 15301697636) (lf 46730922074131) (lf 46730922074131)) (lf 69823216705567) (lf 123710025212065) (lf 3326271)) (node (lf 122608365592719) (lf 12175328519692063703106) (lf 1925347) (lf 3342701)) (node (lf 128104984289417) (lf 1080987069898653840) (lf 811059) (lf 123155503644696))) (node (node (node (lf 2617368583) (lf 15301640256) (lf 2617368583) (lf 2617368583)) (lf 103366241173668) (lf 9298167940976811344076) (lf 3449251)) (node (node (lf 47830836371475) (lf 139654083887216) (lf 47830836371475) (lf 47830836371475)) (lf 4362592305) (lf 55531981545509) (lf 3490121)) (node (lf 35736342732817) (lf 7315496973) (lf 132507057823917) (lf 3408249)) (node (lf 3288703013) (lf 1531274456545771588) (lf 17181909224) (lf 125354795368476))) (node (node (node (lf 92919001325703) (lf 1925315) (lf 92919001325703) (lf 92919001325703)) (lf 12685107379) (lf 69825364418591) (lf 3522845)) (node (lf 1269787) (lf 6778626117) (lf 7449894983) (lf 3359063)) (node (lf 123705863938193) (lf 7449731087) (lf 8523735087) (lf 3383707)) (node (lf 3288719399) (lf 122060220809414) (lf 1711436586065559612) (lf 15771877406))) (node (node (node (lf 43432789811215) (lf 139652204838996) (lf 43432789811215) (lf 43432789811215)) (lf 103916399665309) (lf 122609976598687) (lf 3326251)) (node (lf 85837127663781805736230924) (lf 712775) (lf 7584161893) (lf 3514795)) (node (lf 125906229469349) (lf 62128917192781) (lf 141303419363561) (lf 125353990062096)) (node (lf 62126769446959) (lf 53332555816989) (lf 141304358756543) (lf 17046683683)))) (node (node (node (node (lf 4630585349) (lf 125356405981236) (lf 4630585349) (lf 4630585349)) (lf 12148170899) (lf 121510733455517) (lf 1157563659344281824)) (node (node (lf 46731190542357) (lf 138553766936676) (lf 46731190542357) (lf 46731190542357)) (lf 11732696719620923834398) (lf 123709890896033) (lf 3440961)) (node (lf 999903581619609742) (lf 1695939) (lf 62129722662989) (lf 3309935)) (node (lf 1044931881915957384) (lf 5704933395) (lf 2056403) (lf 131951596797976))) (node (node (node (lf 11208302727) (lf 16643981376) (lf 11208302727) (lf 11208302727)) (lf 12752142502) (lf 69825498701915) (lf 3457297)) (node (lf 10256777031044682629126) (lf 11806208975238779502624) (lf 13134550210374361710628) (lf 3244363)) (node (lf 53328528744465) (lf 14832738501) (lf 139104127590573) (lf 3506553)) (node (lf 7315234853) (lf 1531274456545656852) (lf 8389615675) (lf 136349911810076))) (node (node (node (lf 92919001391241) (lf 16644595832) (lf 92919001391241) (lf 92919001391241)) (lf 35738222026805) (lf 140202833862875) (lf 3178789)) (node (lf 10404368998033204142098) (lf 55531042086981) (lf 13208364209916231598118) (lf 3490135)) (node (lf 319523) (lf 16040730831) (lf 132507191861423) (lf 3506559)) (node (lf 7449468967) (lf 122060220809414) (lf 1153060609606910172) (lf 139648580960286))) (node (node (node (lf 927837190414786694) (lf 15772336214) (lf 927837190414786694) (lf 927837190414786694)) (lf 139100905971885) (lf 9371954918371161129118) (lf 3309875)) (node (lf 990879889489084556) (lf 5839052807) (lf 132506789388457) (lf 3424613)) (node (lf 1026919682631049348) (lf 62128917192721) (lf 141303419314385) (lf 138548129792016)) (node (lf 62126769446929) (lf 53332555767885) (lf 1153061708313116862) (lf 1597608))))) (node (node (node (node (node (lf 155653) (lf 1925288) (lf 155653) (lf 155653)) (lf 132503030849681) (lf 68725987057693) (lf 141304358969585)) (node (node (lf 7674638256168252850316) (lf 125359358771296) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1135011022429847708) (lf 1585320401457348688) (lf 3506485)) (node (lf 34636831121431) (lf 7047094343) (lf 1925227) (lf 3408231)) (node (lf 95668787273862) (lf 132506252353741) (lf 9445818464107209818288) (lf 11275534360))) (node (node (node (lf 13221798021) (lf 138550545711156) (lf 13221798021) (lf 13221798021)) (lf 3557187605) (lf 139103322218701) (lf 3252619)) (node (node (lf 46732801187861) (lf 16644923512) (lf 46732801187861) (lf 46732801187861)) (lf 17114325167) (lf 1153045214564843680) (lf 3178821)) (node (lf 53328528793629) (lf 5436448837) (lf 68726792429645) (lf 3482023)) (node (lf 1532077) (lf 14295916691) (lf 137454121795762) (lf 11275567132))) (node (node (node (lf 1140924423) (lf 14362001475) (lf 1140924423) (lf 1140924423)) (lf 4362510361) (lf 69825498701903) (lf 3293463)) (node (lf 10330320810210796666888) (lf 811075) (lf 130307497435301) (lf 3178833)) (node (lf 88521357631633) (lf 5436465223) (lf 1957999) (lf 3391869)) (node (lf 11611185293) (lf 14765695172) (lf 16980598971) (lf 10603724830))) (node (node (node (lf 95118293082253) (lf 123159530176596) (lf 95118293082253) (lf 95118293082253)) (lf 35738221977629) (lf 140202833862863) (lf 3227943)) (node (lf 120407060603027) (lf 125908377182341) (lf 7584161893) (lf 3211615)) (node (lf 55528894275589) (lf 16040714383) (lf 62129722499121) (lf 11275468816)) (node (lf 11745419407) (lf 14832853203) (lf 2089087) (lf 14362001443)))) (node (node (node (node (lf 1204359) (lf 17047027838) (lf 1204359) (lf 1204359)) (lf 1080961229026328744) (lf 68725718491165) (lf 141304224751841)) (node (node (lf 1543675923) (lf 136354475212896) (lf 1543675923) (lf 1543675923)) (lf 35738356146207) (lf 1585320401457250336) (lf 3522875)) (node (lf 86441664369572614550798350) (lf 1477237857080344584) (lf 1007723) (lf 3178861)) (node (lf 128104984289447) (lf 1008921229322190992) (lf 1007699) (lf 13087473688))) (node (node (node (lf 2617319431) (lf 14227767360) (lf 2617319431) (lf 2617319431)) (lf 3557072917) (lf 121510330736797) (lf 3350935)) (node (node (lf 47830433718291) (lf 17047576702) (lf 47830433718291) (lf 47830433718291)) (lf 4362592317) (lf 128658163130562) (lf 3408201)) (node (lf 53328528793617) (lf 7315497029) (lf 110016824868412175078228012) (lf 3391859)) (node (lf 1925307) (lf 1744981) (lf 17181909224) (lf 116558702215196))) (node (node (node (lf 1677860873) (lf 15302418532) (lf 1677860873) (lf 1677860873)) (lf 4228341811) (lf 52232909938719) (lf 3293467)) (node (lf 1253512) (lf 1859779) (lf 1062975421309026468) (lf 3473749)) (node (lf 123705863954577) (lf 7449731143) (lf 69826572574799) (lf 3506557)) (node (lf 15906218125) (lf 1540282755446358038) (lf 68727732019293) (lf 123155906297886))) (node (node (node (lf 918828892453707908) (lf 131955623329876) (lf 918828892453707908) (lf 918828892453707908)) (lf 68723570810925) (lf 122610245099679) (lf 3195179)) (node (lf 1286173) (lf 1630279) (lf 925801) (lf 3440993)) (node (lf 95119098552453) (lf 62128917192783) (lf 13577312604388730732592) (lf 116557896908816)) (node (lf 16040452239) (lf 1810525) (lf 1720444884026638398) (lf 16107044899)))) (node (node (node (node (lf 1089541) (lf 116560312827956) (lf 1089541) (lf 1089541)) (lf 11289668610479358230546) (lf 139103322218715) (lf 1157564759124410592)) (node (node (lf 29139004465171) (lf 15772450916) (lf 29139004465171) (lf 29139004465171)) (lf 69823216607263) (lf 123710025113761) (lf 3350935)) (node (lf 999887088878043278) (lf 1695949) (lf 2056427) (lf 3211631)) (node (lf 792726454291169416) (lf 1728595) (lf 679987) (lf 125354526933016))) (node (node (node (lf 2617434119) (lf 876608) (lf 2617434119) (lf 2617434119)) (lf 12617949362) (lf 9298167940976811278492) (lf 3514795)) (node (node (lf 47830836371463) (lf 138555109113976) (lf 47830836371463) (lf 47830836371463)) (lf 4362592289) (lf 59930162274341) (lf 3539273)) (node (lf 53328528777233) (lf 14027432133) (lf 139104396091597) (lf 3424633)) (node (lf 7315267629) (lf 1531274456545771540) (lf 2056315) (lf 10469859356))) (node (node (node (lf 84122371432581) (lf 16107044931) (lf 84122371432581) (lf 84122371432581)) (lf 12685107355) (lf 69825364353055) (lf 3359007)) (node (lf 32437673631771) (lf 6778691653) (lf 7449894951) (lf 3408215)) (node (lf 123705863905425) (lf 100949364644900102929432590) (lf 110621361578709332567638062) (lf 3408255)) (node (lf 4228259887) (lf 14899929298) (lf 1711436585126035516) (lf 131951999451166))) (node (node (node (lf 87420906365063) (lf 123159664394326) (lf 87420906365063) (lf 87420906365063)) (lf 139100906021045) (lf 140202699579551) (lf 3211569)) (node (lf 121506572230797) (lf 5839052807) (lf 8121032805) (lf 3539297)) (node (lf 125905424130181) (lf 7584096337) (lf 141303419347177) (lf 15771762704)) (node (lf 62125695688721) (lf 68725718605909) (lf 1153061709118554334) (lf 12080971828)))) (node (node (node (node (lf 2483200005) (lf 12080472116) (lf 2483200005) (lf 2483200005)) (lf 1532083) (lf 139103053766813) (lf 3162371)) (node (node (lf 46730922074117) (lf 139653278580836) (lf 46730922074117) (lf 46730922074117)) (lf 12819325087) (lf 1153045214564942032) (lf 3473729)) (node (lf 999903581552459918) (lf 1794255) (lf 62129722662957) (lf 3375473)) (node (lf 1044931881915941000) (lf 6107619411) (lf 2056371) (lf 136349643374616))) (node (node (node (lf 13355786375) (lf 16912449600) (lf 13355786375) (lf 13355786375)) (lf 1556658) (lf 53332690034719) (lf 3178773)) (node (lf 1253401) (lf 1597507) (lf 13134568224772871192612) (lf 3260747)) (node (lf 53330676293657) (lf 15906480325) (lf 139104127393965) (lf 3539321)) (node (lf 7315365933) (lf 120960574963908) (lf 8523833435) (lf 138548935098396))) (node (node (node (lf 15944059559941) (lf 16912449603) (lf 15944059559941) (lf 15944059559941)) (lf 68723839311931) (lf 123710025195679) (lf 3227941)) (node (lf 10404369013426366930962) (lf 55531042021381) (lf 1612345847780524070) (lf 3539287)) (node (lf 417827) (lf 14027448463) (lf 1080995317913600174) (lf 3539327)) (node (lf 7449600047) (lf 1794139) (lf 1153060609606910140) (lf 1376291))) (node (node (node (lf 82209907429036952849055752) (lf 131955757547606) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 139100905971869) (lf 9371950412022486253726) (lf 3375413)) (node (lf 990895282853224602) (lf 118211393151111) (lf 136904835899561) (lf 3457381)) (node (lf 1368103) (lf 101553901350691461298487312) (lf 141303419314353) (lf 139647641436176)) (node (lf 11215908654132681342992) (lf 68725987057749) (lf 1148555359906676926) (lf 14228455508))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107503728) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318390276241) (lf 68725718556749) (lf 141304358969569)) (node (node (lf 7674638256168252850312) (lf 15033262176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1564735) (lf 12986944728738600452128) (lf 3522869)) (node (lf 52229017165847) (lf 7047094341) (lf 893035) (lf 3424615)) (node (lf 97318121824421) (lf 123709085556881) (lf 9445818464106941382832) (lf 98966247473176))) (node (node (node (lf 882795696314450053) (lf 139650057355316) (lf 882795696314450053) (lf 882795696314450053)) (lf 29140480991253) (lf 123709890863261) (lf 3293443)) (node (node (lf 46732801122309) (lf 16912449643) (lf 46732801122309) (lf 46732801122309)) (lf 17114325151) (lf 1153045214430625952) (lf 3195205)) (node (lf 35736342749209) (lf 6241787981) (lf 68726792429613) (lf 3506545)) (node (lf 1925293) (lf 14698602707) (lf 2039929) (lf 98966515908636))) (node (node (node (lf 1677795335) (lf 14362894422) (lf 1677795335) (lf 1677795335)) (lf 8120705077) (lf 53332689936415) (lf 3326231)) (node (lf 10738671752) (lf 1614019) (lf 1062977070778040516) (lf 3375445)) (node (lf 123705863954589) (lf 6376005711) (lf 8523751535) (lf 3416479)) (node (lf 15906218149) (lf 1761367) (lf 17114816731) (lf 10603749406))) (node (node (node (lf 112710479126669) (lf 125358553464916) (lf 112710479126669) (lf 112710479126669)) (lf 68723839311925) (lf 123710025097375) (lf 3309863)) (node (lf 981886983952629915) (lf 954875284410613892) (lf 8121032805) (lf 3318163)) (node (lf 10773132750418740527108) (lf 1712209) (lf 13577312605488510992464) (lf 98965710602256)) (node (lf 16040452263) (lf 16846135515) (lf 1720444884832075870) (lf 15033172003)))) (node (node (node (node (lf 1597575) (lf 12080119860) (lf 1597575) (lf 1597575)) (lf 1466419) (lf 105181121531399715726917660) (lf 141304224686305)) (node (node (lf 1812111379) (lf 138553498501216) (lf 1812111379) (lf 1812111379)) (lf 69823350956079) (lf 1585320401323032608) (lf 3211583)) (node (lf 86441664369572614550765582) (lf 1477237857751449608) (lf 1941739) (lf 3195245)) (node (lf 128104447402121) (lf 1080978823360118928) (lf 1007667) (lf 116558433779736))) (node (node (node (lf 4764803079) (lf 14362001472) (lf 4764803079) (lf 4764803079)) (lf 33538661720085) (lf 139103053717661) (lf 3391749)) (node (node (lf 47830836387863) (lf 136355548954736) (lf 47830836387863) (lf 47830836387863)) (lf 35738356260913) (lf 1876069) (lf 3424585)) (node (lf 53330676293663) (lf 7315628109) (lf 139104396091621) (lf 3252619)) (node (lf 128655344124076) (lf 51132995624981) (lf 2097401) (lf 117658213859356))) (node (node (node (lf 84122371432583) (lf 1925187) (lf 84122371432583) (lf 84122371432583)) (lf 94905178124558541550665754) (lf 69825364418639) (lf 3326235)) (node (lf 10738671752) (lf 1613893) (lf 1062977070777794724) (lf 3490133)) (node (lf 88521223381137) (lf 5302181903) (lf 69826572574767) (lf 3539325)) (node (lf 8707709976289488437388) (lf 1540278906820018198) (lf 1711436586065690716) (lf 125354929586206))) (node (node (node (lf 17043571204103) (lf 136353669906516) (lf 17043571204103) (lf 17043571204103)) (lf 68723570810909) (lf 140202699612319) (lf 3244331)) (node (lf 51129237069845) (lf 5839118407) (lf 991337) (lf 3473761)) (node (lf 125905692598437) (lf 6510223437) (lf 132507192107241) (lf 117657408552976)) (node (lf 1450033) (lf 53332555817045) (lf 14093884496544365527102) (lf 16643981347)))) (node (node (node (node (lf 1409359877) (lf 117659824472116) (lf 1409359877) (lf 1409359877)) (lf 1482931) (lf 123709890977949) (lf 1157564759124345056)) (node (node (lf 46731190509587) (lf 131956697071716) (lf 46731190509587) (lf 46731190509587)) (lf 11732417495893935505438) (lf 141302345490593) (lf 3375425)) (node (lf 999903581619609754) (lf 1679555) (lf 1941613) (lf 3244399)) (node (lf 1044931881915957412) (lf 5839167571) (lf 1666398938913718322) (lf 10201423896))) (node (node (node (lf 4764917767) (lf 1925184) (lf 4764917767) (lf 4764917767)) (lf 12148162724) (lf 1826911) (lf 3547567)) (node (node (lf 10256524826167014998022) (lf 139654620758136) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 4362575921) (lf 13134568226422340206660) (lf 3162443)) (node (lf 53330676293661) (lf 14832771277) (lf 139104396091565) (lf 3449251)) (node (lf 4094009381) (lf 1531270608053633044) (lf 8523849851) (lf 15771861020))) (node (node (node (lf 92918464454789) (lf 16107724912) (lf 92918464454789) (lf 92918464454789)) (lf 9224227824150620029082) (lf 105785658228184424664121374) (lf 3522847)) (node (lf 50029859676187) (lf 5704818693) (lf 1612349146718289990) (lf 3424599)) (node (lf 1008894837821505680) (lf 14027448519) (lf 140203907735759) (lf 3441023)) (node (lf 7449485359) (lf 14430126278) (lf 141304224522429) (lf 136350046027806))) (node (node (node (lf 96217938927759) (lf 125358687682646) (lf 96217938927759) (lf 96217938927759)) (lf 139100906021021) (lf 140202699514015) (lf 3244337)) (node (lf 121508719763613) (lf 581639) (lf 8121098345) (lf 3375461)) (node (lf 125906229502117) (lf 6510223377) (lf 132507057856721) (lf 131951059927056)) (node (lf 35737416605713) (lf 51133398294557) (lf 1153061709118554302) (lf 1376320)))) (node (node (node (node (lf 4630683653) (lf 15772057652) (lf 4630683653) (lf 4630683653)) (lf 1466515) (lf 123709890928845) (lf 3187075)) (node (node (lf 46732801155093) (lf 16107044971) (lf 46732801155093) (lf 46732801155093)) (lf 17114325179) (lf 1013431976714698912) (lf 3506497)) (node (lf 1318945) (lf 1925327) (lf 68727060930637) (lf 3408241)) (node (lf 483375) (lf 5839151123) (lf 1859795) (lf 138548666662936))) (node (node (node (lf 13355835527) (lf 17046683712) (lf 13355835527) (lf 13355835527)) (lf 1458342) (lf 53332690001999) (lf 3326229)) (node (lf 18143619768341) (lf 565315) (lf 13134568226422339960868) (lf 3293515)) (node (lf 53330676293649) (lf 15906611405) (lf 8855504637150434525356) (lf 3187075)) (node (lf 12685025453) (lf 14765695186) (lf 8523833403) (lf 139648446742556))) (node (node (node (lf 42333143965709) (lf 17046683715) (lf 42333143965709) (lf 42333143965709)) (lf 68723570860085) (lf 123710025162959) (lf 3309861)) (node (lf 87421711769747) (lf 97926681115943859833552900) (lf 1612349146718060582) (lf 3178845)) (node (lf 811043) (lf 14966972615) (lf 1144045712696787118) (lf 83572547584016)) (node (lf 11879702695) (lf 6376104027) (lf 1153060609606779068) (lf 12080021539))) (node (node (node (lf 6493974569610265067656) (lf 136353804124246) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 139100905906333) (lf 1843297) (lf 3391797)) (node (lf 8117414157133615939724) (lf 113263053914246) (lf 136905372803241) (lf 3506533)) (node (lf 1324083581831888902) (lf 132506252353743) (lf 9445818464107210014928) (lf 85772107743256)) (node (lf 11216124826914795126800) (lf 53332555767837) (lf 141304359002361) (lf 14362673238))))) (node (node (node (node (node (lf 1106053) (lf 16644374648) (lf 1106053) (lf 1106053)) (lf 132503030833321) (lf 51132995575837) (lf 141304358904033)) (node (node (lf 7674638256168252833928) (lf 15772418144) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35738356244511) (lf 1585320401457348640) (lf 3391803)) (node (lf 52228882915351) (lf 1477237857751449668) (lf 909419) (lf 3457383)) (node (lf 92919941079177) (lf 132505178579089) (lf 9445818463007429755056) (lf 10201071640))) (node (node (node (lf 1105927) (lf 548928) (lf 1105927) (lf 1105927)) (lf 4094074917) (lf 139103322218653) (lf 3318163)) (node (node (lf 83417800140907063963435012) (lf 16913358972) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 140200551768223) (lf 1859683) (lf 3227973)) (node (lf 53328528793625) (lf 7315529805) (lf 110016382146554406048989228) (lf 3539313)) (node (lf 1532079) (lf 14430134419) (lf 25233924200) (lf 10469507100))) (node (node (node (lf 1140924421) (lf 15033172035) (lf 1140924421) (lf 1140924421)) (lf 8120606745) (lf 69825498701855) (lf 3473689)) (node (lf 10738671752) (lf 1630403) (lf 1062977070778040484) (lf 3391829)) (node (lf 88521357598865) (lf 7449747535) (lf 7584211023) (lf 3441021)) (node (lf 12684992653) (lf 52232641372183) (lf 17114816699) (lf 116558836432926))) (node (node (node (lf 112711552835717) (lf 14227955796) (lf 112711552835717) (lf 112711552835717)) (lf 68723839311917) (lf 140202833862815) (lf 3326247)) (node (lf 981886983818403986) (lf 1026932878448541828) (lf 860261) (lf 3375457)) (node (lf 10773348923200854310916) (lf 6510223439) (lf 13577312605488510992432) (lf 9664200720)) (node (lf 12819226767) (lf 14832853147) (lf 1720444884832075838) (lf 15301640227)))) (node (node (node (node (lf 1597587) (lf 12080144436) (lf 1597587) (lf 1597587)) (lf 3959857203) (lf 105181121517887267174711324) (lf 141303956250849)) (node (node (lf 115460667555987) (lf 139653010145376) (lf 115460667555987) (lf 115460667555987)) (lf 69823350956063) (lf 141302345490653) (lf 3309887)) (node (lf 122608365609119) (lf 1477237857751433224) (lf 1958123) (lf 3309933)) (node (lf 128104984289445) (lf 1080987069898670224) (lf 811091) (lf 117657945423896))) (node (node (node (lf 1543626759) (lf 15033172032) (lf 1543626759) (lf 1543626759)) (lf 11363464594523139899412) (lf 139103053652125) (lf 3416479)) (node (node (lf 47830433718279) (lf 138554572243056) (lf 47830433718279) (lf 47830433718279)) (lf 35738356260897) (lf 59930162520133) (lf 3457353)) (node (lf 53328528777241) (lf 6241755149) (lf 132507057823949) (lf 3375481)) (node (lf 1417261) (lf 51132995510293) (lf 2040040) (lf 123155772080156))) (node (node (node (lf 92918464454791) (lf 1597547) (lf 92918464454791) (lf 92918464454791)) (lf 12819341499) (lf 52232641437727) (lf 3440925)) (node (lf 10738671752) (lf 5704884293) (lf 7449944103) (lf 3539285)) (node (lf 123705863938201) (lf 7449862223) (lf 8523735119) (lf 3359103)) (node (lf 1433647) (lf 1540282755446259734) (lf 1711436586065690684) (lf 10604077086))) (node (node (node (lf 25840603766799) (lf 138552693194836) (lf 25840603766799) (lf 25840603766799)) (lf 68723570745373) (lf 140202699579599) (lf 3309867)) (node (lf 85837127663781805736280084) (lf 647239) (lf 66528037642341) (lf 3490145)) (node (lf 99517145063557) (lf 7583965261) (lf 132507192107217) (lf 123154966773776)) (node (lf 35737416622097) (lf 68725987057755) (lf 141304358887615) (lf 16912449571)))) (node (node (node (node (lf 2483101701) (lf 123157382692916) (lf 2483101701) (lf 2483101701)) (lf 12550840499) (lf 139103053766869) (lf 1157564758855909600)) (node (node (lf 46732801122323) (lf 136354743648356) (lf 46732801122323) (lf 46732801122323)) (lf 11732696719620923932702) (lf 141302345474257) (lf 3408193)) (node (lf 8191210140627843104910) (lf 1794253) (lf 68727060930661) (lf 3285391)) (node (lf 1044928033423917192) (lf 6107603027) (lf 2056419) (lf 15771828248))) (node (node (node (lf 4765048839) (lf 16107044928) (lf 4765048839) (lf 4765048839)) (lf 12617949348) (lf 53332690034775) (lf 3383707)) (node (node (lf 10256777027746147745798) (lf 139654889193596) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 4362477601) (lf 13134568226422340206628) (lf 3195211)) (node (lf 35736342700049) (lf 15906513101) (lf 132507057627309) (lf 3473785)) (node (lf 3020201997) (lf 12544200348022960848916) (lf 8389615707) (lf 131951865233436))) (node (node (node (lf 92919001325701) (lf 16643981379) (lf 92919001325701) (lf 92919001325701)) (lf 1548349) (lf 123710025195735) (lf 3326241)) (node (lf 32437673615379) (lf 6778560517) (lf 1612349146718289958) (lf 3473751)) (node (lf 303139) (lf 14966989007) (lf 140203907735727) (lf 3473791)) (node (lf 4228243495) (lf 14899929286) (lf 139104127525053) (lf 138549069316126))) (node (node (node (lf 113810124972175) (lf 14362173526) (lf 113810124972175) (lf 113810124972175)) (lf 103915996946589) (lf 8265145767599913156766) (lf 3309873)) (node (lf 846764701413228684) (lf 5839118407) (lf 136905372803301) (lf 3391845)) (node (lf 1026915284316102788) (lf 7583965201) (lf 132507057660081) (lf 136349106503696)) (node (lf 62126769446957) (lf 68725718605853) (lf 1153061709118423230) (lf 1376323)))) (node (node (node (node (lf 78582687194285503361908741) (lf 131953475846196) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1482805) (lf 139103322218709) (lf 3195139)) (node (node (lf 29139004465157) (lf 16108052592) (lf 29139004465157) (lf 29139004465157)) (lf 140200551866527) (lf 1153045214564941984) (lf 3522881)) (node (lf 18144022470673) (lf 1794243) (lf 68727060930605) (lf 3441009)) (node (lf 10994736881380318609442) (lf 14430150867) (lf 1859763) (lf 139648178307096))) (node (node (node (lf 13356032135) (lf 14227767363) (lf 13356032135) (lf 13356032135)) (lf 1556646) (lf 69825498701911) (lf 3211543)) (node (lf 13745439023113) (lf 581699) (lf 130307766132901) (lf 3342667)) (node (lf 87046200935750735069642768) (lf 15906480269) (lf 9298240007368015970476) (lf 3219847)) (node (lf 15906250925) (lf 14295908548) (lf 17114833147) (lf 11275583518))) (node (node (node (lf 86321394720901) (lf 17047249022) (lf 86321394720901) (lf 86321394720901)) (lf 68723570860061) (lf 140202833862871) (lf 3326245)) (node (lf 102815008792731) (lf 125908377247941) (lf 1612349146315407398) (lf 3195229)) (node (lf 1351717) (lf 16040714439) (lf 1974385) (lf 85771570872336)) (node (lf 12819243183) (lf 8255168603) (lf 1139548160517701820) (lf 524323))) (node (node (node (lf 7674566190327676371080) (lf 138552827412566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 851282596235411612) (lf 53332690051153) (lf 3424565)) (node (lf 990895282853224588) (lf 5436399685) (lf 136355549880548) (lf 3539301)) (node (lf 11745435815) (lf 123709085573265) (lf 9445818464107210014896) (lf 86871619387416)) (node (lf 97318524493969) (lf 68725987057741) (lf 141304359002353) (lf 15033761888))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ea45cc2f10791 0x16d42f448bb842a 0x22fe1ca83ca917b 0x70e0e081c301ed) (w 0x23062e6858b0761 0x1bda461c58b0bd1 0x231e38e88c58e8a 0x1b42464c46f07a1)) (q (w 0x233635488cb8ea2 0x1ba4467c7450e85 0x121c469c5cd11a3 0x235e0f2824091ab) (w 0x1e246cc2a30bea 0x15142f3407983d6 0x23762cc85f291b7 0xef246fc3a10779))) (q (q (w 0x238e2ec88e18b32 0xeca472c5bf0bb1 0x1d443a748e7872a 0x17442f4874111d3) (w 0x1c72475c5b508a2 0x15942e688ed919e 0x87410d80e691df 0x23ce2fe88e491e3)) (q (w 0x23d64108823104a 0x207c411852d1031 0x20ec305882e91ef 0x23ee0a480cc91f3) (w 0x1cba47ec4a909a9 0x1b1247fc74f0ea2 0x1652480c6d10ea2 0x20ea394c6370e52)))) (q (q (q (w 0x241641e89038bfa 0x20c4483c52d11c9 0x242641d883d106e 0x1b9a485c5bf0bb9) (w 0x243e3a7890d8ea2 0x24041da49118916 0x245630285b09227 0x177248bc1490fa9)) (q (w 0x246630085bf04f2 0xf4a48dc6e70915 0x1bbc245491d88e6 0x248634e891f8c66) (w 0x20e2491c58f0791 0x1c8c36b4925920a 0xa9411f49278e0e 0x24ae30185ac9253))) (q (q (w 0x8ea496c58f0971 0x1d14363492f854a 0x20c2499c6e91263 0x24d63fa883909f6) (w 0x1214486c90d0da1 0x24e6374848c926f 0xf2249dc6c70c5e 0x1bc4377493d921a)) (q (w 0x248649082b88ddf 0x1b2249fc5b50bc9 0x250e32789418e6a 0xf4a4a2c0f1076e) (w 0x162c2f2494788c2 0x24442f449498792 0x25362df85da9297 0x5a40b888930359))))) (q (q (q (q (w 0x25463a88694929f 0x1d024a9c4e51105 0x18fc05a49558ea2 0x255e0a081128c7f) (w 0x25661f585150bbd 0x17824adc7510e35 0x189c321495d8a5a 0x190e463856a8c4f)) (q (w 0xc4433786e50d79 0x60411e495f833e 0xd341a8894892c3 0x25260b48236869b) (w 0x19c24b1c2850475 0xef2338c19f0c56 0x60411f4965873e 0x25a60a080c692cf))) (q (q (w 0xef24b5c5450bd5 0x5043ea496d885a 0x25c610a823292df 0x19f2322c62b0c89) (w 0x2164008467d8e8a 0x25ce29985e090b3 0x1bc43414975885e 0x1c8c36549778d9a)) (q (w 0x12e41da89798df6 0x25f613d823292f7 0x6b24bfc17f047d 0x25443a74981853a) (w 0x260e49d83b892a3 0xf524c2c6f10d99 0x53c41749878b42 0x53c0a087ca9313)))) (q (q (q (w 0x263639a87329317 0x31a4c7c9310e61 0x11841eb4991829e 0x26563a887009327) (w 0x8f24cbc5bb0bd1 0x108c24d49998b42 0x19be337819e9337 0x179c3a7c95b0e9d)) (q (w 0x26764c785a692b7 0x161a4cfc2070335 0x25f24d0c535040e 0x1cd43a3497d842a) (w 0x2696131882c9347 0x1dfa4d3c3eb0ba1 0x1cd436a49a9825a 0xf244d6c7551357))) (q (q (w 0x26c639a86ac935f 0x26d618689b38dd6 0x16fc2f949b78916 0x18c4356830c9373) (w 0x26f639686209377 0x14fc0df81c50335 0x9cc13c81ac8a7f 0x1ae24dfc23304e7)) (q (w 0x26f61888005137a 0x46408d814311e1 0x234c24148f18476 0x27062cd85fa91a7) (w 0x270e31787430ba1 0x12344e2c8d10ba1 0x272610a8234938f 0x1aaa4e5c43f0791)))))) (q (q (q (q (q (w 0xfa24e6c6c70e8a 0xae24e7c0e10836 0x9f40d649d184ae 0x111c4a549d384ea) (w 0x18ac314494b851e 0x18ae2c784b48c53 0x18bc36386f70762 0xa6c0e081ac8def)) (q (w 0x85445d82350466 0x275e465874093ab 0x6b236cc6f10db1 0xabc45e49d98436) (w 0x1d043aa84870ba2 0x1b5431b86310dce 0x16d41ca83c90da2 0x16d42e642af87f6))) (q (q (w 0xff405183b28dab 0x27762da85d093b7 0x12324efc3730915 0x24f424349e191a2) (w 0x278e1698830927b 0x12324f2c933090d 0x271424349e786e6 0x16140df857c938b)) (q (w 0x27a64868486837f 0x6fe2be81bf0a81 0x173a2a0c5c70359 0x1bc435845c78a3e) (w 0x27b61bc848a93d7 0x1e924f7c2d30761 0x25043a349f18132 0xb342e683b913e7)))) (q (q (q (w 0x27d626384c90a2a 0x27de2e8858b0765 0x18c431987470d9a 0x12319c67f0d06) (w 0xeca310c6230c42 0x272a311c6310d92 0x18c61ca83b31202 0x206233fc0df0229)) (q (w 0xcac2e646cd85a6 0x27ee01182e893f3 0x1d924fec2150461 0x18d434249ff86ea) (w 0x5d60ba89fc8c6b 0x67a342c9b30919 0x27cc1d9466d8cda 0x12d2501c5cd1403))) (q (q (w 0x1ae41884a058b12 0x9dc13881ac8d73 0x281e41a87a704e3 0x1d0c1d8858b0ba1) (w 0x1c82317c62f0d8e 0x1d0e37687218e46 0xc1a504c48d0ad6 0x13c42468a0b9366)) (q (w 0xc1a506c37305a6 0x226a507c2d309e2 0x22ba508c8990bfa 0x22c2509c5fd0c06) (w 0x285650988b70c12 0x171423680e107d1 0x17161fe898287d3 0xc1a50bc8c50d55))))) (q (q (q (q (w 0x7041194a1993d6 0x287630485aa9437 0x191c357c7230d5d 0x27c604e89f08c8f) (w 0x131a50fc3fd0f49 0x4bc3d34a218a72 0x16342f44a238276 0x187430d8004944b)) (q (w 0x18761fe84868c37 0x22ea157c43f055d 0x144c2a04a27850a 0x18dc36883cc8a83) (w 0x272a31bc3b30d8a 0x17d24f4c43f13d2 0xe544e54a298b7e 0x26fe10a89be9457))) (q (q (w 0x1922516c2a50bf5 0x243424546498e7a 0x202a518c3cf145f 0x168a519c7fd087e) (w 0x23a51ac3a3043a 0xe8c10e8a3781ba 0x28ee1b98a309473 0x21251ec7510d51)) (q (w 0x18242c24a3f80b2 0xff449d89da8b0b 0x51c0664a41872a 0x29161e987fc9487) (w 0x1732523c9e30761 0xe7c1e94a498a2e 0x147c13585ce9497 0x24364868482949b)))) (q (q (q (w 0x24f2527c9ab0791 0xa02528c441025a 0x7e415c425384a6 0x294e13687a68503) (w 0xa0a52ac74b1491 0x82451f41c18382 0x17943a78566947f 0x296616683c294af)) (q (w 0x16241f58a5b896a 0x297e1aa849c94bb 0xb4c2e989f30761 0x298e3a886f494c3) (w 0x2996228828f0bd1 0x102447389f30ba1 0x159a533c26d0146 0x16242f6495b92b6))) (q (q (w 0x163c26a45ed89aa 0x212535c3cd14d3 0x15142f24a6d80ea 0x29c620483b294df) (w 0x35606980d512bd 0x1d52539c74f0ad1 0x68c1544a758e6a 0x268c37c4a778342)) (q (w 0x12f453dc5cf14f3 0xe9422b83d094fb 0x2a061d383d494ff 0x2a0e169892d0769) (w 0x2a1645f89010765 0x17da378c6f10e11 0xddc3b24a8788ce 0x25564aa87009513))))))) (q (q (q (q (q (q (w 0x12a428b84d70b9e 0x1a9639f86a49517 0x1024500ca010ba1 0x137449383cc951b) (w 0x1ac637886b0951f 0x30e18686470185 0x8f2323c7450e05 0x285c18546f1807e)) (q (w 0x153c2a8895e9523 0x2a562c784da9527 0xc2a54bc02302ed 0x1cd438f4a99919a) (w 0x8ec0f081829537 0x135a54ec5a11332 0x15145454a9f82f6 0xbc431b4a8b8b6a))) (q (q (w 0x231c2b34637872a 0x2a8e2c484d49543 0x12d237cc7350df1 0x29d43824aa592f2) (w 0x1c1e391870694eb 0xed2323c6470d8d 0x352553c3950d9a 0x145c2e7406f80de)) (q (w 0xb4c28b8a7c9553 0x22dc22887d694fb 0x5ec11e4aab90fe 0x1bee39186fa955b) (w 0x8d4119824f0381 0x1ab654d86ac8383 0x169c2e889a30e65 0x1cba557c5b51347)))) (q (q (q (w 0x169c1e78ab19196 0x23fc2d34ab385e2 0x169c55883ca956b 0x37c12a4ab7872a) (w 0x2ae64d688be84ab 0xeca55acab51179 0x21aa4c7c5a7131e 0x114455a4abb8a8a)) (q (w 0x2afe178887a957b 0xf3425c8a630da1 0x1b4625482f105a6 0x8c2531cab10b4d) (w 0x167c11a4ab18b3e 0x2b0e1cf83be9583 0xf5a314c6290009 0xbc426e4ac588be))) (q (q (w 0x2b2603a8118958f 0x3ba565c24f0551 0x1b4c32783c9020e 0x1b1c36487450e6a) (w 0x1b1e14788ea8c9f 0x2362364c2a31301 0x78411e48d98b7e 0x17aa0f0c2151176)) (q (w 0x25462a282b912a2 0x15142b486ad0619 0x12a426b498186ee 0x22ec0f08aca959b) (w 0xe544ce8a709597 0x286e50d8234959f 0xf4a399ca9b0e65 0x1cc42d34a9b88be))))) (q (q (q (q (w 0x2b4e142823e95a3 0x2b5e2f58ad582f6 0x33256cc5450acd 0x10243634adb892a) (w 0x1a8434f4add84d2 0x1d6c56fc2b90d3f 0x2b8e14782b895c3 0xa8411f81e30231)) (q (w 0x2b961bb856a83c7 0x136a573c6c91175 0x2bae1788ae98952 0x8cc0f089d51595) (w 0xbc41854acb842a 0x15141788a8e95db 0x85446c827295df 0x1c0451e830a91b3))) (q (q (w 0x28f653a85ea8e03 0x2bc6178854509ba 0xef2382c7350e09 0x28c5384735883e) (w 0x2a161ca8a8494e3 0x293e3aa8451149d 0xa3c2da8ae114c9 0x1956350865495e7)) (q (w 0x299257ac2eb07a9 0x155c2a04af78b6a 0x24ba57cc5f90bee 0xa7c2fb4afb842a) (w 0x226214fc541035a 0xd8c03c4afd85a6 0x1576287855c80f3 0xbf22adc50f0ab5)))) (q (q (q (w 0xb2c25542fd858e 0xb9616282e48957 0xba2173c2c505cd 0x143429e42e9858a) (w 0x27ee16289fa8a7b 0x14a2295c5050a55 0x141429345298a0a 0x5f60ac817c8a4f)) (q (w 0xb720adc15b0425 0x55c0b24213857a 0xb76283855282cb 0x2baa0b3c15702cd) (w 0x143429f455389ce 0x2a2e2718a8a8a7f 0x29f21a6c44d0699 0x13ac5784a7d89e2))) (q (q (w 0x2bbe2758aee95d7 0x2752549c5071525 0x13ac4c049d583c2 0x189631280049303) (w 0x7a002c61f0009 0x19a40cf401f8c5a 0x67e335819e8c3f 0x9320adc67902b5)) (q (w 0x1a24126462d8d0e 0x936345824c8cd3 0xc42335c6b50621 0x1aec18846798d6e) (w 0x1a2635e83108d0f 0xd4a188c6bf0621 0x1cac2ca43538d82 0x194e3a886528b2b)))))) (q (q (q (q (q (w 0x7a1a9c75106a5 0x1d14316401f8e8a 0x16563a285948c5b 0x194231cc7230c71) (w 0x1a8412646518d42 0x187e39e861e849b 0x1b7a335c73d0cd5 0x1cfc386468b8e7e)) (q (w 0x1639f80048d43 0x19e20cfc73f033d 0x1cb432d46798e7e 0x198e39686628cb7) (w 0x1a1a353c72d0d4d 0x1b9432546878e2e 0x189637286248c97 0x1a42344c6e50d11))) (q (q (w 0x1a4c32f46918d26 0x1936349864c8cbf 0x18f2333c6930ccd 0x1a4c32b463d8d26) (w 0x1a4e42880108caf 0x4218cc3190021 0xb1400842c98592 0x1ad63f08010858b)) (q (w 0x4235bc84f0021 0xb1c00842bb8576 0xb2e1658010858f 0x4218ac3150021) (w 0x1fe4008431f863e 0x1af642580108d77 0x4235fc8410021 0x217c00846c19052)))) (q (q (q (w 0x1b9642a80108dbf 0x42386c8450021 0x204400847178f16 0x3e00783208023) (w 0xc82004c0090641 0x4b44a5400d801a 0x1c8e2768ab28643 0x132a368c4e70da1)) (q (w 0x2162265c5d30a2a 0x228c004800d001e 0x1cb60e082388e57 0x9b4538864f0c6d) (w 0x102417883950146 0x1164231800c8c9f 0x1cfe56b8acc8e7b 0x14f43a2c1c90bb9))) (q (q (w 0x5c410c82348ea3 0x1f86364823a8f17 0x2b923fcc2cd077d 0x257a408c1f90a2e) (w 0x12e428281b30656 0xbcc3104829896e 0x21061e583cf073a 0x226a422c545103d)) (q (w 0x5bc11a484b85a6 0x1e92427c21502df 0xb22428c26504d2 0x176242ac9990302) (w 0xdf424d47518ea2 0x2aa24a5c46310bf 0x231446785d314ba 0x297640885170e3a))))) (q (q (q (q (w 0x1c4084806f0219 0x1ccc2b5406f821a 0x2ace27a83770b4e 0x279a56bc2cd0781) (w 0xe5c4de4ae58276 0xdcc1874af18732 0x1a16342830e95ff 0x163c11b815f0971)) (q (w 0x2c0649888c50762 0x265a581c5bf0bed 0xdc418849978872 0x16641ea437186d6) (w 0x12344ac856a960b 0x2c1e21d848692b3 0x2c262a184350be5 0x170423583a5139d))) (q (q (w 0x8641d3808e939f 0x1c3c295421981ba 0x243c2434b0b8d12 0x2c361f68439132e) (w 0x121a587c3ed0761 0xa62588c3ed0872 0x2c1a0cec297033a 0x230c1d9429787da)) (q (w 0x1ba4373893111d2 0x11a43954299890e 0x12be2578728960f 0x1e9a589c5c30bb9) (w 0x177258ac7670286 0x1ab4187433d867a 0x12a42a284d48d5b 0x3400786c0962f)))) (q (q (q (w 0x3436f4b198012 0x17a236fc8ab0012 0x12dc3f342918522 0x12d20abc15702ba) (w 0x212442d8b1b8a2e 0x229258ec2bd0586 0x2c7e282850b0b9e 0x1732590c5b51551)) (q (w 0x16e42e84b238a16 0x179a12fc25f164b 0xec2593c1d303aa 0x14a2594c2c1057a) (w 0x2cae282866b0e16 0x17fc4dc4b2d8366 0x2cc61528b02965f 0x2c8a599c509096d))) (q (q (w 0xb6437b4b238a0a 0x96c5924b358a46 0x1f0c239883c966f 0x2cee01a84da9673) (w 0x2cf60ea81d11599 0x12d259dc0331675 0xcb45964b3f8952 0x142c28385e49683)) (q (w 0x20f42ff88369687 0xcb425a4b459076 0x2d262548b3a968f 0x2cca5a5c5150bb1) (w 0x28142e74b338a0a 0x2d3e01182c4969b 0xf5a5a8c9eb0e71 0x20d458c4b53886a)))))))) (q (q (q (q (q (q (q (w 0x2d560af84bc9633 0x1bda5abc5a107a5 0x2d4a5acc323064e 0x142425a4b5385d6) (w 0x16f42f34b5b8a0a 0x2d7e2aa89b896bb 0x25325b0c7070e6d 0x2d9613c8b638a6a)) (q (w 0x161a5b3c5ff1215 0x17fc5b24b698a2a 0x24006870c96d7 0xc3a5b6c879001e) (w 0x17da4d9c48b1366 0x16fc2ff8b650d92 0x26d64da848c96cb 0x1caa5b7c3970761))) (q (q (w 0x177a5b8c42f0836 0xb5c1854b738b86 0x2dde46e83d096eb 0x12d25bcc5c10e55) (w 0xe4c1d84a7994f2 0x2df62e185da96f7 0x6b413985350bb5 0x111c2da89c496ff)) (q (w 0x2e0e00482e69703 0x2e1622184390d11 0x1b7a1cbc397161d 0x2d6a36fc8ab001e) (w 0x11c458c4b0f918a 0x17f44a64b1988d6 0x2e1e28b856a96b7 0xe225c4c3eb090d)))) (q (q (q (w 0xbac1ec4b8b86aa 0x2c0412b862e971b 0xfec28b86f69603 0x2e462db85cc971f) (w 0x12aa5c9c9330771 0x24cc1d944ab8a22 0x156a5cbc487172b 0x2c0c4dc8b9983d2)) (q (w 0xcf619e8b5a9737 0x243e243890f0bc9 0x23920dfc555037d 0x20a5cec5330852) (w 0x80e1018b9f80ea 0xa9e2ab82a70be9 0x9ca5d0c2710465 0x1cc03e4ba383c2))) (q (q (w 0xb4429184b4974b 0x2ea6594883e974f 0x2eae1a3834309a9 0xb725d6c2eb060d) (w 0x57c11a4baf8e26 0xafc15e83069763 0x2ed6222848a9767 0x8e25dbc17b0331)) (q (w 0x11a41e84bb982fe 0x2ef60dc81649777 0x16242fd854309ad 0x233c4ca85d10b66) (w 0x2efe2d387310e5e 0x169a4d1c58b1345 0x121c5e0c6eb131a 0x2f1613285ce9787))))) (q (q (q (q (w 0x122a320c6410169 0x4d430e4bc786ea 0x2f2e2c588b89793 0x23ba5e6c17b047d) (w 0x295a477c5450b6a 0x17d252bc5450b6a 0x182c2d64bcf8ab6 0x2f4e4678aa897a3)) (q (w 0x18142d64bd58ea6 0x145c2da895a97af 0x2f661ca898e92b7 0x17625edc4e50b4d) (w 0x7144a64bdd8c1a 0x27f410a86010fc2 0x200c5d1897097bf 0x2f8e27685a697c3))) (q (q (w 0x2b2a5f2c0390d75 0x85411e4be79006 0x180446c8bde97d3 0xf0a5efc80317ce) (w 0x14b42ec4be7883e 0x201c12287f497d7 0x2f7c3f98bd117db 0x2fbe3ac85ea97bf)) (q (w 0x22ea5f8ca1b0fc1 0x2fd610a8bf38382 0x1fd45fbc2450fe6 0x201a5fccbdf029e) (w 0x236a5fccbf90b5a 0x7e415c869511d2 0x202c40285b5051e 0x201a5fdc6050c1e)))) (q (q (q (w 0x9a45fc8bfb17ee 0x1efc3d187630fea 0x4740a4814f02a6 0x20425efcbdf1012) (w 0x322356c3770d5a 0x23145684bdf97be 0x2606178898097ef 0xf5422e803b05f9)) (q (w 0x8745f24bf987a6 0xd541ac8b7697cb 0x2fee17889b696ef 0x1b9c5fec8cb0795) (w 0x300627085ae97ff 0xbc406580410616 0x47424386eb1362 0xefc1de83eb059a))) (q (q (w 0x300e0648bdf0ffe 0x301611e80390195 0x300c2d083a30d76 0x32c5f289289807) (w 0x110451987bf125e 0x28ce1e28bdf0ffe 0xb1c1ae83e1001d 0x32c1ea83d30076)) (q (w 0x25941cf83bf0672 0x2f964018c030ffa 0x10d45198a4b0ff9 0x10d45254a3397ca) (w 0x8601080ca97cb 0x174a601ca33077e 0x301e132851714f2 0x121a003c0071539)))))) (q (q (q (q (q (w 0xbc449e4bff97fe 0x300c0038a329813 0x2042bc8b8a800f 0xaa418b806b03be) (w 0x43c23c8a7702aa 0xf410d823f0be2 0xf4c37882fb007e 0x122a01ec39f07aa)) (q (w 0x110452241df9782 0x168411d42fb886a 0x1e0038bec9467 0x169a522c58b1389) (w 0xdcc0ef4bed89ea 0x13dc2d741df89ea 0x300e46588b889eb 0x2014605c6090b59))) (q (q (w 0x122c1fd83731012 0x9944fb4c0d890e 0xa3c4b549f787f6 0x20142fe880b181f) (w 0x27dc4048c0b0b5a 0x23a437488cf1262 0x27de0968c0d0dce 0x17f40fc8ae31015)) (q (w 0x201660585ad100a 0x26dc17782f51379 0x16dc19585af09c2 0xfec2e885d30c5e) (w 0x1d8c1ba88051012 0x32c3d1814d0082 0x8a404b80a50192 0x1a7c46789f70146)))) (q (q (q (w 0x1f6c60686f30dd2 0x1c3fd88010fee 0x1ffc0968245100e 0xf52402c7f517be) (w 0x1bc454e49bd9332 0xbec3fe85a107ae 0x1ffc40284350882 0xd7417e46f197be)) (q (w 0x2a744fbc3d3100b 0x43c0644a9d807e 0xf542d0823b021f 0xf4a54eca9d07ae) (w 0x2a744cc823f021e 0x1d8c1ba8a40821f 0x4740a081470f46 0x1efc08787fd0192))) (q (q (w 0x1fec5ef87ff0de2 0xbc45184007800e 0x202a087c3730882 0x2b9c12b83fb1702) (w 0x25f450d82331012 0x3240a087bf042a 0x2f7c3ff8803027a 0x1c3f987f50ff6)) (q (w 0x1e8e0a680c88de3 0xf52378c6f10ec6 0x3224fbc3a713ee 0x1345214a9d828e) (w 0x151c17784d49487 0xa3c223896a95c7 0x15a43a1848c981b 0x7844df8bf49823))))) (q (q (q (q (w 0x1bc400387f31006 0x1fcc4018ba28de3 0x130c54b49bf800e 0x16842ed83bf038a) (w 0x26fc11982370b36 0x130e00387f30de2 0x1fca2edcbc10919 0x2d3a4dfc00712e2)) (q (w 0x16841d18235180a 0x175454bc3bd0786 0x1fcc37884c3137e 0x13040bb44c3800e) (w 0x3d45fa40238046 0x16bc06480230786 0x85450d82350466 0x8c57386128047))) (q (q (w 0x2f7c40182151436 0x130c00387f30de2 0x22e458484d48047 0xbec3df40f585e2) (w 0x4b43fa4177923a 0x1efc0bb8bc305f7 0x3d43fe839f123a 0x26542e885b30b12)) (q (w 0x1cc439788cf1196 0x201c27689a30b4e 0x2bec3df40f58b5a 0x130c07a880882ef) (w 0x2f7c3ff86f10046 0xbec4e2402384ae 0x32207ac5b5088e 0x1d8c1ba848d023a)))) (q (q (q (w 0x1bbc07a87bf153a 0x202c2da85d10e96 0x130c40482570046 0x2a5a011cbdf0ffe) (w 0x1c3f986f107d6 0x1c01189be800f 0x8e56084c8800f 0x17ea07ac9e10ba5)) (q (w 0x14e42ef42fb80f2 0x130e10d823a8983 0xbea2eacbc10905 0x11042ea42fb8b36) (w 0x1bc654a88b88bab 0x8fc465899502f6 0x2ad42d382850e5e 0x120a3b1c2f109da))) (q (q (w 0x4d4520491d8dce 0xed411584b8937f 0x151436c8bee93c3 0x23144f04a419172) (w 0x110424549e19262 0x79411f4a95825a 0x2d3e4f086d2952f 0x16aa5efc72f0b4d)) (q (w 0x136a27bc60309ee 0x17442418589060a 0x233c31787070dce 0x22e436986d71196) (w 0x2fbe17883fb072a 0x1fca0f4c1e911ad 0x1c3c1824303c2 0x2fd61cf83d491af))))))) (q (q (q (q (q (q (w 0x200c46b8ba117e5 0x1e0c12187f3042a 0x70246bc5c9000e 0x2e8c11941c184e2) (w 0x235c5f088089743 0x1c3c182430fe6 0x1e0e0bd8552800f 0xc84373858b17f9)) (q (w 0xbc41e748d78916 0x28c406089b69747 0x2f365e6855297c3 0x18a25f9c1b91655) (w 0xc4442080ab015e 0xd341a948418d72 0x23a4465854b05da 0xd4e49384d4869b))) (q (q (w 0x159258dc4a91635 0xe7c1dd474f8e9e 0x1e00387f497fb 0x17e42fb81e90a81) (w 0xb4c4bd45418d92 0x232c4ca8a6a980b 0x12741b2856894d7 0x305653a85e69827)) (q (w 0x305e1698aa50769 0x1abc18580c10799 0xed436286cb1196 0x9dc0ba40c1872a) (w 0x30661ca8aee82eb 0xee2315c62b0769 0x138c25b4c1b85a6 0x23442e94c1d8952)))) (q (q (q (w 0x23461ff851d13ce 0x21242778bf71639 0x308602b80ce983f 0x2ca2611c12f0919) (w 0x10fc5e44c2587f6 0x30a60b88236984f 0xc2a52fc45d14bd 0x2415d4b5196a2)) (q (w 0x24c41d84c2b801e 0x30be2b085ea985b 0x30c61e9835d07a9 0x11e61ea835d08f1) (w 0x51c619c0590189 0x30de2fe8b02986b 0xce61de8339077d 0x135261cc12d090d))) (q (q (w 0x53c0644c3b8a86 0x30fe27d87f6987b 0x231e25a88c70ac9 0x2e662f98b990bed) (w 0x31064f587390b4d 0xf4a621c39f12d9 0xe8c1de4c458b32 0x30ae0068c2a988f)) (q (w 0x30aa5bec52d16f9 0x2d442d34c2b909a 0x17e25a8c2bd057e 0x2c5a624c35706b2) (w 0x99c2e34c4b8e0e 0x7e41bb85688b8f 0x313e1d283d2989b 0x183c628c4fd0b61))))) (q (q (q (q (w 0x1c244f58bb298a7 0x2eca62ac4eb09aa 0xdcc45c84eb119a 0x151462a4bb38582) (w 0x17aa62ac2c3057e 0x1940434c579222 0xd642bf4c59870e 0x10d41e94c5b8b0e)) (q (w 0x15fe2ac857e98bb 0x317e02880570575 0xfec630c99d0761 0x203c3c58c5e98c7) (w 0x8f262fc2450fee 0x317c4134c65843a 0x8d262fc8570196 0x203c10a87f702e2))) (q (q (w 0x215a633c827048a 0x332633cc670b5e 0x30fc633403d807a 0x2d4402080ca987f) (w 0x317e61f8c5e98cf 0x203c634c245104d 0x14b42ff85d898d7 0x25f46354c6d8b7e)) (q (w 0x30941fe885b0f52 0x17f42d64ba99752 0x2c744bc8c2498d7 0x312c36b4c2590b6) (w 0x3094635885d1396 0x138c42482c1057e 0xfac6034c259092 0x168410a83bb101e)))) (q (q (q (w 0x265426d817b047a 0x216c58e88270dea 0xb0c15e82bf18d6 0x2eca625c4e11092) (w 0x16bc625885d087e 0x309662f8c25107e 0x1f14494817b15d1 0x272c1e4885d0882)) (q (w 0x1cbc625c8cb132a 0x309442b84ef0b4e 0x317c42482c1057e 0xb0415f8c4a89df) (w 0x30962728bdf09ca 0x2d2e25a83eb1695 0x8ea625c2250b29 0x16d41428595041a))) (q (q (w 0x16b4304885b117a 0x272c36986d90eb2 0xafc495885d087e 0x309442b82c30582) (w 0x317c42484ef10a6 0x13bc561884289df 0x13944ce8ba89257 0x2d842d34ac3907e)) (q (w 0x30964f087309753 0x317c424892b1585 0x2b0e01f82fc9257 0x16841e983d506ba) (w 0x31c611f8c6f8476 0x16bc3fb818d0195 0x3152639c92b10ae 0x1fdc27e885306e6)))))) (q (q (q (q (q (w 0x16b42d785f110ba 0x31c4639899907a6 0x13bc421892b10ae 0x994565880e89df) (w 0x2c7437d87491552 0x217442988270b6a 0x16bc5eb860f09c2 0x317c424884d0b5a)) (q (w 0x13bc4238bd110b6 0x317c279884889df 0x215a495c4ef10ae 0xeea634c4ef18d2) (w 0x2ec425c4c71883e 0x212416182bd118a 0x31a4407821518be 0x24ac277885715a2))) (q (q (w 0xe401d89bc89df 0x2b460c087f69257 0xb0c15f817b09b5 0x11041e44bb189c2) (w 0x210a634c2c1057e 0x31a42f88c7387a6 0x2f5c15288470f8a 0x83439485b510ba)) (q (w 0x2ec44cc823f047a 0x2c7437a88cb132a 0x215c2d785ad09c2 0x172416182c1183e) (w 0x13f42d74b1d98be 0x91442b87f7183f 0x2b2a3fbcb1d10a6 0x203c10a8a1b15ce)))) (q (q (q (w 0x1fde42688270fee 0xce41ae84171855 0xe7c1e983d5077a 0xaea19cc7f710b6) (w 0x13bc010821d15a2 0x10d421f8c7295a3 0x1da40fc83791242 0x8fc1428a771486)) (q (w 0x1ea4131813515a2 0x8744b6880f0576 0x13bc01085a1042a 0x31ac42e8bd1108e) (w 0x216c6058853104e 0x1c1c5d847698fee 0xb0415f89cb0dae 0xce44214a438b5e))) (q (q (w 0x21745e888471486 0x215c3fb885b18d6 0x24ac01e433998ce 0xae46178a94807b) (w 0x1b6434f86e70eb2 0x210c4e586db1196 0xa843e28447007a 0xaec0d68263026a)) (q (w 0x8743b487a9101e 0x25b414282150436 0xce44cc823f047a 0x211c42e882710a6) (w 0x31ac2d68c0b0042 0x319c42b85af17a2 0x13bc160884d057e 0x215a01ec7f710b6))))) (q (q (q (q (w 0xf427085af09da 0x8461f82e8807b 0x2722010c03d09de 0x13bc01e8c5f13f6) (w 0x845ed88568577 0x203c6128c5f1092 0xb0c15e82c10576 0x8442b84f3107e)) (q (w 0x8601e8c5f1092 0x23a01ec46316bd 0x2722071c3a901c6 0xdf40df42bb82e2) (w 0x1afa0dfc6070626 0x21a40068009001e 0x5c410b82308587 0x276c09189e48463))) (q (q (w 0xf74188433987fa 0x7640be43a9865a 0xc1a277c4d509b6 0x14741b785cd0652) (w 0x1f162758ae28ed3 0x2dca3fbc13b1351 0x18a2423c1ad13a6 0x18ba424c097014a)) (q (w 0x3c38b462f87f6 0x1c5e3cb8009001a 0x6b2429c6c91451 0x17640e489a9849e) (w 0xe945dd49e58bba 0x27ee13585d0874b 0x290e1ba812b0915 0x7ae0f583630ab5)))) (q (q (q (w 0x14402b89f70d69 0x2b460ac8aea8d6b 0xf3a368c3950da1 0x2b8e1788553124e) (w 0x2bae20182691389 0x2c7610a87e91741 0x7025afc3731369 0x78445d8b1d042a)) (q (w 0x70610a82330fd2 0x5740ac82f109b5 0x5764b185e682b3 0x1fa62d388ff14dd) (w 0x135a4b1c2d30971 0x32258ec5a716c2 0x13840ac44918922 0x2dce2d0823496c3))) (q (q (w 0x2e8628a82570bbd 0x135a5d8c32b060d 0x10fc2f24a3d947a 0xfec4734bbb8b6a) (w 0x30961ba848c97b7 0x1faa615c0510189 0x13f43f381570a2e 0x1f720abc4e109f6)) (q (w 0x16ba3f3c1c1048a 0x55e46287db02ae 0x1fb43f3c7e70fbd 0x9143ef415782ae) (w 0x55c3818158985f 0x55e3f387ed1802 0x56619f81cb0a79 0x1c223f3c4270bb9))))))))) (q (q (q (q (q (q (q (q (w 0xdcc5b0848b0dde 0x10fc2d78ad10566 0x302c3f887eb0fbe 0x1fbc5e887e518d6) (w 0x7fc536415782ae 0x1fae1ab84a48fcb 0x9523f7c325081d 0x30bc3f642558436)) (q (w 0x55e0e087dd02ae 0x32a3f6c80507a9 0x90c3c087db0d6a 0x1f740ab87e30fbe) (w 0xb3425d41578382 0x1ad629a85e08383 0x1e223c0ca7514dd 0x181c4a540218042))) (q (q (w 0x1f6e2728ae88f13 0x2d223eec4e51599 0x14141d447df89ca 0x1f8e20b88de8753) (w 0x20423f8c4e3162d 0x2c4fb480589e2 0xcf62df833c8017 0x24220dfc31d037d)) (q (w 0x1414585431d968a 0x1ab627886ac9023 0x235a1a6c44d0699 0xc4c1c748d7887e) (w 0x17f419e438f8722 0xe462028b34867b 0x2902484c32516b1 0xda41a6494b887e)))) (q (q (q (w 0xfb41fc8310869b 0x2b4662583b494db 0x5662f0815901fd 0x1e9a574c6011371) (w 0x13f450e4b0b884e 0x2c5e3238552943b 0x27bc1da884914d9 0x2ac1e64b3582ae)) (q (w 0x3d25acc2f1073a 0x13525b0c3730a2e 0x30fe2548c2f85e2 0xf24183839315ad) (w 0x1ce44f5872f1196 0x312e2df85a295af 0x317e29a82790bc1 0x15141e6803309b9))) (q (q (w 0xd34188862905e6 0x55c4ca88cb0b1e 0x263e2c7898e98cf 0x1f5a015c02b02f9) (w 0x31a641188b715f6 0x31ce0288181032d 0x31d633c86e308a9 0xf3263bc85d1152)) (q (w 0x5040734c7985e2 0xec2073c1190236 0x233c498840513f2 0x186c31d80a68237) (w 0x110444049f982ae 0x10fc3ec4c7b888e 0x14a263dcc7b0f92 0x163c25c84b50372))))) (q (q (q (q (w 0x1fae3f5849e98fb 0x31fe0e881d90ad1 0x15942b481b31021 0x24464888a6e9023) (w 0x26a2640c2670ba1 0x3e407d81e7038e 0xf5a0e3c11512ae 0x29cc2f541e78076)) (q (w 0xcac28d895e92af 0x26a60ab84b9096e 0x29ce2dd84490bc9 0x55c224844d12bd) (w 0x32163008b309907 0x321e2458325090d 0x2a4a06ac15701a9 0x55c4144a9382ae))) (q (q (w 0x186e0ab861a9053 0x2bc2002c1570009 0x55c3144af182ae 0x18860ab86208c53) (w 0x19ba312c1570c49 0x55c037466f82ae 0x19c60ab867080df 0x187a336c1570cd9)) (q (w 0x55c0cf461f82ae 0x257e0ab895e833f 0x2122420c1571081 0x13ec2d7415782ae) (w 0x322645688951093 0xe7c43e8c0b10f5 0x13f42c24c8b877a 0x22cc60f88ae8b0b)))) (q (q (q (w 0x2bf2645c3eb1916 0x21bc45783b509ea 0x21ac16984ba991b 0x32342c485851912) (w 0x136c27c8bb68977 0xb4c17f8305112e 0x22b43bb83b500b2 0x322c25d886d0f36)) (q (w 0x257c0fa81b11172 0xd942b083471682 0x150c243848b190e 0x7b401085890a0e) (w 0x29b424444bb83aa 0x7dc2b0854b0ce2 0xae22b0c1d50a0e 0x261437786970976))) (q (q (w 0x19f446589950df6 0x4b433d86810d06 0x265c45e85eb1186 0xa3c22385e90b7a) (w 0x257c16884b48977 0x19f653682988b0b 0x21ec183839f15e9 0x22541ba88b905a2)) (q (w 0x232c4d88c0d03fa 0x321c55d86e70dd6 0x13ec2a7895f0cfa 0x19cc2d784e109fa) (w 0x7540d8819f0ce2 0x265c2f585071186 0x12ec11780210b7a 0x4b41228243000e)))))) (q (q (q (q (q (w 0xa3c22385e9144a 0x22540b08a928cfb 0x1a743778c8712a2 0x16bc27e84fb0572) (w 0x16f44cb85eb0cfa 0x1c25d822f0042 0x289409682450486 0x19f614784470bd2)) (q (w 0xdb425a832d0911 0x15440b0895f05a2 0x22b427c88970a9e 0x1a7446286ef12a2) (w 0x138428382b90d2e 0x1a0e2238a428d03 0x3c44368c430f71 0xcb4198887d076e))) (q (q (w 0x231446584b51172 0x1ba437386511262 0x2a4c16886830de6 0x22b40fe84f9112e) (w 0x16244cb88c3025a 0x138445e88b30042 0x754283819f0ce6 0x111c2f485bd0bd6)) (q (w 0x1a040d88c0d051e 0x16f42c489970bd6 0x1c25d822f0042 0x17a4122867d0486) (w 0xa3c0968447144a 0x22e44fb887c81e3 0x1ddc34186e71196 0x66c02b805910b2)))) (q (q (q (w 0x111c14788c303da 0x257a198c79b18e6 0x122403d832f036e 0x1544065804106ea) (w 0x8428384470a9e 0x8240cd407b8f36 0x1ec456877700b2 0x1a7431c86ef0a8a)) (q (w 0x3c419882b90d36 0x8bc0af867d0f36 0x91412180070976 0x265c2f58a25025a) (w 0xa3c22385e90b7a 0x164521877680f7 0x6de34386e081e3 0x424085802f0c51))) (q (q (w 0x24e04f80ed0126 0x36c084802f0215 0x1fbc04b8157065f 0x19ac32686dd0126) (w 0x122c64383470622 0x1a543298507090e 0x42a198c69d0dde 0x192c31280db00da)) (q (w 0x1ddc32a81f50cde 0x32c07880590de6 0x4b40518097014a 0xbc45c80b680db) (w 0x34431381090216 0xe8c0fa808f0cde 0x1ddc32a8089043a 0x14402c86f310b2))))) (q (q (q (q (w 0x141c09680f100ae 0x21b406581d50f36 0xcc415c81d500da 0x4b44d582450f36) (w 0x22f42f585071186 0x8403d85bd132e 0xa3c22385e90486 0x1e6c07880ca805f)) (q (w 0x90c01786eb048a 0x19ba017c007088e 0x19940be406d8c4a 0x22c59d80b78c4a) (w 0x23401880b681e3 0x133c0788109021a 0xe7c23c8a4a8063 0x22c0468108816f))) (q (q (w 0x4261a8810a811b 0x100407680930622 0x36c08440938a0e 0x103c36e86490cd6) (w 0x105c05b40db8a0e 0x136a076c87b12ca 0x26140188b3505ea 0x1bd437e8655132a)) (q (w 0x225441482d30dfe 0x138427e84fb0a9e 0x2940ea8507088e 0x842c488c30b5e) (w 0x17ac4cb85e90b7a 0x4261478447025a 0x1954325832f0c49 0x15840fb86f30cde)))) (q (q (q (w 0x28c04b80a50212 0x16f44cb8507025a 0x17ac0ea80210bd2 0x2afa084c447051e) (w 0xf144e585af09fa 0x321c04980da821b 0x1954373808d090e 0x22ba046c6db1196)) (q (w 0x16bc27e886b01da 0x424606808d021a 0x8400383310572 0x11f408085e30486) (w 0x22f42f588c3025a 0x111c2f485bd132e 0x8ac017807b051e 0x105c1de402f80f6))) (q (q (w 0xe7c2d68615016e 0x1ee27e887b10d6 0xfec1698b2d0969 0x57c0e0408d852e) (w 0xe6c0c983bb165a 0x154c45c817b0726 0x225425481ed00f6 0x16b430a85c909f6)) (q (w 0x23427e847d10d6 0x1dd444a80590952 0x290c1f5836706e6 0x178c243848b190e) (w 0x1d4c46284470202 0x1bbc3aa87051356 0x90c01082b90eb2 0x1c27d84fd09c2))))))) (q (q (q (q (q (q (w 0xa3c017875b0d3e 0x277c3cc407b825a 0x1bbc22384fd00f6 0xbc00382430eb2) (w 0x83c117407b825a 0x1ee03d85ae811b 0x1dd2049c3750ef1 0x20205bc37506e6)) (q (w 0x211c2c0806b06c6 0x173a035c3130a5a 0x22cc30985b516d2 0x1ac0bc40818bc6) (w 0x12e417f84da80d7 0x1d4c46284e70952 0x160206dc7550e0a 0x5cc296806b0aba))) (q (q (w 0x20406d889702da 0x6640af817b02fe 0x1ddc45680590336 0xfac1b28a4306e6) (w 0x178c10f84870916 0x1d4c467844708fa 0xae40f687590dde 0x1ec3cd88a3000e)) (q (w 0x1d6c34f8243048a 0x1ae096828f005e 0x20627c83731159 0x19cc018808d033d) (w 0xb5c17f81fd09aa 0x2cf425b84b90366 0xdcc1ba84a901b6 0x1d6c31a8655088e)))) (q (q (q (w 0x1d543828753118a 0x20444b84e11142 0x16e406b862c8063 0x12d4350819f0a52) (w 0xbfc33986750c42 0x2cf426d81fd05ea 0x1640c984a902f6 0xdcc1ba836d0eee)) (q (w 0x57c11081b102c6 0x231404088970062 0x7b43aa87050ea6 0x1ac24584e11142) (w 0x1c010807b0f36 0x1bbc15c82450486 0xbc3ad87590d3e 0xbe0968447051e))) (q (q (w 0x211c2cd817f0479 0x5fc0d640318bbe 0x1ae2cd85c3047a 0x12a42a284e31479) (w 0x206312865c80f7 0x5f2046c14d1865 0x1dda06bc66d0cc6 0x36e3dc879b011a)) (q (w 0x15a2076c37312ad 0x10fc14c410986e6 0xb4c4f08702821b 0x21620b9c4a9187e) (w 0x30120d8cc211856 0x18a418841c18952 0xd9c176830683fb 0xcc61d383d2865f))))) (q (q (q (q (w 0x12d21a8c59b0bb1 0x79c06343b79522 0x113417683c8818f 0x11e6002863e83cf) (w 0x12260d081a704fd 0x1ae225dc08b13f1 0x2762267c43d086e 0x8fc11d856182fe)) (q (w 0x8fc2b087e08c4f 0x18e636485fa8ac3 0x30e231fc2cf03f9 0x2b41e5464987f6) (w 0x3343cb43cb88a2 0x194e1bc85da8c97 0x256a339c5b511b5 0x147c4af46758a8a))) (q (q (w 0x1a0617883068cfb 0x1444289839f0b45 0x144c2ec4683842a 0xb4c449469b8a1a) (w 0x144c1c985a28d3b 0xa943e846a18a22 0x144c21a84410bf6 0x91440e46db8a1e)) (q (w 0x224c4a784c68dbb 0x144428681ab0352 0x1bfe4cc83d28a23 0x2072414c2451069) (w 0x256e414895797d2 0x6d60da81bb096d 0x19c24abc24512ad 0x29b44cbc25904c2)))) (q (q (q (w 0x230e46188b893b3 0x19d24efc8cb11d2 0x16bc451467589c6 0x1bc24fbc95b13c3) (w 0x4ec32546f185e2 0x644325c835023a 0x229a548c9f71006 0x2d6c2b58b2d8a2e)) (q (w 0x248437682570e42 0x10d41b98a910916 0x17d42f9889f050a 0x228c27d84fd1126) (w 0x143c289880312b6 0x138441a81ed0a1a 0x2cb44494a9193ee 0x228a596c4fb0bfa))) (q (q (w 0x2cd641a895792ae 0xfec4628a5b10d1 0x2824254871d07d6 0x2cb444988a70ad6) (w 0xdcc59a84fb0bfa 0x82c44f84e103da 0x6944fb8a910af6 0x82c0c8864b0352)) (q (w 0x2a442bd81a50352 0x272440e419193ee 0x63c41a82450c97 0x18142bd88a30416) (w 0x221c4fb81a9034a 0xa94543418f8322 0x256c2d688a28323 0xe544f7418f831e)))))) (q (q (q (q (q (w 0x1a6c1f5841f10d2 0x221c28b88a70c16 0x24c438d81090ace 0x7b46178703132a) (w 0x13ec44984a909c2 0x200c27e889f0a8a 0x82e0c788ab13ee 0xbac34dc99907b1)) (q (w 0x1c6c21a89950fe2 0x2f44443810901da 0x21e45698675114e 0x224c44f85450416) (w 0x7b440184fb09fa 0x63c45589f709c2 0xf520c7c83512ae 0x2654378403f807e))) (q (q (w 0x92441a420b9196 0x200c28886dc92af 0x257a288c4e109ca 0x133c241495b8a92) (w 0x9140c2864a93ef 0x27840c78835000e 0x616401818f0316 0x1b9c2c48995185d)) (q (w 0xdcc275848b1222 0x31e20c5c43f0a8a 0x2e3c374418f9196 0x1894332464b95ca) (w 0x19ca52dc4ef13c3 0x163c6174a87850a 0x1d544d587051172 0x2442548c43f1776)))) (q (q (q (w 0x179a572c447024e 0x2cd62a285b517aa 0x236a5a0c43f0905 0x1d5c5548567055a) (w 0x265438388cf0e36 0x16d42a285170e06 0x4ec36d8be0855b 0x300a5b4c2f106e6)) (q (w 0x120c46986e70b16 0x1ed40a18772976f 0x282413481f90192 0x1643b94bd581ea) (w 0x47409e8be1819e 0x20d25eacbd5180b 0x2f543e84c05980a 0x2ede1b98bb70882))) (q (q (w 0x285e25a8a17060d 0x2edc5eac3eb0785 0x285c16682d310d2 0x13841788b690f2e) (w 0xdcc2548803106a 0x257a5b4c893113e 0x234c59b8bb78b6e 0x15240fb83bb07d6)) (q (w 0x15942b582cd0a8e 0x233c3908ba7096a 0x122c37486ed118a 0x140c1cf8a4b086a) (w 0x12a42d784e1109a 0x192a469c13b06e6 0x234c43482d307f6 0x12d2325c5af09c2))))) (q (q (q (q (w 0x122c37488c50ff2 0x13841cf8a4b086a 0x234e44384a90b5e 0xb4c1fd8b8f1271) (w 0x16bc27088d310d2 0x30144438373114e 0x2da443c864b0f2e 0x31ac5968887114e)) (q (w 0x13ec44988350c0a 0x200c2d684fd113e 0x2f843cb464b8b5e 0x234e08e813b027a) (w 0x1b9c4ca88e90e7d 0x1ac4507473f8916 0x21a41eb82eb0fe2 0x138439f84351496))) (q (q (w 0xdcc2a284fb1126 0x20d4469818b10f2 0x192c455860b110e 0x200c27e889f0b5a) (w 0xbfc2b2418b8b5e 0x1d5c4628721096a 0x5ec56986730ea6 0x145c15687f1159a)) (q (w 0x22ac2a2818b114e 0x224c44f84a90c96 0x138440184fb09fa 0x27ba0c5c8350b5e) (w 0x1ac62e6864b93e6 0x30ba39fc9af14dd 0x1cfc3aa858f0e0a 0x234e178854514de)))) (q (q (q (w 0x27449cc2d30769 0x1d8e21f8762935f 0x2cb625c8bbd0969 0x2da6221854f0bc9) (w 0x123230fc61f0e15 0x2f861b682d1168e 0x1e5c0c589571145 0x255e1448b5c8f2f)) (q (w 0x18a2602c39d0c41 0x2eda606c0ab015e 0x9742e74bb78b72 0x16d45374c898b72) (w 0x15a40d985649917 0x144c30085f2991b 0x83c3164c8f8a1e 0x10fc36d88aa8c5b))) (q (q (w 0x32461fc848c8db7 0x324e14682890cdd 0x46a64acaa311b5 0x3243cb411b872a) (w 0x52415488ba992f 0x1e5c0d581a9192e 0x5ec26e41a98bc6 0x326e2a28c99847e)) (q (w 0x6a440ec8291039 0x6a6443818b1146 0x17643cb8491191d 0x124630085130a1a) (w 0x32c1418187046d 0x325c11e814f0922 0x8543cb81ab034a 0x6a44558887000e)))))))) (q (q (q (q (q (q (q (w 0x6960c588a3103a 0x29bc0d4c58909ad 0x5ec37841ab8a8a 0xa0e4ca88cb047e) (w 0xa0e14182851185 0x12462d38c030e5d 0x62c45182150d42 0x20d436e81a50db6)) (q (w 0x135a289c18b1146 0x1a4a350c1d703b6 0x1dcc01c80530432 0x4f406287d10f6a) (w 0x1e5c08e812d026a 0x25f44534039834a 0x18741fd87b500a7 0x169c39c86ef090e))) (q (q (w 0x854434823d0072 0x62c45181a50d06 0x228c36e851310f2 0xc3a01cc8350316) (w 0x1a4c1ba878b0d3a 0x15c02c80510ee6 0x8660d287970082 0x1a0e0c585a71145)) (q (w 0x14a349c2d31259 0x1dcc1ba848d07f6 0x864062811d029a 0x1a0c39c89eb0dde) (w 0x1b740d288030f2e 0x14e0c588a3106a 0x19ac580870b18f9 0x224c21d82d313de)))) (q (q (q (w 0x160461a84f90fa2 0xdcc1ba889f0ee6 0x12341b2834506da 0x1ce449888c50dde) (w 0x140c28786830e62 0x1e5c0c2884d0a1a 0x20d409a88030072 0x69402987b507fa)) (q (w 0x62c45188350dba 0x14c525886880a7 0xe421a851310f2 0x20d40c588a30a22) (w 0xd3c1a285688073 0x6162338c8480a7 0x18a40c5c2f90799 0x2d1c1d841a5981a))) (q (q (w 0x1b84206421985b2 0x92c0ad440d8d0e 0x177c2d985e482b7 0x140e2dc85ce8877) (w 0x15aa286c5651139 0x24bc412450f83f2 0x61441245118f82 0x6163e08823102e)) (q (w 0x11342da811b0621 0x4ec2ed45138892 0x1a7601c8ae68d07 0x140a36dcc3d0f4d) (w 0xbb40fe450384b6 0x25f43de42ed85aa 0x1b8657d87d28dbb 0x1bc60d58ad512d5))))) (q (q (q (q (w 0x2841fa840703f9 0x5240a9876083fb 0xd0c1a5856487eb 0x1dce16783108e17) (w 0x1e5e28286d51149 0x1a22148c5bd0521 0x28942f2815b0696 0x214a0adcb430b1a)) (q (w 0xe436447b58072 0x10141f986b88d93 0x200e585882e8fa3 0xa1e143828b0cd9) (w 0x2272145c7730761 0x31b440f466d98da 0x1dce41288191046 0xbb616782f305d9))) (q (q (w 0xc441e680b302ad 0x25c1ca82cf05da 0x1e8240ec44f0896 0x183441748298292) (w 0x213605983cc906b 0x214e41e8601105d 0x22a2434cb310f85 0x207a43cc89d16ca)) (q (w 0x1152443c8170c1a 0x19e437182f3109a 0x22dc10a8bf088ab 0x21e2371c0391046) (w 0x165c262484d8072 0x224e0a480c890f3 0x17ca0fec09503f9 0xe40d6489f8b66)))) (q (q (q (w 0x228e01c89d4835b 0x9c2453c03913a5 0xe413942718072 0xa7e01c829e84e7) (w 0x2362455c0391595 0xe43f048c38072 0x2601c80088fc3 0x3a006c0390019)) (q (w 0xe439e400f8072 0x236601c8b648e7b 0x2e0a496c03916fd 0xe42a049d38072) (w 0x275601c89e48a83 0x71a423c039108d 0xe431341c78072 0xc601c80308c4f))) (q (q (w 0x158231cc0390c71 0xe403545618072 0xc44191848c8073 0x844fc8629026a) (w 0x2c8c452406b803a 0x84045847893cb 0x31e404580a688f3 0x7401083110c7a)) (q (w 0x1e1c36d882e93f3 0x2b2e0048010944b 0x2b563d08afb0f79 0x2cdc640811b12bd) (w 0x2cc25d4ae7919e 0x172c25744bb8042 0x172e0f48638895f 0x9ca580c9c9102d)))))) (q (q (q (q (q (w 0x286c119863903d2 0x2c2e44782150b7e 0x2464591c6c90bed 0x188248cc6010b7e) (w 0xf34050809505f2 0xe4446583b30d72 0xe54398872f1262 0x203412387868723)) (q (w 0xe544ce89ee968f 0x24064808c7896cb 0x8ac5bfc4a90971 0x5c427c80229707) (w 0x3c0068aca8047 0x5b429884c697e3 0xb340114c7d89f2 0x11043eb87cd18c6))) (q (q (w 0x14c42664023872a 0x132a642c4f902da 0x5c46148ac104ae 0x2d1c15d87f48997) (w 0x1582560cb651062 0x1f0c3fa8c8f854a 0x24bc2cd85f6992f 0x321430c8c9d854a)) (q (w 0x318c3e182cd192e 0x16941ca847d0882 0x20c441d87f5086a 0x2be63648af898c7) (w 0x24bc61a82fb0231 0x1f0c17dcc2b054a 0x209c21a881d192f 0x1e9c4c4872f1196)))) (q (q (q (w 0xb34265880d0146 0x233c1ca89310762 0x20ec41885a70e62 0x2d9441e8c630fea) (w 0x1e9a265cbd91582 0x1e1c04c898992fa 0x2b062658bd9168e 0xa7a5a2c6531689)) (q (w 0xa7e2df8b6b054e 0x2d1414f8653106d 0x172408e81470ece 0xbea14fc0c9107a) (w 0x28c3d382a78282 0x20f43fa829f101a 0x10d422087c317b2 0x25c214fcac10996))) (q (q (w 0x9f45914ac19186 0x28c3d388031216 0x16fc21a8ac1101a 0xd642b7855a9007) (w 0x2f622b7c4a10bc2 0x132c429883d1006 0x2743e0429f853e 0x2440d244cb8efe)) (q (w 0x1e4a401c3950f0a 0x24c43418b2393de 0x1a725a2c5a70e62 0x327e11b8c6382d2) (w 0xc8c18882451005 0x32142b04ca1803a 0x132c1528ca1168a 0x232c21b843d0882))))) (q (q (q (q (w 0xec41668b290e5e 0xe542d387311262 0x1694003861917b2 0x9243bf4b4588fa) (w 0x11045a288bb054a 0x328659d84ee968b 0x2bec3df89ef0045 0x169c39889310882)) (q (w 0x11f42d28619072a 0x21440bd8bbe8047 0xbec15281411252 0x9143dfc8230f82) (w 0x1c2208435177f 0x329613285d29947 0xa7c5a280231945 0xaec4f787cc8047))) (q (q (w 0x11041ca800715f6 0x2d162d387311262 0x200c3ce82650ba1 0x1a0c3ce48038492) (w 0x200c18883230236 0x132c15285f70b66 0x2ca439788cb119e 0x1cc449883b1003a)) (q (w 0x2efc5ec83950b4e 0x110421a8b45000e 0x8c14f8437087a 0xe443ef806a8047) (w 0x3240a087bd012a 0x1e7c63d82bb1136 0x87c63480231016 0x26545ec8441078a)))) (q (q (q (w 0xec439c86ef0e5e 0x1cc44988b29072a 0x10f421b82490b4e 0x914412406b853e) (w 0xa7c03580230723 0x1ae15d8b228047 0x1c0358249053d 0xe542d387311262)) (q (w 0x188404a89f880d7 0x113c341c6b908aa 0x2d9444d8afb0f9a 0x232c01180070576) (w 0xec400e8b290e5e 0xe542d387311262 0x1ac05d821f17b2 0x1cc449883b1059e))) (q (q (w 0x8ca035c3950b4e 0x1ac1ef85d104ae 0x169c39888cf042a 0x1e4404e881680d7) (w 0x200e122878487bf 0x1ac14f89f98492 0x2d1612487849647 0xb3c00e83950d05)) (q (w 0x1efc341c44f0896 0x2ec5948435104a 0xe5449883b100d6 0x169c398872f1196) (w 0x1c14f802317b2 0x1ae14f82451646 0xe542568afd18c1 0xaec44c47bf80d6))))))) (q (q (q (q (q (q (w 0x1efe03588090f7e 0x53c17d881d0fad 0x274051879d0f76 0x24c446583b30762) (w 0x169c41187310e5e 0x216c45b888d0f7e 0xe54011806b1012 0x155c1394023886a)) (q (w 0x5de0bb880a80d7 0x8fa2e5c5bf0b95 0x172c63d87bf8542 0x286c139817702fe) (w 0x10d41e284410466 0x18045604177842a 0x212c1d8481d9616 0x20741ca82bb133a))) (q (q (w 0x8c21a8177000e 0x1e6404e881e82ef 0x1df40518784903b 0x2743c949f193e2) (w 0x13e42624ac19032 0x262c41487ae898b 0x176c1bc875c9053 0x4624c5c11d0286)) (q (w 0x20744c58b0b83d6 0x2cc415285ff0bf6 0x16fc21a89f10996 0x3272265cbd90882) (w 0x9143e0881f0bfe 0x1d9240ec441086a 0xbec0a3811d0ca6 0x1d7a329c7f30f82)))) (q (q (q (w 0x1d824c5c141028e 0x1d864c587a1029a 0x132c40e82450ca5 0x132e21a84410492) (w 0x842e486830309 0x5dc26589f90176 0x1cbc4658bd90046 0x169c39889310762)) (q (w 0xa7c1228395053e 0x8e14f81770722 0xff456a897d18d1 0x5de011844107f6) (w 0x5dc3ff8c631601 0x616364856082ef 0x9c414fc6c91771 0x9de10a8c9f04ee))) (q (q (w 0x2fa40bd82f10fb5 0x1cbc4ca82bb0f62 0x102400382770b4e 0x246437142778046) (w 0x8c1f5817704ee 0x1d403e4177886a 0x1d940a18b0a84ef 0x207c2a1856903f2)) (q (w 0x1cdc2ff85fb0e42 0x1e9459882a50b7e 0x1f04411880d0b4e 0x11041fd83fd08fe) (w 0x132e0bb8023086a 0x1e142b0c2491019 0xc3a341c1770ca7 0x31402080591512))))) (q (q (q (q (w 0xd9434046e38fe6 0x207c30384a10fff 0x2c463c46e38dc6 0xb5422a8629103b) (w 0xfac21a83950dc6 0x27ac39788cb029e 0x1e9434185a70e72 0x31d418888170812)) (q (w 0x8c265840507ba 0x1f0222ac177101e 0x53c17d8455089e 0x10d420487a50d06) (w 0x132c40b87f30046 0x229c2b742fb82ee 0x16fc2fb82a315d2 0xa8c4ea44558c02))) (q (q (w 0x1804341c5f70adf 0xbec41186e38b7e 0x10d40bb84cb102e 0x20ba0bbc02307d6) (w 0x81c0d642fb848a 0x9143c344cb8402 0x2a260bb8919848e 0x1fd256ac1410f85)) (q (w 0x6b23facad5192e 0x3fc07d806301be 0x1fd43d34b01914e 0x4640f585fa8feb) (w 0xff412287f49617 0x10d454484410046 0xc6c0734b2382ee 0x2ca60f580e78ab6)))) (q (q (q (w 0x2c8e59182fb02ed 0x1e9a5b2c1450f85 0x10c1bd4bbf829e 0x1cbc183830b17da) (w 0xf3436b88cb0d5e 0xebc0ab80b305e6 0x2ec010847d072a 0xb543104043880a)) (q (w 0xbc41e680b10166 0x1cbc49888cb076a 0x2ec01083950e62 0x1b0c3fa80430b4e) (w 0x101435c83110cd6 0x840bb802307ba 0x10d43fa844f0176 0x1e9a021cb231512))) (q (q (w 0x2efc021883b08aa 0x2c8c01183eb086a 0x2cc0c540439512 0x5dc12280428317) (w 0x10d4371883a8087 0x8c021840907d6 0x10e0bb82451646 0x5de150829b0359)) (q (w 0x5ec44d823f02ea 0x113c3ec84dd11fa 0x13ba0bac349069e 0x62c178829b8952) (w 0x1f4433182bb1136 0x232c4ca817518ee 0xe5441285a70e5e 0x101442e880b07ba)))))) (q (q (q (q (q (w 0x8c20487bd07f6 0x207431041758086 0xe540c5885d05aa 0x5d4122883c86f7) (w 0x1b741c841758086 0x5d445b883d07fa 0x7f2277c0230086 0x62e42e83950316)) (q (w 0x1cc4498837b0769 0x31d40c585a7072a 0x13bc42e83dd0d72 0x22dc01186dd080e) (w 0x9ca011c04302ea 0x5ec614823f0542 0x2ea447e84dd1136 0xd241a7844f0fb2))) (q (q (w 0x298c011418b9016 0x10c0ba88b70316 0x8e021883d0722 0x11e2021c0ad156d) (w 0xd8423b4175814a 0x23920c5cb031452 0x25221a4c5ff0a6a 0x2f3a1a7c69d04f2)) (q (w 0x24bc64e859b08ea 0x4f44f6437b854a 0x205c15d888288ef 0x24c415d8a4688f3) (w 0x13be1ca85a70e62 0x1e42361c0dd038d 0xe5424846dd8492 0x14406e80108923)))) (q (q (q (w 0x71e06281c700ae 0x1ca2011c0230921 0xff43de44b18962 0x30341a183108feb) (w 0x26c2458b11190e 0x2f615f843f017a 0x1bbc21f8ab70f0e 0x1cbc46589cb0e72)) (q (w 0x202e1ca80230b4e 0x1e1a40ec9891075 0x10fc0f382d51082 0x1cbc46589cb057e) (w 0xecc1f683b50652 0x1cc449883951016 0x144a0f3c0230b4e 0x26c0d242bf981a))) (q (q (w 0x209c3c385130122 0x1cbc4658731072a 0x6b2405c0230b4e 0x3ec0b480df03c2) (w 0x8440d24841846e 0x73c25785251906 0x210412b8a070b9e 0xe5415d883105b6)) (q (w 0xfac15e88cb0b6a 0x2d943d384510f86 0x144c41787870f4e 0xed41d98acf057a) (w 0x79c00383951016 0x46c467893108a2 0x169c39785b50e62 0x1efa0d2c80d0046))))) (q (q (q (q (w 0x25c413981e782fe 0x9cc0bb897e8423 0x1efe10887c2895f 0x8c22880071076) (w 0x2ad20d2c80d034a 0x1344394480b944e 0x23a42f2824b09a3 0x56c268424b8b6a)) (q (w 0x1a3c0ed82950162 0x17941a582bd0d12 0xe5446583c911d2 0x232c1da83c90496) (w 0x1cbc20283f31262 0x169c5ec8ab70e62 0x8c1ca85b5156a 0x264405881c82b7))) (q (q (w 0x84402187c28497 0x1e1c125815b1076 0x20340d280070046 0x7f4314828a8087) (w 0x13bc2048a2482b7 0x696011843f0176 0x256050809502b5 0x20ec01184510f7d)) (q (w 0x20340218007034a 0xb5431f40438922 0x9c40bb8bb882b7 0x25c450d84ae834b) (w 0x10fc36e80428497 0x6c5de428b8046 0x1e4c25484b9096a 0xe540c7872e895f)))) (q (q (q (w 0x92c3ce44d18b4e 0x924125c77f042a 0xb4c32f84ae89df 0x231401087930a26) (w 0x12be01185a70e62 0x2fc04d8b51057d 0x8c2d38731095e 0x12be00384d10576)) (q (w 0xa6e3c987df0535 0x3ec11b80df129d 0x1f340a281e304e2 0xafc16d82bb0f62) (w 0xaf428986670536 0x2f641da8acf07d6 0x1cc44988395095e 0x10d42d3872f132a))) (q (q (w 0xf1c145802308a2 0x13bc00384d10576 0x8c22880070086 0xa6e2a685e68517) (w 0x1b541698c930a4e 0x233c1d78c8115ce 0x46c344870f11d2 0x405342bf8b6a)) (q (w 0x10240c7808b016a 0x1cbc1ca82bf0762 0x113422484511262 0x8428986450c7a) (w 0x169c398828b0176 0x322045c0230086 0x10fc0458acf1052 0x22e145802308a2))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1769950938648330244),(3,168),(4,119860593524869),(5,1761427),(6,119860593524871),(7,119860593524883),(8,810728206269186100),(15,126033025614159698469126149),(16,548888),(17,4649124500410815144021),(21,161631296610313),(23,4685909879624235917343),(24,76473265944723369867157661),(28,139105066647721),(30,9445881522748665897167),(31,118211594215559),(33,36573917221508354666922036),(41,13577312602189103489072),(53,9408979020804787773621),(54,262463237744553761983627837444),(55,3189150858733424164177580376726053472253952017),(60,131401304367238),(61,4685981957011764920358),(64,1319590975911280644),(69,3671425659844690913315930111647796),(70,92919269892241),(73,1134986279256858705),(74,56494339979131811446129343967487238150),(91,131951059804241),(94,58488607943028570159653938817478615061),(96,31435281426293639801413652),(97,257515709270439689015296950280),(99,999917325514907783),(106,2150128559605231334346751075393563),(107,3910970977696532979718),(109,9150346234869540126736),(113,120408469905555),(115,39881687919145557218458581319036321934),(118,314470926191642827008533577776),(120,7261360159256587128833464298807300),(122,37782916796576829731733536),(132,13577312605488242499632),(134,314466089824205014045408100372),(135,4169401057653117149206),(141,15385147574503235821645),(171,15089819494550180372486),(172,633901773527669423098173849757),(173,262470492295739758674184388614),(174,1720472922714226798),(178,1315079681447600132),(179,1315106069726666756),(183,99517749076101),(185,33249297417081030716309557),(186,25691629156803867679301638),(187,12819202207),(190,161631296610310),(194,17114169513),(197,633902378470176560832933511326),(199,227054990278678),(200,1153061709118447775),(206,1432213955031851038),(207,1769972931565568044),(210,57128423499881214377189533),(212,1612356293946572838),(213,115465624213973144286511142),(214,12483674284),(216,9150346256868162289784),(218,13134550210374361653293),(219,12876304794493026664514),(223,77078319244940828349309135),(224,3837377677628698558484),(225,779213455983091866),(227,4503239680035854004255834181410868),(239,544997683829129248),(240,1482927),(241,122057536045215),(243,11745435807),(244,16040476847),(245,16108085391),(254,262471398990104467994314973190),(257,72845455265533977341075596),(261,1860043827017605158),(264,139100369002655),(265,11953940565911115702276),(268,881516070503235683983752314957),(280,1031427681311695017),(293,6678482546591088754712),(294,130870721258093759498174490),(297,1135011022027194523),(298,9224227824150619873437),(303,1711436584052023325),(312,103915996954781),(313,139100905971886),(315,53199193144132843315757192),(320,96718234826099057001496593),(321,124835685727983674915012695),(323,14610298723676822274079),(325,3671492508606812323850774664355892),(328,1720444882952609823),(331,12986944727088862855199),(332,314466089898014508338383159316),(333,14093884496544566591535),(335,1148515773259808937),(339,9408839369628551717017),(342,108505778346419773464420417),(343,38388006895679902000398401),(349,15369412777),(351,38094991699704367612791415319821158464403026747413),(353,981901280825409620),(354,108311694327940),(355,109411205955716),(356,116008275722372),(357,124804368744580),(366,13503584177088541343790),(370,116561924366468),(371,125358017388676),(372,125358554259588),(374,262470492369558261266127536146),(381,123153423269941),(382,13826056326),(392,15053020595190753755202),(394,112709740839044),(396,113809252466820),(398,8117134914162489327680),(399,120406322233476),(400,4686022487208448499743),(407,12101532540046865457220),(408,14899929235),(412,29319919496391666742583325),(414,1148557009912176828),(420,1148557009375428781),(422,1860056472676393039),(423,140204712566953),(424,1153060608667254963),(425,1544795152307732550),(440,123314603042287727034376258),(445,1153061708446941343),(455,131956429430928),(456,1144013269855313985),(459,1531277205727518788),(466,140202431144134),(468,15053034108739421585474),(475,32644834507279762436161544),(485,12618144951404268347417),(495,8264952076524132671509),(500,9408830389920510238877),(506,1013398437112299536),(518,2515281263158786803703400460992540),(541,945862663279975253389777682526),(554,77078356066365883634942109),(571,12987016787982039916561),(572,1008899231975211060),(580,103915929854108),(584,544992735825420373),(597,1868003),(600,124826092335673094391087141),(605,215417284015135404566960578564),(608,9335178527112722612397),(609,1556667),(610,8892393618949312905385),(613,132503634845865),(615,119687567288493311217205314),(634,16712081637),(635,140204444623077),(641,1711436585125814331),(646,111230030337156604477898832),(647,111225344855152482161532945),(648,810745797917704222),(649,8458775002182810373307018299220034),(659,13429734148748914294828),(660,13429788193594314162220),(661,13429788191944442740780),(670,1080994217999302828),(671,76171182140357687318487176),(672,1153061707239014572),(681,196819360079910),(685,131957436039342),(686,139654017433774),(688,98964167098393),(695,9445881522749269835967),(703,77380144848956864486310063),(706,3969679664935341329451999059053977205614166060),(714,1878068121400131634),(738,29319587432472643843104788),(739,14020088513050473668653),(741,9408979010355333554348),(746,36573843403009611350540319),(749,4464580493531446640672),(758,945894393560854487196217425982),(781,1751936540138848260),(782,12986944728738130296861),(783,1643872141999194156),(784,1787965337157812228),(785,1896066026362781716),(786,1823994134176776196),(787,12752093353),(788,1842008532686258180),(789,881516070650823149021578166292),(790,126035017979635242799374362),(791,15385147560759206117436),(792,38386973855493776128655380),(793,11400650838089163833364),(794,3547445),(795,414379000178327572),(796,1148555359906676908),(800,14757530380152145592326),(801,13171484234767120597040),(802,3350807),(803,2941269),(804,106390084249006641368277023),(805,1715926989540073554),(806,3350811),(807,37782141979261094703915037),(808,3547421),(809,98966248038452),(810,3547423),(811,3350817),(813,3252517),(815,3350821),(817,3252519),(819,3350823),(820,126941712344346214680379418),(821,14352044320389790793794),(822,9408979014206442307691),(823,1819512527466643500),(824,1842030525603495980),(825,1720444885033427006),(826,4686036006804832895024),(828,14499618272979467206722),(830,20771479616327491572077834781940203566),(831,8191210155471317229725),(832,1477237858221293636),(833,9445881522749269852380),(834,31435650392705808942235656),(835,14794766178158820032578),(836,14942340130748496445506),(837,3219805),(840,3350847),(841,13134550210373489418276),(845,122060220711078),(846,17114243244),(847,3547457),(848,1612345847780466735),(850,3219781),(851,3252549),(854,37783101282018770190213128),(855,3481929),(856,37783433354955438108090450),(858,9445872508950931800237),(859,80273342496875),(860,14610298737421724516418),(861,92368775725188),(862,1026900988382969956),(863,954843394345042004),(864,80273342496832),(865,67103500276667713489936531),(867,38388006873161902521286687),(868,17114325164),(870,1026919676791791668),(872,454911396824776726),(874,1711437685778645084),(876,3514711),(877,123705326305308),(879,1144034165945630846),(880,1148549858522431518),(881,1148557008301703388),(882,1080944183911415920),(887,3514721),(888,14094924830807268589662),(891,126034501659974905484714052),(892,3449189),(893,3481957),(895,14899929254),(896,1616849445528829960),(898,3449191),(899,3481959),(901,13577312604388730724423),(902,963850593599782998),(907,981897982155882520),(912,3481969),(913,66526762426390),(917,1117012568181407864),(918,1135006623846416540),(921,3088753),(922,139103322153170),(926,1148541615004549255),(927,38387896287276902206029894),(929,3023201),(930,9445872513899875238061),(935,14130714927699797540944),(936,77380587633869427754893516),(944,725163654659670032),(945,572025880273756247),(948,940933566386332928226974343238),(953,66497561474192870334038068),(960,1616862093402579038),(961,196823789379671),(964,1148550411231920335),(965,125906229469331),(971,1711506405389590620),(977,10537345169),(986,1153061709319880876),(991,1139510222868971550),(994,196820165476431),(1000,119688268305299409180672066),(1005,1612355193830686758),(1006,1612355194434920486),(1008,17114218668),(1009,16980336853),(1010,62870599741582824055120008),(1011,9445872513899069669533),(1012,4686022500404802945118),(1013,1153045214430617760),(1014,122609976623238),(1015,105181121517887267174752284),(1016,1612358493171130438),(1018,9371648620262064889941),(1019,711652310518341665),(1020,14295908421),(1023,1477295583722659908),(1025,810731503931105304),(1026,13577366650332836798481),(1032,500916249433740747871160036878566971506754),(1044,725163659088871452),(1050,1157564208629153856),(1058,1080962875139153972),(1059,9335115471767049961629),(1060,16711983273),(1061,1144039658134085701),(1062,9335052399928568316011),(1063,12148088965),(1064,810733703222796349),(1065,1157564200911634496),(1066,116009819324548),(1068,1116972980930379896),(1071,9445818456959444811983),(1076,9445881522747389509662),(1084,1130533264413204676),(1091,9482765963555997745204),(1097,15100797081),(1103,1153061708313116795),(1105,1482911),(1107,139100905914525),(1109,2080949),(1116,188022797295698),(1117,1556661),(1118,1720444885033271358),(1119,1540282755446382614),(1120,114860497212369227316109380),(1121,1153061709319479477),(1122,3416421),(1123,279807698323500494243930701892),(1124,1148536116574019782),(1125,3383639),(1126,2810185),(1127,3416445),(1128,4612194978516762591264),(1129,4686022496006152372311),(1130,37783433354953239219109920),(1131,314466089639706037113791438870),(1132,1148557009375445173),(1133,1720444884832100414),(1134,1153061708313116883),(1135,14765744341),(1136,16846127317),(1137,1153060608667254997),(1138,1153061709319864540),(1139,1531274456680013844),(1140,3383679),(1141,38388006873161902319960095),(1142,3121521),(1143,38388006967749042185666640),(1144,8191336257910083821710),(1145,1148557009912430812),(1146,71334740735372763992096820),(1147,8744567407048492089396),(1148,1157562001754161216),(1149,123705729687688),(1150,1612349146718314566),(1151,3137913),(1152,187472571678742),(1153,1157565308677881920),(1154,1157562001888608320),(1155,9445881522748665929948),(1156,15385052987366054699085),(1157,1153061709319733436),(1158,1544788004811014224),(1159,38387896273767753061204000),(1160,38387896287278551943217184),(1161,1544781406935744532),(1162,140204444549345),(1163,9150598458997050638366),(1164,10201538613),(1165,1855536379099480096),(1166,1855536379099578448),(1167,1932097572764778528),(1168,240188780329896536974230421536),(1169,1540285504695230534),(1170,1157494381789249600),(1171,2941271),(1172,17114120351),(1173,14429528199),(1174,77380587633869974691815598),(1175,17114218655),(1176,3416405),(1177,2892117),(1178,128101158518848),(1179,12654903335411828523040),(1180,1531279404348096532),(1181,1535780805421957152),(1182,29319919527919614859722784),(1183,1720444885033402462),(1184,3449173),(1185,2793757),(1186,1866192158128120523177374324523020),(1187,123709488251039),(1189,4685981954812272066622),(1190,1153061709319864508),(1192,314470925601171357020625174560),(1193,1026943868463816800),(1194,3121511),(1195,1720444884026400827),(1196,500954135271504611083693451522241779335200),(1197,2292187139941215097370564656316460),(1198,9445872508951536042172),(1199,262470492037476332793191841836),(1200,11946762375),(1201,13134550210374361849892),(1202,14765711573),(1203,12752068743),(1204,87421711753352),(1205,1720444884227964990),(1206,139102516822173),(1207,9150310226421875671070),(1208,1540277),(1209,9445872508950931939516),(1210,9445872508949925167261),(1211,2793781),(1212,2924885),(1213,257522057164249056065618214932),(1214,16980025501),(1215,12752117929),(1216,4685981949312096149512),(1217,29319845709414273399390228),(1218,3514709),(1219,14430027955),(1221,725166961448943632),(1222,3449209),(1223,4464580494630958309396),(1224,123705595469960),(1225,123709488152735),(1226,3383655),(1227,15089914069593136472110),(1228,1728678),(1229,9445872500154973159629),(1230,22885113960),(1231,8892375573760652378248),(1232,77380587593332631719485609),(1233,4612231011163079073852),(1234,963817603351355421),(1235,1711489362825265212),(1236,3969686470582679748221268326546125840978395172),(1237,3449175),(1238,3137879),(1239,12544240880419607060505),(1240,3449161),(1241,31435650401713008196976648),(1242,31435650392705809076453384),(1243,31435650401713008331194376),(1244,1153061709319880926),(1245,1896072623096905736),(1246,14430027942),(1247,29319661241973536102719517),(1248,1148548761762906291),(1249,1878069772278267964),(1250,37783433305411993916112928),(1251,37783433305410893599178784),(1252,1482916),(1253,12618144956902162448454),(1254,2793801),(1255,1139531116677685405),(1256,11806767423241975103520),(1257,1026940575633998021),(1258,9445872513898734149806),(1259,3121495),(1260,17614238568164229386743457245607403566),(1261,12544222866021097578525),(1262,1711437685778513980),(1263,1860056471401324606),(1264,1328598175166021636),(1265,125350030385216),(1266,208924121587804),(1267,1585329197751697440),(1268,38386973855493775927328800),(1269,3514697),(1271,1531279404817883218),(1272,810733705034899477),(1273,3121493),(1274,4706086072895540145821421006397460),(1275,8032705744873831698113613118668866),(1276,98966248038465),(1277,14020088513049064284205),(1278,12617949348),(1279,810727104274112564),(1280,37783433282889047305846804),(1281,37783433354950489835978772),(1282,13134635782615975370820),(1284,279807093712985204193264795680),(1285,1589827848435712068),(1286,34155881083315910609518624),(1287,12101573074642400837702),(1288,9482747975546707083364),(1289,1157565308677881968),(1290,1157562001888608368),(1291,32644834507279763107266628),(1292,1932101420115869764),(1293,12148162733),(1294,139104932995241),(1295,6641530481409864146996),(1296,9335097462319832473764),(1297,85768416796697),(1300,1153061709319880894),(1301,12618144956902162473030),(1302,1148555359906676895),(1303,1544788004810915872),(1304,29319919505397767626555414),(1305,1728702),(1306,137454121820307),(1307,945853788954271891),(1308,117108659953811),(1309,34155733495849772264980502),(1310,38387453524888936023310374),(1311,72845455238512379174199438),(1312,4685981953163004624958),(1313,1585320401456848913),(1314,37782510954696409440813088),(1316,14020088513050473963612),(1317,14899929301),(1318,14020088513050473570349),(1319,14130777965448451899423),(1320,29319845718422572300247071),(1321,702630265642000437),(1322,15790975944126590918748),(1323,38388006967749042185682992),(1324,14765695045),(1325,886396503815519383892395081732),(1326,527400239836867544818041454609),(1327,8302025743298712887456),(1328,37782916814591228576940092),(1330,14093884496542821785631),(1331,4612235505416387600413),(1332,1612349146718167110),(1333,15237506058023544078358),(1334,123314344747336099095494722),(1335,1720444884832100446),(1336,12544348966810663952413),(1337,1720444884026613847),(1338,3137895),(1339,139650795937950),(1340,14056905430107817787460),(1341,1607853794636169276),(1342,37783433377473435774976036),(1343,123709756727494),(1344,14430027923),(1345,107606942200102011332231188),(1346,3468402264857574031380),(1347,1720480069539831921),(1349,4686036006804832878630),(1350,37783433251362199170162708),(1351,33249297354027886147059734),(1352,4686036005155767066711),(1353,38387490355314592152240172),(1354,12986944724889504325663),(1355,16040575151),(1356,1544791851490902024),(1357,140202833797330),(1358,10671562897),(1359,1612380483202383970),(1360,13171484235866900856880),(1361,1612356293946572870),(1362,12581165904211053658180),(1363,102767107193236858792738836),(1364,14020088513050473963580),(1365,9372081014208897974367),(1366,1458215),(1367,4686036011203080978492),(1368,124807187701924),(1369,544997684566949905),(1372,1724930340168572950),(1373,1080980467325198420),(1374,38388007003775639040278559),(1375,131955757547591),(1376,8412526029114077519893),(1377,13826056359),(1378,140202833797318),(1379,1612349146718199846),(1380,8191210148874247463057),(1381,65894058146388948185825332),(1382,1612349146718314534),(1384,8458606640825314068308624958464037),(1385,1359935),(1386,725165861937610782),(1387,933473288400036933322949656646),(1388,13577375657532561621040),(1389,1157548814258872456),(1390,38388006850642804872568861),(1391,15975173135897138167840),(1392,14130498728526183006240),(1393,454915245249708054),(1394,38387896287278551003291673),(1396,1148557009174143198),(1397,37783433305411992103944221),(1398,1477237858221195272),(1399,4685981949314378022934),(1400,262468981064678267941168398340),(1401,314474552120375782775898505247),(1402,14430126151),(1403,14093884498192089227295),(1404,1153061708514443436),(1405,17114243231),(1406,1135032458745126981),(1407,12101573076292473487368),(1408,76472675441732034267160721),(1409,1153061709319749822),(1410,16846086342),(1411,77078171589914098054824056),(1412,1153061709117513823),(1413,77078245453455433774923935),(1414,4685909893919564873760),(1415,1878059875465732164),(1417,1153060607593251003),(1418,725166955476254736),(1419,187473511243814),(1420,1004420928095117376),(1421,13134644792564009181252),(1422,544996035031482406),(1423,208924121587772),(1424,14020097521898996146236),(1426,1711436584052031547),(1427,1720444884831576111),(1428,4868370107317572902643869789921426),(1429,307042983687519092713074475052),(1430,881501563393400308432514744324),(1431,1148557009375576286),(1432,1153061709319749791),(1433,1603340298196131876),(1434,4686036006804832895036),(1435,1711436584052072507),(1436,1004420922859847710),(1437,1612345847780139015),(1438,1612345847981678639),(1439,1603340847951945796),(1440,12987079838376689066064),(1441,210015244607582),(1442,810731503931105332),(1443,98966248038464),(1444,1612345847981465607),(1445,7221171720673890716718013046562884),(1446,940942028867007175288410374204),(1447,849258302747764551326900977717),(1449,14429184071),(1450,13134824933800324931652),(1451,14899929267),(1452,188022327025683),(1453,1148557009912430780),(1454,1720444884026376251),(1455,34155991763780351859884040),(1456,37783101282034714921107488),(1457,9445881522748665594029),(1458,1013398437381013534),(1459,1148557009375428796),(1460,1720444884831969359),(1461,1148557009375109293),(1462,981902380337037398),(1463,1531274456948449348),(1464,9335169515514481582200),(1465,14161453220),(1466,12101532542244747280389),(1467,9445881505704490705103),(1468,9335183041156771053688),(1469,1531339877957410884),(1470,9445872508951535780027),(1471,1603338648727093284),(1472,38388006895682649101434911),(1473,13134550210372348321813),(1474,122408425186410819356295234),(1475,111225787599528250737033264),(1476,1585388571379613728),(1477,1080987069898653895),(1478,122060220809287),(1479,1032479775865302696979031826500),(1480,1711436585126035547),(1481,1589821251701473300),(1482,1589821251701587988),(1483,29319919527918515347783700),(1484,9445881521099331322062),(1485,9445881522748598763726),(1486,9445881522748665798861),(1487,62870636662092569238446220),(1488,1139548159443050557),(1489,188022797295638),(1490,53198639737299335484866695),(1491,13134644787616005505101),(1492,24093073512),(1493,1612345847780614223),(1494,1477290086164463684),(1495,14462814868921438027822),(1496,12101555061892823228486),(1497,508960090515759171),(1498,12986944721041146249247),(1499,309522188201359284755134529580),(1501,14093884498193632993367),(1504,23690420328),(1505,4464580493531580956704),(1506,14020088513050138124341),(1507,1585320401456857105),(1508,12986944728738130567197),(1509,188024743510103),(1510,196825332883543),(1512,16980582625),(1513,15385147574504980783164),(1514,14295793757),(1515,17114800353),(1516,4464580490782332067860),(1517,12544348973408069525524),(1518,9335178533710866424028),(1519,27649843304),(1520,881519697280694527872081698848),(1521,3080313),(1522,14430150751),(1523,139103322153156),(1524,1482918),(1525,9445872513900143747292),(1526,25233924209),(1527,37782510954693660795961382),(1528,981897982156111924),(1529,307042983687519092713074475045),(1530,14430150854),(1531,23958855784),(1532,123709488251017),(1533,31435650401716857292980232),(1534,120960709206212),(1535,29319919527919614859411478),(1536,2039913),(1537,227055460081746),(1538,14647106653327127003140),(1539,2535581006341135292622127065735221),(1540,3579091739247999860768),(1541,16980582641),(1542,15089828501747556081668),(1543,14093884491595489222687),(1544,279807698175895011507852148768),(1545,7464483874264993413778714647134256),(1546,1616862093402554430),(1547,32644834507279763442909204),(1548,4685981949314579349526),(1549,1531279404817883156),(1550,1603343596999450660),(1551,16712081577),(1552,92919471218821),(1553,12986944727638283100185),(1554,1585320401322639377),(1555,106390158035979087915786269),(1556,125906699329705),(1557,92919471218823),(1558,1878051627853299780),(1559,1612349146718290007),(1560,14430126287),(1561,92919471218833),(1562,92919404109969),(1563,1148557009912316094),(1564,12986944728738600329247),(1565,1612420065218281542),(1566,15100780697),(1567,1612349146718314583),(1568,22079807592),(1569,139102651064477),(1570,16846143703),(1571,14765695123),(1572,1153061706366836926),(1573,1148557008368713906),(1574,13577312605488242237457),(1575,14899962071),(1576,140754200436905),(1577,136905372737705),(1578,69826572320835),(1579,38387453493361538668937248),(1580,72845344589573134576918664),(1581,9445818463007429746864),(1582,14430126175),(1583,9445872508950931742893),(1586,1360019),(1587,4605276765716465148867941405634022596596088836),(1589,17114833145),(1590,1148557009375502556),(1591,14429962407),(1592,1139534415078768836),(1593,1044928033289609351),(1596,188022327492630),(1597,1144031963700273247),(1598,1085493419445690537),(1599,13577312602188096593959),(1600,14020088513049064382509),(1601,2576128491667288936085707345477676),(1602,1085493417432424617),(1603,1585320401457225760),(1604,1711436585125765173),(1605,1720444885033427038),(1606,13577312605488242360365),(1607,140199276650655),(1608,12986944723789992796192),(1609,14905541226988472623148),(1610,945894393560868001294305509438),(1612,1612393127586103366),(1613,13208724510531811868742),(1614,140754602934431),(1616,13209192872247667769367),(1618,14020088505352482988085)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570249,get4 s2570249 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570249 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27ac18780410189 0x103419285a70e72 0x29e05d80211052 0xbcc1e680290615) (w 0x1ce44f5872f1196 0xebc05381fd016b 0x114421f85a7072a 0x84011844d0892)) (q (w 0x29e045828b0176 0x5240f1827312e1 0xaec23c8afd0f9a 0x10fc21a81fd85a6) (w 0x22c145800708a2 0x1cc449880a70762 0x29e1ca80230b4e 0xed2179c177047d))) (q (q (w 0xe5404580a703fa 0x10d42d387311262 0xa2c0118451087e 0x162446d408b800e) (w 0x22c24840a7985e 0x5143ff849c8117 0x27ac05a80950f4a 0x112421a880f0e72)) (q (w 0x1f0421f8817089a 0xfac1da808b08a2 0x169c39889310762 0x131204ac3950046) (w 0x2cec40f88f7094e 0xbb41e6830d06ee 0x15c008808902b6 0x31461587650082)))) (q (q (q (w 0x1cc41ca82bf186a 0x27ac39789951196 0x203c02185a70e72 0x1b34166844d0892) (w 0x10fc40b814905a6 0x1fcc01184510f82 0x1e9205ac0950116 0x71e1f58409038e)) (q (w 0xd941bb88870941 0x4404482ed061a 0x30ac3b2804100ae 0x5244078c35018a) (w 0xfac0e38823102e 0x27ac0a480b517b2 0x10d43f985a70e72 0x1f0421f88170892))) (q (q (w 0x254045802308a2 0x12440458043168a 0x18341be84a08087 0x5dc33f81ac8113) (w 0x2561428c988117 0x114402182450f85 0x10a05ac8930046 0x8c21f80b505f6)) (q (w 0x2d62a685668047 0x8e02180231231 0x25c05286210fa1 0x6b2021c3b50762) (w 0x2a641e441c78986 0x8c24841fd85e2 0x13e429688788047 0x198c35c428b97d6))))) (q (q (q (q (w 0xc1a176c17d057f 0x92441942fb864a 0x14242838a9e864b 0x1cbc4ca823d075f) (w 0x2242206c0230b4e 0x12460af81711666 0x1032257c01913c1 0x169c3988595041a)) (q (w 0x8c28483950a16 0x109c0a784548047 0x62410a872c881b 0x1f543e085af1392) (w 0x30f4261c5c91126 0x205c45187ca898b 0x286c0d244c5898a 0x22ea0d2c2150466))) (q (q (w 0x9c411b816902ee 0x249c2a941e383c6 0x183c42244d198f2 0x13ec17885ab151e) (w 0x13bc268881889df 0xc2c28986aa89df 0x2bc05f8c0d02b6 0xe5417884ef017f)) (q (w 0x8c410844d0892 0x5ec04d8091101e 0x13143c2823d0c7b 0x5140f1843f08a2) (w 0x179a31fc023086a 0x1b642ca875909a6 0x134e2778c790da6 0x8fc14282f1017e)))) (q (q (q (w 0x16d42268449072a 0x208404d8091101e 0x18fc106863d0046 0x13140a281e30f0a) (w 0x8c21a843f08a2 0x178c45587c0817f 0x1ee404c879a8c7b 0x2fc45189f08c7f)) (q (w 0x10fc22884c50c7a 0x2643d740bf8046 0x205c3e58791034a 0x10fc01184c5017e) (w 0x844446409988a2 0x13165e88822817f 0x2f443eb463d9042 0x19fe31e88a30faa))) (q (q (w 0x19fc40b80bf0f95 0x8c21f84510132 0x17dc2cd85108133 0x20844128605054a) (w 0x2fe080814503c6 0x85411981e104e1 0x23f44938c7883c7 0x245233fc54305e2)) (q (w 0x5ec268468f89f6 0x19fc2f946dd847a 0x1e1405686dd0b36 0x18143478819187a) (w 0x78c41088250f82 0x2fe1ca8023017e 0x8e41518c7b111d 0x694119827102fe)))))) (q (q (q (q (q (w 0x212440c41a5842a 0x9c63a1856883c7 0x1d940fc83791821 0x156c0f5831b11e2) (w 0x180c2a1881f12fe 0x14442cd85f70bf6 0x30dc09d882307f6 0x1f0415382a50f0a)) (q (w 0x208441288170882 0x8c1e280bf034a 0x1a7445540bf886a 0x20820d2c2151436) (w 0x39a153c02317ae 0x166c10e85fb00f2 0x25fc0d18c350c06 0x323c4b38c9d0476))) (q (q (w 0x205c22087c1054a 0x208441289f1054e 0x10d404c80bf034a 0x178c45540798046) (w 0x1d544d588b88133 0x1892073c8bd017f 0x5ec33784ef015e 0xa24313823f035e)) (q (w 0x39c4078285051a 0x30f43c280910136 0x2644108079072a 0x249c3f840e78046) (w 0x13ec17888190792 0x2874305881f0b56 0x1e41ca80e71046 0x39e01180991042)))) (q (q (q (w 0x2fea277c2f1055d 0x3143b28041027a 0x2bfa288c141186a 0x12ec4d88015003a) (w 0x4b454a88d70dd6 0x2ec1b985110f82 0x2f41e4401581d6 0xe5436c86ef117e)) (q (w 0x1d6438486f0817b 0x207c00a8785017a 0x205c2778823143a 0x264410807901ce) (w 0x2b7426140158046 0x2f64f887a50c7a 0xff409a82f113d1 0x543d280bd102e))) (q (q (w 0x5601183950132 0x2f602289e10055 0x2ffa073c2a71049 0x82c37342a7825a) (w 0x1b9c4658ba28987 0x27fc28844ef8c92 0x746164511986a 0x13bc32484bb0dd2)) (q (w 0x206200ec39507f6 0xfac25dc2f1141a 0x207c2d585dd09f6 0x28742fe85bf04fa) (w 0x1f04096801d1046 0x209405d81850a22 0x205c07580231042 0x12ec40f401d81ce))))) (q (q (q (q (w 0x208c27e84fb07f6 0x4ec40b8c6b0b5e 0x39c40b801d0f0a 0x540d28821104a) (w 0x207a00ec02300f2 0x16c427e8a610a2e 0x181442884091032 0x1e94410863d0d1e)) (q (w 0x12ee60186e681cf 0x205c1fe81351811 0x209400e87a501ce 0xe5403c8015034a) (w 0x26440640158046 0x286c34e883c803b 0x5400e880d042a 0x309c1fe8b94802b))) (q (q (w 0x9a4546401d872a 0x1744a240798b6a 0x1ab202ec40705b2 0x43204cc2d30096) (w 0x1372073c13b07f6 0x101e2a2867314ea 0x20e2277c15b0769 0xfec54245118046)) (q (w 0x17aa2d8c817087e 0x1b643ac863d908a 0x208c50e8451117e 0x242a33fc0231042) (w 0x50461546ad8bfa 0x16d426985b08dbb 0x134e0118821072a 0x25aa2d8c60b0fcd)))) (q (q (q (w 0x16c440b843f1572 0x1f0440f82a1114e 0x134c411867f143a 0x8f42cd820d002a) (w 0xa1401181a51042 0x24c427744d3847e 0x234c3a98449089a 0x205c629881f0ce6)) (q (w 0x1b743c280e70156 0x203c00a8395004e 0x2084269823f050a 0x9e2da8023034a) (w 0x19cc46985130ea5 0x314c3c2881f181a 0xbc41578817187a 0x203c01380110026))) (q (q (w 0x8fc142823d043a 0x8c0d2882109a6 0x114405f40278b6a 0x9c3e080bf95ee) (w 0x252a013c1a5072a 0x2f4440b40e7872a 0xa1450e881f01ce 0x134e5278af681cf)) (q (w 0x208407380271045 0x9e11f8023034a 0x23d44118539154d 0x1b4c1f583fb1262) (w 0x110445c812d127a 0xe541788bd7102e 0x1f0441280231042 0x39e41281851252))))))) (q (q (q (q (q (q (w 0x9e0d28015004e 0x13be40c8b17154d 0x8c41080151092 0x9e01381a502f6) (w 0x136c2c484a713e9 0xfec1d986c5132a 0x16ac40b85fd1046 0x13bc27d868f02da)) (q (w 0x8c410839505e2 0x2a9c32387f0894f 0x207c27d82f11032 0x208c3058c530b56) (w 0xe5400e8079102e 0x39c0bd84a689df 0x20842778825030a 0x69401387a50046))) (q (q (w 0x560d2880d002a 0x1caa013c16d1441 0x4f461240e7882a 0xa9e22082a6894f) (w 0x222277c4650e55 0x15642c1408988ca 0x119613985d70402 0x144e4f783751275)) (q (w 0x27ba2acc46d0e55 0x2faa2d8c3951202 0x151455145d78c1a 0x14b427c84c68c8f) (w 0x1a3e29c81ac8cff 0x8c45588a210359 0x65c0cd81dd04e6 0x8c632585d083bb)))) (q (q (q (w 0x1f32325ca051491 0x4740a0893d0882 0x1d0447486728e53 0x309c49989ee8e5b) (w 0x1c6c62647af87fa 0x7760b881dc8fbf 0xdcc3f3c517142d 0x22241fd85b08fff)) (q (w 0x2d659380b49017 0x207663c89ad11b5 0x6b2420c5fd0b55 0x8cc11b821702d2) (w 0x19f628e867c842f 0x295242ecaa50761 0xec442e89850b12 0x2d2c1d848798a2e))) (q (q (w 0x16243a585cc9147 0xb641d8885d130a 0xdf423242d98a46 0x148e27d85aa88cb) (w 0x19fc02b80510595 0x5c43c584f903ba 0x39e21280e683bb 0x22c2165c4750ab1)) (q (w 0x2172212c88917ae 0x108c5f8455985a6 0x24c4568478b8826 0xe5463c86d10da6) (w 0x12e2368c4a905a6 0x23142ca83b5044a 0x55c0e042259262 0x64c0e0c31102be))))) (q (q (q (q (w 0x2cec0208bab02f6 0x1c0c18583070aa6 0xfcc36882250d56 0xbc411884a9080a) (w 0x541ca857b05a6 0x65a2bdc02310ae 0x1045d5817b0382 0xc2c18385531676)) (q (w 0xbc411286ab0e06 0x541ca84a90da2 0x90c3cd419785a6 0x10141f981968383) (w 0x215c1ca8231032f 0x8c45a85b50af6 0x225c00a82650c0e 0x63c37a457b8046))) (q (q (w 0xb4c3688589096a 0x32920c7c517072a 0x29c420489850e96 0x21760c780148b2b) (w 0x235e4028c330eed 0x7043a48721029e 0x231438e88d691e3 0x8c0a782d3096a)) (q (w 0x51458548d78a2e 0x2b43ea82a508ce 0x16cc2c488d70f36 0x1ee442e88f1178a) (w 0x145c00a83950b2a 0x15ec3088023115a 0x15ee01188b3112e 0x21760518c3d0f6d)))) (q (q (q (w 0x1d4c46bc9311271 0x217444987d314ca 0x29f242ec8b1072a 0xe5449c82650456) (w 0x99455487471282 0x217600a885d002a 0x145c2ca8c3d0f79 0xe5442e85b51162)) (q (w 0x90c3cc4595802a 0x23c600a860f10bb 0x1d1c37c85171839 0x23d63cf85b51552) (w 0x8ac11084b10769 0x1d043a3894111ea 0x90c3cf85b51552 0x16544788265072a))) (q (q (w 0x88600a860f0c0a 0x5ca03dcaad00f5 0x5445b83950a8a 0x12c617887f082e7) (w 0x8843078173115d 0x1ec20b9c57b0c0a 0x28c5608221987a 0x1e41104595843e)) (q (w 0x90c3c94079872a 0x181444d859500f2 0x90c00a4079802a 0x5cc03c88988443) (w 0x1b0c0d840798af6 0x2fc44987d482e7 0x22cc00a81c1072a 0x7ac4e040bf8046)))))) (q (q (q (q (q (w 0x119c0a481190476 0x48432741eb854a 0x15ec61e87b88af7 0x181c0f587d5002a) (w 0x2b7c35945958046 0xddc11d830d050a 0x1ddc10e812903f2 0x10402b805910b2)) (q (w 0x22d42ca81c08d67 0x5401188b3017e 0x16560bb8626817f 0x1e2313c2430f3d) (w 0x207203cc0bf1092 0x8fc61782850b12 0x306436b817b0e0e 0x2fe2a2839518f2))) (q (q (w 0x24a43ea84410c91 0x18bc37487030f06 0x184c44b864985a6 0x222c00a88b304ca) (w 0x2bb240ec02300f2 0x66c31780410d56 0x81c642816d059a 0x2074478c4f9030a)) (q (w 0x1864445861304ca 0x1e400a80231166 0x27744eb88be8c27 0x1b4240ec3fb087e) (w 0x23d6441888f0b6a 0xfec40e85b11135 0x65a2d8c26511ea 0x16d411880bb0042)))) (q (q (q (w 0x9941ca8883111e 0x7642a94197802a 0x1c0c197895f185e 0x16e431785250d56) (w 0xb4c53085890b6e 0xe541fd82d90462 0x1d1c0ba862291eb 0xabc01789dd006a)) (q (w 0x188e1fd8265072a 0x226c05d802111e9 0x9942d881970c46 0x65e27e80bb002a) (w 0x18522d8c6231039 0x65e3098079032e 0x1bf41b489850085 0xedc25a8a170052))) (q (q (w 0xe5416984a905e2 0x145c05d8021002a 0x22240c786031112 0x10e30180151106) (w 0x180c00a818f1015 0x199c55f8ca0831f 0x1aac381832f0622 0x21e431785890b6e)) (q (w 0x180c1e282d30462 0x8c61ca83fb05b2 0x63a311c4411871 0x8400a82650462) (w 0x1af20c7c0430176 0x24bc494821d0302 0x8c452887cc8463 0x1ec417887291842))))) (q (q (q (q (w 0x22541ca8373137e 0xfec00a818f0c06 0x1aac50740438086 0x1e40218196831f) (w 0x90c3c840438c26 0x10c00a8079032f 0x16c613285b08463 0x180c3cc851714c1)) (q (w 0x9941ca85b10f3e 0x1af600a824307f6 0x1e4a394c37113ed 0x10c11882430d7a) (w 0x22e2021c613002a 0x12a41ca82d3169e 0x72118c43f1132 0x8c445b46bd8146))) (q (q (w 0x10c03c888d002a 0x2cec54a81748463 0x265437683b5079a 0x1aa435789311196) (w 0xdcc1788a0f0d56 0x202e254839505a6 0x223400a82311426 0x2ec021889900f2)) (q (w 0x233445f40798c26 0x188453684cf065e 0xfe404b80a502ae 0xb4c48988b88463) (w 0x8843ce432f872a 0x184c424804300f2 0x1e60a08c208087 0xb1419d80570a7d)))) (q (q (q (w 0x167c10e84c9098e 0x1040fe422198e6 0x321c1308a9283fb 0x11042618a948993) (w 0x1f0c22888d28987 0x20dc41e85b51126 0x144441786050c1e 0xfcc4af453f8086)) (q (w 0x2a1c11f4613880a 0x1b640bd8759103b 0x319a466cc7915de 0x135418587690092) (w 0x26144ca86af0e96 0x56c1da86c50d96 0x113422480ab015e 0x151446982f1119a))) (q (q (w 0x183c41b8827072a 0x20f42da8015013a 0x10c28887870c0a 0x1446021853f105e) (w 0x8c28888f91165 0xb4c43c45118086 0x188431487288a7f 0xb6452482db0b6e)) (q (w 0xb661fd839510f2 0x1ca601180431071 0x9740ed861f0a4d 0x27ec5dd88bd05a6) (w 0x1d641d885d10b9a 0x1b6449888cf0236 0xfec1ca88bf0da6 0x247208dc43f0b6a)))))))) (q (q (q (q (q (q (q (w 0x1d9c51588cb06ea 0x10fc0ba8c35006a 0x18c201ac1010f0e 0xd61fd803505e2) (w 0x5d65c0810311d5 0x1ba445e8103090d 0xecc362893111d2 0x15443378625014a)) (q (w 0x5d412e826b1522 0xd43e180b10166 0xfec4138015072a 0x5408d883d087e) (w 0x81c2c04035907a 0x120c2ca854306ca 0x23a437487c31776 0x1b144988515015a))) (q (q (w 0x2741d98a03150a 0x13f42da843f006a 0xe5430a883d0abe 0xfec394847d002a) (w 0xd628880431076 0x14fc49a82211061 0x259c10e86c102d6 0x20dc41d82a5125e)) (q (w 0x22e2081c1850c06 0x110408dc373121a 0x8c1ca81030f86 0x180c41b883b07f6) (w 0x1ca401a85110f0e 0x27431b41038086 0x144441d83fb002a 0x16ba0bac0430206)))) (q (q (q (w 0x2ac05782d9126a 0x20dc413802302ea 0x1d2c39480350c06 0xecc49886e9130a) (w 0xfec00a8395013a 0x10c08185111076 0x22e42c48352806b 0x151421f88d305e2)) (q (w 0x1c1c3ac86f08087 0x222a055c6d70db2 0x30f444540af9322 0x1ddc0fc89808207) (w 0x886020805902eb 0x16d453381030f71 0xb6600a80231166 0x1ee21a9c4671939))) (q (q (w 0x8c288c57b1322 0xb4c38087828a7f 0x161c1c182e48af7 0x15ec44b8531190a) (w 0x87411e818d05e2 0x10402b805110b2 0x6141d582070a7e 0x14fe01183530faa)) (q (w 0x1aca288c5110fa9 0x994288805105e2 0x8c45687d5002a 0xd4c45980150a7e) (w 0x222c41c82d9116a 0x8c3cd80350046 0x14462d888b485b3 0x8c32488f1112d))))) (q (q (q (q (w 0xa1a29fc01504ca 0x2c405982d50c42 0x1104153862f1242 0xdec24687d50dd2) (w 0x6840d7813d03f2 0x215c1ca818501b6 0x26fc456837307f6 0x144429f88ad06e6)) (q (w 0xa9e011801504ca 0xdee0c281a106f5 0x20e401a82a705b1 0x20e412180231166) (w 0x1292153c0150046 0x90c41e42d98706 0x14fe12187a68a23 0x24ba288c5110f3d))) (q (q (w 0xd42d6457b8b36 0x198c2674035854e 0x5ec56988da854f 0x23a461784dd0b12) (w 0x16c62a282f1132a 0x180445a822111f5 0x8c30688ad1072 0xbc405583c88443)) (q (w 0x187e45688b50157 0x22d411087d508a2 0x8c1ca86010c1a 0x4f41ba8a2e8443) (w 0x20e435e80db1172 0x884445843f072a 0x10ea06dc0230f36 0xfac1fc87591526)))) (q (q (q (w 0xbc445c893d0db2 0x98412c8b0d0a5a 0xbc147861704ae 0x10fc2f18857025a) (w 0x6c221dc88b072a 0x6c60a0892f043a 0x1f5422084bb1529 0xdcc4df87b90362)) (q (w 0x22d449285ff115a 0xe54110888b01b6 0x36e011879b0b92 0x5200bc0170615) (w 0x32206dc03501b6 0x165c01341b18282 0x20e2018c5df0062 0x36c01182218486))) (q (q (w 0x5cc3ea40db802a 0x10d422a88b508a2 0x127a0b9c14f084e 0x28c3dc8427029e) (w 0x1e6c06d8035002a 0x18c6011888b086a 0xe5416989010769 0x25ec2c8822e8c93)) (q (w 0x1ace0a98c328cdf 0x1caa324c6310c91 0x1ee2394c4130846 0x8c0b9c0a302e6) (w 0x1ddc10282f28ed3 0xae408281310faa 0x19bc0af819303da 0x128421387b904c6)))))) (q (q (q (q (q (w 0x8fc1b28041050a 0x1abc3c183070616 0x1b2c34f8635132a 0xb4c1da86cf0d8a) (w 0xf1c21a8023072a 0x25dc33741058ed2 0x18a416d8163076a 0x113c05980b10622)) (q (w 0x1f54131805d0896 0x54c0a487b90eee 0x215c1ca811d029e 0x41441c405d8046) (w 0x174011879b1116 0x222c41c86490ed2 0x1e6c06d8035002a 0x2cc445a405d8046))) (q (q (w 0x11043ea8035087e 0x416011843501b6 0x235c369405d80ba 0x312098c395117e) (w 0x53c02e839503fa 0x222c16980a30f72 0x7f601180150f36 0x7f60fe805d065d)) (q (w 0x118c22c853b0e55 0x109c0a7845511ca 0xb418342db830a 0x27bc1ba8231061e) (w 0x24c4357839505a6 0x215c45f86d30dae 0x1ee4064814d0eee 0x4c401180150146)))) (q (q (q (w 0x7f402e80230f36 0x1f54114802e8263 0x22d435e87b90282 0x8c00a82318192) (w 0x8ec0d082a88897 0x17742cd85c30072 0xa3c12b829907d6 0x4740a087d5005e)) (q (w 0x1af43dc844b0192 0x8c01a8015116a 0xfac28942a981b6 0x8a4490444b8692) (w 0x112c45681f906f2 0x18840c281af050e 0x5043bb87d50166 0x1ee4064811d029a))) (q (q (w 0xe5404b80a3014a 0x8c42b8035002a 0x4c441c832f0552 0x8c3cd805d03fa) (w 0xa2c05f88ac80bb 0xed41d982cd07d6 0x22d463c86d31262 0x18da05fc023072a)) (q (w 0x2c0c0d089d507d6 0x10d405f85bf030a 0x8c02e889701b6 0x2de205fc631006a) (w 0x22604485d70706 0x1c6c18382cf1021 0x22b42d885450d52 0x172425083650112))))) (q (q (q (q (w 0x8c45a889710ae 0x5dc1b181188113 0x14b41be89a10afa 0x16c4456411989f2) (w 0xecc39586c50232 0x2241f584130846 0x113422884490faa 0x10d444b8395116a)) (q (w 0x250c1d940898046 0x48408383eb01de 0x1ee43ea89d504c6 0x10341a98b030342) (w 0x41e21a85bf030a 0x22d40448451122d 0x8c1ca8173020e 0x36c00a80bf078e))) (q (q (w 0x222c01a805d0f36 0x165c33f40898046 0x5b401c40bf8bae 0x41e2968bdd017e) (w 0x187a098c1f912a1 0x300c36241738bc6 0x1ee405181fd8766 0x5cc08383eb084e)) (q (w 0x7f20b9c023072a 0x176405181fd87d6 0x61416d85390f72 0xe540b988b50b7e) (w 0x5ce011888b0f36 0x5ca143c25701fd 0x225c06d80150112 0x20e4011803500ba)))) (q (q (q (w 0x41608280898046 0x6b41b881cf0ce1 0x170c45685390642 0x17744ae85e10b66) (w 0x8c4086417390ae 0x98412c817307d6 0xbc1478b0d04ae 0x1ee40d887d5025a)) (q (w 0xd400a85e30d7a 0x22402e889701b6 0x19fa086c0230f36 0xdec497816d0b3e) (w 0x9f40c242a9991e 0x106c364818a85b7 0xb6c4a685dd0a72 0x1ee216dc2a90b7e))) (q (q (w 0xaa43ea82db0672 0xe541e2810d116a 0x225c06d8035002a 0x22423e802300ba) (w 0x132c2bf405d820a 0x316a044c275114e 0x14b40448b7d0996 0x17441c408989f2)) (q (w 0x17600a82430046 0x1dba06dc0231072 0x151438d8c4d186a 0x65c082c88f0b62) (w 0x22242e488f9002a 0x223c22887cb0c12 0x36c01a860b0bfa 0x1f2c1478a40821b))))))) (q (q (q (q (q (q (w 0x65c4478395020a 0x22242e488f9002a 0xd430585fd0c12 0xb92082c10d01b6) (w 0x9f42668031085e 0x13ec0b6853900f2 0x202c4df8a110f7a 0xeac3cf859506e6)) (q (w 0x285448283c518f6 0x90c21f85fd0b92 0x36c21f8905002a 0xc608280350b92) (w 0xc32086c2431209 0x1dd402082f106ea 0x1f4c0a08c35018a 0x17b213ac7990f6e))) (q (q (w 0xa4464382611526 0x4b4017828f052e 0x1c1c373875904ea 0x1b5c46586d90d5e) (w 0xe541e28abf0792 0x2ac41b42758042 0x9d635e82748553 0xb6e01883950155)) (q (w 0x11da021c3950085 0xc861bc81f904e2 0x182400a82db04e9 0xc4082803501b6) (w 0x36c30483950552 0x31213ac031006a 0x122c02082a9823a 0x232c35786e7061a)))) (q (q (q (w 0xdcc17888b90dae 0xe5413a8a150f3e 0x36c01a85fd0b92 0x541218031020a) (w 0x182402188368063 0x4142e48023124a 0x16b406d8031006a 0x228a01ac0db0063)) (q (w 0x1b4c2d98931118a 0xb4c1ca8c790da2 0x16cc45140438952 0x41649888c5044a) (w 0x154c47e854901e1 0x12a402181050e06 0x294178839505a6 0x29645385dc8087))) (q (q (w 0x3c62b287430915 0x2c0a018c031000d 0x4162df85f506c2 0x8962cf859d146d) (w 0x22420adc2bd02b5 0x20cc0184275982e 0xc427085a88063 0xb6e2758836857b)) (q (w 0xc601882bd0c12 0x257a15ec3e10e55 0x1ba424143398a9a 0x265447481aa86c3) (w 0xd8e26688968357 0x22521b8c4e9103d 0x139c44b437b89d2 0x103627588ac878f))))) (q (q (q (q (w 0x20e4225c4ed0045 0x9c01c40318062 0x5b44cf40398b2e 0x115629a81ac889f) (w 0x1ed212ac2550359 0x11de453827d0aae 0x1b242aa82bd0bed 0x177429a85330f6a)) (q (w 0xaf62ff85bf129a 0x1ca2289c56d0f69 0x144a01ec907007a 0x72c07b45138a6a) (w 0x15362ad8a2881ef 0x1a3a2b6caa11839 0x5dc12a45b18b86 0x1d4212ac5df0a72))) (q (q (w 0x16c42f045ed866e 0x15322d8c8a70bba 0x93c13f4105820a 0x15362f685d8849f) (w 0x71a2f6c14d0189 0xacc48f41c782ee 0xdcc08480ed0e4a 0x18a62a3895a8c3f)) (q (w 0x2bc2318c2a51615 0x13a456c42c18582 0xab627182ac8c6f 0x144a23bc5ff08ed) (w 0x6842e545138ae6 0x172e282867c8ae7 0x234a314c5070c51 0x13ac055464989d6)))) (q (q (q (w 0x119630684648157 0x1ba2b6c4e30ad9 0x2ccc4d4406f823e 0x8cc2d083bc823f) (w 0x30fa119c27b085a 0x229c12a427b89ce 0x206040816484ab 0x17742f085c308a9)) (q (w 0x9c0d64455914e 0x95612a85970b86 0x1332337c2430061 0x142413a42e585ca) (w 0x206a13ac0350a0a 0x13ac01a467d8486 0x1a3e45488b10cff 0xe5427084fb04e9))) (q (q (w 0x2ac44a42758b5e 0x1b464418a1d087e 0x303a13ac275000d 0x166c120474388a2) (w 0x116e22d84ee8ed3 0x9d4410866f0f35 0x66c10388ac89df 0x57c44b805709c6)) (q (w 0x874117802710b2 0x18d44b3820d0b3e 0x1b3c1528c8f125e 0x1af44ed8263116a) (w 0xe5444581b10f72 0xc402e84e11042 0x13bc00382751142 0x116c08c872a841b)))))) (q (q (q (q (q (w 0x175c30684130846 0x225c01c84eb115a 0x13bc106814909ce 0xc4003805d09c2) (w 0x2dc201cc2751142 0x22663685ff0112 0x1f5445a8451065d 0x5ca08cc2750072)) (q (w 0x96413083eb0876 0xbc586829904ae 0x1144450888b025a 0x22d408c8897051e) (w 0x208401880390faa 0xb34145417384ea 0x24c41d983b507d6 0xe5430688b90da6))) (q (q (w 0x46444b800708a2 0x9d401c87d5116a 0x2ac456411982e6 0xe5445a84510232) (w 0x46613a80390faa 0x228401884e700b9 0x31b20b9c00704ea 0x225c08c839503fa)) (q (w 0x1f54445844102e6 0x17420682750072 0x9d44508031000e 0x180401e83c68073) (w 0x17408c8039081a 0xc413a88a1000e 0x25f400e87b88073 0xc413a88b50072)))) (q (q (q (w 0x201a00ec2751116 0x1194394403d84ea 0xf40b88c29017e 0x9d401c8173112e) (w 0x2b24045401d803a 0x13ac02e408b82ee 0x22b401888a1100e 0x1ed200ec275003a)) (q (w 0x2dac2ff82bd00d6 0x17427588ad00d7 0xc401c801d007a 0x45200ec2751142) (w 0x139c00a403981c2 0xd201ec0071036 0x2743ca805d89ce 0x1c00e8ac1007a))) (q (q (w 0x2b2a01ec0071092 0x118c22c873d001e 0x16b42fe868e817f 0x2272070c007143a) (w 0x13f401a86d10086 0xe542d484e109f6 0x1c05d8021003a 0x9a021c0e1007a)) (q (w 0x30842ca86e5044a 0x17aa08ac1410dba 0xbc14b82910992 0x4543e9828f025a) (w 0x232c36c86e70eb2 0x22243db843f1396 0xbc427584e7112a 0x2ec0108007072a))))) (q (q (q (q (w 0x740518031007a 0xf6021860901c2 0x10fc1b9874f1685 0x14142838885113a) (w 0x138401e4115806a 0x18240708007022a 0x13ac40f403d8086 0xf440d8015143a)) (q (w 0x22aa01ecbd1000e 0x285a01ec03d1082 0x22441b982f105a6 0x14142848885113a) (w 0x138427d84fd006a 0x1c0a021c007007a 0x224413d82d3161e 0xf427080350a0e))) (q (q (w 0x1c021860b0a46 0x274118879a807b 0x25f431f40439116 0x19c2070c03d003a) (w 0x85a08ac1f703e2 0x2241e3411984e6 0x28c3dc80310086 0x228400380db003a)) (q (w 0x1ebc3dc4043807a 0x3840ee889712fa 0x222c0038031072a 0xc601e80431042) (w 0x2084018806b1169 0x36c206803d0086 0xc601e88a1000e 0x109c2738107112d)))) (q (q (q (w 0x28c3dc88a101b6 0xf400e80070062 0x1c45080db081a 0x25f4018c03d1042) (w 0x228427380da8087 0x18fc00381dd112e 0xf4018801d0086 0x228400380db081a)) (q (w 0x167c11d401d807a 0xf622781848063 0x6b200ec44b0039 0xdea021c2731626) (w 0x9c4245406b89ca 0x36e1d1896c8113 0x3862df874511c9 0x41e20b84290e55))) (q (q (w 0x15920b9c243105d 0x29cc188851906de 0x29621680a483fb 0xb7c006800f0589) (w 0xb241e0420d85c6 0x3400489d3001e 0x8861238220842f 0x2082112c3230615)) (q (w 0x11dc4ba423193f2 0x105c2148bf084e3 0x186c31d80a884eb 0x50c58040a98042) (w 0x20f422887c28523 0x1fe039807e8533 0x3c16482c518e1 0x1f8c1c1800d0012))))))))) (q (q (q (q (q (q (q (q (w 0x183420f84a50fd6 0x60e0c1823e857b 0x8e216fc0e10309 0x9442d142e38b42) (w 0x31b407084ab04fe 0x16fc0c584170742 0x14d40de858284a3 0x17740528250837b)) (q (w 0x62c51484170aae 0xd5c0de418b8b7e 0xa2c2e0820c837b 0x317c0bb425197d6) (w 0x1d4419d83c284ff 0x62a145c5bf11ca 0x6f44dc418b8d92 0x205a0dec5550f6a))) (q (q (w 0x223c1a7882f048a 0x132c2bf81ac8647 0x14b42cb85c3004e 0x14cc10b432f89f2) (w 0x126a10bc7e311c6 0xb7c36f847b0706 0x107c15e81490fc6 0x1c5c22c8b028677)) (q (w 0x1e7c5ce80e10d92 0xcee1e2833b083e 0x85a1a7c2470ac1 0xe4441e4217883e) (w 0xb9a1bdc41f0f12 0xef45f385a102de 0xc4c1bd816f883e 0x122447085dc85cf)))) (q (q (q (w 0x16844ea823a86f7 0x53c1bd87350b32 0xdee5a3841f057a 0x237a128c32f04a1) (w 0x23741de432f883e 0xe46231849b06b2 0x10a16fc41f05bd 0x162c05543b398be)) (q (w 0x6dc20740ab8c92 0x151c17b88fc836f 0xf1e5a188a8876b 0xf3a207c6e1103d) (w 0x22e4178858f1942 0xa4e14985ea884f 0xe6c330868b0fdd 0x265446588b9084e))) (q (q (w 0x23a446582828877 0x198c5b486b88507 0x22e4213858b0736 0x23a45a189951196) (w 0x17fc070818a889f 0x46440f418b904a 0x308451c86c088b7 0x11963e187a70dba)) (q (w 0x11ee3af8c350f41 0x28fc3f280770ab9 0x12962c0814700b2 0xc762af82830639) (w 0x10ea264c7a7085a 0x169c397801d0b92 0xc4433384268877 0x10ec1f88833084f))))) (q (q (q (q (w 0x122c2438c8706ce 0x1ce446589950dde 0x2ec01085a70e5e 0xf14227818a8997) (w 0x1244213418b88fa 0x8d45fb80bb0042 0x232c4ca818b042a 0x91405d8021000e)) (q (w 0x122c1b38c870996 0x2f7c080848707d6 0x62c1f8843a8317 0x6620c5c4870916) (w 0x1640ff817f09fe 0x1c2d2877508b6 0x8440d8426846b 0xfc64ca88cb0176))) (q (q (w 0x5fc17987cf084d 0x841f881190342 0xfc64ca88cb0176 0x232c1f8839b1171) (w 0xdd411a818b17be 0x122c643837306ce 0x2f042658245000e 0x4ac61987668317)) (q (w 0x4ae003818b023a 0x4cc3e18c350ecd 0x4ac003818b0267 0x474003812b08ca) (w 0x30d43b2412b8316 0x91423d82330f82 0x4b411ac135027a 0x4ae003818b0256)))) (q (q (q (w 0xc720c5c1df106d 0x169c3978bc307d6 0x62c09584ad0b92 0xa3c4ef8bde8317) (w 0x7745e183eb0ee6 0x91425685c90abe 0xfc615d881e863b 0x91418e81df83be)) (q (w 0xc7609580070316 0x1d94213c2090949 0x1b9c245836506ea 0xfac63687730506) (w 0x14b40ee87c11786 0x12b42e4855f09f2 0x62c12281df048a 0x62e0958007063a))) (q (q (w 0x48c25685c90991 0x62c09685a70e5e 0x4b441b412b8256 0x2b5a095c12b0316) (w 0xdcc3d3842d05e2 0x4b409185a70256 0x4cc232412b8316 0x4ac0c58007023a)) (q (w 0x1c0c5812b046a 0x4ce283827a8257 0x62e28285070a19 0x2eba0eec1190f81) (w 0x9ec2a9867903b2 0x6410941df8266 0x9ea11ac30d060e 0x20c43e18a2d0a86)))))) (q (q (q (q (q (w 0x1cbc4ca883d0b7e 0x110421f84350b4e 0xa9c01542838256 0x12a42a4830d17c2) (w 0xdcc178827b0aa6 0x2ec0108133054f 0xa0e12282828267 0x17fc59888d90f81)) (q (w 0x77410a8572863b 0x27ac09941dd8f82 0x1cbc39c88c5132a 0x103c40c85a70e62) (w 0x77418e8afb0882 0x4ac21a84410506 0x2f82099cbc1000e 0x842af81df0952))) (q (q (w 0xa9c45841df8176 0x26544f586ef03be 0x1cc43978739118a 0x4cc454889b0b4e) (w 0x10f421f80bb0042 0x133a099c12b086e 0xc1c19482350d4e 0x1f0c12281dc83bf)) (q (w 0x4ac2208435000e 0xc74122886883bb 0x86c59442838bfe 0xc411d897f146a) (w 0x77414182a5145a 0x110421a80070b7e 0x77c2ed41dd8256 0x77e2d3873913d6)))) (q (q (q (w 0xd941ba84270ef5 0x13e429682f103be 0x12b405d8021003a 0xf1463d843f1152) (w 0x77c1b988b08507 0x2ec010801d0506 0x10fc17888a9095a 0x4ac003813303ba)) (q (w 0x10fc0ee883c8267 0x30d43bd41df8256 0x77463d81df027a 0x4ac21f8007078a) (w 0x4ce3c3812b8266 0x215462541dd848a 0x16fc00384ab146a 0x9e414f827283bf))) (q (q (w 0x30a40ef4283842a 0x854003884f0506 0x113c2008bc283bf 0xa9e4bf8118853f) (w 0x8cc3be8021053d 0x7743c281df0f3e 0x4ca0eecbdf0256 0x92c0efc12b13f2)) (q (w 0x1c2e481dd0882 0x8cc0ef41dd8256 0x4cc0ee81350efa 0x2034123812b8256) (w 0x1efa099c12b0492 0x4cc0958723015a 0x7760958249000e 0x77422082490f7d))))) (q (q (q (q (w 0x13b409580070266 0x29942288bca8257 0xa2a099c8e91196 0xfa20eec41f0c02) (w 0x4ac41741df8742 0x4ac41a837a8467 0x5bc1898216848f 0x1c0958835048e)) (q (w 0x2ea4258416f8466 0x20dc41881dd107a 0x1ae119816f00d6 0x159463f851905d9) (w 0x1f2c0bd82f282df 0x4640d081330aa6 0x1cbc4ca8245102e 0x220c191812b0b4e))) (q (q (w 0x254c003806b0256 0x12c43ec41198256 0xb9c19d42178fa6 0x26545e642478c1a) (w 0xa3c3e685a70e5e 0x215439a424b850a 0xdf41c1800f0012 0x1f8c4ef84350936)) (q (w 0x1c397860d083e 0x524035824b0b4e 0x9fc153424b857a 0x1cbc099877f1006) (w 0x92c306841f0b4e 0x4640358007048e 0x9144558824848f 0x91c08c806b03ba)))) (q (q (q (w 0x178c449821683bb 0x169c39789950266 0x114444987cc842f 0x85e10b88950156) (w 0x35c08f81610f09 0xa14144828d054e 0x18da08fc7950042 0x1d740fc82b91742)) (q (w 0x10d424e811d0296 0x47c46d896b0b66 0xbe43bf816f06ca 0xed4566874314e6) (w 0x265447487210fe2 0x1cbc39b869f118a 0x842d3873b0e62 0x15142548795083e))) (q (q (w 0x77410b87930f32 0x4640358007048e 0x1245ba411989da 0xbc45ac8a5a823f) (w 0x1ac124811882df 0x107c12885d680d7 0x77616f883c8233 0x85e09588530466)) (q (w 0xe44197820d17cd 0x85a123c41f0c02 0x46210bc007048a 0x326c41b424b906a) (w 0x169c397899505e2 0x4ac003806b0496 0x9461198217050a 0x15142f38589185d))))))) (q (q (q (q (q (q (w 0x1cbc4ca88e9106e 0x1c035824b0b4e 0x85c11982510256 0x4663068118842f) (w 0x7dc33c85210c6d 0xcc0be80d70cc2 0xbc41a68a6b09ba 0x23a42a28a73132a)) (q (w 0x85a0bec28d0512 0x12b423c4217848a 0x1c03584ed042e 0x214c0ee42338256) (w 0x844406412b8256 0x178c41b80ab0532 0x46427682170256 0x4ae003806b0466))) (q (q (w 0x209439a817116e5 0x169c399817c82e3 0x15144ca8c2f0a12 0xfd41588c1282fb) (w 0x15140be871b189a 0x5f60558451086a 0x15144ca88e9014d 0x5c41f8817d17be)) (q (w 0x85c010812b048e 0x8cc08c841f09da 0x1dfa053c00700d6 0x1e7c05584510b2a) (w 0x1e1461482790506 0x8cc08c80a70f32 0x1ac00384ed042e 0x1ac124812a80d7)))) (q (q (q (w 0x29e0d383b280d7 0x46621f80ab106d 0x4ae465899502dd 0x5be02280490dce) (w 0x5c617889b70916 0x5f609a813d0ebd 0x27c02d8047003d 0x156a00fc16305ae)) (q (w 0xf640f2805b86be 0x17dc2fc85990ed2 0x13c41698b8e813f 0x22741b9818a834f) (w 0x796121883283bb 0x219a108cac3047d 0x85e1f583fb12ca 0x12fc0e285130a79))) (q (q (w 0x230c4fe8b5b067a 0x2435b41c58b56 0x313c4ea8423001a 0x117c58185bf0662) (w 0x1804581835f0546 0x8ce562845f15d2 0x91e2df856f047d 0x1f74274866d1121)) (q (w 0x141c123817b09ae 0x4b441942478a12 0x946122881a8497 0x26543778b89048d) (w 0x22845f1872f0e72 0x1f3c12584350b5a 0x5ec58e424788e6 0x228444e823f09d2))))) (q (q (q (q (w 0x91c2fe85ff0be2 0x26f2123c5090a0e 0x13a426a83af05d6 0x26542848507113a) (w 0x2364128424b8e5e 0x213440d424b8496 0x92c2d3824509d2 0x22844548833048e)) (q (w 0x2212123c8a918d6 0x8ce45482470466 0x286c123c2511065 0x228454d85a10fc2) (w 0x25544f2424b97ae 0xbac0bd83fb09be 0x292c1eb86ff10ce 0x94645285090a0e))) (q (q (w 0x1414096821711a9 0x11cc3e788330a16 0x22144528251086a 0x21dc45482330496) (w 0x2d0c21a82508467 0x1e5a125c74111d2 0x92e452824b042e 0x94640d8bc51065)) (q (w 0x14145e2826d0db5 0x1f7444842798a16 0x1d5400387051852 0x8f4142817b0bce) (w 0x9e440d82151176 0x141c2858b1f04ae 0x92e1258885114a 0x10d41428a3307a5)))) (q (q (q (w 0x1d044748b430bce 0x92e283850b0496 0x9fe11d85a118b9 0x6b43ee80271121) (w 0x169c00384e112fe 0xf1c3aa898d0e0a 0xc410d817b04fe 0x178c283823b047e)) (q (w 0x13b426b40278496 0x91a125c5090a0e 0x92c0bd823d042a 0xa142f387550e0a) (w 0x9e283850b004e 0x2b4a123c4e103b9 0x138428588db075e 0xa1421a85ea8497))) (q (q (w 0x92a13fc23f0dfe 0x91c38d899511d2 0x302c44285af113a 0x138451e424b97a2) (w 0x5ec2d785070a12 0x1362141cc6f050a 0xbac2d784e1182a 0x142c141843507ae)) (q (w 0xa140bd85090a0e 0x85c442428398de 0x233c58f85cd04f2 0x85440d827f0ea6) (w 0x92c4528283047a 0x85e283850b0a0a 0x9e10b80271141 0x1ada10bc4f9000d)))))) (q (q (q (q (q (w 0x92e10a8961109e 0x20cc19888010cfa 0x21dc11980270f2a 0xbf4540824a84f3) (w 0x79440d821512c2 0x9e422e8795000e 0x92e43b8233004e 0x231460084911001)) (q (w 0x22ec14285e70ea6 0x2284283850b13fa 0x91c2d74279864a 0x233c3908b1f143a) (w 0x57412b87530eae 0x141c28582791002 0x221419288a1042a 0xe4c1ec415d8f2a))) (q (q (w 0x7960f2881a848f 0x79e0f384fb04a9 0x1e54125815d03c9 0x9e43b8233004e) (w 0x576201826d1389 0x796446860f115d 0x248a119c32b0a4d 0xbf2125cbab068a)) (q (w 0x9561e983d508e2 0x16ba13cc23b0b42 0x1afc10e823d031a 0x9fe065805700a2) (w 0x1e3a141c6011735 0x2d52145c82d0492 0x1cc40bf8195118a 0x15dc2ba85a7000e)))) (q (q (q (w 0x317c02185d90a2a 0x13cc1698245102a 0x175c627882d10ea 0xc5c18d8153071a) (w 0x104c24f849b0b82 0x741454043803a 0x21f2021c043189e 0x10c00e8c4f0b5a)) (q (w 0x29c0f0892c8087 0xe3441582451026 0xc5c18d81530fc6 0x104c24d849f0b82) (w 0x1ac41640a78086 0x9243c641959056 0x313c0538195065e 0x13ec3fd40a78086))) (q (q (w 0x126c2d485750a9a 0x29c197886d0bb2 0x10e02184130b82 0x29e409801d1029) (w 0x2cfa0cac8c5167d 0x3417e428b85a6 0x115c021429986aa 0x64e0c98006853f)) (q (w 0x77a153cb050bb1 0x13ac34041df8832 0x99c12d8c82857b 0x177c2df861684b7) (w 0x10741dd42678bc2 0xb241e842df841a 0x8c41642e7858e 0x19c4388852a85db))))) (q (q (q (q (w 0xbe630785ac85e7 0xba18ec43f0155 0x9fc3fd432384c6 0x16e42db85ca84ff) (w 0xcae1788a3a864b 0x1e32197c6290ac9 0xcf613f833b8486 0xd3610a8a1b0a81)) (q (w 0xd3421a8aad15c5 0x219419e8813042a 0xf3a1a6c82b0c0a 0xdee4658a6b1612) (w 0x1f1a19ec33d1055 0x1e341a680ad06a6 0x2f4a056c60504fe 0x27f4381858b04ae))) (q (q (w 0x5ec0c4855309a2 0x204c10a82390b5e 0xc441528c0d0486 0x110421e84370f8e) (w 0x1fec0b882d705a2 0x4ec28b8373142e 0x180c415886f10d6 0x1e34433883f0bfa)) (q (w 0xbc427384a904fe 0x219405688630b5a 0x21ac60f87fa815b 0x5c60568871063a) (w 0x21ba0c4c33d1025 0x5ec0bf82731516 0x8f40b489fd04ae 0x2aa11cc2150b2a)))) (q (q (q (w 0x21ac11c87c708a2 0x1fec0b8886318a6 0x2b6056887110ca 0x6220b8c2431055) (w 0x11a45f840ad815a 0x1ac053418988de 0x17f4082406b902a 0x8e62db8628814f)) (q (w 0x2ba217dc32905f5 0xfac2e9432988be 0x1fb4525433d8786 0x12cc19e434d873e) (w 0xbbc183433d859a 0xbf21c8cbab071b 0x23a440e43a186aa 0xfec0d38360875f))) (q (q (w 0x2e4c241436186e6 0xb3c28e88c08767 0xfa61f78b90878f 0x17421f8c4210785) (w 0xbfc25a43f587e6 0x100620283c685ff 0xb1e16482c707a9 0x246048809b0c49)) (q (w 0xb1c5b686b70069 0x13ac18f83150632 0x12a43f343d58d76 0xdcc0d3818e881f) (w 0x12f41168b4c831f 0x24c446288cf1272 0xb241df41a785a6 0x8b616283d50d7e)))))))) (q (q (q (q (q (q (w 0xb1616482c5077d 0xf32164c545185d 0x273415e43cd8b16 0x10a1eac3950762) (w 0x16242ac40438c02 0x109e2e684138b16 0x10ee02880570e19 0x8bc2c685931401)) (q (w 0x1a4c1d8444f8c66 0x4aa22dc931118a 0x1f2095c049008a 0x16b21adc08706b6) (w 0x107416c44658c2a 0x9bc28f85d285b3 0x11e60a086c284df 0x3e607c825301fd))) (q (q (w 0x126a07fc457189d 0x832129c37d0c1e 0x2f5c446447b88d6 0x2f4445b448798d6) (w 0x2022248c487111e 0x1c14258889909f6 0x16bc0f2896b0eaa 0x1244228828f0b5a)) (q (w 0x24ac56d41e597a2 0x79443f834d1496 0x11f42d688930fae 0x23e42d641e597a2) (w 0x10ca0f2c47d03ca 0x2fc2248c3130636 0xd5e1f08357066a 0x1fca1f0cc530fe5)))) (q (q (q (w 0x13ec3f944a5802a 0xe141bf8bf08957 0xe1625585ae86ff 0x12ae3a386f90515) (w 0x1ac2259c057000d 0x2f5c41244138826 0xbf617e8a80897b 0x12562d684950191)) (q (w 0xbac25fc2ad0fe1 0x211461f44c987ae 0x132440a82ad09c6 0x2094406860b1046) (w 0x16b4307881f0c0a 0x12561c28819092a 0x1a264cc6b1045 0x261c12044cb89fa))) (q (q (w 0x135c26a817b05d6 0x287418e881e89a3 0x208c2648825000e 0x1c1457a87f089b3) (w 0x20645f2896b0eaa 0x20941cf85af09f6 0x205450e881f0992 0x95226fc82309b2)) (q (w 0xa1414787c112ce 0x20941cf880d09be 0x95626c88150992 0xa3c3e0896704f1) (w 0x209426c8815050a 0x31fc01542798992 0x27ac38e8acd061e 0x1bd437e88c5132a))))) (q (q (q (q (w 0x2e3406144df89d6 0x26c2ef80b90b32 0x145400180010092 0x137c4b18b3f02ca) (w 0x1b340d7827d0952 0x208c0f385951032 0x20942a284eb102a 0x10d426c87c10992)) (q (w 0x199c32f83eb088e 0x203c40d8a6d0c8a 0x151413c8c570886 0x204c264882506e6) (w 0x30ac173400184aa 0x1e140a0807908f2 0x136440a83eb0002 0x315c22387c1086a))) (q (q (w 0x20941b9854504f2 0xb3c1d840018992 0x236c5ae858b12be 0x1ba4373893111d2) (w 0x304424681f703e2 0x315c2218b0d09d6 0x1e92001c3730a8a 0x203c00183fd0002)) (q (w 0x204c26488251036 0x1d92000c27904aa 0x4f43d28785011a 0x2fc2001c1350276) (w 0x287440f409b8702 0x203441180030002 0xe0c5f840018fe6 0x131440b400386fa)))) (q (q (q (w 0xbfc47e40018002 0x1d043a389950df2 0x138c59f40b98952 0x12ac21341e78a2e) (w 0x29242c78a7884ab 0x1b3428b84f113de 0x2b8445e42799032 0xb7e16f8bf085cf)) (q (w 0x188217fc35707ad 0x26d21bec049008a 0x1d9409e881705e2 0x205c40683eb06ca) (w 0x109c02c87f2884f 0xe7c1e844278082 0xd5417f806a8957 0x131609a85da85ff))) (q (q (w 0xf8c035835707a5 0xbfe17f833517e2 0x44a264c8511019 0x1f041ec83a100e6) (w 0xf9c1f1880d025a 0xcd41ab838117e2 0xd9427685db023a 0x12ac218407387d6)) (q (w 0xd5618d83550227 0xd5c23e80730716 0xf4a039c2ff066a 0x205c1ab800307c6) (w 0x27c44c7407380e6 0xbac1d084d5018e 0x20942648aae818f 0x9bc31480c7074a)))))) (q (q (q (q (w 0x204c3d283c704be 0x203c1ed8411082a 0x24c4276835707d6 0x1cbc4ca8731119e) (w 0x208c039881f17da 0x2322063c49905fe 0x3134406438b91ba 0x1d941c58825108a)) (q (w 0x2fc41bf829906b2 0xcd41ab8497018e 0x2fb439b872109da 0x44a063c073103e) (w 0x31c1c48b8b0636 0xbfc039833506ae 0x1f041f2863080e7 0x176c2ea8433023a))) (q (q (w 0x31e2af83eb08fa 0x227a089cc4917e1 0x21445f885d106b2 0xfac24b84210822) (w 0x8c409833506ae 0x1cc44678073102a 0xbfc41184ed0b4e 0xa940894299901a)) (q (w 0x175406387c10832 0x157c14c88170c32 0xcd41ab83eb06ca 0x8c40982ff0b4a) (w 0x31e2768073102a 0x1d943d281df0135 0x175409e81350f82 0xcd41f583650bb6)))) (q (q (q (w 0x1cc40a80231026 0x26e063881f09da 0x2032089c4110005 0x207c08988170136) (w 0x20540118813018e 0x320a04dc4ed00e6 0x29bc28e856903e6 0x207c422825f0eca)) (q (w 0x104408987a506fe 0x6ec5a088170842 0x23a437787210daa 0x1cbc39c8737119e) (w 0x16d455785a70e62 0x8c409809b104a 0x208c2768073102a 0xd9440d880f05fe))) (q (q (w 0x16b4410407387d6 0x205c24b809b80e6 0x44e6278bf0818f 0x1734109851d0465) (w 0x12a438786a31902 0x4ac312861b0b12 0x26d418380450092 0x1bac4d886e9119e)) (w 0x123437388cb16b2 0x12b8276 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136901278269492),(1,8892344073304956895284),(2,1769950938648330244),(3,168),(4,119860593524869),(5,1761427),(6,119860593524871),(7,119860593524883),(8,810728206269186100),(10,6235476935654773530676),(11,12101532525202183069701),(14,16979255381),(15,15385039450175134900229),(16,548888),(17,66527433515093),(19,876630),(21,161631296610313),(23,4685909879624235917343),(24,1859774),(26,761166618121920597),(28,8191340761509778415773),(30,9408924972660785750152),(31,118211594215559),(33,1148557008301703387),(41,13577312602189103489072),(45,131957435981998),(46,761166617920594005),(53,1139528365549494324),(54,262463237744553761983627837444),(55,389300641935232441916208542080267184160785),(57,995410428694569012),(60,761195758737367173),(61,6567612909522462163006),(63,62870046294216368882516103),(64,19949194683203772953444356),(68,279807698175895012607363776544),(69,8191129075834550460561),(70,92919269892241),(72,14942245541958624911366),(73,1134986279256858705),(74,1612349146718060607),(76,37783101282028116039114769),(77,1153043014668943412),(79,9445881515600565166270),(82,9445872513898264248477),(83,9408979025202901401774),(84,25388475337673277540712452),(85,69826572435543),(86,1121521665768611924),(87,9150292209823202082912),(90,945897415875457571913424764975),(91,131951059804241),(92,14056914439506297135185),(94,19948973299750293232230404),(95,9408852910117267865652),(96,31435281426293639801413652),(97,257515709270439689015296950280),(99,995410428694364212),(106,2150128559605231334346751075393563),(107,3910970977696532979718),(109,139102516387987),(112,1153061709319733421),(113,120408469905555),(115,9150598491985956544632),(118,314470926191642827008533577776),(120,279807698323500492044639010848),(122,37782916796576829731733536),(123,8744603462786767626394),(124,76170444013856571874582668),(127,15101288663),(129,1116979029519302752),(130,9445881522748598501550),(131,9335169515514951745656),(132,13577312605488242499632),(134,9482747919471479267353),(135,4169401057653117149206),(137,8191322755910314917940),(138,15089945617330784911409),(140,1080933736067555392),(141,4169401061505434837074),(143,12101532542244747419653),(149,170158465392035974456711584250157844668441),(152,314470925601171357020625043473),(153,1860056470931382303),(171,15089819494550180372486),(172,633901773527669423098173849757),(173,32039855016569794759639046),(174,37783433305411991298637853),(178,1315079681447600132),(179,1315106069726666756),(183,106691540945158952922062857),(184,116553870123033),(185,123151745196057),(186,614061785501068231806011580424),(187,12819202207),(190,702640713217089569),(193,104465282957446),(194,17114169513),(196,9408843898519966613556),(197,1657456611449176144),(199,4612194980717128228934),(200,1153061709118447775),(201,96768164659336),(202,1878060425221546052),(203,1008889885857685557),(206,1432213955031851038),(207,1769972931565568044),(210,181),(211,1032479775680835256241130979381),(212,1612356293946572838),(213,15237582624166152749094),(214,12483674284),(216,10671595673),(218,13134550210374361653293),(219,2515281262251981731506388558430236),(222,9445881522748665749693),(223,77078319244940828349309135),(224,1116976278525190197),(225,779213455983091866),(226,1153061709319970997),(227,11678351519),(238,1657456611449176161),(239,1148538315798208669),(240,1482927),(241,1121495274603970612),(242,1121520016568819836),(243,1603350194404761668),(244,16040476847),(245,1148549861475606681),(254,4549872033103966266778950729452905511210565698),(257,72845455265533977341075596),(261,1860043827017605158),(262,1031444175731146949),(264,13826056382),(267,16175145189),(268,881516070503235683983752314957),(272,16643432473),(274,12101532531250101272584),(278,80273342496881),(280,1116991673835462708),(282,812186592599971418776158175302),(284,309522188459762320574771576876),(291,122060220710995),(293,108211478896877923908313158),(294,130870721258093759498174490),(295,860291444757594268),(296,14020336212679850819691),(297,9187564039927511089359),(298,4612172464368527310933),(301,21104029996757999467943174895263260718),(307,76473708756679523212951740),(311,14020088508101261893661),(312,9445881522748665733277),(313,139100905971886),(314,9335047913926496256052),(315,53199193144132843315757192),(316,6896583820305756195725442808455220),(317,196819964174423),(319,136903425990740),(320,96718234826099057001496593),(321,9408979020254092705998),(323,990879889488969789),(325,1603340847951945813),(328,9335043388883237838993),(329,14093884489946221633567),(331,12986944727088862855199),(333,14093884496544566591535),(335,1153060607929049303),(339,9445872506202152952006),(340,10268770337),(342,13245334270803194978369),(343,38388006895679902000398401),(349,15369412777),(350,1477242806023618628),(351,10884056434532395089986),(352,32039670540121858879045636),(353,981901280825409620),(354,117107787350148),(355,118207298977924),(356,13208440776058102104151),(357,9408956492908697215096),(364,9445818456958840709280),(365,16106987584),(366,13503584177088541343790),(367,567044548113797287115417354292),(369,14161526950),(370,71335183677954199131553924),(371,314474552378630200908149293088),(372,125358554259588),(374,963836847690784832),(377,307042076882518952194490089516),(380,16712081633),(381,1477237858623922246),(382,118211325616262),(392,15053020595190753755202),(394,112709740839044),(396,113809252466820),(398,69826572460119),(399,120406322233476),(400,34156213156237184156049425),(401,4685909879623765975069),(402,37783470270965980770877486),(404,1148557009174143191),(405,4169401061505098842134),(407,61146779985817826670059413572824809516),(408,14899929235),(412,21103786620225480697445307646606786604),(413,954846689523933237),(414,114855811739370655255592997),(420,1148557009375428781),(422,14430150790),(423,12080586777),(424,1153060608667254963),(425,140754602959007),(426,623989487837079860239159386316),(427,1004424226965717044),(429,7637744768020833730696),(432,4612194980717128302677),(433,74962108724252676436459620),(440,1080962874736451636),(445,1022615853111144878013015441430),(446,1787965337627672585),(447,8302016732799110881332),(450,136904567062580),(454,1477237857751523396),(455,131956429430928),(456,13209345994634998440004),(459,1531277205727518788),(464,14027382918),(466,140202431144134),(468,15053034108739421585474),(471,1860077914092970097),(473,29319919527918515213860884),(474,13208377720715315175503),(475,32644834507279762436161544),(485,12618144951404268347417),(486,1540298698364862486),(490,4169378539658537467972),(495,8264952076524132671509),(496,1121528813467369524),(500,1711436585126076507),(504,123709353918621),(506,14020088513048997437500),(512,14021056788619625930829),(515,38388006967746840880463910),(518,136355548954729),(519,37783101295547712021250116),(521,37782916828106975731163218),(530,1121528257067221088),(531,4543806983888353904902666032177204),(541,7895967656007152246870),(549,8120885333),(551,37782326446705681499455508),(554,9445872508950931685533),(557,126034354072506568653963300),(562,1144052860529279200),(571,1148557009375174813),(572,8191345248066774179987),(573,69219231389185426411004063),(579,140204443664480),(580,103915929854108),(584,1135030266232430748),(586,1121520014354227252),(594,6641305305276383666228),(595,1585320401322909713),(599,10883889788148015767558),(600,1612358493171130455),(601,10268778629),(605,194070111248466),(606,1121520014354006068),(607,4686036006804832960577),(608,9335178527112722612397),(609,31435650370187810604105759),(610,36573843403009610880655389),(613,16712081641),(615,119687567288493311217205314),(616,13208837135156911079522),(617,38388006850641155940950047),(634,16712081637),(635,140204444623077),(641,1711436585125814331),(647,111225344855152482161532945),(648,139648178307125),(660,13429788193594314162220),(671,85765463965721),(681,196819360079910),(685,131957436039342),(694,4169459615997775708196),(701,17114816671),(706,3969679664935341329451999059053977205614166060),(714,11544109215),(728,9445872502353861918877),(738,29319587432472643843104788),(739,14020088513050473668653),(741,309519165997544756919495245870),(747,9335178533710396661980),(749,4464580493531446640672),(758,86321931624584),(777,2535563671855448907461402672087084),(781,1751936540138848260),(782,12986944728738130296861),(783,314470926191642827008533602352),(785,12986944727638753157151),(787,1143997876692066357),(788,34156249986663390040768556),(789,881516070650823149021578166292),(790,126035017979635242799374362),(791,15385147560759206117436),(792,9408965509455008759967),(794,3547445),(796,1148555359906676908),(798,115461271021070224993009716),(800,14757530380152145592326),(801,13171484234767120597040),(803,13208440781556264271942),(805,7708197100478707265419444872773700),(806,3350811),(807,37782141979261094703915037),(808,3547421),(809,98966248038452),(810,3547423),(811,3350817),(813,3252517),(815,3350821),(817,3252519),(820,126941712344346214680379418),(821,14352044320389790793794),(824,1842030525603495980),(825,1720444885033427006),(826,4686036006804832895024),(828,14499618272979467206722),(831,761170466546835541),(833,9445881522749269852380),(834,31435650392705808942235656),(835,14794766178158820032578),(836,14942340130748496445506),(840,3350847),(845,122060220711078),(846,17114243244),(847,3547457),(848,1612345847780466735),(850,3219781),(854,1148557009912299708),(855,3481929),(857,123706400776337),(858,9445872508950931800237),(860,14610298737421724516418),(864,80273342496832),(867,38388006873161902521286687),(868,17114325164),(870,1026919676791791668),(874,1711437685778645084),(876,3514711),(877,123705326305308),(881,1148557008301703388),(882,1080944183911415920),(887,3514721),(888,14094924830807268589662),(891,126034501659974905484714052),(892,3449189),(893,3481957),(895,14899929254),(896,1616849445528829960),(898,3449191),(899,3481959),(901,13577312604388730724423),(912,3481969),(913,66526762426390),(917,1117012568181407864),(918,1715941285406056510),(922,139103322153170),(927,38387896287276902206029894),(935,14130714927699797540944),(944,725163654659670032),(945,572025880273756247),(960,1616862093402579038),(964,1148550411231920335),(965,9335065932723052249140),(977,10537345169),(986,1153061709319880876),(994,196820165476431),(1000,119688268305299409180672066),(1005,1612355193830686758),(1007,15200626083974682779665),(1012,4686022500404802945118),(1016,1612358493171130438),(1018,9371648620262064889941),(1019,711652310518341665),(1020,14295908421),(1023,309519165813126866775497556036),(1026,13577366650332836798481),(1032,500916249433740747871160036878566971506754),(1044,725163659088871452),(1058,1080962875139153972),(1059,9335115471767049961629),(1060,16711983273),(1061,1144039658134085701),(1063,12148088965),(1064,810733703222796349),(1066,116009819324548),(1068,1116972980930379896),(1070,1080947480969355317),(1071,9445818456959444811983),(1091,9482765963555997745204),(1097,15100797081),(1107,139100905914525),(1116,188022797295698),(1117,1556661),(1118,1720444885033271358),(1122,3416421),(1123,279807698323500494243930701892),(1125,3383639),(1127,3416445),(1128,4612194978516762591264),(1133,1720444884832100414),(1139,1531274456680013844),(1140,3383679),(1142,3121521),(1143,38388006967749042185666640),(1145,1148557009912430812),(1148,1157562001754161216),(1150,1612349146718314566),(1151,3137913),(1153,1157565308677881920),(1156,15385052987366054699085),(1159,38387896273767753061204000),(1160,38387896287278551943217184),(1162,140204444549345),(1164,10201538613),(1165,1855536379099480096),(1168,240188780329896536974230421536),(1172,17114120351),(1175,17114218655),(1176,3416405),(1178,128101158518848),(1179,12654903335411828523040),(1180,1531279404348096532),(1182,29319919527919614859722784),(1183,1720444885033402462),(1187,123709488251039),(1195,1720444884026400827),(1196,500954135271504611083693451522241779335200),(1199,262470492037476332793191841836),(1200,11946762375),(1201,13134550210374361849892),(1202,14765711573),(1204,87421711753352),(1205,1720444884227964990),(1206,139102516822173),(1207,9150310226421875671070),(1209,9445872508950931939516),(1210,9445872508949925167261),(1212,2924885),(1215,12752117929),(1217,29319845709414273399390228),(1218,3514709),(1221,725166961448943632),(1222,3449209),(1225,123709488152735),(1226,3383655),(1227,15089914069593136472110),(1228,1728678),(1229,9445872500154973159629),(1230,22885113960),(1233,4612231011163079073852),(1234,963817603351355421),(1235,1711489362825265212),(1237,3449175),(1238,3137879),(1239,12544240880419607060505),(1240,3449161),(1241,31435650401713008196976648),(1242,31435650392705809076453384),(1243,31435650401713008331194376),(1245,1896072623096905736),(1246,14430027942),(1249,1878069772278267964),(1251,37783433305410893599178784),(1252,1482916),(1253,12618144956902162448454),(1255,1139531116677685405),(1256,11806767423241975103520),(1260,17614238568164229386743457245607403566),(1262,1711437685778513980),(1263,1860056471401324606),(1265,125350030385216),(1267,1585329197751697440),(1269,3514697),(1271,1531279404817883218),(1273,3121493),(1276,98966248038465),(1284,279807093712985204193264795680),(1285,1589827848435712068),(1286,34155881083315910609518624),(1287,12101573074642400837702),(1290,1157562001888608368),(1292,1932101420115869764),(1294,139104932995241),(1295,6641530481409864146996),(1297,85768416796697),(1301,12618144956902162473030),(1302,1148555359906676895),(1304,29319919505397767626555414),(1305,1728702),(1308,117108659953811),(1313,1585320401456848913),(1314,37782510954696409440813088),(1316,14020088513050473963612),(1317,14899929301),(1318,14020088513050473570349),(1321,702630265642000437),(1323,38388006967749042185682992),(1324,14765695045),(1326,527400239836867544818041454609),(1327,8302025743298712887456),(1330,14093884496542821785631),(1331,4612235505416387600413),(1332,1612349146718167110),(1333,15237506058023544078358),(1334,123314344747336099095494722),(1335,1720444884832100446),(1336,12544348966810663952413),(1338,3137895),(1339,139650795937950),(1341,1607853794636169276),(1343,123709756727494),(1344,14430027923),(1345,107606942200102011332231188),(1352,4686036005155767066711),(1353,38387490355314592152240172),(1354,12986944724889504325663),(1355,16040575151),(1358,10671562897),(1364,14020088513050473963580),(1365,9372081014208897974367),(1367,4686036011203080978492),(1369,544997684566949905),(1373,1080980467325198420),(1374,38388007003775639040278559),(1375,131955757547591),(1377,13826056359),(1378,140202833797318),(1379,1612349146718199846),(1382,1612349146718314534),(1386,725165861937610782),(1387,933473288400036933322949656646),(1394,38387896287278551003291673),(1397,37783433305411992103944221),(1401,314474552120375782775898505247),(1402,14430126151),(1403,14093884498192089227295),(1404,1153061708514443436),(1406,1135032458745126981),(1407,12101573076292473487368),(1411,77078171589914098054824056),(1418,725166955476254736),(1420,1004420928095117376),(1421,13134644792564009181252),(1424,14020097521898996146236),(1426,1711436584052031547),(1427,1720444884831576111),(1428,4868370107317572902643869789921426),(1429,307042983687519092713074475052),(1430,881501563393400308432514744324),(1431,1148557009375576286),(1434,4686036006804832895036),(1435,1711436584052072507),(1436,1004420922859847710),(1437,1612345847780139015),(1438,1612345847981678639),(1444,1612345847981465607),(1449,14429184071),(1451,14899929267),(1452,188022327025683),(1455,34155991763780351859884040),(1456,37783101282034714921107488),(1457,9445881522748665594029),(1458,1013398437381013534),(1459,1148557009375428796),(1462,981902380337037398),(1463,1531274456948449348),(1467,9445881505704490705103),(1469,1531339877957410884),(1471,1603338648727093284),(1473,13134550210372348321813),(1474,122408425186410819356295234),(1475,111225787599528250737033264),(1483,29319919527918515347783700),(1484,9445881521099331322062),(1487,62870636662092569238446220),(1489,188022797295638),(1490,53198639737299335484866695),(1491,13134644787616005505101),(1494,1477290086164463684),(1496,12101555061892823228486),(1497,508960090515759171),(1498,12986944721041146249247),(1499,309522188201359284755134529580),(1501,14093884498193632993367),(1505,4464580493531580956704),(1506,14020088513050138124341),(1507,1585320401456857105),(1508,12986944728738130567197),(1512,16980582625),(1514,14295793757),(1515,17114800353),(1517,12544348973408069525524),(1521,3080313),(1524,1482918),(1527,37782510954693660795961382),(1528,981897982156111924),(1529,307042983687519092713074475045),(1530,14430150854),(1532,123709488251017),(1534,120960709206212),(1536,2039913),(1538,14647106653327127003140),(1539,2535581006341135292622127065735221),(1540,3579091739247999860768),(1541,16980582641),(1542,15089828501747556081668),(1543,14093884491595489222687),(1544,279807698175895011507852148768),(1549,1531279404817883156),(1550,1603343596999450660),(1551,16712081577),(1553,12986944727638283100185),(1556,125906699329705),(1559,1612349146718290007),(1560,14430126287),(1561,92919471218833),(1562,92919404109969),(1565,1612420065218281542),(1566,15100780697),(1568,22079807592),(1569,139102651064477),(1570,16846143703),(1571,14765695123),(1572,1153061706366836926),(1574,13577312605488242237457),(1575,14899962071),(1576,140754200436905),(1577,136905372737705),(1578,69826572320835),(1579,38387453493361538668937248),(1580,72845344589573134576918664),(1586,1360019),(1589,17114833145),(1596,188022327492630),(1597,1144031963700273247),(1598,1085493419445690537),(1599,13577312602188096593959),(1602,1085493417432424617),(1604,1711436585125765173),(1605,1720444885033427038),(1606,13577312605488242360365),(1608,12986944723789992796192),(1609,14905541226988472623148),(1610,945894393560868001294305509438),(1612,1612393127586103366),(1614,140754602934431),(1616,13209192872247667769367),(1618,14020088505352482988085)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570249 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ee0398c1f1041 0x16bc27082f10255 0xe2418d84310756 0xd9440787f30376) (w 0x11f42e4833507d6 0x20344108001018e 0x17b41c741bb80e6 0x15e42708491084e)) (q (w 0x1724063847d0b5e 0x1e1403988210002 0xe220ddc09b0376 0x7ce063847d066a) (w 0x6ec0f985790b5d 0x26e04d80731042 0x2054089833506a9 0x1724063847d0136))) (q (q (w 0xd5c03988210002 0xd3c410409b866a 0x1c35989f8818f 0x23a464a41139042) (w 0x20520ddc545132a 0x13520f9c023158a 0x17442c485b70c52 0x233c4ca826f166e)) (q (w 0xbac2d387310e5e 0x2abc412880f03e6 0x268c4ce83b1059e 0x13120f9c40904d2) (w 0x10240f9881706e6 0x84e1b985da83e7 0x175c03982170af9 0x17a42f585b30a86)))) (q (q (q (w 0x4410880d051e 0x2fc2039c8230a5a 0xf62119c46b08e2 0x1624268425f8b42) (w 0x9a62f585e5050a 0xa140bd8b570481 0xbac120c1bb09ba 0x9a421a83d7132a)) (q (w 0x35a134c99511d2 0x117c1414037806e 0x7e44e889588507 0x106c22a429986f2) (w 0xbfe453897517e2 0xc6e2aa846f165d 0x203419ac28d0ce1 0xd2c2f585e50b7a))) (q (q (w 0x110c1b38711060e 0x206c4078b2b0a52 0x2021a5c5c90abe 0xc3c183801b005a) (w 0xfe448483990772 0x12d40dc834b0432 0x23a4462880f12c6 0xe5c39c89eb0e5e)) (q (w 0x13cc2d387311262 0x12a42e480011042 0x1fa00dc8190d9a 0x9d41de404d809a) (w 0x1ac00d8813073e 0x6e2e480011042 0xd4411e8ac3054d 0xa7c5f8853300ff))))) (q (q (q (q (w 0x6c40b88870f16 0x1724000882100d6 0xc24d401b8abe 0x1ac3c5845f0086) (w 0x17fc2e480011042 0x208403f806a8007 0x17fc29985c90002 0x313a021c01b104a)) (q (w 0x1ac0218bf10312 0x20942e480011042 0x13cc5e140438036 0x10bc3d2812300ff) (w 0x10d423981890f82 0x20841f5882500d6 0x2fca040c5c90002 0x24c437b845b072e))) (q (q (w 0x176c1a2873106da 0x203409a807f0b4e 0x2cbc2ab82ff0f4a 0x9d440986cd0102) (w 0xc40b804307d6 0x203c00d88250bfe 0x4410881909e6 0x127a001c55f0b92)) (q (w 0x194a00dc4a30136 0x301435c4043829a 0x1fe21f854f1172 0x2fd2040c059000d) (w 0x251a01dc34d0076 0x65438e409b873e 0x139c40285170313 0xfac5db8a48832b)))) (q (q (q (w 0x231419e83c3036a 0x32a0dcc2cd119e 0x138c47e403b8076 0x1fcc17581e3055a) (w 0x207c406839f07a2 0x2c6a0f1c8450002 0x13ac40c82cd118a 0x322c16f83bb0ea6)) (q (w 0x10d422b845d091e 0xe7c40f861503c6 0x16b400085c90bc6 0x86660f87f283c7) (w 0x10745f841e383c6 0x208401d865284eb 0x11745f841e383c6 0x17c411f42a788ae))) (q (q (w 0xc3e1f5896485ff 0x2ed219ec5bf0d05 0x104413a434586ce 0x5762da815c84eb) (w 0x151427181890acd 0xb4c28b862a8313 0x1fc21a5c8c51262 0x92a1aacc0f14ea)) (q (w 0x4d4575424b8686 0xe6c5a4807e8687 0x12e445c83cf05ae 0x23144d58705174e) (w 0x12a421f87530eaa 0xd5e2738a9105e2 0xe6c03f82d7002d 0x9ec1e78ba70066)))))) (q (q (q (q (q (w 0xd5c27385531172 0x1d4c462843f05e2 0x1d5438289b11356 0x163c65040178952) (w 0x265446583cf0792 0x8b611686e480ff 0xd5e3c6801d0f1d 0x204c41080231029)) (q (w 0x21b400e887c8047 0x2441cc893886b3 0x12432c865d0c36 0x258417e4091808a) (w 0x162461d85fa85fb 0x303c3e043798b66 0x2ec21c5c43508c2 0x233c17d86d5064e))) (q (q (w 0x169c39c89eb0e62 0x37e06f8116864f 0x2dda1c7c5ff16c5 0x17fc0de439788de) (w 0x7162fe81c4837b 0xb22179c50505e5 0x50c04542c989d6 0xe66169845a8117)) (q (w 0xf205cc4e70171 0x13c40fe403d89f2 0x1e7404e882283fb 0x9462828250878f) (w 0x8b2071c21d01c5 0x117c37143cf8012 0xf6e1b68c9087a3 0x29221a0c5370681)))) (q (q (q (w 0x5ec4de43e38b6a 0x76c26e43e585d6 0x50401c41d783ae 0x229401a403988da) (w 0x11340fe41db9012 0x1d5c08f80ab181a 0x265438389eb0e36 0x22dc25885450e12)) (q (w 0x21bc0f284870f3a 0x11f442d88a503b6 0x13f445782f11132 0x20242d784e109f6) (w 0xcd42f341e590fe 0x1d5c1e681fd12ae 0x9ec38487070db2 0x16bc0d784fb1132))) (q (q (w 0x2ac555844d0b2a 0x29ac38d85ad11f2 0x216c45282f109d6 0x121c45b854510fe) (w 0x202423e8c53115e 0x2bd41aa41e583ca 0x26c3eb8a4b086a 0x22bc5eb88b7073e)) (q (w 0x11f42d688f918a6 0x7942d784fb1132 0x26bc59641fd9012 0xda402280910582) (w 0x47c507830b0a32 0x24c446289eb0516 0x12a447e87030e12 0x24642783c6808b))))) (q (q (q (q (w 0x2654566817b1331 0xb1c04889390d8a 0x2a042d0839312c2 0x11417580bb15ea) (w 0x15140fe886f15fa 0x13ec44c8bd7116e 0x314c45785af09c2 0x20240f288a510b6)) (q (w 0x2b341f287f0808b 0x1514626871b132a 0x24435987788123 0x13ec44c80450f3a) (w 0x22dc45788f909c2 0x2f5c62985ad0b5e 0x116404847d03ca 0x24649888c51505))) (q (q (w 0x11408fc44b1165 0x7f6103818483cb 0x1e7219ac4eb03b5 0x122a1aac8091866) (w 0xe541ba83c78976 0x24c1e343cd887e 0xd540f2888d072a 0x7944468a15087e)) (q (w 0x22ba049c335023e 0xd5608f880918a2 0x1ba451583030909 0x10fc36289311196) (w 0xc1449b8a2a8607 0xe5418183b10602 0x24c1aa4301887e 0x17444c4093866a)))) (q (q (q (w 0x47c40488a509ee 0x1de202ec335115e 0xff43dd814d079a 0x76c0f2888d0602) (w 0x1e74049805d116e 0x229433f88ae80bb 0x5b42ca40939012 0x202401a84e71132)) (q (w 0x17409687d7114a 0x8240cd81e5111a 0x1e7409e877900b2 0x24c0f2888d1012) (w 0x76a01ac83b00ba 0x20ec121803509c2 0x22946008014806b 0x5608f8809006a))) (q (q (w 0xb7201ac3710b4d 0xdb434487190ec6 0x76456b824b06e6 0x82c2c7839b185e) (w 0x204c407881b1172 0x1cbc4ca88cb05e2 0x198c03f405d97c6 0x153c5f186b90e5e)) (q (w 0x208c407881b064e 0x13541cd83c500d6 0x24e276858f05e2 0x19e41be82250619) (w 0x47e16e87130e2a 0xe4418680190179 0x206c049811f068e 0x7641ce839b101e))))))) (q (q (q (q (q (q (w 0x163c17884db09aa 0x1a1c320409389da 0x13b4193854f14ca 0xe741cd858b05e2) (w 0x524233801a817b 0xb6405f801a823f 0x7f428040bf8c0e 0x14542a185830afa)) (q (w 0x163c2e782df09aa 0xbc445c858b0726 0x208422588130c0e 0x233c4658995092a) (w 0x10d42d387310e5e 0x205423184590926 0x1ac411814f10a2 0x205c24a882108be))) (q (q (w 0x125441084ed101a 0x13b441041d9902e 0x16cc2e841db892a 0xfac2f988cf10a2) (w 0x1554398814f101a 0x181c2d380bf0f12 0x205c24a88211046 0x7f63148c2e83cb)) (q (w 0xe2c41242258a3a 0x208403583d7158a 0x204a125c8230002 0x2e9a16cc3fb061e) (w 0xb7628b836f0c86 0x206216fc2e10785 0x16bc27d82f1097e 0x12f43f9880d0002)))) (q (q (q (w 0xc04629881e8603 0x3fc1bf43018fe6 0x9e44f983e28607 0x127213cc8190b6a) (w 0x52e230814b0606 0xa6c45e84530c25 0x233c47485c70a06 0xbac50786ab0d52)) (q (w 0x206c1b2837f14fe 0xa3c28b85b5101e 0x9e41f5814b0f82 0xe1440c80990eca) (w 0x78c40984950f0a 0xc0440a83e1103e 0x1814412880d0002 0xa1c554429b8b5a))) (q (q (w 0x18f2143c819119e 0xa9c03282870ea6 0xa3c14d849d086a 0x1e940a581510f82) (w 0x1d9413c83eb0812 0x20341c288190132 0xf8440f84950f0a 0x78c40980010b6a)) (q (w 0x20542d68605104a 0x1e43d240998602 0x4b409a87850f82 0x26440b880d0276) (w 0x205c16c800080f3 0xad4504414b8132 0x207c1b9851716c2 0x20642d78c1f09c2))))) (q (q (q (q (w 0x404c88171092 0x1e603c814b101a 0x2a04198835d05f9 0xf4a008c9610022) (w 0x8b430a803f05fe 0x168410e8c1f0b5a 0x26400085c90022 0x4aa008c7f300f2)) (q (w 0x207c409837317aa 0x307c17886cd09c2 0xb343f988490b5e 0x4440a8001101e) (w 0xfe4068099102e 0x206417884e1081d 0x205400088490b5e 0x205c1b9803f0022))) (q (q (w 0x307c40f87f30132 0x32c3c2403f8fe6 0x1f0203cc041007e 0x5c532812b8362) (w 0x4407881b0b6a 0x4440a87a5101a 0xfc3c28099102e 0xed463f81b8802f)) (q (w 0x265439284b70aa6 0x1aa44f582d1118a 0x12a418683b70d56 0x207c1b9851705e2) (w 0x16bc2d684e10c06 0x206c4098017104a 0x4440a8079101e 0x5e0008099102e)))) (q (q (q (w 0x5c2d784e10949 0x206400888151036 0x1bb454a812a802f 0xdcc275830d0d5e) (w 0x205c3d28079101a 0x4440a82f10132 0x207a01fc03f0f0a 0x5e00b803f09ea)) (q (w 0x4d403c8c011369 0x400b8403101a 0x270a000c099102e 0x200bc6e90b16) (w 0x86440f837305e2 0x4440a8099102e 0x10dc1cd893c8003 0xfe00080c68023))) (q (q (w 0x1f0203cc3731759 0x10d423088bd051e 0x31e2018c228133 0x11cc245812d0f81) (w 0x4118412b886a 0x215402b80ca8297 0xf4c19880578fe6 0x546000882113f2)) (q (w 0x208c44380730005 0x10d423e855f0132 0xe22f882508ba 0xc3aa898d17c5) (w 0xe000882102a2 0x27e400380431865 0x187452187a50eca 0x2f8c39c86ef025a)))))) (q (q (q (q (q (w 0x44108003102e 0x20641668c8480e7 0x206204ccc1b0772 0x2840b28399007a) (w 0x26406280430f4a 0xdd423f876500b2 0x6bc49880011042 0xd24411403d830a)) (q (w 0xf424683eb07f6 0x1cc44fc8007030a 0x20845f187390dde 0x1cc22388250002) (w 0xf6c1a283110cbe 0x2f8c39c86ef052e 0xc40b812d09da 0x4410880f1036))) (q (q (w 0xc27680228007 0xe1d580011042 0x207c09683fb0425 0xc000882106e2) (w 0x205c61e89f8807b 0x207c0f987a5007a 0x4410800306e2 0x92c1af8282807b)) (q (w 0x10e411881f0652 0x18e413e853904cd 0x283c36688110a86 0x27ac2df880f060e) (w 0xdcc09587370e42 0xdc40118817103e 0x2f8c39c86ef0756 0x1ce00088211046)))) (q (q (q (w 0x1d940e5814d01f9 0x9f414c80e904ce 0x17ec31c8285053a 0x16fc000882106e2) (w 0x207c1b9848d07d6 0x17bc11d4099902e 0x16841d3833d0132 0x1cc17583a507b2)) (q (w 0xa5c39b87210202 0xfac095834507b6 0x1bbc40f8373091a 0x10c40b812d0e72) (w 0x1cec34f872f11d2 0xeac1b8802317c6 0x208401e88230006 0xdcc2468a1f0002))) (q (q (w 0x207c0218817025a 0xeac00183710046 0x1ce4377872f11d2 0x4410803d17c6) (w 0xf6000882113f2 0x23a40dd8b5312d5 0xd2039c28f0087 0xf441280730e5e)) (q (w 0xc40f83710046 0xe00088210756 0x4410855f0069 0x20944228240807b) (w 0x264c2cc82eb0c62 0x157c4a384610292 0x2654000882109d2 0x20842748c9880e7))))) (q (q (q (q (w 0x2662af88450002 0x1bc2050ca3307b1 0x1cbc4748995086a 0x441084e9007a) (w 0x13a41eb802281d3 0x3a400088210756 0x6ec142809881d3 0x1cbc4ca80e905d6)) (q (w 0x441084e9007a 0x150c62687648133 0x16fc3188a2d028e 0xa94239809f0c32) (w 0x1c840398099104a 0x8c01e872f0e6e 0x4410855f09d2 0xf600187c10756))) (q (q (w 0x5dc3ed8c7d1031 0x1fcc37f823b02f6 0xf5c2d0859d05d6 0x207c00187c107a6) (w 0x26541d58023007a 0x441085a70e5e 0x26609e8bc680e7 0x60a04fc209000d)) (q (w 0x20c043811100b2 0x194101804d013e 0x50404c8765070e 0x1ce43778bc90f4a) (w 0x118411988170b4e 0xeac0118073086a 0xc3e080011042 0x2084276803d103e)))) (q (q (q (w 0x441089f90002 0x6c0a489f88007 0x1fa200dc0011042 0x208c2da801b086a) (w 0x1ac3088371103e 0x4410881303c6 0x23fc01a401b8bc6 0x211400088211776)) (q (w 0x1f041478abc8047 0xdc401188170036 0x78c0358823102a 0x6e00088211026) (w 0x8e0008be31041 0xa1427682f11931 0x208c2da88150bce 0x208440981e300d6))) (q (q (w 0x1cbc47489950002 0x2f201ec0030046 0x22e42c780931676 0x2084407881b0e46) (w 0xac2a9404d8002 0x12741b28235061a 0xfac01f87850292 0x19ac4ee86650d46)) (q (w 0x10d4224825b0d12 0x13b41788327009a 0x1f042af880f1036 0x2084035882315ee) (w 0x204c0f188150002 0xf42a785510006 0x232c4ca88e913d6 0x1cc43978739119e)))))))) (q (q (q (q (q (q (q (w 0x6e001801b0046 0x82c4e580330179 0x2f8c391872f1196 0x203c12484ed05e2) (w 0x208c40a843f1036 0xc40981e300d6 0x23a449f80011042 0x205421f80230e5e)) (q (w 0x204c0f1806b1046 0xce00088210006 0x6e019801b102d 0x1bbc2538a9d0ec9) (w 0x1e143e080230e72 0x205423f805c8067 0xec035882307d6 0xf600088211026))) (q (q (w 0x174166847f060d 0x27ac01983eb0782 0x8c27682f10e72 0xec0358823102a) (w 0x441080031026 0xf454a40238f0a 0x2f8c39c86ef0c46 0x2054000882109da)) (q (w 0x1e1401188130076 0x208440b834f0006 0x107c37140238002 0xf600081128067) (w 0xfc41dd8851134d 0x14c2a482cd064a 0x7e462683070ad6 0x233c4f5872106ee)))) (q (q (q (w 0xd439887390e6e 0xbc4407881f06e2 0x44108a4b102a 0x209421a80331046) (w 0x8c01e87650036 0xc1a01fc0031026 0x126c4f5836514b2 0x7942d382750e72)) (q (w 0xbc401f860703b6 0x11f44fc8a4b102a 0x209401184350066 0x208400188130036) (w 0x76405f40338002 0x11c186403f88fa 0x126c3308365000a 0x2cc058827500fe))) (q (q (w 0x1c8c0f28c410e5e 0x47c0ed87c117c6 0x20944078607007e 0xbc4019847d0036) (w 0x52c01d806b102a 0xf43b280011042 0x6e00188130046 0x147433086a50469)) (q (w 0x2acc03f89eb0a2e 0x7e41bb872f0e72 0x6c40f8371006a 0x208c01e82f10eca) (w 0x52c01d881500d6 0x441080230066 0x15a00dc0031026 0xc409801b0746))))) (q (q (q (q (w 0x2034000882113f2 0x74c0d982f28003 0x6e16089ee8007 0x266a011c3fd10dd) (w 0x11bc58340338c1a 0xee3238a6e806b 0x201ec41d05bd 0x112c161403f9176)) (q (w 0x32244af404d96da 0xfec20187aa80a7 0x67c346829480af 0x131c0e480f680b3) (w 0x9fc3c6405d8386 0x1ce424800680d7 0x1e3a041c0451119 0x13c420940938486))) (q (q (w 0x10d412340bd8a2e 0x63c1b080bd05d6 0xa3c62b40bd87f6 0x2b60568860817f) (w 0x3a600e8bdb0029 0x145c46288cf0c95 0x14e526805281ef 0x11c01689310035)) (q (w 0x1a1437485190a96 0x129c5068a091822 0x4f416984f106e6 0xb4160401b83f2) (w 0xeb40d3402d95fe 0x13c428b80f70696 0x3de0da8584808f 0x1712080c5fd0679)))) (q (q (q (w 0x341e74111826a 0x1c2c1834113801e 0x47e38e86ab06d2 0x20b2095c54b18ad) (w 0x10a408941478486 0x5842b64149882e 0xeea0a5c1f70a36 0x162c4874151841a)) (q (w 0x1fe178807e82cb 0x42019c3830065 0xdcc505401187de 0x63e522893c8307) (w 0x20b4c1690001 0x854000419f846e 0x5e610f8178834f 0x20d9c9c90001))) (q (q (w 0x1a7400041b584e6 0x70e0f080008373 0x12220e4c2bb0001 0x2fa400041cb843e) (w 0x76e10f83de83b3 0x93a0f0cc290001 0x71400041e3843e 0x3e610f80f8838b)) (q (w 0x20f2c21f04a1 0x10ac0894001834a 0xccc26641a58832 0x1120f9c52f0b0e) (w 0x7a42ad41f797a2 0x3961f380e483d3 0x80e14781f905cd 0x1024436839f02a1)))))) (q (q (q (q (q (w 0xc5c18985d107d6 0x233c59088970b6a 0xd0a0a8c8bd0ea6 0x8843cd42098b16) (w 0x5600e8014841b 0x2f1200ec0d101f9 0x8fc0d382850e5a 0xab4566817b047a)) (q (w 0x3f628b85450b6a 0x21fc07e8bd71101 0x314c43d84e717a2 0x20b443a887d000e) (w 0x84c42487fc8427 0x145c12a421390fa 0x307c43e421589d6 0x8561fd82148433))) (q (q (w 0x4d406a822b01dd 0x1e8c61a87ad0f92 0x5843b685490a8e 0x1c8425b88050aca) (w 0x1d1c3a486510df2 0x301c2e982d10e9a 0x139c254884310ee 0x21ec1b9851704ca)) (q (w 0x212443a882d0432 0x35643e821310e6 0x1eb43d18a5d0ed9 0x85443080d50806) (w 0x21cc132821910f6 0x21d4273882d0426 0x1eb206ac87d1092 0x266415c896d134a)))) (q (q (q (w 0xbd40bd80d70d42 0x23a43f88acd12ae 0x1c9c38d869f132a 0x21dc0fc813d189a) (w 0x52c27384a910e6 0x21d443d88810a8a 0x21fc50e8c6b1092 0x20b4109887d01aa)) (q (w 0x1eb419187c881af 0x35c3b687a3186a 0x2204416821310e6 0x21f406a887f18d6) (w 0x50421d80cc81af 0xc8421a8c7b08f2 0xff43d6808d0eda 0x28c08840ef87d6))) (q (q (w 0x6c3b6808d0f5a 0x35c43082d301de 0x21ec44083730a8a 0x35443f8a1d18d6) (w 0x21dc424887509ce 0x20b443e821310e6 0x2362a28c568037 0x2dfa00dc01b0001)) (q (w 0x6c3fe40a38df6 0x35616089ae8037 0x1a06bc2451059 0x1b242fa40ef8392) (w 0x265453483c88223 0x10f42a382f71196 0x84e63f81a88393 0x6a210cc02b0619))))) (q (q (q (q (w 0x25ca0e8cb2703a2 0x2e8c43e421f8846 0x8ae22b872a8443 0x7e400386b30eed) (w 0x6160c280068463 0x16fc08281cb0bb9 0x72e3c087f0820b 0xb4c27380a30d95)) (q (w 0x6a446d40a39836 0x6a62a2899511d2 0x5220b6c16d000d 0x16dc1fa41499862) (w 0x8d6273828a8467 0x8e02b80230f75 0x2e5a02bc85d106d 0x6c049416582ca))) (q (q (w 0x71441685a50127 0x6d60e181b4846f 0xfa0e1c74f0bcd 0x31ec03d4241850a) (w 0x21d40b4803f02ee 0x21ec0f081a7033e 0x182c43988810482 0x16b46058007046e)) (q (w 0x6c3c78147036a 0xddc287407b8b4a 0x114c038810a828f 0x42e0cd800680e3) (w 0x1a0b4c169000d 0x13ec003405180a2 0x69e2208c088337 0xaa0f0c06b10d9)))) (q (q (q (w 0x271a11bcc7f057e 0xd02120c403025e 0x1e42034c0690706 0x4963fb87cb024a) (w 0x91e09a812d0f41 0x312125c177007d 0x25fc003424f8102 0x1d7409d876e84a3)) (q (w 0x4dc09e879084ab 0x6060c08006826f 0x44a10fc60d043d 0x1a089c46908de) (w 0x4dc12a425b983e 0x9561578014826f 0x520f2c50b03c9 0x193c00a427394ce))) (q (q (w 0x9e627882dc84eb 0x520e8c1d503a1 0x13c43ff41d597de 0x80e09482028507) (w 0x1a07ec4e301f9 0x81c0034205840a 0x5ae0b58006840f 0x1a100c201000d)) (q (w 0x15400341ff83fe 0x13e027800680ab 0x1a0c6c18d000d 0x61c003417f82fe) (w 0x1e0cc8006830f 0x1320ccc1810d81 0xc7c18a82c5058e 0x96c42c404d8632))))))) (q (q (q (q (q (q (w 0x8b2026c22d009a 0x132143c85904b6 0x154043428b98ca 0x6b214ac061040a) (w 0xea100c2070402 0x329201dc7590e12 0x634145429787f6 0x8aa0c6c4b300a2)) (q (w 0x17fc138422b88ba 0xa2e0ff8b9e84e3 0xe7c5fa8c310421 0xa660c680ca8423) (w 0x32c064808102a9 0xa6614c85ae82ab 0x9a214dc4b30195 0x86c10042698a8a))) (q (q (w 0x9d2003c23d000e 0x60414342018242 0xa1e4978929043a 0x101a0cac2d30329) (w 0x5fc0e3429d89d6 0x265404a81ba854f 0x91444540958a8a 0x220a0ddc82f0532)) (q (w 0x26542a981bb01de 0xa6444585a70e5e 0x20bc12281d881df 0x3ba0ddc2991116) (w 0x612077c1bb02f6 0x13b407741bb82da 0x6e2077c2991116 0x2c8444781b302d2)))) (q (q (q (w 0x12a425b86fb0e92 0x6ca0dcc51709c6 0x223a0d9c1b902be 0x19d40b4803f0d92) (w 0x95c15582b5033e 0x3bc3c882430366 0x92412d888a807f 0x92a0d9c0ef0f22)) (q (w 0x1cc441416982d2 0x222c0d98889007e 0xfe07787910492 0x1f2c0b481b5033d) (w 0x302c44480ab08a2 0xfc44681c5111e 0x1e4412182491116 0x13c5d2403f81de))) (q (q (w 0x14940b084b682d3 0x9ac2928a7b033f 0x34007804c8367 0x117442f40098012) (w 0x3e35a8af8801b 0xff42ef88a70f4d 0x8140e641b587d6 0x3120dcc16d00c6)) (q (w 0x5b426341c5831a 0x12cc02641d98a72 0x13c0c9404d80a2 0x18c1ad40518302) (w 0x914176882a8303 0x3bc439424589da 0x45608a831081df 0x2b1a124c57b0c61))))) (q (q (q (q (w 0x14cc004424b82f6 0xab603b80088557 0xb92067c04d019d 0x106c00742af8a62) (w 0x9c423b800908d2 0x6e2007c5ff0636 0x14742e941b98a72 0x8ce3e882330d72)) (q (w 0xd6c0e683370711 0x1e42043c063010e 0xe0c00440ef81de 0x1e6405e8792839b) (w 0x11e169804684e3 0x60205ec0bd1061 0x2a5c31c4181840a 0x97a151c1a10546))) (q (q (w 0xa8c11d85fb00b6 0x2ce4093878680b7 0xaee12e8b2484bf 0x13e02780550459) (w 0x97a02ac1790325 0x99452941798276 0x1e9c09187c2845b 0x1fd44384123848e)) (q (w 0x31641568084848f 0xe0400440858286 0x21604f8c59010a 0x27e11d821d019d) (w 0x3ee07d80dd0099 0x257a0adc15b16f5 0xf6212fca930526 0x56e17582f502b6)))) (q (q (q (w 0x99c02d853b0069 0x6140d085bf014e 0x57c0a68086806b 0x7b40fc80910eee) (w 0x26cc49086e90082 0xdcc23e8445068a 0x1dda02dc12d05a6 0x29e0fc80878f46)) (q (w 0x24e40b1802d141d 0x1a6449880911362 0xdcc02d82b90d2e 0x2562016c12d05a6) (w 0x16e1b986e90e3a 0x1e6c01682270121 0x16c4628b830486 0xb4c3ea812d014e))) (q (q (w 0x225c14282a50f36 0x9f426080350d5a 0xfac23e85bf030a 0x32a016c24307f2) (w 0x16e0058035809a 0x9f435640a78f3e 0x29c0168185115a 0x90c1e2802707d6)) (q (w 0xb402d879c805b 0x3c2016c3fb0486 0x324c4af8b850a96 0x6b42ef81af0a2a) (w 0x166c10d817f114e 0xa24142823b047e 0x110c09540a7851a 0x229c2d881588257)))))) (q (q (q (q (q (w 0x5660a0809f0542 0x2c0b1c141019d 0x99e0bd869a835f 0x1c6c04a81a905d6) (w 0x93204ac5450212 0x1d6c13e8063003a 0x83c4ab81430116 0xad408a875d0b7a)) (q (w 0x315c21a809503f2 0xf1401381af0a8a 0xdcc09582430042 0x1c6c6268760803b) (w 0x16bc2a28043038a 0x151407640638efe 0x18c00e8481056e 0xfe41f680eb07d6))) (q (q (w 0x4ac19c401d8486 0x315c130825900c7 0x74223802f025a 0xf1401383f907da) (w 0x761b982430042 0xfac00e82b3014d 0xf1401383f907da 0x761b982430042)) (q (w 0x964147806318ad 0x111c017812d04c2 0x1e6c30b81590faa 0x11f41f58373003a) (w 0xf1401383f907da 0x90c010802d0bc6 0x2dc5498c56803b 0x4b40a6826104b2)))) (q (q (q (w 0x714223828f005e 0x1e640d785af0fa6 0x90c010801d115a 0x761fc83ed005a) (w 0x212031c08112d1 0x273c042408b8286 0x4b43bb87d50102 0x27a042c11d027a)) (q (w 0x256142828f12de 0x110c1b3854f18ad 0x229c07d80c4814f 0x27e0a0809f0542) (w 0x225c29681b9108d 0x2dc1148090816f 0x315c3a983750eee 0x265c549825f039e))) (q (q (w 0x95c113826104b2 0x27c3ea8447005e 0x1e6c04a80a714da 0x22d442b88a10486) (w 0xfe400e8c0b001e 0x1e6a048c3eb07da 0x244042c13b010a 0xba00ec01d1816)) (q (w 0x2543ea80a713b2 0x2284121879b013e 0x22d41f5808510ae 0x165c0ec400f801e) (w 0x225c29685df108e 0x3c0e784e7114e 0x3e00e84e107d6 0x3c45684eb0039))))) (q (q (q (q (w 0x21b2007c01d1802 0x302c00ec00f1886 0x2166358870805f 0x110c09582b10c3d) (w 0x2442048c373036e 0xdcc04884390b76 0x25614280a08123 0xbac04a82670351)) (q (w 0x1c6c38f89b105f6 0xcb40788565086a 0xdcc41f88670122 0x1e3403187c68123) (w 0x4f409d812d0ed6 0x3ac2e4809080c7 0xbc0428abb10d6 0x3e007801d00c6))) (q (q (w 0xbe1b981830915 0x746008c43001d 0x762f88210801f 0xff4031c96510d9) (w 0x21600783eb0f72 0x23cc08084690555 0x2fc3d040918636 0x262c06640958246)) (q (w 0x1e204ac321012a 0x324c02183d70d52 0x13404a8435170a 0x2c0a5837305a6) (w 0x31ac27182470a8a 0x1ea41fc80730f62 0x302c1fe87b70f66 0x41429d81e28087)))) (q (q (q (w 0x40435685fd0226 0x90c3be407991e6 0x2140f083fd0086 0x1e2007c243001e) (w 0x259400740438122 0xfec031400f87d6 0x18e1f5800f1166 0x292c2d6801d0c29)) (q (w 0x90c0f0401d88fa 0x3c031801d07f6 0x111c147808c80f3 0x21bc011812d005a) (w 0x22bc2758373003a 0xb6007806300f2 0x1f5c12181af0f39 0x7403c8023005a))) (q (q (w 0x18c12d800f00c6 0x76238847a801f 0x2e62011c0ff0399 0x117c24d8397188a) (w 0x259419d402d8c0a 0x18c4b2827e80c7 0x684148407987d6 0x9a43ef876e810b)) (q (w 0x1342a280cd029a 0x31ac271888f0016 0x22240cb80731106 0x2365e8800f1816) (w 0x2222048c00f032d 0x1dbc2d784cb032a 0x1cc44180c9029a 0x3c04680830122))))))))) (q (q (q (q (q (q (q (q (w 0x297c561407980f2 0x51423086ff07ae 0x1e4c1478b348123 0x217403982430efe) (w 0x24617c809104ca 0xbe4048802d0c4d 0x53c00580ce8123 0x23404180790122)) (q (w 0xa9a03cc00f07d6 0xc6018823f03b2 0xb424d82530045 0x20a011c60508be) (w 0x1ec2016c19717a2 0xbe43db807301fa 0x8c01684090f7a 0x3c1f58063032e))) (q (q (w 0x704016c05b00f2 0x18c007810280c7 0x29dc0f14079805a 0xa7c0068008811b) (w 0x8ea006c60d0066 0x87c046853306a2 0x3430684610456 0x54c127400d8bc6)) (q (w 0xcc09887768067 0x48421a88ad04c6 0x23623087d5051e 0xd2048ca4b10d9) (w 0xfac006808d0662 0x222c03180790f72 0x152006c00f005a 0x1c173821703da)))) (q (q (q (w 0x8445fc8ac314ee 0x1f54147839f0bc6 0x1f5401e812117ea 0x10d422e84610456) (w 0x21b4131800f1116 0x1ee400688b30812 0x21b4525802d00f2 0x1ee400688b30812)) (q (w 0x542003c02d00f2 0x118411587d5051e 0x292c4568263086a 0x22cc204886d000e) (w 0x222c03c87b9001a 0x242003c00f005a 0x117c1e888b30812 0x1e43dc8007116a))) (q (q (w 0xfac007802d1116 0x20bc1fd883a800f 0xcb4001400d9056 0x3c40448c570b7a) (w 0x1f0c1b98ae5024e 0x10d4256801d05b6 0xea001c8370a8a 0xdcc5fa82eb1432)) (q (w 0x138c41782cd086a 0x20dc001800f9062 0x2ff4525882f0f0e 0x172412d800707d6) (w 0x1ba449880d48007 0x122c17782f50092 0x13ac1b9802f1366 0x5dc12881c6803b))))) (q (q (q (q (w 0x2a04027402d8f86 0xa2c0b4807d0742 0x19442381ff00ea 0x1f0c3b38b19010a) (w 0x7408e81270272 0x20dc419882f086a 0xf4c2cc81b4805f 0x111c016c02d0342)) (q (w 0x14541fc8833003a 0x13ac1b984a9118e 0x49c016401d8a8a 0x231c28a802f003a) (w 0x1cc4f188310952 0x1e1c1f5837309d6 0x1e9c41b854507f2 0x76415882f07fa))) (q (q (w 0x70a016c1ff04ed 0xc00e402f8a8a 0x24d2001c25b000e 0x29bc3a988c503ce) (w 0x2ff42d48435059a 0x3430a85b51496 0x1c1f5883b106e 0xfec435401d8bc6)) (q (w 0xdc01d403d915e 0x2cf401b403b8356 0x96c001801c806f 0x1ab413e81848007) (w 0x1c1f5883d0086 0xfac4b2800c803b 0xe0018007003a 0x16f428d81d30075)))) (q (q (q (w 0x22462b86e70dde 0x1514245891101e2 0x1c41c401d89c6 0xea001c0030077) (w 0x14a021c00303ee 0x231c3818b3d0172 0x145c0238189023e 0x1cc41889e30952)) (q (w 0x1514413883305b6 0x8c41e85b5106e 0x292c415840507e6 0x322401b404787d6) (w 0x145c0e58acd14ae 0x2934039883109c6 0x1d4c3aa88cf0e0a 0x16d402384351916))) (q (q (w 0x20cc41b85450086 0xec0118007107a 0xec17c83eb0006 0x259441540038006) (w 0x1c41783eb07fa 0xaa4223801c8047 0x1341b989690f86 0x302c41e88370016)) (q (w 0x1e9c4b2800d18d6 0xfac03988310046 0xec003882f1066 0x102436d400b8006) (w 0x25945e8882b008a 0xc01d800b07d6 0xfa41974003800e 0x2e1b3838c800f)))))) (q (q (q (q (q (w 0x257a006c05b0419 0x24c446782bb0802 0x19dc63f81fa803b 0x1c845c28acd0ad2) (w 0x19c2011c519132a 0xc44566895718fe 0x10e44ca88e90e42 0xecc36286cb0886)) (q (w 0xb4c2a283731836 0xee1368240806f 0x62c646801d1021 0x2654474872103a2) (w 0x110c21c82d3059e 0x304437486e70dda 0xdcc4f381651306 0x20da00ec4eb0a8a))) (q (q (w 0x25e40f340438486 0x32022c2d30772 0x3c1dd404780e6 0x1b9a007c42d1496) (w 0x12627589e704d2 0x12409d800f1445 0x16b4086839f08fa 0xc02381710b92)) (q (w 0x8c365400f801a 0xecc46381610d8a 0x4e425480a31836 0x90c00e883113c6) (w 0x13ac1b9854518aa 0x4ec4c1401d813a 0x1cc00e884b107a 0xdcc013800f013a)))) (q (q (q (w 0x10c001800d078a 0x3c23e8464801f 0x5244b2400f801a 0x10d40ad401d873e) (w 0x120c507800b16de 0x9a435486c50dce 0x231c28c8037012e 0x52c00e878d05a6)) (q (w 0x8402387930952 0x1e1c2a284eb0f2a 0x3c3cc879f06e6 0x11f400684650006) (w 0x2c635800c8017 0x1c845d38006801f 0x97413588c5119e 0x279c5b086e90dda))) (q (q (w 0x1e28b84a906e6 0x20c400381791495 0x90c413883b05b6 0x2f441540078bc6) (w 0x11c00382431076 0x15c007800b0006 0x1d74028834c800f 0x2e1c402815f03da)) (q (w 0x1d2437c8721183a 0x1e343c38ca50e8e 0x11c3c982710a2e 0x13ac1b9800f0f3a) (w 0x1e00180070f32 0x2f443c88bd102e5 0x23ba005c00d000e 0x151428b83e30172))))) (q (q (q (q (w 0x13ac418883d001f 0x20c0398243003b 0x1dfc14786728047 0x27743a0809b11d2) (w 0x1e443cf878704ca 0x9e02b80830046 0x2c0138bd702e5 0xde0068003000e)) (q (w 0xdc023cbd70f21 0xc003800b004e 0x2740224027801a 0x3c0398792806f) (w 0xc011879f09d6 0x34003800b0106 0x24540b9400f80ae 0x76c02240238336))) (q (q (w 0x20c2022c8631106 0x11201bc82b006e 0x8e023802317ae 0x3c0118bd71111) (w 0xc0058083004e 0x96c02d8007001a 0x92c1d74003801a 0x3da003c545132a)) (q (w 0x1d5c5548c89016a 0x1c1c3a086f50e36 0x12a400383dd089a 0x145c2da80ab0962) (w 0xbdc226873e8017 0xf2c4d68c8a801b 0xba007c39508a2 0x257c02c85cb06de)))) (q (q (q (w 0xdac48d40238b6a 0x11dc5b340278392 0x120c00b811a805f 0x2a743bb401786e6) (w 0x277c022c6e70132 0x225a023c8b5087e 0x82c2a984e10062 0x11411f817b132a)) (q (w 0x1f544598047050a 0x20e409a832302ba 0xc43e88b5087e 0x28e40674031841a) (w 0x26404340458282 0x1143ea81330dce 0x20e4178825510da 0xc43e88b5087e))) (q (q (w 0xc601887b9041a 0xd6c01282e10711 0x81414a806102d6 0x81c2b8810a808f) (w 0x61464e8a2d1652 0x8ec10e821b0b36 0x126494817f054a 0x19c43682e10049)) (q (w 0x12421a82cb03aa 0x6140bd84b302d6 0x834012c929050e 0x98c001887d0062) (w 0x2cc25740499072 0xaf403f89b7073a 0x215c17888b90442 0x232c1b9887d0882))))))) (q (q (q (q (q (q (w 0x1bac4d8840d00a3 0x22b41b98a950dce 0x20e402487d5026a 0x24f2029c00310fa) (w 0x15609a84030412 0x17fc02cc0e10309 0x15541c787b480c3 0x17fc0308107037a)) (q (w 0x9d443680551166 0x4d4018805305e2 0x20e402487d50882 0x142024c00310fa) (w 0x2a5437386eb1362 0x114028c7d5025a 0x1ee443e883906b2 0x103445683730092))) (q (q (w 0x142029c003041a 0x14c4598265004a 0x20e4018820d081a 0x22b41b9800310fa) (w 0x14e040808a80a3 0x130a017c42d005d 0x42c0c984e102f6 0x139c16b8b7e80ab)) (q (w 0x5b411788970152 0x18610680bb02be 0x26dc16684e706c5 0x154020818d0612) (w 0x162c2e7851500c2 0x6141e482070b26 0x231446788cb1362 0x1bac05880b30c6a)))) (q (q (q (w 0x28c437986e90dce 0x9941d583751486 0xbc441c802f1166 0x1f54220803100a2) (w 0x83402487b9008a 0x1ee4043800310fa 0x1f52017c20d0092 0xc41068025034e)) (q (w 0x5413283fb072a 0xc43e802f10da 0xe402940259072 0x4b43bb87d5054a) (w 0x1ee40288025027a 0x20e4018820d0092 0xbe065820c804b 0x6140d180e50779))) (q (q (w 0x22cc5798031916a 0x8741188735011e 0x484017804d0746 0xc43e87b904c6) (w 0x224c3ea8839115a 0x834012888b10da 0x834012888b187a 0x9bc1128ca48073)) (q (w 0x26144ca874b081a 0x16242db85b90d8a 0x215c204827314e2 0x5441c8395115a) (w 0x116001887d0072 0x1261068025015d 0x124020808102e9 0x22d4106800310fa))))) (q (q (q (q (w 0x1a6417889ba8093 0x4a41bb82850502 0x20410e87770476 0x9940628041009a) (w 0x53c001887d002a 0x1f5410680251116 0x1ee4024840d03d6 0x222c01c8839008a)) (q (w 0xe6456820d004a 0x102c0fa865500dd 0x11443638af30eb6 0x257a022c28f15ee) (w 0x7d432a80710c5a 0x1d4c1fb840b03de 0x1b1c2da8af30eb6 0x994094828f15ee))) (q (q (w 0x53c3dc80310093 0x23c06488b301a2 0xe8c10e87770e6a 0x1f54017804d0102) (w 0x21f445088571126 0x834012888b0006 0x1c042a940319072 0x17444b82d309ce)) (q (w 0x63411d817b02ee 0x374047859d1332 0x9cc3ea88290f72 0x20e401285b509a6) (w 0xc44368015072a 0x134178821d0082 0xc43e820d005e 0x14e0f982ae80a3)))) (q (q (q (w 0x6fc07380690e55 0x1ee4071805305d2 0x1f5410381870402 0xd4c0c2818d047a) (w 0x87402888b50c0e 0xd64017804d0966 0x21f441c803110da 0x834012888b0006)) (q (w 0x100c4e340258072 0xc743cc402f84da 0x1ec28881190486 0x20ba018c0250006) (w 0x1ec0188039807e 0x21ca018c0250006 0xc423240398072 0xc60128299004a))) (q (q (w 0xfe5af858902dd 0x92028c1191079 0x1e1a029c03118d6 0x20c202ac12f026a) (w 0xfc01d405d80e6 0xbc41b9812f018e 0x84a01dc40309d6 0x1c843e285cb0c52)) (q (w 0x16dc2dc851f132a 0x234437386ed0b12 0x100c246802f01ea 0xdcc275812f04da) (w 0x6c421878f10fe 0xea01fc00310f6 0xee121883b104e 0x26543908c7f09ad)))))) (q (q (q (q (q (w 0x1bb421e85cb0c52 0x16e428f851d0dce 0x3d424680170b12 0x9b4201802f0022) (w 0x13ac01d80210f3a 0x15c02a837305e2 0xa1a017c053007e 0xbc01881550536)) (q (w 0x17ec1518b28805f 0xa942cd821b043a 0x10d422087a1125e 0x82c39082368077) (w 0x26dc24586e70dda 0xbc41b98011004e 0x93c0be401189d6 0x5c1ff8011023a))) (q (q (w 0x1df43d3822d0076 0x1eec3d487b30a7e 0xc01787ad0f6e 0xe2008c0530062) (w 0x24a008c0110006 0x2a743bd40278006 0x20b2017c79f0fb2 0x2c41e40318006)) (q (w 0x1cc5eb8935003a 0x9441988270b5e 0xe65eb883c803b 0xc40fb82db0039) (w 0x4441b801d804a 0x6e00d878e8077 0x9201fc2430075 0xcc3b8405383ee)))) (q (q (q (w 0x224c3e684510406 0x23f202ac4bf0f26 0x67c55485030472 0x1c6c46288cf132a) (w 0x7e40a382790e3a 0x12a428b80330ef6 0x2f5c02a879f1136 0x13ac178802100e6)) (q (w 0x6c131802500ab 0xec00880530006 0x7bc0364057807e 0x2c405980d3003e) (w 0x1240d9875305ce 0x2bdc1478121008a 0x1f4c3ba85b508a2 0x11f44498033084a))) (q (q (w 0x12a4273889d04c6 0x1e640298073112a 0xfc010801b00ae 0x4401280030076) (w 0xce0298010803f 0x2f5c3d884bf0f79 0xc3d682f100e6 0x4401980250f4e)) (q (w 0x21fa008c01f0f6e 0x144417401f80f6 0x10b402c4033803e 0x4401989031076) (w 0x544158003004a 0xce0018025003e 0xee02f804701f1 0x58a01fc2430065))))) (q (q (q (q (w 0x4043cf87d908f2 0xcac21a8045885a 0x442024c31d021e 0x145438d85650a86) (w 0x17f4479837b01c2 0x4b409e802f0b7e 0x13ac18e83730092 0x4da024c42d05e2)) (q (w 0xcdc19f828b0192 0x4740ef84750012 0x17f4052842d11e6 0x32409240098b7e) (w 0x110402240098012 0x640024053886a 0x22e433082bd073a 0x1bac465807f1362))) (q (q (w 0x26dc24580290dce 0x161b984eb05e2 0x4f40228009005d 0x14c002811d025a) (w 0x7c010831d0092 0xfc07780250022 0x43a004c0330006 0x1f5c0968441000a)) (q (w 0x3bc004879d0362 0x7c008803f0042 0x260198003004a 0xd5a00cc0730159) (w 0x7c00a886f04fe 0x2401f80250006 0x1e6406d80348013 0x24457886b007e)))) (q (q (q (w 0x9400f80150022 0x2601281f70006 0x560188119105d 0x8a411186690c51) (w 0x1aa409c80c314d6 0xbc4025830d1362 0x30340098286803f 0x67406c8a4d003e)) (q (w 0x1a443268b5906f2 0xc4446788cb132a 0xc341ff86ab0d52 0x3ac09c804b136a) (w 0xbc415280090022 0x13c01d81988027 0x7c17183bc803f 0xb200fca39054a))) (q (q (w 0x45c06f81ad01e6 0x7c0d280770302 0x4c3b38b15009e 0xb6c3e182a51472) (w 0x3ac413883300a2 0x4400480150b92 0x110421e8437086a 0xcaa009c3730062)) (q (w 0x11c1434005800a 0x1d9c51c804f030a 0x47409381390f86 0x4c5d98051000a) (w 0x4e41780110062 0x560f288ed03b9 0x4e02182430025 0x7e3c381b10f85)))))))) (q (q (q (q (q (w 0x154c18685490055 0x1d1c4ca89b104f6 0xbc42408ca50e82 0x1f32015c51706e6) (w 0x2d82016c7930362 0x133c331802b17aa 0x12a414182cd05a2 0x9940108073005a)) (q (w 0x94275801505e2 0x6c0778441003e 0x2400880130006 0x840968004803f) (w 0xfac1c9811a800b 0xa0c16683c3077e 0xbc403988310952 0xb6039802c8057))) (q (q (w 0xb42548a590505 0x1400b82f107d6 0x44012802b04ca 0x4c07780090036) (w 0xd2002c01f0006 0x11040c783eb188e 0x9940d887d3025a 0x443cc8009106e)) (q (w 0x3bc00d8005157e 0x74002c0030026 0x6a00bc2430027 0x4c132801700aa) (w 0x1400480250006 0x20dc61e885c8027 0x1600880050026 0x218410a807310e9)))) (q (q (q (w 0xc004802510e6 0x1740124013800a 0x8d44bc8938802f 0xc00c8395013a) (w 0x1400980170a2e 0x922009c0250012 0x11043c387c315aa 0xe5408d883d086a)) (q (w 0x6c03583fb063a 0x94001801301de 0x4e00280090022 0x147c14b40178486) (w 0x113c4c281670e96 0x661fd826501d2 0xaec28f858903f9 0x233c38382970ba2))) (q (q (w 0x13ac13286d30dae 0x10dc1b983d5059e 0x761fd83950236 0x26542e885891941) (w 0xc3435586a9119e 0x55c00e8c790052 0xc4432d86630032 0xb5421b843d099e)) (q (w 0xfec1ea811b059e 0xdcc00a806b072a 0x8413284eb05e2 0x240098005004a) (w 0xc00b801b01de 0xc10a80ac8027 0x242568005004a 0xc00b80ef0026))))) (q (q (q (q (w 0x1403580248027 0x5e0098836802b 0x129c3ba8761049d 0x133200cc6e90c46) (w 0x27bc44a819b0376 0x18bc14b82cd0a2a 0x22c400c8931119e 0x440758abf04aa)) (q (w 0x21ec4358395007a 0x217401282650006 0x242e48889002e 0x20aa001c013000a) (w 0x31240f44013800a 0xa9425085f90b36 0x5e30284670322 0x75c117825d0045))) (q (q (w 0x1d6416486730b22 0x31e436b86d90e0e 0x293416a8167181a 0x1d0433d80c10cb6) (w 0x3400387d10622 0x5c41e85b50016 0x13ac1ca8b650f86 0xfac413809d05e2)) (q (w 0xe2005c3f3080a 0x1c41e400f801e 0x239c0cd86c5122a 0x5e04e84eb006e) (w 0x3c00b88330015 0xc0098031000a 0x1601280110012 0xc07586db0f0d)))) (q (q (q (w 0x9c002c0050022 0x3e12180048017 0x158c10c4013802a 0x324c14e82b903e2) (w 0x13ac11986630d12 0xea432b813f03ca 0x2f1452682fb189a 0x1d04354871b13ba)) (q (w 0x3422480070d2a 0x13ac17880ab09a6 0x84132847d01d6 0x4c2a285b5072a) (w 0xc002800b001e 0x1e7a002c0110012 0x1e7a003c14f17ae 0x3c0038bd70192))) (q (q (w 0x1401280110006 0x1e62003c043000b 0x1c3cc814f0192 0x96c0088003000a) (w 0x1648c8003804a 0x1fe2003c0d70005 0x104026830b0746 0x1ce44f580cb000a)) (q (w 0x1427682f10b4e 0xa003c0070006 0x12001c007048a 0x800300b6) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h20 h28 h36 h44 h51 h58 h59 h64 h74 h75 h81 h91 h96 h100 h108 h115 h122 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570249 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4028 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1215,Z2344,Z3293⟩,⟨⟨Z402,Z4132,Z402,Z402⟩,(R Z1548 u96 96),Z2439,Z3568⟩,⟨Z724,(R u36 Z1821 36),(R (R Z2697 u100 100) u115 115),Z3784⟩,⟨(R u91 Z970 91),Z2047,Z2908,Z3920⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4047,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u28 Z1290 28),Z2368,Z3321⟩,⟨⟨Z477,Z4156,Z477,Z477⟩,(R u91 Z1596 91),Z2485,Z3620⟩,⟨Z780,(R u101 (R Z1904 u69 69) 101),Z2769,Z3829⟩,⟨(R u85 Z1060 85),(R u121 Z2096 121),(R u121 Z2944 121),Z3940⟩⟩,⟨⟨⟨Z141,Z4082,Z141,Z141⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2389,Z3427⟩,⟨(R u28 Z573 28),(R u37 (R u1 Z1677 1) 37),Z2583,Z3680⟩,⟨Z804,Z1957,Z2804,Z3873⟩,⟨(R u85 Z1107 85),(R (R Z2168 u74 74) u122 122),(R u121 Z3137 121),Z3964⟩⟩,⟨⟨⟨Z285,Z4114,Z285,Z285⟩,Z1511,Z2415,Z3500⟩,⟨Z648,Z1756,Z2647,Z3746⟩,⟨Z901,(R u101 Z1998 101),Z2869,Z3897⟩,⟨(R u85 Z1166 85),(R u101 Z2304 101),(R Z3210 u122 122),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4032 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1227,Z2348,Z3301⟩,⟨⟨Z406,Z4137,Z406,Z406⟩,Z1557,(R Z2459 u64 64),Z3593⟩,⟨Z747,(R (R u36 Z1840 36) u44 44),(R u37 (R u21 Z2719 21) 37),Z3791⟩,⟨Z1019,(R Z2058 u100 100),(R u57 Z2923 57),Z3926⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4066 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u28 Z1300 28),Z2372,Z3327⟩,⟨⟨Z481,Z4160,Z481,Z481⟩,(R Z1603 u96 96),(R u57 (R u51 Z2490 51) 57),Z3652⟩,⟨Z785,(R u37 Z1910 37),Z2777,Z3833⟩,⟨(R u85 Z1068 85),(R u121 Z2109 121),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3947⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4087,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u28 Z1413 28),Z2394,Z3441⟩,⟨(R (R (R (R Z614 u74 74) u75 75) u92 92) u108 108),(R u101 (R u65 Z1703 65) 101),(R Z2591 u122 122),Z3710⟩,⟨Z810,(R u37 Z1969 37),(R u51 Z2813 51),Z3877⟩,⟨(R u85 Z1111 85),(R (R Z2191 u44 44) u59 59),Z3158,Z3971⟩⟩,⟨⟨⟨Z293,Z4119,Z293,Z293⟩,Z1516,Z2420,Z3517⟩,⟨(R Z670 u69 69),(R Z1762 u100 100),(R u51 Z2652 51),Z3759⟩,⟨Z920,(R u36 Z2017 36),(R Z2884 u64 64),Z3904⟩,⟨(R u85 Z1170 85),Z2325,(R (R Z3234 u59 59) u64 64),Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4037,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u57 Z1254 57),Z2356,(R Z3312 u96 96)⟩,⟨⟨Z463,Z4142,Z463,Z463⟩,Z1569,Z2465,Z3612⟩,⟨Z770,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101),Z3817⟩,⟨Z1034,(R Z2063 u100 100),(R u57 Z2927 57),Z3931⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4071 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1336 u92 92) u122 122),Z2376,Z3333⟩,⟨⟨Z525,Z4164,Z525,Z525⟩,(R u28 Z1611 28),Z2551,Z3658⟩,⟨Z791,(R u37 Z1915 37),Z2792,Z3859⟩,⟨(R u21 Z1077 21),(R (R Z2138 u44 44) u58 58),(R (R (R Z3103 u92 92) u108 108) u123 123),Z3953⟩⟩,⟨⟨⟨Z175,Z4094,Z175,Z175⟩,(R u85 Z1478 85),Z2401,Z3458⟩,⟨Z618,(R u36 Z1724 36),(R u51 Z2606 51),Z3716⟩,⟨Z818,(R u37 Z1974 37),(R u51 Z2824 51),Z3881⟩,⟨(R u21 Z1130 21),(R (R Z2217 u108 108) u123 123),(R (R Z3181 u58 58) u64 64),Z3976⟩⟩,⟨⟨⟨Z309,Z4123,Z309,Z309⟩,Z1532,Z2426,Z3525⟩,⟨Z697,(R u51 (R u36 Z1773 36) 51),(R u36 Z2659 36),Z3763⟩,⟨Z924,Z2025,Z2890,Z3910⟩,⟨Z1191,Z2333,Z3247,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4042,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1271 121),Z2362,(R Z3316 u96 96)⟩,⟨⟨Z472,Z4146,Z472,Z472⟩,(R Z1578 u27 27),Z2476,Z3616⟩,⟨(R Z775 u75 75),(R u101 Z1894 101),Z2765,Z3824⟩,⟨(R Z1040 u92 92),(R u57 Z2074 57),(R u121 Z2940 121),Z3936⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4076 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2385,Z3395⟩,⟨(R Z538 u27 27),(R Z1630 u64 64),(R Z2565 u58 58),Z3665⟩,⟨Z795,(R u101 Z1936 101),Z2797,Z3863⟩,⟨(R u21 Z1083 21),(R (R Z2143 u44 44) u58 58),(R u57 Z3112 57),Z3958⟩⟩,⟨⟨⟨Z184,Z4098,Z184,Z184⟩,Z1501,Z2411,Z3488⟩,⟨(R Z640 u5 5),Z1729,(R u51 Z2617 51),Z3722⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1987 101),Z2842,Z3885⟩,⟨(R u21 Z1142 21),(R (R Z2222 u75 75) u123 123),(R Z3205 u122 122),Z3980⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4128,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1544,Z2432,Z3560⟩,⟨(R Z719 u74 74),(R u51 Z1785 51),Z2686,Z3778⟩,⟨(R Z934 u81 81),Z2031,Z2902,Z3916⟩,⟨Z1202,Z2340,(R Z3262 u123 123),(R Z4021 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4029 u20 20),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1218,Z2345,Z3295⟩,⟨⟨Z403,Z4133,Z403,Z403⟩,(R Z1550 u96 96),(R (R Z2456 u44 44) u64 64),Z3569⟩,⟨Z730,(R u36 Z1824 36),Z2700,Z3786⟩,⟨(R (R Z985 u81 81) u115 115),Z2051,Z2909,(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4048,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u28 Z1291 28),Z2369,Z3322⟩,⟨⟨Z478,Z4157,Z478,Z478⟩,(R u91 Z1597 91),(R Z2486 u108 108),Z3632⟩,⟨Z781,(R u37 Z1906 37),Z2770,Z3830⟩,⟨(R u85 Z1062 85),(R u121 Z2100 121),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4083,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u28 Z1406 28),Z2390,Z3428⟩,⟨(R Z587 u44 44),(R u37 (R u1 Z1678 1) 37),Z2586,Z3689⟩,⟨Z805,(R u37 Z1959 37),Z2806,Z3874⟩,⟨(R u85 Z1108 85),(R (R (R Z2169 u74 74) u108 108) u122 122),(R u121 Z3138 121),(R Z3966 u96 96)⟩⟩,⟨⟨⟨Z287,Z4115,Z287,Z287⟩,Z1512,Z2416,Z3501⟩,⟨Z651,Z1758,(R u51 Z2648 51),Z3752⟩,⟨Z903,(R u101 Z2000 101),Z2875,(R Z3900 u20 20)⟩,⟨(R u85 Z1167 85),(R u101 Z2307 101),Z3211,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4033 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1230 u96 96),Z2349,Z3302⟩,⟨⟨(R u1 Z408 1),Z4138,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1561,(R (R Z2460 u44 44) u64 64),Z3596⟩,⟨Z748,(R (R u36 Z1842 36) u44 44),(R u37 (R u21 Z2720 21) 37),Z3810⟩,⟨Z1022,(R Z2059 u100 100),(R u57 Z2924 57),Z3927⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4068 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u28 Z1302 28),Z2373,Z3328⟩,⟨⟨Z516,Z4161,Z516,Z516⟩,(R u28 Z1607 28),(R (R Z2537 u81 81) u115 115),Z3653⟩,⟨Z786,(R u37 Z1911 37),Z2778,Z3835⟩,⟨(R u85 Z1073 85),Z2117,(R (R (R Z3100 u92 92) u122 122) u123 123),Z3950⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4088,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1458 21),Z2395,Z3447⟩,⟨(R (R (R (R Z615 u74 74) u75 75) u92 92) u108 108),(R u101 (R u65 Z1704 65) 101),(R Z2592 u122 122),Z3712⟩,⟨Z812,(R u37 Z1970 37),Z2814,Z3878⟩,⟨(R u85 Z1112 85),(R (R Z2193 u44 44) u59 59),Z3166,Z3972⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4120,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1518,Z2421,Z3519⟩,⟨Z671,Z1765,(R u51 (R u36 Z2653 36) 51),Z3760⟩,⟨Z921,Z2019,(R Z2885 u64 64),Z3907⟩,⟨(R u85 Z1171 85),Z2329,(R (R Z3236 u59 59) u64 64),Z4009⟩⟩⟩,⟨⟨⟨⟨Z35,Z4039,Z35,Z35⟩,(R Z1256 u27 27),Z2358,(R Z3313 u96 96)⟩,⟨⟨Z465,Z4143,Z465,Z465⟩,Z1573,Z2470,Z3613⟩,⟨(R Z772 u75 75),(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101),Z3820⟩,⟨(R Z1036 u92 92),Z2064,(R u57 Z2928 57),Z3932⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4073 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),Z2379,Z3337⟩,⟨⟨Z530,Z4165,Z530,Z530⟩,(R u28 Z1612 28),Z2560,Z3660⟩,⟨Z792,(R u101 Z1932 101),Z2793,Z3860⟩,⟨(R u21 Z1080 21),(R (R Z2140 u44 44) u58 58),Z3105,Z3955⟩⟩,⟨⟨⟨Z178,Z4095,Z178,Z178⟩,(R u85 Z1481 85),Z2402,Z3460⟩,⟨Z621,(R u36 Z1726 36),(R u51 Z2607 51),Z3718⟩,⟨Z821,Z1983,Z2830,Z3882⟩,⟨(R u21 Z1131 21),(R (R (R Z2219 u75 75) u108 108) u123 123),(R (R Z3184 u58 58) u64 64),Z3977⟩⟩,⟨⟨⟨Z331,Z4124,Z331,Z331⟩,Z1533,Z2427,Z3546⟩,⟨Z706,(R u36 Z1774 36),(R u36 Z2661 36),Z3764⟩,⟨Z925,(R u36 Z2028 36),Z2896,Z3913⟩,⟨Z1192,Z2335,(R Z3258 u123 123),(R Z4017 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4044,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u121 (R u91 Z1274 91) 121),Z2365,Z3317⟩,⟨⟨Z474,Z4147,Z474,Z474⟩,(R u91 Z1591 91),(R Z2482 u108 108),Z3617⟩,⟨(R Z776 u75 75),(R u101 Z1895 101),Z2766,Z3826⟩,⟨(R Z1041 u92 92),(R u57 Z2076 57),(R u121 Z2941 121),Z3937⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4077 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2386,Z3412⟩,⟨Z565,Z1659,(R Z2566 u58 58),Z3666⟩,⟨Z796,(R u101 Z1937 101),Z2799,Z3864⟩,⟨(R u21 Z1085 21),(R (R Z2164 u108 108) u122 122),(R u57 Z3117 57),Z3959⟩⟩,⟨⟨⟨Z258,Z4099,Z258,Z258⟩,Z1504,Z2412,Z3491⟩,⟨(R Z643 u5 5),Z1732,(R (R u51 Z2618 51) u59 59),Z3724⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1988 101),(R Z2855 u115 115),Z3886⟩,⟨(R u21 Z1144 21),Z2276,(R Z3206 u122 122),(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z379,Z4129,Z379,Z379⟩,Z1545,Z2434,Z3563⟩,⟨(R Z720 u74 74),Z1809,Z2688,Z3780⟩,⟨Z936,Z2035,Z2903,Z3917⟩,⟨(R Z1203 u20 20),Z2341,(R Z3263 u123 123),(R Z4023 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4030 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1220,Z2346,Z3296⟩,⟨⟨Z404,Z4135,Z404,Z404⟩,Z1553,(R Z2457 u44 44),Z3570⟩,⟨Z731,(R u36 Z1830 36),(R u37 (R u21 Z2710 21) 37),Z3787⟩,⟨Z1016,Z2052,Z2910,Z3923⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4049,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1296,Z2370,Z3325⟩,⟨⟨Z479,Z4158,Z479,Z479⟩,(R u91 Z1598 91),(R Z2487 u108 108),Z3633⟩,⟨Z783,(R u37 Z1907 37),Z2771,Z3831⟩,⟨(R u85 Z1064 85),(R u121 Z2102 121),Z3052,Z3944⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4084,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u28 Z1407 28),Z2391,Z3430⟩,⟨(R (R (R Z612 u74 74) u75 75) u92 92),(R u101 (R u65 Z1692 65) 101),(R Z2588 u122 122),Z3707⟩,⟨Z807,(R u37 Z1960 37),(R u51 Z2811 51),Z3875⟩,⟨(R u85 Z1109 85),Z2170,(R u121 Z3143 121),Z3967⟩⟩,⟨⟨⟨Z288,Z4116,Z288,Z288⟩,Z1513,Z2417,Z3505⟩,⟨(R Z668 u69 69),(R Z1760 u100 100),(R u51 Z2649 51),Z3756⟩,⟨(R Z904 u20 20),Z2011,(R Z2880 u64 64),Z3901⟩,⟨(R u85 Z1168 85),(R u101 Z2310 101),(R (R Z3232 u59 59) u64 64),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4035 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1235,Z2353,Z3304⟩,⟨⟨(R u1 Z411 1),Z4139,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1562,(R (R Z2461 u44 44) u64 64),Z3608⟩,⟨Z749,(R (R u36 Z1843 36) u44 44),(R u101 (R u85 Z2736 85) 101),Z3811⟩,⟨Z1025,(R Z2060 u100 100),(R u57 Z2925 57),Z3929⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4069 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1305,Z2374,Z3330⟩,⟨⟨Z519,Z4162,Z519,Z519⟩,Z1608,Z2541,Z3654⟩,⟨Z787,(R u37 Z1913 37),Z2790,Z3854⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2124,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z3951⟩⟩,⟨⟨⟨Z172,Z4092,Z172,Z172⟩,Z1470,Z2399,Z3449⟩,⟨(R (R (R Z616 u75 75) u92 92) u108 108),Z1712,(R Z2593 u122 122),Z3713⟩,⟨Z814,(R u37 Z1971 37),Z2815,Z3879⟩,⟨Z1128,(R (R Z2194 u44 44) u59 59),(R (R Z3179 u58 58) u64 64),Z3973⟩⟩,⟨⟨⟨Z305,Z4121,Z305,Z305⟩,Z1519,Z2424,Z3521⟩,⟨Z678,(R u36 Z1770 36),(R u51 (R u36 Z2655 36) 51),Z3761⟩,⟨Z922,(R u36 Z2022 36),Z2886,Z3908⟩,⟨Z1182,Z2330,(R Z3237 u59 59),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4040,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 (R u91 Z1265 91) 121),Z2359,(R Z3314 u96 96)⟩,⟨⟨Z466,Z4144,Z466,Z466⟩,(R Z1574 u27 27),Z2471,Z3614⟩,⟨(R Z773 u75 75),(R u101 Z1890 101),Z2753,Z3821⟩,⟨(R Z1037 u92 92),(R u57 Z2067 57),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3934⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4074 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),Z2382,Z3339⟩,⟨⟨(R Z533 u27 27),Z4166,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u28 Z1617 28),(R Z2562 u58 58),Z3661⟩,⟨Z793,(R u101 Z1933 101),Z2794,Z3861⟩,⟨(R u21 Z1081 21),(R (R Z2141 u44 44) u58 58),(R u57 Z3106 57),Z3956⟩⟩,⟨⟨⟨Z179,Z4096,Z179,Z179⟩,Z1496,Z2406,Z3467⟩,⟨Z622,(R u36 Z1727 36),(R (R u51 Z2615 51) u59 59),Z3719⟩,⟨(R Z827 u96 96),(R u101 Z1985 101),Z2840,Z3883⟩,⟨(R u21 Z1133 21),(R (R (R Z2220 u75 75) u108 108) u123 123),Z3200,Z3978⟩⟩,⟨⟨⟨Z334,Z4125,Z334,Z334⟩,Z1536,Z2428,Z3547⟩,⟨Z713,(R u51 (R u36 Z1775 36) 51),(R u36 Z2664 36),Z3775⟩,⟨Z927,(R u36 Z2029 36),Z2897,Z3914⟩,⟨Z1196,Z2336,(R Z3259 u123 123),(R (R Z4019 u20 20) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4045,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 (R u91 Z1277 91) 121),Z2366,Z3318⟩,⟨⟨Z475,Z4154,Z475,Z475⟩,(R u91 Z1592 91),(R Z2483 u108 108),Z3618⟩,⟨Z777,(R u101 Z1896 101),Z2767,Z3827⟩,⟨(R u21 Z1050 21),(R u57 Z2080 57),(R u121 Z2942 121),Z3938⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4078 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2387,Z3420⟩,⟨Z566,(R u37 (R u1 Z1666 1) 37),(R Z2567 u58 58),Z3668⟩,⟨Z797,(R u101 Z1939 101),Z2802,Z3866⟩,⟨(R u85 Z1104 85),(R (R (R Z2166 u74 74) u108 108) u122 122),(R u57 Z3118 57),Z3960⟩⟩,⟨⟨⟨Z262,Z4101,Z262,Z262⟩,Z1507,Z2413,Z3495⟩,⟨Z645,Z1737,(R (R u51 Z2619 51) u59 59),Z3742⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1995 101),(R Z2858 u115 115),Z3895⟩,⟨(R u85 Z1156 85),(R u37 Z2278 37),(R Z3207 u122 122),Z3983⟩⟩,⟨⟨⟨Z400,Z4130,Z400,Z400⟩,Z1546,Z2435,Z3564⟩,⟨Z721,(R (R Z1814 u100 100) u115 115),Z2691,Z3782⟩,⟨(R (R Z957 u20 20) u27 27),Z2045,Z2906,Z3918⟩,⟨(R Z1205 u20 20),Z2342,Z3291,(R Z4024 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4031 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1221,Z2347,Z3298⟩,⟨⟨Z405,Z4136,Z405,Z405⟩,Z1556,(R (R Z2458 u44 44) u64 64),Z3591⟩,⟨Z737,(R (R u36 Z1839 36) u44 44),(R u37 (R u21 Z2716 21) 37),Z3789⟩,⟨Z1018,Z2053,Z2911,(R Z3925 u96 96)⟩⟩,⟨⟨⟨Z88,(R Z4065 u96 96),Z88,Z88⟩,(R u28 Z1299 28),Z2371,Z3326⟩,⟨⟨Z480,Z4159,Z480,Z480⟩,Z1599,Z2488,Z3635⟩,⟨Z784,(R u37 Z1908 37),Z2776,Z3832⟩,⟨(R u85 Z1066 85),(R u121 Z2106 121),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4085,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u28 Z1410 28),Z2392,Z3436⟩,⟨(R (R (R Z613 u74 74) u75 75) u108 108),(R u101 (R u65 Z1698 65) 101),(R Z2589 u122 122),Z3708⟩,⟨Z808,(R u37 Z1961 37),(R u51 Z2812 51),Z3876⟩,⟨(R u85 Z1110 85),Z2188,(R u121 Z3144 121),Z3970⟩⟩,⟨⟨⟨Z292,Z4118,Z292,Z292⟩,Z1515,Z2418,Z3506⟩,⟨(R Z669 u69 69),(R Z1761 u100 100),(R u51 (R u36 Z2650 36) 51),Z3758⟩,⟨(R Z906 u20 20),(R u36 Z2016 36),(R Z2881 u64 64),(R Z3903 u96 96)⟩,⟨(R u85 Z1169 85),(R u101 Z2311 101),(R (R Z3233 u59 59) u64 64),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4036,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1242 57),Z2354,Z3307⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4140,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,Z1563,Z2464,Z3611⟩,⟨Z760,(R (R u36 Z1844 36) u44 44),(R u101 (R u85 Z2742 85) 101),Z3816⟩,⟨Z1028,(R Z2062 u100 100),(R u57 Z2926 57),Z3930⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4070 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1313 u58 58),Z2375,Z3331⟩,⟨⟨Z521,Z4163,Z521,Z521⟩,Z1609,Z2547,Z3656⟩,⟨Z790,(R u37 Z1914 37),Z2791,Z3858⟩,⟨Z1076,Z2135,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z3952⟩⟩,⟨⟨⟨Z173,Z4093,Z173,Z173⟩,(R u85 Z1475 85),Z2400,Z3454⟩,⟨(R (R (R Z617 u74 74) u92 92) u108 108),(R u36 Z1723 36),(R u51 Z2601 51),Z3715⟩,⟨Z816,(R u37 Z1972 37),(R u51 Z2823 51),Z3880⟩,⟨Z1129,(R (R Z2195 u44 44) u59 59),(R (R Z3180 u58 58) u64 64),Z3975⟩⟩,⟨⟨⟨Z308,Z4122,Z308,Z308⟩,Z1520,Z2425,Z3524⟩,⟨Z694,(R u51 (R u36 Z1771 36) 51),Z2658,Z3762⟩,⟨Z923,(R u36 Z2023 36),Z2888,Z3909⟩,⟨Z1190,Z2332,Z3246,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4041,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1268 121),Z2361,(R Z3315 u96 96)⟩,⟨⟨Z469,Z4145,Z469,Z469⟩,(R Z1576 u27 27),Z2475,Z3615⟩,⟨Z774,(R u101 Z1891 101),Z2764,Z3823⟩,⟨(R Z1039 u92 92),(R u57 Z2070 57),(R u121 Z2939 121),Z3935⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4075 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2383,Z3341⟩,⟨⟨(R Z536 u27 27),Z4167,(R Z536 u27 27),(R Z536 u27 27)⟩,(R u28 Z1623 28),(R Z2563 u58 58),Z3663⟩,⟨Z794,(R u101 Z1934 101),Z2795,Z3862⟩,⟨(R u21 Z1082 21),(R Z2142 u58 58),(R u57 Z3111 57),Z3957⟩⟩,⟨⟨⟨Z181,Z4097,Z181,Z181⟩,Z1500,Z2409,Z3475⟩,⟨Z630,(R u36 Z1728 36),(R (R u51 Z2616 51) u59 59),Z3721⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1986 101),Z2841,Z3884⟩,⟨(R u21 Z1140 21),(R (R (R Z2221 u75 75) u108 108) u123 123),Z3204,Z3979⟩⟩,⟨⟨⟨Z335,Z4127,Z335,Z335⟩,Z1543,Z2430,Z3550⟩,⟨(R Z718 u74 74),(R u51 Z1782 51),Z2684,Z3776⟩,⟨(R Z932 u81 81),(R u36 Z2030 36),Z2901,Z3915⟩,⟨Z1197,Z2339,(R Z3260 u123 123),(R Z4020 u20 20)⟩⟩⟩,⟨⟨⟨⟨Z61,Z4046,Z61,Z61⟩,Z1288,Z2367,Z3319⟩,⟨⟨Z476,Z4155,Z476,Z476⟩,Z1595,(R Z2484 u108 108),Z3619⟩,⟨Z779,(R u101 Z1898 101),Z2768,Z3828⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2093 121),(R u121 Z2943 121),Z3939⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4081,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2388,Z3424⟩,⟨Z567,(R u37 (R u1 Z1672 1) 37),Z2580,Z3670⟩,⟨Z799,(R u101 Z1941 101),Z2803,Z3868⟩,⟨(R u85 Z1106 85),(R (R (R Z2167 u74 74) u108 108) u122 122),(R u121 Z3132 121),(R Z3963 u20 20)⟩⟩,⟨⟨⟨Z284,Z4102,Z284,Z284⟩,Z1510,Z2414,Z3496⟩,⟨Z647,Z1755,(R (R u51 Z2620 51) u59 59),Z3743⟩,⟨Z883,(R u101 Z1996 101),Z2859,Z3896⟩,⟨(R u85 Z1157 85),(R u37 Z2290 37),(R Z3209 u122 122),(R Z3987 u96 96)⟩⟩,⟨⟨⟨Z401,Z4131,Z401,Z401⟩,(R Z1547 u96 96),Z2437,Z3566⟩,⟨(R Z723 u74 74),(R u36 Z1819 36),(R (R Z2694 u100 100) u115 115),Z3783⟩,⟨(R u91 Z967 91),Z2046,Z2907,Z3919⟩,⟨Z1214,Z2343,Z3292,(R Z4025 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
