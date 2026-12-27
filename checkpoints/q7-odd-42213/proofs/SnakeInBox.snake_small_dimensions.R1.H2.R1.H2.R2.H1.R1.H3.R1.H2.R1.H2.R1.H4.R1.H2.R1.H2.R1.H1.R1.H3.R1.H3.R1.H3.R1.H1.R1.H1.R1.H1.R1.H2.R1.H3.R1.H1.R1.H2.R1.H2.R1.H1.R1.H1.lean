import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2721262 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 548899) (lf 155653) (lf 155653)) (lf 1532077) (lf 62128917192781) (lf 16443416757)) (node (node (lf 6198790635083801870468) (lf 125357748158536) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1466515) (lf 123709622509769) (lf 3227941)) (node (lf 117108525670533) (lf 17248542897) (lf 122609976598687) (lf 3440993)) (node (lf 34636831121431) (lf 110514274869385) (lf 2056427) (lf 13087408144))) (node (node (node (lf 4630683653) (lf 13423149128) (lf 4630683653) (lf 4630683653)) (lf 15906250925) (lf 132505178579089) (lf 138004414546106)) (node (node (lf 113809185431687) (lf 123159664394326) (lf 113809185431687) (lf 113809185431687)) (lf 1098977826827436180) (lf 9150593986187843240136) (lf 3522869)) (node (lf 1253401) (lf 1859779) (lf 1153045214564942040) (lf 3457383)) (node (lf 18143888220177) (lf 1679555) (lf 1957999) (lf 10201096216))) (node (node (node (lf 4764803079) (lf 123157382692916) (lf 4764803079) (lf 4764803079)) (lf 11879702695) (lf 14698569875) (lf 3162371)) (node (node (lf 1543675923) (lf 15301697636) (lf 1543675923) (lf 1543675923)) (lf 4094124059) (lf 123709890863261) (lf 3227975)) (node (lf 118757524668552) (lf 117111478853765) (lf 8707908163813707907236) (lf 3391859)) (node (lf 125905692598437) (lf 15906513101) (lf 1657386792662171696) (lf 98966515908636))) (node (node (node (lf 84122371432583) (lf 15301640259) (lf 84122371432583) (lf 84122371432583)) (lf 97318390276241) (lf 9003002018649834291348) (lf 3326221)) (node (node (lf 46732801187861) (lf 136355548954736) (lf 46732801187861) (lf 46732801187861)) (lf 12685107357) (lf 69825498701855) (lf 3424597)) (node (lf 33537319477275) (lf 56630687883271) (lf 128108474212521) (lf 3441021)) (node (lf 95668787273862) (lf 100949364644900102929432590) (lf 679987) (lf 98966650126366)))) (node (node (node (node (lf 1106053) (lf 14362001443) (lf 1106053) (lf 1106053)) (lf 128655344124076) (lf 62128917192721) (lf 141303956185305)) (node (node (lf 9887797121271134789636) (lf 131954818023496) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3557187621) (lf 119311441666201) (lf 3309863)) (node (lf 7822122132367603810436) (lf 17181425852) (lf 1843297) (lf 3539297)) (node (lf 52231030431767) (lf 119310502109321) (lf 62129722662957) (lf 123154966773776))) (node (node (node (lf 11074084997) (lf 15302197348) (lf 11074084997) (lf 11074084997)) (lf 12684992653) (lf 8855446076609906966672) (lf 208915397443644)) (node (node (lf 927837190414786694) (lf 15772336214) (lf 927837190414786694) (lf 927837190414786694)) (lf 1556658) (lf 1794139) (lf 3326265)) (node (lf 2214797335) (lf 55531042054213) (lf 6913040483) (lf 3342701)) (node (lf 10625473221738958618640) (lf 1794255) (lf 69826572574799) (lf 117657945423896))) (node (node (node (lf 4765048839) (lf 15772057652) (lf 4765048839) (lf 4765048839)) (lf 16040452263) (lf 186922681647124) (lf 3252619)) (node (node (lf 945853788618653843) (lf 15301853284) (lf 945853788618653843) (lf 945853788618653843)) (lf 16845873339) (lf 1008927827197264028) (lf 3424585)) (node (lf 50029859676187) (lf 125908377182341) (lf 61029808136231) (lf 3375481)) (node (lf 99517413499013) (lf 15906611405) (lf 141303419314385) (lf 116558702215196))) (node (node (node (lf 110511187370119) (lf 1925187) (lf 110511187370119) (lf 110511187370119)) (lf 132503030833297) (lf 1540282755446358038) (lf 3277079)) (node (lf 99516071190675) (lf 851282596235411612) (lf 69825364418639) (lf 3359063)) (node (lf 10478020867438799962132) (lf 113812943986823) (lf 136904835670185) (lf 3359103)) (node (lf 128104447402121) (lf 14966972615) (lf 2007251) (lf 116558836432926)))) (node (node (node (node (lf 1597575) (lf 876579) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 114912858284177) (lf 136905574121688)) (node (node (lf 112710479126669) (lf 123159530176596) (lf 112710479126669) (lf 112710479126669)) (lf 4094074901) (lf 123709622493337) (lf 3244331)) (node (lf 17044108140563) (lf 1597507) (lf 1585320401457250336) (lf 3391845)) (node (lf 122058542669978) (lf 7969930299079227113608) (lf 7315693613) (lf 131951059927056))) (node (node (node (lf 13221601413) (lf 16107503728) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 5704933395) (lf 1720444884831944766)) (node (node (lf 82209907429036952849055752) (lf 125359358771296) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8120606745) (lf 14967087323) (lf 3244351)) (node (lf 2214797321) (lf 55531042021381) (lf 59930162520133) (lf 3342703)) (node (lf 811043) (lf 1053962173398220994) (lf 69826438094895) (lf 10201423896))) (node (node (node (lf 11208351879) (lf 13422362691) (lf 11208351879) (lf 11208351879)) (lf 8781505959783715618958) (lf 121510599237829) (lf 3416479)) (node (node (lf 46731190509587) (lf 16643981414) (lf 46731190509587) (lf 46731190509587)) (lf 1548349) (lf 53332690034775) (lf 3195211)) (node (lf 120407194837147) (lf 8412670172895966150788) (lf 1612345298024710182) (lf 3473785)) (node (lf 810742502202318980) (lf 6376005711) (lf 9445818464107209818288) (lf 10469818396))) (node (node (node (lf 110510650499205) (lf 16107724912) (lf 110510650499205) (lf 110510650499205)) (lf 16174686353) (lf 122060287959250) (lf 3424537)) (node (lf 117110136283283) (lf 1432179320012783646) (lf 105785658228184424664121374) (lf 3490135)) (node (lf 121508719730829) (lf 1646665) (lf 1925227) (lf 3473791)) (node (lf 1044931881915957412) (lf 16040714383) (lf 1859763) (lf 10604036126)))) (node (node (node (node (lf 2483101701) (lf 1032227) (lf 2483101701) (lf 2483101701)) (lf 7315234829) (lf 132505178579145) (lf 1007707)) (node (node (lf 918828891648401540) (lf 15772319828) (lf 918828891648401540) (lf 918828891648401540)) (lf 134702322458773) (lf 136904298930377) (lf 3309875)) (node (lf 47830433718279) (lf 811075) (lf 141302345490641) (lf 3539301)) (node (lf 53328528793629) (lf 8560262142083443753096) (lf 132507057627309) (lf 86871619387416))) (node (node (node (lf 7231862348606289805445) (lf 13087703092) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228243495) (lf 14698586323) (lf 17249018097)) (node (node (lf 936828446616682632) (lf 131956428636256) (lf 936828446616682632) (lf 936828446616682632)) (lf 171531867422744) (lf 123709890977949) (lf 3178821)) (node (lf 118757524668552) (lf 117111747322053) (lf 1603336999258325028) (lf 3457393)) (node (lf 10773132750418740527108) (lf 7315497029) (lf 1974385) (lf 10201579544))) (node (node (node (lf 40133852209159) (lf 14362001475) (lf 40133852209159) (lf 40133852209159)) (lf 132503030849705) (lf 8117540287063797563540) (lf 3547567)) (node (node (lf 29138736029701) (lf 16643981419) (lf 29138736029701) (lf 29138736029701)) (lf 4094074909) (lf 69825498701911) (lf 3359055)) (node (lf 120407194820755) (lf 56630687899719) (lf 132506789388489) (lf 3219847)) (node (lf 1324083581831888902) (lf 7449731143) (lf 1007699) (lf 136349911810076))) (node (node (node (lf 92919001391241) (lf 1597566) (lf 92919001391241) (lf 92919001391241)) (lf 1482931) (lf 123709622509781) (lf 3522845)) (node (lf 99516071190661) (lf 1564831) (lf 123710025162959) (lf 3211615)) (node (lf 990895282651873420) (lf 1477220814650114056) (lf 1007723) (lf 85771570872336)) (node (lf 385059) (lf 62128917192783) (lf 16712114389) (lf 136350046027806))))) (node (node (node (node (node (lf 548871) (lf 1597475) (lf 548871) (lf 548871)) (lf 1532079) (lf 62128917192777) (lf 1117027413064843444)) (node (node (lf 7379454313395251101828) (lf 13422608456) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12550824083) (lf 136904298930391) (lf 3309861)) (node (lf 117110136348821) (lf 17248526513) (lf 1008928926708973774) (lf 3473761)) (node (lf 52231030448159) (lf 128107668906183) (lf 1941613) (lf 109960827043856))) (node (node (node (lf 4630814725) (lf 14228455508) (lf 4630814725) (lf 4630814725)) (lf 12684992677) (lf 132506252353737) (lf 25502367852)) (node (node (lf 96217938927759) (lf 125358687682646) (lf 96217938927759) (lf 96217938927759)) (lf 1098981675319459988) (lf 8265118743802991411352) (lf 3211577)) (node (lf 18143619768341) (lf 1613893) (lf 1153045214564909264) (lf 3506535)) (node (lf 53328528777241) (lf 1794253) (lf 69826572574823) (lf 13087473688))) (node (node (node (lf 4764852231) (lf 125356405981236) (lf 4764852231) (lf 4764852231)) (lf 12819243183) (lf 1744981) (lf 3187075)) (node (node (lf 10403094675) (lf 15772450916) (lf 10403094675) (lf 10403094675)) (lf 4228341787) (lf 121510330736797) (lf 3342663)) (node (lf 1269787) (lf 125907571875973) (lf 9003056068993060733092) (lf 3424627)) (node (lf 99517145063557) (lf 14832738501) (lf 1657386792661942320) (lf 10469531676))) (node (node (node (lf 92918464454791) (lf 15302418532) (lf 92918464454791) (lf 92918464454791)) (lf 132503030833321) (lf 1761367) (lf 3490065)) (node (node (lf 46732801122309) (lf 16107159664) (lf 46732801122309) (lf 46732801122309)) (lf 12685058221) (lf 69825364451415) (lf 3473749)) (node (lf 33537051025429) (lf 98530627489893313900199942) (lf 136905372803273) (lf 3473789)) (node (lf 97318121824421) (lf 14027448519) (lf 1666398938913718322) (lf 10603749406)))) (node (node (node (node (lf 1204357) (lf 15033172003) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 101553901283135817486237712) (lf 1153058410180968664)) (node (node (lf 86321394720901) (lf 136352864600136) (lf 86321394720901) (lf 86321394720901)) (lf 33538661834789) (lf 136903762043033) (lf 3326247)) (node (lf 7822230220957885309074) (lf 140750240579760) (lf 53332689952801) (lf 3309923)) (node (lf 86441664369572614550765582) (lf 119311039013001) (lf 7584194637) (lf 125353990062096))) (node (node (node (lf 13221568645) (lf 1376358) (lf 13221568645) (lf 13221568645)) (lf 15906349229) (lf 1728595) (lf 25502253116)) (node (node (lf 927837191354310790) (lf 131955757547606) (lf 927837191354310790) (lf 927837191354310790)) (lf 1458342) (lf 8255168603) (lf 3178813)) (node (lf 1677910025) (lf 46734143692805) (lf 106993846205060452603936802) (lf 3211631)) (node (lf 303139) (lf 1925327) (lf 69826572574767) (lf 123155503644696))) (node (node (node (lf 9597689991) (lf 131953475846196) (lf 9597689991) (lf 9597689991)) (lf 12819226767) (lf 1531270608053633044) (lf 3293443)) (node (node (lf 1220629) (lf 876646) (lf 1220629) (lf 1220629)) (lf 12819325083) (lf 995415378645057692) (lf 3457353)) (node (lf 10404369013426501148690) (lf 7822338331541218279556) (lf 1612349146651181126) (lf 3408249)) (node (lf 125906229502117) (lf 14832738445) (lf 9445818464107210014928) (lf 117658213859356))) (node (node (node (lf 110512261111943) (lf 1597547) (lf 110512261111943) (lf 110512261111943)) (lf 11879653521) (lf 1540278906820018198) (lf 3326231)) (node (lf 117108257235091) (lf 1564735) (lf 52232641437727) (lf 3408215)) (node (lf 10478020867438799912972) (lf 118210990497927) (lf 1117024664621449416) (lf 3383707)) (node (lf 97318121808009) (lf 16040714439) (lf 2007219) (lf 117658348077086)))) (node (node (node (node (lf 1597587) (lf 1925155) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 132506252353743) (lf 140754200363224)) (node (node (lf 112711552868493) (lf 125358553464916) (lf 112711552868493) (lf 112711552868493)) (lf 3557072917) (lf 136903762026697) (lf 3309867)) (node (lf 47830433718291) (lf 565315) (lf 193520556703776) (lf 3424613)) (node (lf 999903581552459918) (lf 8560226109437932765320) (lf 110016382146554406048989228) (lf 136349106503696))) (node (node (node (lf 11074183301) (lf 16644374648) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 6107619411) (lf 1720444884026638398)) (node (node (lf 97316511015049) (lf 15033221216) (lf 97316511015049) (lf 97316511015049)) (lf 20938391576) (lf 14832853147) (lf 3309887)) (node (lf 10330320810210796666888) (lf 97926090784102505085681668) (lf 59930162520101) (lf 3375473)) (node (lf 1351717) (lf 1679437) (lf 110620845065368920025317422) (lf 15771828248))) (node (node (node (lf 13356032135) (lf 13423370312) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 121510599237781) (lf 3449251)) (node (node (lf 46732801122323) (lf 1032294) (lf 46732801122323) (lf 46732801122323)) (lf 4094124085) (lf 69825498701915) (lf 3244363)) (node (lf 102814874558611) (lf 1630279) (lf 1612349146650951718) (lf 3506553)) (node (lf 1026915284316102788) (lf 7449747535) (lf 9445818464106941382832) (lf 10469859356))) (node (node (node (lf 92919001325701) (lf 16643981379) (lf 92919001325701) (lf 92919001325701)) (lf 1466419) (lf 118761685926086) (lf 3473689)) (node (lf 86321931657349) (lf 1564859) (lf 105785658223678075989245982) (lf 3359067)) (node (lf 846763051944411276) (lf 44535120453701) (lf 893035) (lf 3506559)) (node (lf 1044928033423917192) (lf 1712209) (lf 1728691) (lf 10604077086)))) (node (node (node (node (lf 4630585349) (lf 12080971828) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 114912724066449) (lf 1007675)) (node (node (lf 918828892453707908) (lf 131955623329876) (lf 918828892453707908) (lf 918828892453707908)) (lf 846776247694688404) (lf 123709622395033) (lf 3391797)) (node (lf 47830836371475) (lf 1614019) (lf 141302345474265) (lf 3359079)) (node (lf 18144022437905) (lf 647235) (lf 130307497500845) (lf 10200834072))) (node (node (node (lf 1105927) (lf 109963242962996) (lf 1105927) (lf 1105927)) (lf 7449468967) (lf 14295916691) (lf 17249018081)) (node (node (lf 936845489248256140) (lf 136354475212896) (lf 936845489248256140) (lf 936845489248256140)) (lf 1531963) (lf 121510733455517) (lf 3227973)) (node (lf 14496768148) (lf 125907840344261) (lf 1603340847750348836) (lf 3482023)) (node (lf 10773348923200854310916) (lf 7315496973) (lf 62129856946257) (lf 86871887822876))) (node (node (node (lf 13745036271621) (lf 14362894422) (lf 13745036271621) (lf 13745036271621)) (lf 11879702673) (lf 9003002018649834406036) (lf 3383707)) (node (node (lf 46730922074117) (lf 16644923512) (lf 46730922074117) (lf 46730922074117)) (lf 4094009373) (lf 53332690001951) (lf 3178833)) (node (lf 981886983952629915) (lf 47833655336967) (lf 132506789388457) (lf 3375485)) (node (lf 11745435815) (lf 5302181903) (lf 1007667) (lf 10470015004))) (node (node (node (lf 110511187435657) (lf 116561655005256) (lf 110511187435657) (lf 110511187435657)) (lf 12550840499) (lf 119311441764553) (lf 3522847)) (node (lf 117108257235077) (lf 12819226783) (lf 123710025162911) (lf 3318163)) (node (lf 990895282651824268) (lf 1477224663142154248) (lf 1941739) (lf 86871082516496)) (node (lf 483363) (lf 53331750412305) (lf 16712114357) (lf 10604232734))))) (node (node (node (node (node (lf 548883) (lf 13422362659) (lf 548883) (lf 548883)) (lf 1925295) (lf 53331750363153) (lf 2039929)) (node (node (lf 1155085) (lf 13422649416) (lf 1155085) (lf 1155085)) (lf 1482805) (lf 123709622509721) (lf 3211559)) (node (lf 117110136283269) (lf 12752224432) (lf 1008928926708908190) (lf 3490145)) (node (lf 34636696870935) (lf 119310502125705) (lf 7584194661) (lf 116557896908816))) (node (node (node (lf 9463472261) (lf 14362673238) (lf 9463472261) (lf 9463472261)) (lf 11611185293) (lf 132505178546321) (lf 208915397443644)) (node (node (lf 113810124972175) (lf 14362132566) (lf 113810124972175) (lf 113810124972175)) (lf 12819259559) (lf 9150593986187843141784) (lf 3227961)) (node (lf 1677910037) (lf 46734412161093) (lf 1153045214430691536) (lf 3178861)) (node (lf 53328528777233) (lf 1925325) (lf 62129856897103) (lf 109961363914776))) (node (node (node (lf 2617434119) (lf 12080431156) (lf 2617434119) (lf 2617434119)) (lf 12819226791) (lf 186922681647172) (lf 3195139)) (node (node (lf 12013707411) (lf 131956697071716) (lf 12013707411) (lf 12013707411)) (lf 12819341499) (lf 1008927827197329612) (lf 3375433)) (node (lf 17044376608787) (lf 125908377247941) (lf 9003074083391570215076) (lf 3506547)) (node (lf 125906229469349) (lf 15906480325) (lf 1657386792527724592) (lf 13087506460))) (node (node (node (lf 110510650499207) (lf 835651) (lf 110510650499207) (lf 110510650499207)) (lf 11879686289) (lf 52232641470487) (lf 3178773)) (node (node (lf 83417800140907063963435012) (lf 16644030584) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12685058205) (lf 52232909938719) (lf 3490133)) (node (lf 33537319477269) (lf 98531217785703672605851654) (lf 136905372803241) (lf 3506557)) (node (lf 92919941079177) (lf 16040730831) (lf 2056437) (lf 13087522846)))) (node (node (node (node (lf 1597573) (lf 15301640227) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 123709085573321) (lf 140754200461544)) (node (node (lf 95117487743109) (lf 13422805064) (lf 95117487743109) (lf 95117487743109)) (lf 33538661834773) (lf 123709622493385) (lf 3162411)) (node (lf 7822230220957683957892) (lf 17181425840) (lf 193520556818512) (lf 3342691)) (node (lf 104464276209806) (lf 128107668906121) (lf 7584194605) (lf 9664512016))) (node (node (node (lf 10000375941) (lf 1376363) (lf 10000375941) (lf 10000375941)) (lf 15906218125) (lf 5839167571) (lf 1720444884832075870)) (node (node (lf 1187857) (lf 136353804124246) (lf 1187857) (lf 1187857)) (lf 1556646) (lf 6376087579) (lf 3309885)) (node (lf 2214797333) (lf 55530236715013) (lf 128658163130562) (lf 3260783)) (node (lf 319523) (lf 1794243) (lf 69826438291535) (lf 125354526933016))) (node (node (node (lf 11208302727) (lf 136351522422836) (lf 11208302727) (lf 11208302727)) (lf 16040583343) (lf 1531270608053633044) (lf 3326211)) (node (node (lf 29138736029715) (lf 1925222) (lf 29138736029715) (lf 29138736029715)) (lf 16845889723) (lf 1008927826794610844) (lf 3490121)) (node (lf 87421711769747) (lf 8412634141899923931268) (lf 1612349146651181094) (lf 3424633)) (node (lf 125905692565637) (lf 15906480269) (lf 9445818464107210014896) (lf 123155772080156))) (node (node (node (lf 84122371432581) (lf 1925315) (lf 84122371432581) (lf 84122371432581)) (lf 16174686377) (lf 1540282755446259734) (lf 3375385)) (node (lf 99516339626131) (lf 69823216705567) (lf 69825364418591) (lf 3424599)) (node (lf 103914386137229) (lf 927851487757353094) (lf 1080992018976014504) (lf 3408255)) (node (lf 128104447385737) (lf 13893165199) (lf 2056371) (lf 123155906297886)))) (node (node (node (node (lf 106662426886276) (lf 16107044899) (lf 106662426886276) (lf 106662426886276)) (lf 3020201997) (lf 123709085573265) (lf 2056315)) (node (node (lf 95118293049477) (lf 14227914836) (lf 95118293049477) (lf 95118293049477)) (lf 33538661720085) (lf 119311307448473) (lf 3326251)) (node (lf 17044108140551) (lf 581699) (lf 141302345490653) (lf 3457381)) (node (lf 122058542669966) (lf 8560262138234951729288) (lf 132507057823949) (lf 9664708624))) (node (node (node (lf 13221666949) (lf 1376382) (lf 13221666949) (lf 13221666949)) (lf 4228259887) (lf 5839151123) (lf 14093884496544365527102)) (node (node (lf 97316510998665) (lf 15033262176) (lf 97316510998665) (lf 97316510998665)) (lf 20938948660) (lf 16846151899) (lf 3350935)) (node (lf 119307280490633) (lf 97926681079912863791333380) (lf 1603340847750594628) (lf 3408241)) (node (lf 55528894341157) (lf 5436448837) (lf 110621361578709332567638062) (lf 131951596797976))) (node (node (node (lf 1122313) (lf 14227767363) (lf 1122313) (lf 1122313)) (lf 62125695688721) (lf 134705007206549) (lf 3482023)) (node (node (lf 29139004497941) (lf 16107044971) (lf 29139004497941) (lf 29139004497941)) (lf 4094124061) (lf 53332690034719) (lf 3293515)) (node (lf 120407060603027) (lf 47834058006599) (lf 13208364209366475784230) (lf 3539321)) (node (lf 1026919682631049348) (lf 5436465167) (lf 9445818463007429755056) (lf 15771861020))) (node (node (node (lf 110511187370117) (lf 16644595832) (lf 110511187370117) (lf 110511187370117)) (lf 3557187603) (lf 122060287959238) (lf 3522841)) (node (lf 99516339658901) (lf 12819325087) (lf 123710025195735) (lf 3391835)) (node (lf 990878240020267148) (lf 40136939708425) (lf 909419) (lf 3539327)) (node (lf 1044931881915957384) (lf 53331750412361) (lf 1126034062429536434) (lf 15771877406)))) (node (node (node (node (lf 2483134469) (lf 1376323) (lf 2483134469) (lf 2483134469)) (lf 12685025453) (lf 132506252353741) (lf 8523833435)) (node (node (lf 43433863536647) (lf 136353669906516) (lf 43433863536647) (lf 43433863536647)) (lf 1098981675319574692) (lf 136904298930329) (lf 3424565)) (node (lf 47830836371463) (lf 1630403) (lf 141302345441489) (lf 3408231)) (node (lf 53328528793625) (lf 12175328519692063703106) (lf 1080994218401956012) (lf 11275534360))) (node (node (node (lf 1543577607) (lf 116560312827956) (lf 1543577607) (lf 1543577607)) (lf 7449600047) (lf 14698602707) (lf 17248952545)) (node (node (lf 936845489248256136) (lf 15033417824) (lf 936845489248256136) (lf 936845489248256136)) (lf 4228358203) (lf 123709890928845) (lf 3342661)) (node (lf 118757524668552) (lf 112713432342661) (lf 9003074085041039229124) (lf 3506545)) (node (lf 99517413531813) (lf 14027432133) (lf 62129722499121) (lf 10469269532))) (node (node (node (lf 40133852209157) (lf 15033172035) (lf 40133852209157) (lf 40133852209157)) (lf 16174686383) (lf 9002984002601856041108) (lf 3178765)) (node (node (lf 46732801155093) (lf 1032299) (lf 46732801155093) (lf 46732801155093)) (lf 11658617006051033448476) (lf 69825498701903) (lf 3375445)) (node (lf 981886983952621714) (lf 56629748359175) (lf 136904835899593) (lf 3391869)) (node (lf 96218610196615) (lf 7449862223) (lf 811091) (lf 10603487262))) (node (node (node (lf 110512261177481) (lf 117661166649416) (lf 110512261177481) (lf 110512261177481)) (lf 12148170899) (lf 136903762043093) (lf 3326241)) (node (lf 117110136316053) (lf 12819226783) (lf 123710025097375) (lf 3375457)) (node (lf 1302559) (lf 1477224663142137864) (lf 1958123) (lf 11275468816)) (node (lf 10994736881380318609442) (lf 53331750395977) (lf 16443547861) (lf 1376291))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767331) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925307) (lf 62127843385361) (lf 3080313)) (node (node (lf 9887797121270329483268) (lf 15772221512) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4094074931) (lf 136903762043081) (lf 3227943)) (node (lf 6641530511650192507012) (lf 140750240579760) (lf 1004422578034032798) (lf 3514795)) (node (lf 52231030431771) (lf 128106595147913) (lf 62129722662989) (lf 117657408552976))) (node (node (node (lf 10000343173) (lf 15033761888) (lf 10000343173) (lf 10000343173)) (lf 15906218149) (lf 132506252353681) (lf 25502367804)) (node (node (lf 113811198713999) (lf 14362173526) (lf 113811198713999) (lf 113811198713999)) (lf 12752142502) (lf 9150593986187708924056) (lf 3309881)) (node (lf 18143619768329) (lf 55530505183301) (lf 1859683) (lf 3309933)) (node (lf 53328528744465) (lf 1695939) (lf 62129856897071) (lf 116558433779736))) (node (node (node (lf 4764917767) (lf 12080472116) (lf 4764917767) (lf 4764917767)) (lf 11745419407) (lf 1531270608053633044) (lf 3227907)) (node (node (lf 14161191059) (lf 136354743648356) (lf 14161191059) (lf 14161191059)) (lf 12685107355) (lf 1008927827197329564) (lf 3408201)) (node (lf 32437673631771) (lf 117111747289221) (lf 9003074085041038983332) (lf 3252619)) (node (lf 125905424130181) (lf 13758931085) (lf 141303419347121) (lf 109961632350236))) (node (node (node (lf 92919001325703) (lf 1597542) (lf 92919001325703) (lf 92919001325703)) (lf 16174686381) (lf 1540282755446358086) (lf 3211543)) (node (lf 86321931657363) (lf 12684992669) (lf 69825364451359) (lf 3539285)) (node (lf 10477894764999764770828) (lf 118211393167559) (lf 132506789159081) (lf 3539325)) (node (lf 97318121824393) (lf 14027448463) (lf 2007267) (lf 109961766567966)))) (node (node (node (node (lf 1204359) (lf 835619) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 132505178595529) (lf 140754200461528)) (node (node (lf 95118293082253) (lf 117661971955796) (lf 95118293082253) (lf 95118293082253)) (lf 4094074917) (lf 136904298930389) (lf 3195179)) (node (lf 7822230220957885309060) (lf 17181409456) (lf 193520556818464) (lf 3375461)) (node (lf 122056462254222) (lf 8560262142083443769540) (lf 7315693645) (lf 15771762704))) (node (node (node (lf 11074117765) (lf 1925288) (lf 11074117765) (lf 11074117765)) (lf 8707709976289488437388) (lf 6107603027) (lf 1720444884832075838)) (node (node (lf 44531361898505) (lf 14362329174) (lf 44531361898505) (lf 44531361898505)) (lf 12752142502) (lf 12765696389844703002650) (lf 3211583)) (node (lf 1677893641) (lf 55531042086981) (lf 1876069) (lf 3285391)) (node (lf 417827) (lf 1925339) (lf 69826438291503) (lf 10201382936))) (node (node (node (lf 13355786375) (lf 12080627764) (lf 13355786375) (lf 13355786375)) (lf 16040452239) (lf 186922681532436) (lf 3350935)) (node (node (lf 46730922074131) (lf 16107044966) (lf 46730922074131) (lf 46730922074131)) (lf 9224227824150620029082) (lf 1826911) (lf 3162443)) (node (lf 102815008792731) (lf 8412670170696942895236) (lf 13208364209366475784230) (lf 3449251)) (node (lf 125906229436549) (lf 5436465223) (lf 8892402629997261095088) (lf 125354795368476))) (node (node (node (lf 92918464454789) (lf 16107044931) (lf 92918464454789) (lf 92918464454789)) (lf 132503030800529) (lf 999917878962176198) (lf 3408153)) (node (lf 117108525670547) (lf 69823216607263) (lf 69825364353055) (lf 3473751)) (node (lf 121506572181645) (lf 963883583311200390) (lf 9150666052578913616040) (lf 3441023)) (node (lf 792726454291169416) (lf 14966972559) (lf 1859795) (lf 125354929586206)))) (node (node (node (node (lf 1089541) (lf 16643981347) (lf 1089541) (lf 1089541)) (lf 7315365933) (lf 123709085556937) (lf 1040507)) (node (node (lf 112711552966797) (lf 14227955796) (lf 112711552966797) (lf 112711552966797)) (lf 11363464594523139899412) (lf 136903762026649) (lf 3359023)) (node (lf 47830836387863) (lf 680003) (lf 141302345490649) (lf 3506533)) (node (lf 18144022470681) (lf 8560262142083443769480) (lf 132507057823917) (lf 85772107743256))) (node (node (node (lf 13221798021) (lf 12080144436) (lf 13221798021) (lf 13221798021)) (lf 7449485359) (lf 14430150867) (lf 141303956250849)) (node (node (lf 792713258540826760) (lf 15772418144) (lf 792713258540826760) (lf 792713258540826760)) (lf 20938948632) (lf 123709890978005) (lf 3547567)) (node (lf 10268868744) (lf 97926681115943859833552900) (lf 1603340847750594596) (lf 3441009)) (node (lf 55528894275589) (lf 7315529805) (lf 131407344681134) (lf 136349643374616))) (node (node (node (lf 40133315338247) (lf 14228676692) (lf 40133315338247) (lf 40133315338247)) (lf 11879702697) (lf 9003002018649834406084) (lf 3514795)) (node (node (lf 46731190542357) (lf 16108052592) (lf 46731190542357) (lf 46731190542357)) (lf 4094074925) (lf 53332690001999) (lf 3342667)) (node (lf 102815008776339) (lf 56630151028807) (lf 136905372803301) (lf 3187075)) (node (lf 1368103) (lf 6375989319) (lf 1007715) (lf 131951865233436))) (node (node (node (lf 110512261111941) (lf 1032259) (lf 110512261111941) (lf 110512261111941)) (lf 11289668610479358230546) (lf 122060220809414) (lf 3326235)) (node (lf 117108525703317) (lf 1564847) (lf 123710025195679) (lf 3440987)) (node (lf 990895282651873428) (lf 1477224663142154308) (lf 876643) (lf 83572547584016)) (node (lf 1044931881915941000) (lf 62127843434569) (lf 16712114405) (lf 131951999451166)))) (node (node (node (node (lf 2483200005) (lf 1597608) (lf 2483200005) (lf 2483200005)) (lf 11879686285) (lf 123709085556881) (lf 8523833403)) (node (node (lf 87420906365063) (lf 14228111444) (lf 87420906365063) (lf 87420906365063)) (lf 1098981675319574676) (lf 136903761928345) (lf 3506485)) (node (lf 10256524826167014998022) (lf 1728707) (lf 1013431976714764496) (lf 3424615)) (node (lf 53328528793617) (lf 1695949) (lf 1067481769849749676) (lf 98966247473176))) (node (node (node (lf 2617319431) (lf 117659824472116) (lf 2617319431) (lf 2617319431)) (lf 91277957943850287122137102) (lf 14430134419) (lf 141303889133792)) (node (node (lf 936845489248239752) (lf 15301656676) (lf 936845489248239752) (lf 936845489248239752)) (lf 4094124083) (lf 123709890928797) (lf 3211591)) (node (lf 14496768136) (lf 125908377215173) (lf 9003074085041039229092) (lf 3359091)) (node (lf 95119098552453) (lf 14832771277) (lf 1657386792662171728) (lf 11275567132))) (node (node (node (lf 40133852274697) (lf 15033983072) (lf 40133852274697) (lf 40133852274697)) (lf 11879686313) (lf 9003002017000365523092) (lf 3244301)) (node (node (lf 46731190509573) (lf 1925246) (lf 46731190509573) (lf 46731190509573)) (lf 12685107381) (lf 53332689936415) (lf 3391829)) (node (lf 1286173) (lf 56630687948871) (lf 136904835899561) (lf 3416479)) (node (lf 11342766215) (lf 7449731087) (lf 811059) (lf 11275583518))) (node (node (node (lf 110512261243017) (lf 123158724870216) (lf 110512261243017) (lf 110512261243017)) (lf 1532083) (lf 119311441764505) (lf 3178789)) (node (lf 99516339626117) (lf 17248542909) (lf 122610245099679) (lf 3408225)) (node (lf 34636831121435) (lf 119310502125765) (lf 1925347) (lf 98965710602256)) (node (lf 1433773) (lf 62127843418185) (lf 16443547829) (lf 12080021539))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x119a473c35908cd 0x1c02474c35f09ae 0xa8a338c6710e9e 0xaa214dc29b0bd6) (w 0x70c14d42a384f2 0x185c31848eb81fe 0x23be216846891db 0x23c631185d90889)) (q (w 0x194c32a87610dc6 0xca429d87130e2a 0x176431848f38b0a 0x23de3af871091eb) (w 0x136c23648f98e6a 0x23f6172829e91f7 0x1b1447fc76b0dd1 0x240e3af875c9203))) (q (q (w 0x241e31189058dfe 0x242e2c789098a1e 0x151a124c249055d 0x18ba2a0c5410bce) (w 0xb1c0ae45478b46 0x1162163c17502f6 0x112222cc4610bd2 0x1dac3b44461885a)) (q (w 0x18c4487c75b121b 0x244630b84ed0c4e 0x244e27c836708e9 0x2456082834108b9) (w 0x188c48bc9030e69 0x45c47d49198b7e 0xbd417d820891f7 0x246e294854a85eb)))) (q (q (q (w 0x213441d84931079 0x125c24f887a923b 0x222c24a889c923f 0x124c3d34921923e) (w 0x248e49087b70f4a 0x249624f849d10fd 0x249445d849b1115 0x1e9424c87aa924f)) (q (w 0x1d22493c9270f6e 0x1b72494c7690ed6 0x111c495c6e90ed6 0x178a223c42d08ce) (w 0x1b4239fc65b0e7e 0x1244413492d8eb2 0x1dac37e492f9046 0x1444499c7691263))) (q (q (w 0x21fc24a8890926b 0x126c248887a926f 0x1c142884937926e 0x122445049398cae) (w 0x126c43e493b90fe 0x119a49dc93b090a 0x1cec377493d8bba 0x15a4309493f8e42)) (q (w 0x250e2ee85389283 0x1bfc4a2c75f0dbd 0x25262b0853c928f 0x144a498c9310dd1) (w 0x252e36f86510dfe 0x253632d86e908cd 0x1c124a7c93108cd 0x185c31647058e0e))))) (q (q (q (q (w 0x1b863a786e092a3 0x119c4a9c5d90c59 0x255e19c845692ab 0x2566446849b1179) (w 0x11d24adc6170c5d 0x230c104495d86d6 0x1d6a4afc1bd038a 0x199c08f49618ed6)) (q (w 0x258e2b186128ccf 0x1f224b2c1bd0411 0x8224b3c7c101fa 0xce422c496984be) (w 0x25b6136830e92d7 0x25be43d80fd1075 0x18424b8c76b0e65 0x3f444e49738ad2))) (q (q (w 0x1bec36a4975909a 0x25de0fe839d0d26 0xa7a4bcc1df0555 0x25524bdc0f104fa) (w 0xc1a1edc3db07be 0xdac00a43df84da 0x25f60de829a92ab 0x1a524bfc2eb0551)) (q (w 0xab234ac1fd0c9e 0x260e17c898183be 0x20f24c2c2810551 0x259e4b380f501ee) (w 0xaaa4c3c5a30c65 0x9e414f49898bd6 0xe541de83969317 0x19ae327866a931b)))) (q (q (q (w 0x1a6a4c7c21b0411 0x21d400a469b8ebe 0x122424f88ac90eb 0x222c245887c9323) (w 0x1cec37149919322 0xdac23949938e2a 0x265e0ed82ac932b 0x185c2c285a31231)) (q (w 0x266e4a5844e9333 0x25524cec7070dc9 0x9b40fb4955863a 0x26863a7874c933f) (w 0x1c6a4d1c9450e95 0x269e38789a58ed6 0xaaa4d4c61d0c61 0x1a4c0fe49ab8be6))) (q (q (w 0x1da64b887688d27 0x19543a849718c5e 0x12c41e183b08cab 0x26b6291852507d2) (w 0x7da4d7c9a30c0d 0xc324d8c25f037a 0x1f9400a49b384da 0x7dc11385cc8fcb)) (q (w 0x9b40fa49b58ace 0x1d3c3b049b78ace 0x26ee2fc86109373 0x4fa4dec07b0271) (w 0x1cd42e249bf80f6 0x91412083049383 0x2716065813c9387 0x16724e3c0f30281)))))) (q (q (q (q (q (w 0xcfc2a149c9878a 0x17e424986109397 0x273e3a786ec939b 0x274e23389d18ede) (w 0x1c044eac74f0d91 0x14444ecc37b13af 0x27763a3864693b7 0x14f42a182270b39)) (q (w 0x88411381f693bf 0x277436949e18b3a 0x14324eec39d000e 0x1d743134907920e) (w 0x241431349e38ca2 0xa824f3c51313cb 0x1d1c369496592ca 0x27ae2eb853693d3))) (q (q (w 0x1b1a4f6c4d908cd 0x18c24f7c6df0ebe 0x193c32649f19266 0x193e13e80c88c9b) (w 0xe7432e87570d9d 0x8842e389c893e7 0x71429f81f70a86 0x11142ee85348b8f)) (q (w 0x1c4632886df0e22 0x1dcc4e4c7050a19 0x27de38386f093eb 0x188a4fcc27f0411) (w 0x38422449fb8c2e 0x27fe2fd860c93fb 0xc22500c9050a25 0x253c2874a0385e6)))) (q (q (q (w 0x28162018512929f 0x143a503c0dd08c1 0x24c42874a0993ca 0x17e423e860a9417) (w 0x1b3638386cc8c17 0xbd233ac6590ce9 0x2836187830d05ce 0x1112507c4090a21)) (q (w 0x35c3e04a118652 0x285637087609427 0x160c1918623089e 0x112250bc53f0a86) (w 0x1b9450cc6270bb2 0x1a7c32986570ec2 0x191c00346538d3a 0x17dc29e46478c92))) (q (q (w 0x112449589ec8c93 0x9041834657885a 0xfcc2e5469d848a 0x1b962fb860c8b97) (w 0x17342e983c10b3d 0x28761f985d29437 0x189a50fc14f0321 0x16144444a2185a2)) (q (w 0x1a543984a239102 0x289e1dc8622944b 0x17d2514c2790539 0x18e44254a2b859a) (w 0x28be4218585145b 0x20a42c286391061 0x28ce175862e9463 0x1a820bcc14f02f1))))) (q (q (q (q (w 0x9ac05f46598cb2 0xcc419588808d43 0x28de0e58a28946b 0x150a51cc9d70a25) (w 0x100c1bb4a3b8646 0x1a4634881fc947b 0x188c51fca150891 0x290e2ec86229483)) (q (w 0x291636e875b0892 0xe72523c5d70a69 0xb7c10446d38da6 0x292e172898a9493) (w 0x16042f682c912c9 0x11142ec86268593 0x1b7e32886df0eba 0x1c0c4b2c73b0e71))) (q (q (w 0x293e1948376949b 0x1f1a528c8f70d8d 0xcc14f4a5381ae 0x295e111829e94ab) (w 0x19cc365c73b0d95 0x284e06e8a128ce7 0x296620184090f05 0x19063218641000d)) (q (w 0x143a321c2f90609 0xbac1514a5b8346 0x1924191844494bb 0x196c374846a94bf) (w 0x27b232dc4490dba 0x27b2530c4d91416 0xd242a14a63885a 0x19443ae862294cb)))) (q (q (q (w 0xaa23aec5850ca3 0x5340bb4a678bd6 0x29ae04780ba94d3 0x29b623689310a21) (w 0x20d2537c1170fcd 0x322538c82509b2 0x10ec14080ef029a 0x29d623e861094e7)) (q (w 0x26ea53bc40314d9 0x122c30849bb892e 0x29ee0a6818c94f3 0x252e216894b13f9) (w 0x63a53ec49f0c25 0x1541bd40c38186 0x2a06329829694ff 0x2a0e16c81991411))) (q (q (w 0x2892542c5850c45 0x8f42f185b30362 0x16ec169828d07a6 0x18b44768573042e) (w 0x1d1431186270a1a 0x1c1c3ad86fd0ede 0x1bb4378876b0e9e 0x10b453186570dd2)) (q (w 0x10dc23846e98c2e 0x1ba626c86e88ddb 0x1bc62c682d70c49 0x18423a2c9310a19) (w 0x24b437c4a258bee 0x2a2279c4f3073a 0x1fc0a0492d848e 0xdda544c49f150f))))))) (q (q (q (q (q (q (w 0x17a42384a8b8d8a 0x2a3e3b28a84951b 0x2822524c2e31491 0x1da42e04a91834a) (w 0x28543134a938c5a 0x2a5616c80e108c2 0x170253ac5f914e9 0x13b4236497192e2)) (q (w 0x17742a54a9786b2 0x292254dc46b1533 0x2a76186830904b6 0x183a54fc0d708c1) (w 0x120c3074aa18bf6 0x2a96203837a9547 0x25da553c5a30c59 0x1dba554c1470292))) (q (q (w 0x123c3074aab8e9e 0x2abe31d8aad8bf2 0xdf2558c5eb054d 0x18ec5514ab393de) (w 0x1c4a55bc5fb156b 0x2aee3128ab99372 0x9e452aca551451 0x10f427a846e957b)) (q (w 0x2b0621f8472957f 0x2b0e19489430895 0x2b16477892b0891 0x2b1e17082e70411) (w 0x189438dc9610e35 0x258629485850a9a 0x2b2624c855d0c21 0x185c51fca3f0c4d)))) (q (q (q (w 0x4ca566c0d71597 0xaaa339c37b0ce6 0x6cc14d4acf80a6 0x2b4e528837895a3) (w 0x25da56ac22502f5 0x154256bc5ad0b5e 0x1d3c39b4ad98bba 0x2b7638f85c115b7)) (q (w 0xaa456fc24503c1 0x2b8e16c829695c3 0x4fa56ecadd0a99 0x2b3c56f4ae5809a) (w 0x2b9e23982ab0552 0xaa41228ae503c1 0x168c4b04ae58556 0xd6432d49618c2e))) (q (q (w 0x161456e465b885a 0x170256ec5290b46 0xbdc56348f991f2 0x280a574c30d061e) (w 0x99c12e8209158e 0x28543144aeb95d2 0x1c4a577c44d15db 0x264c29a47138e9e)) (q (w 0x2bce0a4816895e3 0xbd2555caab0e3d 0x2bd6184830f04ce 0x5a2390c73b0e41) (w 0x13e42914187830e 0x12e42904af78826 0x1d44e34af989ea 0x2bf62c2862495f7))))) (q (q (q (q (w 0x2ba257fc92b0889 0xaaa580c20904ca 0x1cec38a4b0383ae 0x4fc013813a8e2b) (w 0x1b2656d86c88e77 0xbd456dc2410619 0xbd2582c2e31492 0x2c1e184830f04ca)) (q (w 0xbd412d80a304a1 0x2c1c1718a49160a 0xbdc133820884a3 0x2c16184830f05e6) (w 0x189c3a6c9b90e99 0x2c2630b89b98c0e 0x11b4585c8ff0e91 0x181a586c3590c0e))) (q (q (w 0x2c2c2344b0f9252 0x822588c42d0c0e 0xc8c1c84b1385e6 0x2c5e58788ec962b) (w 0xa6a58cc4790dd9 0x112258dc0270052 0x2c7630389a39346 0x2c7e44d85a31129)) (q (w 0x2292590c4ed162d 0x2222591c895085a 0x263a592c8ab06b2 0x10b458e498f8486) (w 0x2ca65858606964f 0xa72595c0fd08b9 0x2cb629f85e70be2 0x2cbe2f385f10541)))) (q (q (q (w 0x2cc630084371655 0x181a326c64d000d 0xbac1844b338e9a 0x9745244b3585a2) (w 0xc3417b8a48966f 0x13b43f44b39861e 0x2cf648887f89677 0x65259fc3590aa5)) (q (w 0x27c05e4b418146 0xa8c12282aa9687 0x1b241bd4b4584f2 0x1b2620385a30b86) (w 0x181a5a3c5290a99 0xa8232ac7390caa 0x1d2c303473994ae 0x75c17582ac94af))) (q (q (w 0x2d2e2d185c09693 0xa9a568c2d115a1 0x91c0ca4b4d85d6 0x2d4617e82ad169f) (w 0x1542120c2410559 0x2d561ac8b538a52 0x17ec5abc63b0c1d 0x2d6e2168acc96b3)) (q (w 0xc325aec0c70be9 0x2aac3194b5f85ea 0x1c7e3a7871e96c3 0x80e0ff820305d1) (w 0x90617b82410619 0xab2562c42d1589 0x1adc33d4b6385f2 0x258e24c89628cf7)))))) (q (q (q (q (q (w 0x1aea5b2c35308e5 0xcd44f4c39d13d2 0x2ce459b8b0496cf 0xb8c133830e966f) (w 0x2da627688ec9673 0x2dae017822503a5 0x1882496c0511259 0x15f42db46218b02)) (q (w 0xdbe18e836e8b6f 0x14b21b6c31d06d9 0xc6c1a8452d8642 0xd2e18d834a86a3) (w 0xd3a1a6c31b0699 0x1204489434f8636 0x16762bd859c9227 0x28a22cfc57b0b3d))) (q (q (w 0x11fc5984b6d8bf6 0x258e31b89629663 0x164a47ec0f511f9 0x6b40ec45938ae6) (w 0x9de0d7827683b3 0xcd219bc313066d 0xc541b143358626 0xd9618a836486c7)) (q (w 0x16d20dcc1ab0371 0xc4c19945b58aea 0x16ce2ba85b28667 0x6ea295c5770a55) (w 0x17f44e541bb8356 0x29962fe8a649397 0x2a5a595c6011655 0x98c4da4a97822e)))) (q (q (q (w 0x26b618d89ac936b 0x2782164c5e50591 0x13a41ed49e18af6 0x2b5e2ba8ad687b7) (w 0x1a2e3c5fb0b8d 0x1914003464b8c96 0x191634681fc800f 0x8fa0fec68f03f9)) (q (w 0x1a6413b423f8d2e 0x1a36367839c84ef 0xe72347c6d10739 0x1b5c1ce46978daa) (w 0xf8636c83e0873b 0x12ba34cc6f3095d 0x1bdc25746cf8dea 0x1b46386852a895f))) (q (q (w 0x178a295c70b0a55 0x1d0c2f146d58e82 0x8fe3b5823e8bc7 0x1a621f0c76b07c1) (w 0x1d7c36746998ed6 0x1b563af86d48d9f 0x198a2f1c74f0bc5 0x1adc33c46638e0e)) (q (w 0x19163ab86448cf3 0x1a346c7570d19 0x1d640fe40078eb2 0x1a3e3ac868e83fb) (w 0x1a1a340c7470d01 0x1d1c35246878e8e 0x1ade3a386ba8d4b 0x1cb235dc7470d81))))) (q (q (q (q (w 0x1bec32546c18e5e 0x1a5e37d86968c97 0x1a2a33bc6b50ced 0x1ad4330468b8d6a) (w 0x19f635a867c8cc3 0x52354c6b50d51 0xe9c00a46b590da 0xc7e18f8014874f)) (q (w 0x5218dc31b0029 0x21ac00a46d79006 0xc4618880148db3 0x5218ec31d0029) (w 0xe8400a43218642 0xeb61d680148743 0x52379c81f0029 0x214c00a46f590c6))) (q (q (w 0x1bee42b80148def 0x52383c8790029 0x216c00a470b90e2 0x1cb643380148e1b) (w 0x52397c7a30029 0x20e400a474190be 0x1d1e3c080148e87 0xec200ac7c50029)) (q (w 0x341d840138026 0x4600883b0801b 0x1b421d8c5fb1579 0x6c429546d18362) (w 0x171e2af85c68a57 0x1d3e31585830a89 0xa8439c802903a5 0x4400988748eaf)))) (q (q (q (w 0xa823acc8db001a 0x1bca3afc1c504fa 0xe5a3b5c0eb01f6 0x21123c0c4230ace) (w 0x21123d1c83b06b2 0x22323e2c84b0b46 0xa82401c8c90652 0x77c18f481f8386)) (q (w 0x1c5429b48399356 0x96c1328b1290a7 0xcca42bc30f0612 0x2dac0bd43338d72) (w 0x175c311485b8536 0x23dc481853710bf 0x10c421789dc90c7 0x21ae06b844e90cf))) (q (q (w 0xdf2436c40306f9 0x6cc29c48719472 0x111406585dd0536 0x21e64a288f7089e) (w 0x183a4eec4cf08ed 0x82251cc5f908fa 0xc1255ec26504b6 0x134c4d44b6f85d6)) (q (w 0xfe4200839c9353 0x2dce2c385be96e3 0x3225bac4d50a1d 0x1e4a5bbc27d087e) (w 0x144a5bcc8db157a 0x24cc2874b7b96e2 0x2dfe17c82a896fb 0x2e0e3fc8b8184f2)))))))) (q (q (q (q (q (q (q (w 0x1fea5c2c4d30a1d 0x23d42244b8785f2 0x1bfc37e8945121a 0x2e145bd4b898a1e) (w 0x14a42d1854a96f7 0x22c03880be9717 0x2d0e0328b42971b 0x144a5c7c08f016d)) (q (w 0xbb43184b918802 0x6c429b880c9727 0x6cc5144b958356 0x2e66486866c972f) (w 0xc6443085850a69 0x15e43124b9b8626 0x185c57e4b9d8ae6 0x1aae35582dc973f))) (q (q (w 0x189a5d0c5790c45 0x2e9616a8ba38c36 0x2d0e5c68b4310e9 0x18ba48ac6011229) (w 0x111211ac235046e 0x1b6a5d3c3170626 0x11c2205c40b0d1a 0x14da36dc43708f6)) (q (w 0x15cc5d04ba98aee 0x163c19787109743 0x2eb602385509757 0x2ebe11b8233168d) (w 0x2ec61eb83dd0a95 0x14d25d6c0451759 0xbc43174bb38a52 0x15e42ba862c976b)))) (q (q (q (w 0x2ee62948bac976f 0x2ea25ddc43708bd 0x83c3124ba98ae6 0x10141be420f8b22) (w 0x16444f5820e977b 0x4c00886f4841f 0x138458b49eb801a 0x2f063668752977f)) (q (w 0x2c5a16ec2bd05b9 0x9c44714bc3899e 0x15dc29a4bc58f2a 0x187c3174bc78ae6) (w 0x11741e184c89793 0x2f3639087509797 0xc72519c5a11465 0xedc4784bcf8026))) (q (q (w 0x1c9c2c94bd1876a 0x1cc42d94bd38d2e 0x34008870c8b67 0xdf2398c8a90026) (w 0x144a4ebc51113ae 0xcb41bc49d993b2 0xb94081898a97ab 0x2ae429a4bd78c02)) (q (w 0x163c1da8bd98c46 0x2f761a9847497b7 0x2f7e16882eb060d 0x2f8620784190eb1) (w 0x2f8e21b847d08e1 0x116c22e83c30699 0x2f9e00580f117cb 0x74a5becb7d11d9))))) (q (q (q (q (w 0x74e2fd8a290762 0x28225f4c43f08ed 0x2fb62708beb8c2e 0x1a5a5f7c00d0699) (w 0x1b4a5f8c4dd09a6 0x2e225f9c4dd09a6 0x11f422d4bf581ae 0x24344764bf7886e)) (q (w 0x2a741268a4897f3 0x822128cb0704a2 0x1b7a12ec26704ba 0x1c4254ec87905a2) (w 0x41400a4bfb8b0a 0xb9414d4bfd8206 0xd9c1b58bce97ff 0x3006113859e979f))) (q (q (w 0x235c00980110e15 0x3016078831c9807 0xe6248ac4371229 0x18643114c07867a) (w 0x26341a883949813 0x26360788bfc86a3 0xe3a296c57f0a59 0x11725fec3970056)) (q (w 0xb443154c0b81e2 0x143c4a38448981b 0x303e486862e928f 0x1fc2608c7050a1d) (w 0x24cc3164c138b46 0x168c60bc50f182b 0x306e04f80b69833 0x11225dec05f1779)))) (q (q (q (w 0x163c29a4c1d81ae 0x2ec42884c1f864e 0xd8e02483629763 0x30861e983cf0a95) (w 0x1cac2da4bb19762 0xc4c1bb88508e57 0x9405d4c23862a 0x137c2884c25817a)) (q (w 0x30a60ed82a6984f 0x30ae19880db089d 0x181a4dcc5d91371 0x30be3808c2d9342) (w 0xb343104c318a1e 0x30ce245860e8c43 0x131a61ac4030a19 0x2422263c4cd0746))) (q (q (w 0x18e430944cd8346 0x26a61cc563186f 0x30ee05d80bd004a 0x246261ec40d0a45) (w 0x2a261fc5a30c2e 0x31060c8818f0496 0x2a4e2d186171525 0x4fa621ca670c1d)) (q (w 0xa045724c458936 0x311403a80690de6 0x5bc04d4ae58936 0x2f410f802d0796) (w 0x17e422e416f8172 0x161430b8970988b 0x1d407c814092e3 0x312602686f2988f)))))) (q (q (q (q (q (w 0x1daa625c2790555 0x4ec09f8473009e 0x1dcc3194c4d886e 0xca454e8a56989f) (w 0x314e07a813a98a3 0x2b7a62ac3591055 0x2b7e15482ab009a 0x2bbe2eb85dd15dd)) (q (w 0x1d8c22685d90c51 0x14d438b8715133a 0x15bc24e813e98af 0x2674226456f95ca) (w 0x18a429a85d90e2e 0x18ec309444d95de 0x217c29a4629893a 0x316647b8a5690bf))) (q (q (w 0x20cc616876110be 0x2084194856f0c52 0x20c4414858515ca 0x217e497813e8adf) (w 0x217a2b7c5090ade 0x17dc307485f8a12 0x18ba616c49d0c76 0x185c2d185531692)) (q (w 0x2da43ef4c5b86b2 0x317615682eb05f2 0x4fc2428b271049 0x30b441981370196) (w 0x1efa2b7c56f10be 0x904563881b152a 0x185c4178b05166e 0x24bc412885f8c7a)))) (q (q (q (w 0x15bc41a813f090a 0xb44584456f8a12 0x317e17c8308985b 0x2cc0414c61985a) (w 0x2ce18081950096 0x20a42c283290a75 0x2cc18282f50396 0x20bc58d829b0366)) (q (w 0x12c37940b39042 0x5dc0a68195004a 0x2a543df82f902f6 0x145c61680b31036) (w 0x20c447b8c610a36 0x20cc303885f0e96 0x185c2b7849d026a 0x32c593402595ca))) (q (q (w 0x14ee012813b0167 0x2b2a42fc63b1885 0x1b2258dc42d05a2 0x1df441586c986b2) (w 0x2bd458382531062 0x1544178b1b061e 0x14ec419863b1042 0x15bc572813b0196)) (q (w 0x31542334025804a 0x181c3a4853b91fe 0x2b7a58dc4ed085a 0x18ec24e860f0bd6) (w 0x943ef8b1b1066 0x9657288210ade 0x13e456fc04f06d9 0x2b9a58dc47108e6))))) (q (q (q (q (w 0x2a8c2f585e9090a 0x310e01288250c76 0xaa415682811891 0x2c5c1758c498e76) (w 0x12146244c61890a 0x1a32631c56f05d6 0x164c3ef872509ce 0x85c192832915ea)) (q (w 0x2c24311837d05a2 0x20c431e852307e6 0x185c416881d105e 0x1d4c366874b1206) (w 0xdea57ac4cf0c0e 0x12142b7805517ba 0x188a5eecae51042 0xf7457a8bdd0b76))) (q (q (w 0x31842678c630c5e 0x1d4c481890d0d9a 0x20cc303874b0e92 0x9441284851886) (w 0x15bc02a8ae51042 0x3172012c8350c2e 0x243409d876b009a 0x15bc41286070e92)) (q (w 0x1424012892f1046 0x208c6268833106a 0x2abc2848025125e 0x276a012c0251046) (w 0x101441a84d918aa 0x184410877d034a 0x209409f805500d2 0x1dac0128827189a)))) (q (q (q (w 0x15be09d80f70f7e 0x1dae37e88ff08d1 0x143a497c6171505 0xd644a7476b8ed6) (w 0x2b9661785109507 0x24ba57ac5f30551 0x278c3b6492f89c2 0x2f7616c88ed0c2e)) (q (w 0x27f416c85d91411 0x310e28786ff128a 0x4ea624cc49027d 0x100c5724c4d8196) (w 0x1b6036814095cb 0x2e2262ac0a30319 0x317630b8a090522 0x1df403080e70de5))) (q (q (w 0x67c09f813b0e76 0x208c4978c5d0f7e 0x1f7c27082eb0ade 0x20d4012882705f2) (w 0x14ec37e456f9892 0x31262d1882a8a77 0x11ca62ec66116e1 0xa442244c619356)) (q (w 0x3196330808698c7 0x2892633c069063d 0x314c40d4c698aba 0xd645364c6b8ade) (w 0xdb2536c40309b6 0x31be2388c6d87d2 0x2a0a638c43f08e6 0x18409f4a83885a))))))) (q (q (q (q (q (q (w 0x16941ab854a98e7 0x3e407486f298eb 0x31e66398c778276 0x29362e18a4d0a25) (w 0x1df263dc5a31069 0x4ea63cc1a518f2 0x30bc2894c7d81d2 0x1df4410840518ff)) (q (w 0x320609e806100d2 0x32040658a5d1711 0x4fa640cc7918ee 0x29c423a8c83809e) (w 0x20d463b8c81099e 0x206c63587bf1046 0x31de01288270ade 0x1a445f885ab182d))) (q (q (w 0x189c31182db0b16 0x2dec37f8903174a 0x20743fe8b7b8c2e 0x2a0c4104c81905a) (w 0x158c4128a711056 0x20c431c86131866 0x17ec41a8c791902 0x1a9c35486a51046)) (q (w 0x1efc63b88330572 0x94413812118d6 0x262a15cc56f1036 0x18aa541c60101fa) (w 0x3f409d4c339572 0xae62b7881b0572 0x15be50485d90ed5 0x4da635cb2f0a85)))) (q (q (q (w 0x1a409b4c7780ea 0x190435c833498f3 0x2806500862a9903 0x91c0f04c858812) (w 0x29c44134c8780a2 0x23c05f4c898912 0x125405988229917 0x127c4198489104a)) (q (w 0x323e17b82a8991b 0x2b86379828115c1 0xbe43ef819f1861 0x1ec3be8ae1055a) (w 0x20cc6468c79026e 0x32246468c77093e 0x9fc1544ae1904e 0xae40128ae098ef))) (q (q (w 0x31e6617850c95c3 0x322654a86171069 0x209464482a31035 0x322624b88230916) (w 0x1f7c41a819916f5 0x1aa43528c8905f2 0x1ff430282b70d4e 0xae4090882d103a)) (q (w 0x2b9215bc025104e 0x1f7c41a819909c2 0x321c15646a585f2 0x6643ef86a9832a) (w 0x30bc2868513099e 0x100c15b88330d4a 0x944138ae11042 0x2b1c31f8308856f))))) (q (q (q (q (w 0xab44178195048e 0x1f7c2708834848f 0x209c26782470d4b 0x209c20185b918f2) (w 0x20cc15b87bf004a 0x20d2123cae11042 0xbac17c87df177e 0x944138833048e)) (q (w 0x10b429d850c848f 0x20944118a71056f 0x100c123848b092e 0x208415c8025104e) (w 0x2bfc473424795c2 0xbac5ee453b8652 0x2ba4186881b0f7e 0x10143be8271166e))) (q (q (w 0x20d431c882f056e 0x125c412882314e2 0x30b418242b78916 0x2bfe1758b1695cb) (w 0x239a5bdc2e70609 0x26940eb8ad995b2 0xbac3a482ad11fe 0x321e1ac8b170c0e)) (q (w 0xaa413f825d0619 0x9fc12e8ae49913 0x20bc57f8c8d8552 0x20d441882b71066) (w 0xae45708821048e 0x323257fc025104e 0x20bc27087df05f2 0x2bfc41a82b71066)))) (q (q (q (w 0x9441382471062 0x9657088210572 0x91e3be819f0fbd 0xa4e22582930a71) (w 0x239c2d189f7189d 0x251447b8292856f 0xae63a486068527 0x1542570c5570c19)) (q (w 0x240c39086270bae 0x10b447386eb0dde 0x9341244aff86b2 0x313e21b84728493) (w 0x1742646c1e10555 0x21aa648c58307e6 0x6746184c938652 0xb8455e8a0c992b))) (q (q (w 0x27c64f8850e992f 0x1f7c3b9819d1821 0x304617582f911da 0xc143be82710c7d) (w 0x304428481a70612 0x30c4012879d106a 0x68c5044c999066 0xb4417287bf0c2e)) (q (w 0x20cc158881b1932 0x326641a80250f3a 0x2b86414863915c1 0x2b865708c491061) (w 0x7f464dc6a30569 0x1ff460b88ed047a 0x1bf44868605105a 0x282448482170a1e)))))) (q (q (q (q (q (w 0xaf464c88350c2e 0x143c37e890d11da 0x327641a86171412 0x16a441886391911) (w 0x113c21783b912ee 0x251440e882f0892 0x242410b850f0dfe 0x1ff441686171412)) (q (w 0x28c42978ae09913 0x304448482d10612 0x2824012879d182e 0x17e441a8c990c2e) (w 0x304411e8c891046 0x243464c8c1711da 0xa44169850f0dfa 0x327441a86171412))) (q (q (w 0x1122570c0250f3a 0x16a43164c1181ba 0x327617b82089913 0xd541edc3db07c1) (w 0xf8648688ff0b52 0x183430985f90945 0x11b449f854a993f 0x328e31c8c9e9943)) (q (w 0x32964868aa71055 0x1d6a653cabd061d 0x329630b8623194a 0x2a9c3b4c7690b7d) (w 0xaf44764ca98b46 0x20c45188ca49957 0x28c641a8c990c72 0x115a652c2d10c85)))) (q (q (q (w 0x27d45534cad886e 0x20c430b882b13eb 0x32be41a8c990c72 0x100c410855d1399) (w 0x326431c8831195e 0x121c3084caf9462 0x2084659c55d1963 0x209460a850d0806)) (q (w 0x31242fb8617158a 0x30546578822982b 0x20d431c88311462 0x2b84094812d1932) (w 0x2c1a518c0250f3a 0x1efc5188b07992e 0x1f7c0d3877d0346 0x943ce8ae1033a))) (q (q (w 0x2e043ef4a31905e 0x305641a8ae189c2 0x266a624c68f1935 0x2462438c871025e) (w 0x11dc5384c978b0a 0xaa415685f300a6 0xbe43524a71899e 0xab45a781e08d4b)) (q (w 0x29c441a84e10fbe 0x1a9651884cf0d4a 0x185c303874d0c45 0x17fc4148585106a) (w 0x2c123a6c5fb1066 0x20bc3a688310c7a 0x20d23a6c6a5104e 0x20cc3a682d11612))))) (q (q (q (q (w 0xcfc22b474d8bf6 0x17c3644a31891a 0x29c65a28a488d93 0x269454d4b4f905e) (w 0x123c5ac4a9b91fe 0xbcc4c7830e9933 0x32be2768ac49937 0xbcc1514cb5822e)) (q (w 0x181c431874a996f 0x72c4148cb98b0a 0x32dc15182f70412 0x20cc4188a290366) (w 0x209c417863b0c7a 0x72e5a7874d0d4a 0x326a65dc00f1919 0x1d3451481cb105e))) (q (q (w 0xdea0e5c2a3169e 0x17523a6ca9b0d8a 0x27543b74b4f8846 0x17c20388ed06fa) (w 0x329c575877d1062 0xca45ee87bf05ce 0x209c31d8aad1046 0xbac15888330d4a)) (q (w 0x20bc1798209106a 0x1e740e5881b05ee 0x94c57442e7804a 0x2f7441587bf1526) (w 0x20844b188310b0a 0x209c31d882f05ce 0xbac15888330d4a 0x1e740e5881b106a)))) (q (q (q (w 0x274455342e7804a 0x45c418882b08d2 0x18344128557085a 0xb9c41485f71546) (w 0x18ec55688230c2e 0xac441986a5104e 0x206c17c87df106a 0xb9e012879d0396)) (q (w 0x2a8a4e8caab0c5d 0x13b44128483151a 0x209c31d82e7099e 0x20d415888330d4a) (w 0x72c40d82f90fbe 0x112a173c0250f3a 0x217c4134a8d95e2 0x206c15888330d4a))) (q (q (w 0xb9c012879d0396 0xde4095846a90bf 0xa4c36386eb0257 0x20ac194852906b2) (w 0x126441085571052 0x208c2418825085a 0x1a94413863b155a 0x72c40d82b11066)) (q (w 0x1832551c0250f3a 0x18ec1738aa314ce 0xac441986a5104e 0x943ce81cb1036) (w 0x23fc365812a9547 0x10b422586dd0dc6 0x75c63d85528257 0x2a9263dc9a5055a))))))))) (q (q (q (q (q (q (q (q (w 0xb8455e877d00be 0x27f43df8309061a 0xd6463d86c50dba 0x10b455188311056) (w 0x12642418821104a 0x2ab4411882f10be 0x20cc35288270c76 0x1e740e5881b0562)) (q (w 0x2e5a012c2e7004a 0x285422641cb85a2 0xca422742e78892 0x1df629485368d4b) (w 0x1e7626884330ed5 0x162c50289050c55 0x20ae62c8b9a8f7f 0xc5c42fc9af0889))) (q (q (w 0xb2c4c74aa38626 0x116a165c30f0612 0x17e4552c457006a 0x271e03989c6972f) (w 0xdb263dc1a30a25 0x159440e4c9b8ad2 0x93c0ca4ca790de 0x32fe0cf8a0e997b)) (q (w 0x3306080834108b1 0x330e18983151479 0xa6a32ec65d010d 0x1fc40e4cc5838a) (w 0x2f065e08378998f 0xa6a664c5ff0ebd 0xcfc22e42cb8596 0x33364b9881c9997)))) (q (q (q (w 0x333e23883e908e5 0x4da668c49d0275 0xf0c22e4cd380f2 0x2f2c22d43c388b6) (w 0x33560ce850e9797 0x152a66bc5fb053d 0x157c40e4cd99556 0x33764958ba699b7)) (q (w 0xc541bb8a511735 0x15a44e64cdf8626 0x338e24f897299c3 0x1b34672c7530c0d) (w 0x19c0fa4cc39986 0x332e2fe8cca99cf 0xc12674c1a7141d 0x12545434ceb85ea))) (q (q (w 0x33be1f9850c99db 0x1162678c4170a3d 0x3a45bb4cf3867e 0x33d621d845a96ef) (w 0x33de0f882450619 0x167267cc5611039 0x10ec6654cfb845a 0xc545e0860699fb)) (q (w 0x1fc1cb4cff8626 0x340e115859c9a03 0xc4221ec43d08e1 0x15943094d0581d6) (w 0x1b346114d078c6e 0x308a684c54b0e46 0x214420188e71202 0x168c6844901862e))))) (q (q (q (q (w 0x3412611c319062a 0x24405f4d0581f6 0x133c23844218842 0x342e19f838e9a13) (w 0x343603380730621 0x5da687c4db0a1d 0xcfc6564d1181ea 0x331e663813e995b)) (q (w 0x27164a289c50895 0x1d7a689c05519fd 0xaaa3afc5ff01d2 0x10fc58d4d158502) (w 0x2144689813e9a2f 0x331e4398cc71a27 0x108c1cc4d19944a 0x34760758cfc9a37))) (q (q (w 0x21da68fc069027d 0x1b744d2890d18b6 0x3484626844a9a43 0x34864288313062e) (w 0x2712691ccdb1a31 0x181c67f874b00aa 0x34624e2c313062e 0x1cc41c4cf999f2)) (q (w 0x20e622e813d0876 0x34360758d0d027d 0x21444e288551072 0x348c67c8873103a) (w 0x2716661885c9073 0x33e609f81e91039 0x346441c85eb0556 0x346606581369073)))) (q (q (q (w 0x1d2c02a89450896 0xc5c67fc60719fe 0x8ec2da4d238626 0x1d244d285510a96) (w 0x19a466186070d82 0x11ac23384db023e 0xc5c1cd83151652 0x48418c80050006)) (q (w 0xc59489ec8007 0x124423f885d10b2 0xc5c18a8d2310aa 0x164f688768007) (w 0x21521cdc317062a 0xc42884951546 0xe6a2dac8651072 0x217442c885519ba))) (q (q (w 0x21cc24e848b092e 0x122dac8390b6a 0xae418b831511fe 0x17e424b860e800b) (w 0x1b065d388548cd3 0xbac36a82730551 0x27dc3b988ed0c2e 0x21dc26c89ed0dd6)) (q (w 0x20e618c8317062a 0x2164594c47f0275 0x320c6824cc39072 0x11fc21b84731986) (w 0x181a641c83910b2 0x21945a98bcd979a 0x1d2a661c1d7062a 0x9e441b86070526)))))) (q (q (q (q (q (w 0xc4c18b8cc30556 0x218464188550632 0x326c40e4cc38b6a 0x11c423983e900a6) (w 0xaa42f585f30c22 0x184266ec48b055a 0x330c439848b19f2 0xe6267cc83910b2)) (q (w 0x15a403f86ff19de 0x2e9c1b681e1128a 0x11cc26783e9159e 0xa9424585e908e2) (w 0x330c4398cdd048a 0x215467c883910b2 0x33be2018c2299bb 0x20742b2886510de))) (q (q (w 0x184443b8ccd10a2 0x122c66e82ab0bd6 0x20e442c8cc310e6 0x12745ab4c839906) (w 0x112a5abcc8310ba 0x329a661c313062e 0x31346614ca79736 0x329c38b899d093a)) (q (w 0x21542da8c8310ba 0x21743148b570bf2 0x2d5e66385b59906 0x126c42a8cff10a1) (w 0x217418983170922 0x2d5c2da88731906 0xac01a813c8b6b 0x1340278c6096af)))) (q (q (q (w 0x2b041c0813e98c3 0x16d419f8d128703 0x21dc677885c9907 0x214433488650c76) (w 0x21ca653c5b5067e 0x21ca641cca71906 0x320c24b8491138a 0x27162da833f10a2)) (q (w 0xc540eb855110c9 0x185c43b4c838632 0x320c15582730e7e 0xc5c5cd870f134a) (w 0x26ea4e2c9c50632 0x343409d4c838aca 0x6646184ca78922 0x260c3e187e31987))) (q (q (w 0x133c09d8d0501ee 0x216423f843708e2 0x21cc653885d000a 0x20744e2886f1906) (w 0x1f0e630813e800b 0x21942ab8d2110dd 0x16d45ab834f144a 0x217424e800510aa)) (q (w 0x14360439b8736 0xe6e1cd86eb128a 0x2d5c1a78cdb1449 0x16d41cd88590916) (w 0x347c188434f800a 0x16d424f8b570702 0x2e2c43b4381869e 0x21845cd870f134a))))) (q (q (q (q (w 0x17dc564439b862a 0x258c437839b0d83 0x20e442c434f869e 0xd3e1a7885d0702) (w 0x21921c0c49f18d1 0x17fc150434f869e 0xe24428439b84f2 0x16d409d81370006)) (q (w 0x4fa001c34f10e6 0x1fc09f45b58912 0x21ca41cc49b103b 0x25143a5834f0c0e) (w 0xc4c18b80cb0896 0x2194001800510aa 0x1611281d08007 0x55622081550191))) (q (q (w 0xe6a0abc157059d 0x1c41c842cf838a 0x3a407c86fa869f 0x71413d829c8737) (w 0x25a612b89688883 0xe641f5804f06dd 0x185c48443eb871e 0x154411d81d8938b)) (q (w 0x316429a4ac98a96 0x162c3114b578b0a 0xdec09385109737 0x31a630b8c16824f) (w 0x320e06980e30c99 0x3400880130e5d 0x3c43274ca78f66 0x105c008464f8876)))) (q (q (q (w 0xb141044cc7881a 0x235c0068c02999b 0x32b62fe8cac9807 0x185c66dc2d90c4d) (w 0x33be16b862699bb 0x33e6202819f0a21 0x4dc09d807b0941 0x255e25e895699ff)) (q (w 0x4ec39d80e70dad 0x2d5449f846c9a0b 0x158c4e6493f86b2 0x344e2b487fc9a1b) (w 0x1b5c29682cd16b9 0x204c0de81df0412 0x2012166c5fb04f2 0x15a4406881511e6))) (q (q (w 0x348620189d896bb 0x29c2614c2f71851 0x7141664a719026 0x348e270850e859b) (w 0xa7c14e82cd0ff9 0x2d141558a710762 0xb362fd82790546 0x6c40d683590aa1)) (q (w 0x2caa692c80f14e3 0x2ae43114b2b892e 0x349e4068585172a 0x34a640a85670ff9) (w 0x205440785a30a99 0x6c40d687fd0ab6 0x2012695c749134a 0x14e419485851a52))))))) (q (q (q (q (q (q (w 0x23dc695880d172a 0x6c40d586070e96 0x41440f4d29902e 0xb2414f481f8c02) (w 0x180413c80f1168a 0xb244bc86d68593 0x1ff429685f5103e 0x1d2c69586d50856)) (q (w 0x34a440386010c0e 0x9e40d881af0c2e 0x2452164c2cd102e 0xca429c491588f6) (w 0x34ae0d881ab1a53 0x2062696ca490539 0x292414d42c98592 0x2c4a697cb451026))) (q (q (w 0x2d144098d2f037a 0x3e436b4b138546 0xaac0ef8b1301d2 0x14b45154b1384f2) (w 0xa640de81c50412 0x324c40242999026 0x11c44058481128a 0x133c27088090e96)) (q (w 0x206458b8b270c0e 0x17fc40682f90fba 0xb3440b87bd05d6 0x201c14c8d2d059b) (w 0x204c07880c701da 0x2d140658b130f36 0xb3214cc2790546 0x82410e8a550bd2)))) (q (q (q (w 0x9c40381f705e6 0x1b5c40f81c301fe 0x2d1415181df0532 0xb2413c88130556) (w 0xa660658b130f36 0x822164c2f7132d 0x292414d81bd196e 0x9e461482991026)) (q (w 0x254c23442998ffa 0x254e5e68a70859b 0x28ae21b847b1995 0x29c60e285611659) (w 0xa6a589c3b906ed 0x2d842a64b2d81f2 0x2054479880c96c3 0x23ce0d585650abe))) (q (q (w 0x2a9a5e6c35313b9 0x13645534cb7899e 0x2a9c4074d2d8c2e 0x185c26c862c9a5f) (w 0x17fc16f84409a63 0x34ce1b9850c8883 0x3dc14b82d90f79 0x1ffc0d581af0196)) (q (w 0x12545438d358532 0x201c40287fd0d36 0x34e603381369a6f 0x4ea4a9c953101d) (w 0x254c40b8d3b892e 0x34dc403869b1a6a 0x14344998d2e8d37 0x205269bc4d912a7))))) (q (q (q (q (w 0x2e564068b950b0a 0x254a69ec55f0aca 0x18e440a84d90806 0x1ff469e860d1032) (w 0x202a69fc5f911ee 0x34f43088d3f091e 0x34fe2fc88f70ffa 0x27342b1855d1729)) (q (w 0x2e5647b8d3f100a 0x34fe2fe833f08bd 0x201c5ca82b1102d 0x1a6c3cd82990ffe) (w 0x2e560ce8d0e8d37 0x20626a0c2b10f35 0x6fc0fb4d438c2e 0x1a6a6a3c0731a8b))) (q (q (w 0x352652b869b9a86 0x1c746868d251009 0x201c6a488170d36 0x100c30b8d369a97) (w 0x17e4308848f1016 0x352440b89cd100a 0x20646a58815100e 0x349468988049a6f)) (q (w 0x205c34d871d1a6e 0x18e4306469b9a92 0x34ba692c5f91a27 0x20643b6861709b2) (w 0x203a697c6291016 0x284436e89a516aa 0x17dc24f880d100a 0x10b40d6860d0c26)))) (q (q (q (w 0x269c6954d378d36 0x2014406880f16aa 0x269e0d685630aae 0x206430b86d514ad) (w 0x1a6c21681b1035e 0xb640708a809a57 0xa643ff81ab035e 0x6ac0d78a809a93)) (q (w 0x2062540c2990ffe 0x203c4058aff09b2 0x32c544880519a2 0x34ac40b81ad1502) (w 0x157c5ae4a818d36 0x34da4d3c1ab134e 0x2bfe69588170c72 0x2054697894518c5))) (q (q (w 0x1ffc54089a715fe 0x205c34d842d0532 0x18324d3c7fd1a56 0x350c39f4a818c76) (w 0x6c40d784490dba 0xa643ff80dd085a 0x1a6e34d89a70f36 0x2a1a4d3ca0312d1)) (q (w 0x1fc2504a038936 0x1b5a57fc13b026e 0xc3a5aec0fb01d6 0x196414b8c6385a2) (w 0x201406e86a50dce 0x122c243880d0f36 0x183430988070bee 0x6bc13685650c16)))))) (q (q (q (q (q (w 0x202414c87ff0356 0x182e3fe86390d36 0x203634d8a751011 0x153438e88f71a79) (w 0x203440788190b46 0x20540d881ad0ffa 0x23cc402480d8c16 0x203440387fd0ad2)) (q (w 0x1dc43598bb4901b 0x162c39084e117e2 0x6b461f854d12a6 0x20040fd81f90362) (w 0x20542d186171022 0x2064201880f0c16 0x120c243880b100a 0x205434d88090c22))) (q (q (w 0x349a0d6c80d0c16 0x182c40a88190c2e 0x16da0d6c1ad0bee 0xdc1a541b187ca) (w 0x7e620e8524806f 0x7ee0d68607102d 0x9b45748cdd0f79 0xa643ff88130ffa)) (q (w 0x20640fd874b1206 0x26545ae813c83f7 0x11fc21b87fd00fe 0xac43cd869b1012) (w 0xa643ff81ad102e 0x34d44e4869e87cb 0xf9440284030276 0x10dc23f8471099e)))) (q (q (q (w 0xac43cd81fb102a 0xa643ff81ad102e 0x269a0fdc69b1012 0xf961208ae9158e) (w 0x7ec4038d490f7a 0xf920fdc8130ffa 0x32c57143e59026 0x1ff41f2813b0f7a)) (q (w 0x6bc30387550cb2 0x205c14c87ff0356 0xa643ff8d41035a 0x35020d5c1ad102e) (w 0x7ec40581ab090a 0x6b440b869b1012 0x1f720d5c2990ffe 0xbac17c88ed09c2))) (q (q (w 0x9b43a48305121a 0x2c2431f860705a2 0x6ac242880b0ffa 0xac43cd869b1012) (w 0xa643ff81ad102e 0x352440341ab9032 0x341436b87bd01d6 0x4ec39d813f18c2)) (q (w 0x6ae34d88090356 0x35020d7caab154d 0x1ffc0d688170356 0xc3d041ab8532) (w 0x6b618c852a8007 0x33ea0fdc3190da1 0x17e45fb4299879a 0xe6e07e839a8633))))) (q (q (q (q (w 0x34721f2c47b1959 0xac4001452b892a 0x1a6e2fe8a308c17 0x2f9a34fc2e51a21) (w 0x3c63846d18c02 0x1e6e2ff8a708daf 0x83a3d0c25719ed 0x13a41f0420f841a)) (q (w 0x1ef60d18bf487c3 0x42e085800b021d 0xada087c43b0da1 0xfdc1f042b789b2) (w 0xe5401a835087c3 0x20cc03e879287ef 0x20cc03588748da3 0x1ff60d58c808fbb))) (q (q (w 0x11aa3ffc5a11439 0x20061ac84350226 0x2802402c5650c19 0xc7a403c4030b0a) (w 0x17cc014875700ce 0x20261ac854a8eaf 0x230c4f5480b8a52 0x11ac0228552901b)) (q (w 0x19340d6835b0b46 0x17741f0839d0d2e 0x6b60d589a511fe 0x762407c5dd1639) (w 0x44c2344811807e 0x19c0ef81f29027 0x281443186fe902b 0x34cc2a848178b0a)))) (q (q (q (w 0x128423b880f099e 0x1d244d2860506e2 0x251422787530e0a 0x43240cc6070e96) (w 0x13c2479c00f0012 0x11aa278c68f0df2 0x161c29a46f986b2 0x30124a9c5dd064e)) (q (w 0xdfc22d49a7820a 0x11121bfc9a708be 0x289c22249c98ffa 0x3924f5c903128a) (w 0x3960d586410cca 0x502036c0f900d9 0x9e440f46658922 0x10140d28c7e943b))) (q (q (w 0x29c6264845e9463 0x2aae1d083ad0636 0x22ba571c34d08bd 0x1fea5aec4e109b6) (w 0x2d765ae87eb09b2 0x2aaa5dac5dd08d1 0xa842f98be79a72 0x3f4300875f038a)) (q (w 0x2f9a5fac2e5143a 0x180415085f304fa 0x2f9e1728a1d01fa 0x117c21d8757026d) (w 0xe941d7834d0992 0xb9424a80fd0c02 0xe8c2598ae297ef 0x2b8e21d864f02b6)))))))) (q (q (q (q (q (q (q (w 0x2b8a602c0fd026d 0x1d5c5554ae38c02 0x29c23abc0fd0c02 0x10143c8434d869a) (w 0x1e0a538cc7f0806 0x29c44448a23190a 0x231c40389209447 0x1df2511ca2311c2)) (q (w 0x1f5c3e8858518b2 0x1e42538c2e50f9e 0x29c40d2878b1972 0x1f640d2879294e3) (w 0xb941688a2314e2 0x173c2818cbc9447 0xf241df8a239446 0xef45114a71873e))) (q (q (w 0xe7c538845f078a 0x2b8c0ac82f5069a 0x19c3ab843b0c9e 0x25a460281ed00f2) (w 0x2f9c0d98bf71492 0xb8c16f82e517ea 0x287407e86010886 0x262c24b847f092a)) (q (w 0x7ba0acc0fd0c02 0xb24524434d83ba 0x5660ac88b71506 0x4f2327cc330ef9) (w 0x288e0ac80fd03da 0x28740fa8ce70ead 0x5023abc1c505ca 0x1fc087414183d6)))) (q (q (q (w 0x5040e281f50eae 0x4f20a0c0fd02b2 0x3f4511814103ca 0x8220a0c1591506) (w 0xebc0338969069a 0x17cc13e8bcb1556 0xb7c17281410542 0x3f43008a8305c6)) (q (w 0x1eea0a0c159143a 0x1de20acc77b034a 0x5660ac8199033e 0xd3620484051111) (w 0x4400680130e8d 0x24c447747578f1e 0xcac43349318a1a 0x6ac2c58449089e))) (q (q (w 0x8cc11d85c29447 0x2a0e2ec8c8894e3 0x333249ac935154d 0x5d40bb824b0452) (w 0xd3a0c7c191031e 0x138c316424b8682 0x13b4166434f8c3a 0x139423442cd822e)) (q (w 0x1b0c1b24aab822e 0x1b0e40e802486cb 0x13a44bb4ae38936 0x117a5e5c1ab09c6) (w 0x2aa25f3c5e70bde 0x6ac56b4aa98356 0x19060d5864095af 0x219a003c1ab000d))))) (q (q (q (q (w 0x6ac32648678356 0x191e0d586468c9b 0x1a4a325c1ab0c95 0x6ac34a46938356) (w 0x1a460d586908d2b 0x7f2322c1ab0c89 0x6ac4bb41fd8356 0x6ae0d58c8292ef)) (q (w 0x22b25fac3f30ba9 0x1ea25fbc7b708fe 0x2fde5fb847d092e 0x7d2602c0e710e9) (w 0x31660338c3383be 0x1e9a638c55f117d 0x21d2640c88f0916 0x1412641c0e701e6))) (q (q (w 0x192c3494c858962 0x18145fb8c809913 0x15a459288ce9903 0x1fc0fb4cad8aca) (w 0x16dc2e74cb98ad2 0x14a42d18b60997b 0x1a4434381d8999b 0x32c62b48cb099ef)) (q (w 0x289267dc4030b85 0xa4c38e4d058abe 0x344626889468527 0x1d0268ec067027d) (w 0x22dc009800d0022 0x1b5414680e49a4f 0x59429880c1008e 0x188c23388ef0042)))) (q (q (q (w 0x273c22484450c4e 0x1db43b789451206 0xc30b8c691a62 0xe72298c4d9085a) (w 0x11c1e78d2b8c9a 0x1434010832f0182 0x1124222846711de 0x1dcc4a289cf0e0a)) (q (w 0x1364216876d0ede 0xa5c2998aee9a5f 0x100c5b345338bbe 0x2bbe21f84708bbf) (w 0x34ce0fa802903e1 0x34d606e80d50f91 0x8b6116822b02f5 0x1502569cad30a69))) (q (q (w 0xf442df41cd839a 0x1d2448685a90c5a 0x7ea69bc75112ca 0x7ee1ac835b0356) (w 0x26f2333c0070ccd 0x30407249bd8912 0xaa40ed89f89a7b 0xc9469549f9855a)) (q (w 0x3ec24a84589a83 0x9c1c84d438682 0x11a26a4c34108b2 0x20ba6a5c4ed022e) (w 0x14fa6a6c8d704da 0x15ec1d2853d006e 0x2da43fa40378afe 0x354606386b49a9f)))))) (q (q (q (q (q (w 0x315e16c858518ad 0x22a421682b711bd 0x122c44c88871a4e 0xe9424b849f093a) (w 0x354e17583af0756 0x35342a3c6170a8d 0x2c3c46f88cd05d6 0x355e15888489aab)) (q (w 0x15ec19f85fd0a79 0x168c4b84d598afe 0xbac12988df12e3 0x18326a6cd4d119a) (w 0x230c2fb83010abe 0x20bc6aa88db1a9a 0x1504191844e9a9b 0x32ce2fb8cb29aab))) (q (q (w 0xde2fb8a75006d 0xb44313861711bd 0x28841844d5b8612 0x185c698876d1206) (w 0x16344bb4a219152 0x357e1a98b8a9abb 0x16d26b0c0fb0cc9 0x69c63f4d6380fe)) (q (w 0x359e41c88869acb 0x157c20389991019 0xe944a08613110e 0x2a126b4c3af0756) (w 0xd641bb4d6b8c2e 0xdc19188a91adb 0x15fc2bd855f0c92 0x35ac4064d6f86e2)))) (q (q (q (w 0x1cdc48189d51ade 0xe9420385c30e6a 0x1cde2d183af0756 0x12642438a211a4d) (w 0xe946b48737110e 0x28862d183af0756 0x181c3a589031ab5 0x17d2510ca2111b6)) (q (w 0x9e42bf8581086e 0x288446f45818c02 0x9ac3ab826d11ae 0x20bc1d283af0756) (w 0x4fa510c2531a9a 0x221c6a6c07f093e 0xebc1d587570e6e 0x359a39bc8d7074a))) (q (q (w 0x1d444b285c3080e 0x1cdc46d863f0c0e 0xe941d783ab0eae 0x94c46f88d70b46) (w 0x2884417826d04d6 0x10240d38a4c8e6f 0xeac1d2863b1a4e 0x355a6adc5a3075e)) (q (w 0x101c46188870f36 0x25945a585c30b0a 0x356c46d86070ea2 0x237c46b85a30af6) (w 0x28841818737194e 0x20bc135826d0eae 0xebc1d583a504a6 0xd9632683648607))))) (q (q (q (q (w 0x4da181c3031199 0x261435a43a581e6 0x1cde075813a875f 0x1d5e16886170c4d) (w 0x814461895f0a7d 0x1e6e2bf857b040e 0x1e6a4d5c9ab08e1 0x14da3cdc8c30bfe)) (q (w 0xe5a109c213042e 0x2b62510c48900f6 0x39c35a4ad986b2 0x6e434086909ab7) (w 0x359e2ad882e8d03 0x79e02681e703c1 0x11ca6b4c05308e5 0x269456c4d6f86da))) (q (q (w 0x14c1b64ad991fe 0x22a41ac888680a7 0x25da6b8c4850936 0x3d457f4d738b4e) (w 0x35de30b86249aeb 0x235c4668d530619 0x15ec2be83030b9a 0x121c4544d538c26)) (q (w 0x2904201842d110e 0x4aa6bcc617187e 0x221c454832906b2 0x35e445b84990906) (w 0x237c2c280dd119a 0x17dc2fc88c31132 0x1ecc4ff860d1092 0xc0c2e688d71aa6)))) (q (q (q (w 0x354e309857b0afa 0x1db4461894514bd 0x15ec2168d310a62 0x235c2bf88cd0b46) (w 0x18ec45b88df0c72 0x26ec44c4a5f9aa6 0x1ecc53c88a914be 0x26946af8a2094f3)) (q (w 0x10243ad88870f1e 0x188c45483f30806 0x22642c28a5f1232 0x29e42fb85f91186) (w 0x23342d186170f66 0x18e446b863b116e 0x11b2510cd5311be 0x297e2018359024e))) (q (q (w 0xdc2018c971185 0x23342d18617110e 0x22dc46f863911ae 0x230a01bcd530c76) (w 0x185c44c8d59150a 0x297c443876d1206 0x273c4ea87730e0a 0x13642d18d310ede)) (q (w 0x31a409488ee94bf 0x34c43b789cf14be 0x219a52fc5a309b2 0x2e2c5a38c2b0092) (w 0xfe452089a50dc2 0x3743ad87610802 0x161442486231232 0x32cc30888c30bf6))))))) (q (q (q (q (q (q (w 0x29d401b8899090e 0x168c5108a5f1152 0x22dc46b8617119a 0x15c431d863911be) (w 0x7c201bcd5310d2 0x6cc0fb45718366 0x28865fd86fe90d3 0x297e564864b0d11)) (q (w 0x1ad22b8c5710a6d 0x1b663e806d18e6 0xdc46b8565105d 0x325e17287d494f3) (w 0x354e2c28403187d 0x151a6acc8cd110e 0x28842864d5f85d6 0xc0c1864a218652))) (q (q (w 0x68c64b830e9af3 0x17744044d7b8606 0x1dbc4e7871f11ce 0x24d26bec4d91a62) (w 0x237a6bfc4e1033a 0x230c53c88cd1aa6 0xdc2b488870abe 0x4ae194812a9b03)) (q (w 0x36066c08aad116d 0x360444c832917b1 0x14a42c288df0c2e 0x157c2b488c3110e) (w 0x20bc53c88cd006e 0x15a46ac88c297b3 0x22dc46f80370abe 0x29e45ec882f0c76)))) (q (q (q (w 0x29e626c850c806f 0x294629a8a5106ed 0x2f663118a151421 0x20224e9c9d3154d) (w 0x274c3b785dd0e3e 0x35661ac85a3154e 0x4fc39d8c610d69 0x360e21584489b03)) (q (w 0x31fa6c2c3290895 0x236c1f988b71af6 0x159c4174d7b806e 0xdc15888da9b0f) (w 0x17446bd88491b13 0x235c181857b0afa 0xca46b388c29af7 0xd6445485811132))) (q (q (w 0x1d4c366837b06fa 0x236c1f985cd0c0e 0x109c3c7805f006e 0x15f42e88423110e) (w 0x355c46b83030af6 0x236c3d988cd1af6 0x35943c74d67806e 0xfcc01b88db084a)) (q (w 0x15ec2be83030b9e 0x321e26c8c868afb 0x1e6c2c08c511131 0x21a23cdc03711b6) (w 0x21a61be853900aa 0x321c454879b1aad 0x20bc01b88db119a 0x22dc46f857d110e))))) (q (q (q (q (w 0x22a22bec8d70c7a 0xdc46d8c870b02 0xdc61688da8b03 0x31442c088988f37) (w 0x23344618d891092 0x18f445b88df0ab6 0x15f4417803711b6 0x16b4316458191ae)) (q (w 0x361c443462d89ba 0x1ecc6b3857d0b02 0x138c233457d91ae 0x1c922c0c3590866) (w 0x10d432347b38c8a 0x2c440918b269aaf 0x44c08c864c9acb 0x186c16986249acf))) (q (q (w 0x361e30b8aa69af7 0x2d5e294832916ad 0x230c4af85ff0a89 0x170c10885be92bf) (w 0x257e191895e8423 0x2e6e3a589031735 0xc1417585471199 0x15f62be83030eae)) (q (w 0x15f23abc2f90619 0x1d2c3a48903121a 0xdc46d88df0c0e 0x362621689ea8afb) (w 0x353e17582f91a9d 0x31f46c04d8b8546 0x15f46c588a9090a 0x31846a88b1a9b03)))) (q (q (q (w 0x121409f873b0276 0x24346c04d518afa 0xdc46d86070e92 0x15f46b888cc9b03) (w 0x362e0eb85529ae3 0x233446b85a3055a 0x24346a78d790c7a 0x35c43038749134a)) (q (w 0x2c2246bc03711b6 0x39c3ea8d4f85b2 0x1cec09f80670d6a 0x212401288d70276) (w 0x15f401b88db1b02 0x22a45718d5091af 0x237c45b857d11ae 0x235e21385d0916f))) (q (q (w 0xc0c58b879b16dd 0x15323cdc03711b6 0x168c5538d518bae 0x22dc26c879a9ae3) (w 0x1cc1d2479b91be 0x8e411e854c9af3 0x3636015834a9b03 0xc0c0d28c970609)) (q (w 0x325e45b850f116e 0x29ee3fa8a7b0fa9 0x67c0d280a90d6a 0x4e43c7806900ea) (w 0xeac1028489137a 0x1b7a09cc8b70afa 0x12244438c5112be 0x1c1464b878f00da)))))) (q (q (q (q (q (w 0x2264303874b0ea6 0x15ec10382050282 0x142401b88db0afe 0x1e6c45482eb116e) (w 0x29ea036c57d105e 0x2a435a80e119f2 0x1e403388990f1e 0x4dc443847f00e6)) (q (w 0xeac10281390276 0x2a606588b70afa 0x1e3a09cc489150d 0x4e4443840519a6) (w 0x15f445b80a90a22 0xd4c5a940a98196 0x12242b084731186 0x206444c42058afa))) (q (q (w 0x221c029847308fe 0xa5c0d981f7040a 0x19644d287050152 0x181c3aa87490ea6) (w 0x22dc28483030756 0xaa413981d715ea 0x23340ef83af00e6 0xbac3cd88a9055a)) (q (w 0x20bc03688490afa 0x237a036c03711b6 0xdc46d80a9962e 0x1cc09b406d80da) (w 0xdc30388da840b 0xc1417580a8840f 0x236c03682d10606 0xca443c4037806e)))) (q (q (q (w 0x2a627088de80db 0x356a181c3291285 0x1fd21d7c57d01e6 0x22dc5c080a98152) (w 0x260c054457b806e 0xdc1d780a9916e 0x15fe1b68476875f 0x1cc03386b5087e)) (q (w 0xeac6b183af026e 0xdc267879b1152 0xdb21d7c82f0afa 0x27f421584771ac6) (w 0xeac103874b128a 0xdc267879b1152 0xebc3ea882f0afa 0xdc054857b1092))) (q (q (w 0x11fc37640a9905e 0x15f40548899040f 0xdc267879b1152 0x2a60718646806f) (w 0x11aa1d5c0471a79 0xebe6b3864d06c2 0x15ee5e8858b0b89 0x13a423383d912a1)) (q (w 0x1ad617287da8afb 0x23523c7c61b0c49 0xdd43fe479b8b7e 0x8f417843758036) (w 0x2c244a88b17057a 0x9de32582768fab 0x13a430b8d890739 0xb9442d47f589c6))))) (q (q (q (q (w 0xd54695481981ea 0x2d244c3482f8656 0xbcc64e48499ae2 0x16fa443c0370552) (w 0xe7244cc3cf07b2 0x15cc4fd48a9864a 0x187e30f8b92916f 0x20bc0fd861d0e7d)) (q (w 0x34c2168329064a 0x37c0cc866683f7 0x230e06080030a1e 0x18aa454c8a90889) (w 0x841d548cd8772 0x251447f844508ce 0x181c588874b0e92 0x230a1d5c003085a))) (q (q (w 0x23fc3828467008e 0x181c58887490ea6 0x2bac47148c3885a 0xeaa46dc0370fb6) (w 0xd6c41743ab9186 0x4740d5482f864a 0xc94417839d08d6 0x13ac27280d3085a)) (q (w 0x230e1dc85c489d7 0xe72002c02f0009 0x822461cb711186 0xdc4d64209806e) (w 0xbd601b82f491bf 0x171a4a1c0371419 0xdc50d45c7806e 0x26b601b89de92bf)))) (q (q (q (w 0x2b1a4dec0371491 0xdc57449df806e 0x286e01b8b00941b 0x263a524c037166d) (w 0xdc582498f806e 0x2a1e01b8b5e94f7 0x215a006c0370019 0xdc55e4857806e)) (q (w 0x4601b8010957b 0x2fba009c0370025 0xdc1284ac7806e 0x97601b825c84a3) (w 0x2f3a574c03715d5 0xdc1654aeb806e 0x2c0601b8b068597 0x331a4b4c03712d1))) (q (q (w 0xdc0c74b05806e 0x2c1e01b8cea831f 0x1ee201bc03713f1 0x26f414d49f9826e) (w 0x2d7e31e8a48966f 0x23f25c9c00d0e85 0x2b4431548fd8bfe 0x19143554ad190c6)) (q (w 0xcbc1d7839c8d57 0x11242228ba7019e 0x23fc469842d1856 0x181c3a58749128a) (w 0x2e9e26884d70f72 0x2ffa3aec75d0e95 0x35c43187db0366 0x181c593874b0196)))))))))) (q (q (q (q (w 0x22f45af88e30b0a 0x2b425d3cba70f72 0xac43dc4ad19206 0x277a5f7c84f179f) (w 0xc341848c2b84ae 0x32760eb8b46992f 0x1d2a5d3cba717dd 0x2b462c2860715a2)) (q (w 0x200c065807f13f1 0x14bc216885f164e 0x2a1a4fcc8350242 0x2a1e31e826d1672) (w 0x1be24fcc9f9174d 0x159c68d492b9256 0x2e442ef4ba780fe 0x1d4c382831318fe))) (q (q (w 0x1ad466245df8c0e 0x32c3dc88c901ae 0x26f235ac02513f2 0x1ad45934cc783b6) (w 0x4c0088b928d6b 0x1ad635a8bee9727 0x156c0e085970a7d 0x6a402b837a97df)) (q (w 0x2d9c33e81ab105e 0x84001857b1186 0x25a20d4c0d301c2 0x4ea2bdc305143e) (w 0xee45b383710942 0xc121dcc2d10c56 0x165c2a0467d970e 0x2c1a461c55b0382)))) (q (q (q (w 0x1d2c48188c30772 0x217c30383230042 0x142426b84d116ba 0x181421684630886) (w 0x9b406581210006 0x1e844de43b99192 0x38446d47a1838a 0x18f418787a1109e)) (q (w 0x9b42ad83b9117a 0xc321dcc8c911c6 0x33144de896905f6 0x94c4a142fb8882) (w 0x213c07081a90fb6 0x18fc2ef850b05f6 0x136c26b84d116ba 0x48430284630a12))) (q (w 0x240c2dc88c90196 0x1d444b287530d9a 0x1d2c4a284450042 0x1ad401283b90c0e) (w 0xd4c42d13f2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,548888),(2,98967322140813),(3,1769950938648330244),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(18,168),(27,12752093353),(41,113263121064103),(54,15385431333716292706377),(84,119989023840511190087385094),(89,81921737154645),(97,999886538451083406),(114,163423802254450952530827460612),(133,954862087519273109),(135,8412688192242479177875),(147,7140220298471078672558488222375959),(149,30528587061584317322043412),(156,968384432145899668),(160,1008923426667438233),(170,986386185466314899),(171,75564874335441879278280851),(172,711654512695975969),(183,8154397711225463095432),(188,8117414171977157157004),(195,703178656626871830444914221076),(199,8191345248066774188180),(212,311997463817105816830035533845),(213,15089819494550180372486),(214,37726427264749282418396537580347231419377666637828),(215,13245334269153927553118),(216,16040730798),(220,1315079681447600132),(221,1315106069726666756),(229,134152565792805),(230,8707908163811694452869),(233,9187505472788638302376),(236,161631296610310),(243,97318457368713),(252,9445818456959310561485),(253,37726427255218218923819748748294928732881879736326),(254,1769972931565568044),(257,103915929854108),(258,92919001415813),(259,122060220833945),(260,12483674284),(263,1711563578248929325),(264,1657386792661942317),(265,1603336999258267693),(278,1067474069576982676),(282,1720444884831576111),(287,124825649438156246720233486),(288,2097327),(291,756691608481308705),(292,16040476847),(293,65289853509024612403519621),(296,140749636362385),(302,16174760113),(315,19949416080169151068422148),(329,108504818994115355989278773),(332,16108069005),(333,103366241058964),(337,1556661),(347,314470925933356879280844906558),(348,3375225),(355,66498963570875804693971084),(356,1433769),(357,1153024870847832212),(358,115465033918161135172050969),(359,125906229469332),(366,11658626014899555631132),(371,32644723754748929913618452),(378,12819202207),(385,13134536690778379984932),(392,80273342496835),(396,1121517267924459668),(397,108311694327940),(398,109411205955716),(399,116008275722372),(400,124804368744580),(409,14315051745353585434628),(410,11953940561512800755716),(411,11953940565911115702276),(421,954875284611965060),(422,1080973868241920017),(423,1720444884026613847),(424,574473094970082794893887996036),(433,12027664488512367419431),(434,252563344724350999821138575364),(438,113263121064070),(439,117661570228358),(442,247610980067397176060280905734),(447,604181237950603220591672991878),(448,136904567234713),(461,815235655193903188),(462,15053020595190753755202),(464,112709740839044),(466,86321931550853),(467,113809252466820),(469,299610809426567427040785661973),(470,120406322233476),(471,8296352310013454361379438493581316),(472,136901815607429),(476,230056304079857013220762164743221117886485),(481,9002984002601856114836),(493,68629144009654251201440942259461283910),(495,1153054008510218409),(496,15237582624165011775561),(498,1031445275377049801),(501,72241877984119475637133508),(507,574473094970082794893888102536),(517,2271892346101135253292025345753104),(528,8892253978219175354504),(542,122060489294039),(544,125906632220841),(547,3468379745758919294996),(550,114851937815019989032730644),(556,990910679573102740),(560,186922815889428),(599,15495814512753716641818),(611,123160135106716),(614,4501491996077509025817),(629,465523892145832307759323987083322233970709),(632,2555846082366163931527589801771038),(633,2555846082063747991168796903096350),(661,1031441426146336915),(662,1868003),(664,38387453511377586915811352),(665,762601593229577688674761875476),(669,31133566520765790011670601),(672,1062977070777794724),(675,1720444884228038718),(695,3579091736497408442390),(696,881483432162743517769810878562),(701,8191210156021677023389),(702,14094852773211485651023),(703,8191322758109472555142),(704,12618144960200965808201),(713,13429734148748914294828),(718,131957301805228),(719,130307430383788),(729,15053047628335000698926),(730,118210990121096),(731,16040706222),(739,77682671420237203461447816),(741,9445818464107210014801),(753,1896082519909613618),(773,8120721461),(783,1720444882952609823),(784,16846110911),(788,136904768757913),(790,14093884496543895789647),(800,1751936540138848260),(801,12617908383),(802,1751958533056086060),(803,1787965337157812228),(804,9187541525778134745284),(805,1823994134176776196),(806,1842008532686258180),(807,486445391383330852),(808,27985395820),(809,169880251236372),(810,3022969),(811,4685909891720541683732),(812,3547445),(813,3800421139085892173844),(814,14315015698960621871108),(816,3350797),(817,3514641),(818,1013427024415588488),(819,19948382936384840604368900),(820,140754200207513),(821,3350807),(824,2892057),(825,198092471764557110219083251720),(826,3547417),(827,3350811),(828,3547421),(829,3547423),(830,103365905203230),(832,32038674276312695781498884),(835,3252519),(837,3350823),(838,14352044320389790793794),(839,14499618272979467206722),(840,1783483730447679532),(841,1819512527466643500),(842,1842030525603495980),(843,14942340130748496445506),(844,15237560095721782919194),(845,8449622216635707965641),(846,140750106255527),(847,990891434361176217),(848,936841640957542536),(850,1531279404348022804),(852,122058542743711),(853,32038784983802034472189980),(858,45943830269856318849998933),(859,3252549),(861,3252551),(864,136904567431369),(865,14497161369),(868,314470925933311835585707712529),(869,3481929),(870,3514697),(871,15385134048311459332122),(872,1117003217701371920),(873,14610298737421724516418),(874,1878068121400131634),(875,118761685844115),(876,80273342496875),(877,122060220833993),(879,229253879201852),(880,3449173),(882,140754200363237),(884,38387158345452511361024053),(886,122060287959253),(888,1711434936193818669),(889,92368775725188),(890,1026900988382969956),(891,900800198816596040),(892,12618036865013211799574),(893,954843394345042004),(898,3514721),(899,80273342496894),(901,1080944183911415920),(902,963850593599782998),(904,1878060425020088388),(905,3449189),(906,3481957),(909,3121511),(911,3449191),(912,3481959),(917,14462814868921438027822),(918,80273342496870),(919,684627416702812184),(920,981902380337037398),(923,118761551241363),(924,1098977826827509908),(925,14496768133),(927,1860053722890649650),(928,1008886589873487968),(929,810728206269186100),(930,188572754493520),(931,657604719426961424),(934,272377941692732534111579848712),(935,114856955905946314494738492),(939,17181311135),(940,1117012568181407864),(942,207266130042981),(943,1031423831812808851),(948,1724940787072729168),(949,3579091736498884837398),(958,1603340847884836900),(960,72846082639502610793832584),(967,208914457526331),(973,13577884562641187070032),(974,436899197472735254),(976,9445777926759606821033),(977,900818887359651892),(985,1643872141999194156),(990,38386973864499874327928857),(991,4169401052158310711328),(993,118761685459079),(994,1080962875139153972),(1002,14094744686822710558750),(1006,9150490364358582894712),(1010,711649014467035166),(1018,1032565307883558269957058502722),(1022,247610980104290664207699984388),(1023,9445818460804647608401),(1024,12618036865012607426579),(1025,1026930674659663941),(1026,1153058410181042345),(1027,4169419077551936471072),(1028,13208364209366475923529),(1029,13208364209366677250121),(1030,1026940575633997924),(1031,66527097954324),(1032,161631296610313),(1033,12617996332616565071891),(1034,1044928033289609351),(1035,4169419077551936274464),(1036,8412706189046654935193),(1038,118760746066073),(1039,959366238378991749),(1045,125352446664771),(1047,2150158273491421285300415744196626),(1052,123708548391065),(1060,14094924830807268581470),(1065,1914089222039158820),(1067,17181409425),(1069,68916889132202542184505492),(1071,66526158405700),(1073,229255422976036),(1075,262468981064678267941168398340),(1076,59157299017236131292052374475409793092),(1077,1531270607113789465),(1078,12101573072442572177416),(1080,29319587432475395038117913),(1082,1116972980930379896),(1084,15385431333716292706372),(1091,1458348),(1100,1657386792527716423),(1108,8276064949556450608129404316491842),(1115,25502408811),(1121,1085493417432424617),(1126,208912377225276),(1131,77380144857966263972266129),(1135,9445746394416664862917),(1139,12618036868861838114889),(1140,12618036870511105556559),(1141,846776247090651269),(1142,210015244501054),(1143,1540282755446382614),(1144,1711554782625964100),(1145,954862087519248519),(1146,1720444882952806462),(1147,3416421),(1148,1607847196761096240),(1149,12618009843414641926169),(1150,1031423832416821401),(1151,3383639),(1152,60450460408816211336028227),(1153,3416445),(1154,3121505),(1155,549498534677430352),(1156,549498534677430304),(1157,4501460470880117825568),(1158,3383679),(1159,3137917),(1160,572004985593102367),(1161,123709488226505),(1162,968391031363379333),(1163,3121521),(1164,549501284329029712),(1165,1612349146651205702),(1166,8006697641899207491636),(1167,1121515614495211592),(1168,977365239832674376),(1169,977347095474798616),(1170,1121515614495309896),(1171,977347096280104984),(1172,3137913),(1173,12581143376865792696342),(1174,113260906021007),(1175,572010482547023901),(1176,3579091736499086557206),(1177,3137889),(1178,314473646385412920766806753312),(1179,977365238222061640),(1180,1932097572764778528),(1181,977365238222078024),(1182,1540285504695230534),(1183,31133566520765789206003734),(1184,1153058408301666473),(1185,140749300818077),(1186,3416405),(1187,3579091735399373209620),(1188,73753182891143743537709225),(1189,29319661241973535297241117),(1190,1860038328989663302),(1191,3579091736498885148704),(1192,210015244632158),(1193,13134590742770001485897),(1194,968384434159108228),(1195,73752777004220180550230217),(1196,977365240235425864),(1197,210015244632126),(1198,999917878962102407),(1199,77380144857964065150337196),(1200,4685981958111746293798),(1201,136905372737737),(1202,3481969),(1203,689132662241525788),(1204,12483698857),(1205,8117540287063462060180),(1206,140753663131817),(1207,7379386762146062336052),(1208,4685981958111746310192),(1209,1121530462131003561),(1210,9150274193224595308596),(1211,262470492037476332793191841836),(1212,11946762375),(1213,1098995419684708499),(1214,846776247359185044),(1215,1458239),(1216,12752068743),(1217,11342700679),(1218,1556627),(1219,14093884491596093440062),(1220,2007206),(1221,134153036538004),(1222,959366236432547868),(1223,105015844151461),(1224,977365239832690760),(1225,2924885),(1226,972895731106521223),(1227,12752117929),(1228,572019281996062800),(1229,3579051200253008281620),(1230,3514709),(1231,1085495064887853192),(1232,3449209),(1233,207263646760980),(1234,3383655),(1235,959376134184804486),(1236,1720444883154198590),(1237,122060287959206),(1238,73753330478608783041462468),(1239,2793593),(1240,1044934630963486856),(1241,140753663148201),(1242,77380144857947019029061768),(1243,1085478022457639048),(1244,8120852540),(1245,136904768659609),(1246,12685058222),(1247,118760745934993),(1248,1873559574641508400),(1249,12617900199),(1250,572016532814282784),(1251,972870438781919365),(1252,56494218272293882227500336080090087428),(1253,8560320698775009566884),(1254,136904768659657),(1255,3449175),(1256,1616862093402554430),(1257,314473646385412919117069566022),(1258,3449161),(1259,29319919473868721810046984),(1260,3579028678406714949640),(1261,29319919473868721944264712),(1262,118211594469471),(1263,12685000861),(1264,8855504636049311998088),(1265,27985395772),(1266,23690428476),(1267,549492486222348320),(1268,11990861078954968186946),(1269,1878068120527716429),(1270,12618144956902162448454),(1271,2793801),(1272,4686022487209387999264),(1273,9924825742699498405954),(1274,38387896287281850679541840),(1275,3514711),(1276,38085627907363748929265749),(1277,25502408812),(1278,1531270608053510173),(1279,140754200363189),(1280,486442091439161376),(1281,1013420428419604628),(1282,1585329197751541792),(1283,1531271707766464537),(1284,549492487161872416),(1285,188572754493472),(1286,17181311133),(1287,12987016787982039646225),(1288,1531279404348096585),(1289,810733700538114069),(1290,3121493),(1291,604184865318429912085807407124),(1292,1711554781082255380),(1293,1153023770866458769),(1294,117110136447109),(1295,999903583431549085),(1296,34155881083317010121228361),(1297,56494482003047105471900207140611194886),(1298,136904768790744),(1299,208915397189701),(1300,134153036538020),(1301,1031442526463664276),(1302,1157562005512388660),(1303,9482747975550330839092),(1304,544988886124961809),(1305,1720506462113882234),(1306,1026930671908069381),(1307,1099004215777730733),(1308,140754200223957),(1309,9003056068993060470853),(1310,12101573072442572193860),(1311,549485889286799380),(1312,549498533872025620),(1313,25502253139),(1314,226506643775508),(1315,1603349094557589572),(1316,17181843637),(1317,134152566579348),(1318,4169459609949052469280),(1319,12101519022650443767878),(1320,32644723813294625893433412),(1321,7379400237759766667285),(1322,1098981675319574661),(1323,3407993),(1324,900799097895395409),(1325,1585320401456832537),(1326,1482815),(1327,886396201584064480235101405188),(1328,4685909891720340357152),(1329,12618144956902162473030),(1330,8560320698775009263749),(1331,2007230),(1332,8117414156583860076691),(1333,7674638263315883761806),(1334,279805582297411222430007156758),(1335,7379409246058533036055),(1336,1657386790648406055),(1337,117108659953811),(1338,136904768676053),(1339,279803768798001336046537932822),(1340,1585336894333050960),(1341,17181843644),(1342,1153058409375408281),(1343,1477255999693332550),(1344,136905574121697),(1345,14093884491595489370191),(1346,208915397484645),(1347,1085491217402503327),(1348,1121506819476496532),(1349,1855527031841275972),(1350,32644723813297375276466196),(1351,235303676551269),(1352,4501442454830058807313),(1353,4685981960860659859504),(1354,549486988999696413),(1355,103367843513964111937658905),(1356,1612349146651058246),(1357,15237506057473788264470),(1358,1878100557194502212),(1359,1531271707766267929),(1360,140754200232117),(1361,8120868931),(1362,9003002018649834406021),(1363,14093884496544566927454),(1364,2150128559605231334346751075393563),(1365,12617982821817683009561),(1366,140754200305877),(1367,16711950549),(1368,16443228326),(1369,1535771458297954312),(1370,136905574064343),(1371,136904298913973),(1372,3121509),(1373,196271013724220),(1374,12483698833),(1375,1013430327178879174),(1376,118761685827731),(1377,107606942186582415551791124),(1378,423386199433068564),(1379,8412697195593711812805),(1380,13209192871697911955462),(1381,572003887423651860),(1382,4685855845774556110873),(1383,13356122247),(1384,815232904535613541),(1385,32644723813290777401393160),(1386,8117414164280978415764),(1387,314470321470415540720478142508),(1388,15237474527328594370598),(1389,140750240473255),(1390,4685981958111746195494),(1391,113263121064073),(1392,815243900054413407),(1393,15101141145),(1394,104465416839289),(1395,972895731106332840),(1396,17181843613),(1397,8043748802220925706372),(1398,187474920702012),(1399,122060287959187),(1400,1535786853340037188),(1401,85837090770293658451419156),(1402,1728702),(1403,9445818456959042117839),(1404,9445746396066469306525),(1405,972888030967963781),(1406,1711434936194211900),(1407,74961665921338910543388820),(1408,140748159950993),(1409,1458215),(1410,1013429776953188487),(1411,103365905580191),(1412,8523817020),(1413,3088727),(1414,4464575988282216226838),(1415,3137657),(1416,544987237797502998),(1417,12101555048698482335814),(1418,7969930299079226622021),(1419,69827109306430),(1420,123709958054101),(1421,8302007728900404740233),(1422,66526158405652),(1423,1080980467325198420),(1424,572023678968512543),(1425,117661972086867),(1426,8855401035659521876039),(1427,66526292647956),(1428,118211795427476),(1429,9187437930889862357145),(1430,846776246755074181),(1431,124806717800596),(1432,968391031027835033),(1433,3121273),(1434,17180385341),(1435,99517480599700),(1436,140753663074477),(1437,7822131125819338842196),(1438,74959230559257430262792252),(1439,13208364209365737611302),(1440,999903582626242705),(1441,5030552625516973389041000359534712),(1442,1482927),(1443,1612349146651205670),(1444,516135),(1445,13577375657532561612848),(1446,11946737727),(1447,77380144848956865694474416),(1448,14899601567),(1449,1612345298226036774),(1450,13208332683068834390054),(1451,4464621029227231879241),(1452,136904298922165),(1453,4685864854623078293529),(1454,117658348167263),(1455,16175079605),(1456,38387453520385336395939878),(1457,1360031),(1458,118761685925959),(1459,2150183033198643116711202311913476),(1460,1720444882482872351),(1461,125355601207437),(1462,136901815607460),(1463,12617908287),(1464,123314603042287727034376258),(1465,13577312605488041033805),(1466,1585320401255530527),(1467,968373436022988947),(1468,1116994974048518160),(1469,104465417216157),(1470,572010485298741280),(1471,1458335),(1472,1482911),(1473,136351589531678),(1474,1585336894333083680),(1475,12818825246),(1476,38386973864499874327953428),(1477,13208440776058035019846),(1478,7674750854955835465861),(1479,6494033123002691993736),(1480,1585329197751574560),(1481,981897982156111924),(1482,1585320400987086873),(1483,9187469459386929922181),(1484,3137817),(1485,207266130042957),(1486,25502244924),(1487,1711437684973281340),(1488,3113067),(1489,25501859899),(1490,25501851677),(1491,72846082639502610659614873),(1492,195720251220004),(1493,229254953082957),(1494,1612345298024325127),(1495,1612345298225864751),(1496,108211847827261846859669536),(1497,1603340847884836932),(1498,1540285504695230486),(1499,210015244607582),(1500,1612345298225651719),(1501,9003002018100078477460),(1502,12101501001654058819601),(1503,572023679639601183),(1504,1697897196391268360),(1505,122604070314046),(1506,97315235692560),(1507,195720251220036),(1508,1720444884026376251),(1509,2576128491667288936085707345477676),(1510,118211593625671),(1511,83571340419125),(1512,1711554781082427469),(1513,2271899778577775274351287710793772),(1514,12101519016052702380037),(1515,14295670941),(1516,4501491998275928735817),(1517,549494686453735501),(1518,572008833883742237),(1519,140749300031549),(1520,9150670547930928717944),(1521,136904097587413),(1522,604183655912936430039030988932),(1523,1022438075987951764),(1524,122060220711059),(1525,572010485298724896),(1526,572010483016794143),(1527,9003096601389706879145),(1528,122408425186410819356295234),(1529,119688342092277903713206338),(1530,9445818463007429492817),(1531,977398225181523992),(1532,227057674731582),(1533,1878063173799157828),(1534,8560262142083443769477),(1535,99516809453716),(1536,130307430383781),(1537,1080983771162443888),(1538,74959193782878819228614776),(1539,70125667467949770584162437),(1540,25502253147),(1541,73752444949314404689027219),(1542,25502916716),(1543,1860056473280561214),(1544,1531270608053510169),(1545,711638567697113118),(1546,99517077397599),(1547,4686022494356415168544),(1548,38387896287281850679541792),(1549,6493970066010503446663),(1550,1531270608053313561),(1551,1603336999258398793),(1552,1612345298024800335),(1553,7379269648765816537155),(1554,936845489248256133),(1555,12986944721041146249247),(1556,11946811561),(1557,103915728478365),(1558,12684615801),(1559,2891897),(1560,66526963810336),(1561,1044931881915711623),(1562,1585329197751713865),(1563,136905372795096),(1564,136905372664009),(1565,62871669684270893469147278),(1566,9445746397715736682697),(1567,572019282331623504),(1568,8191282197671789592710),(1569,3579091735397427052573),(1570,9187451443338951557268),(1571,972888032578576517),(1572,36271685703549354183770164),(1573,1482918),(1574,14496768021),(1575,118761685950662),(1576,815218059786231881),(1577,118759403790489),(1578,855780147139395729),(1579,279804977871385893316214366228),(1580,1044931881915850887),(1581,115465624213973144219344969),(1582,81304430810679363213336642),(1583,17181409439),(1584,118761685328007),(1585,17181311037),(1586,15089778950056423038980),(1587,7785431306752970793092),(1588,572017632325910560),(1589,73753035317174659844440212),(1590,122608969900166),(1591,7969961829224555274374),(1592,1121524411662123108),(1593,118757524643975),(1594,13208377720165357969481),(1595,1556667),(1596,66526963810384),(1597,1585320400517308441),(1598,118759403757715),(1599,66526963695648),(1600,1121515609998917656),(1601,9150292209824074612856),(1602,1008928926910234782),(1603,4686017986908497043529),(1604,262463237744553761983627837444),(1605,7674638263315883761800),(1606,97868213190790),(1607,1458351),(1608,9445818464103182475345),(1609,12544240880419002884121),(1610,544988887534264345),(1611,140750240424093),(1612,136904298897589),(1613,9187528000683587739782),(1614,1612380483202375781),(1615,77380439978843247753101464),(1616,33249260510085932839911446),(1617,75264524646612467344539800),(1618,11812462653),(1619,981897982155882520),(1620,38387896287284599861264464),(1621,1720444882952626235),(1622,9187528005079620517959),(1623,4685864854621132079124),(1624,1121530462063894697),(1625,136904567349449),(1626,4685864854621132103700),(1627,14094316844858177626215),(1628,9187383869000824160409),(1629,97868213190803),(1630,72846488539933675269521582),(1631,12987016787982039638033),(1632,8117540287063193264261),(1633,544988887534264349),(1634,1031427680908943508),(1635,103915996913831),(1636,1031423831812767891),(1637,8449581680390569533588),(1638,38387564200851427920691238),(1639,118761685926095),(1640,136904298406036),(1641,92919001415825),(1642,1585320401456848921),(1643,1121499673456427156),(1644,1724939137335443526),(1645,208915396993053),(1646,208915732537373),(1647,1026882842816749635),(1648,136903493492905),(1649,1121530461124108441),(1650,3506297),(1651,8560081976655523029127),(1652,12987016787982039588881),(1654,959377232891158676),(1655,208915396993069),(1656,8302034753247350726857),(1657,8449599696438547783828),(1658,9003002018649833898131),(1659,3910970977696532979718),(1660,12986944728737324982289),(1661,13577312605487772540976),(1662,8449581680389965119635),(1663,74961665921338909469606033),(1664,70125667467947571359850649),(1665,131957301805245),(1666,136904567357609),(1667,1121528813467664553),(1668,118761685925983),(1669,70126147119328882568274118),(1670,136905372639433),(1671,1585320400987095071),(1672,29319808824936074953621524),(1673,136905574195432),(1674,1360019),(1675,8302007728899733217417),(1676,10268770325),(1678,118758598451335),(1679,118760745934983),(1680,4169401049959085899784),(1681,1585336894332600351),(1682,136905372795093),(1683,1008926177124515936),(1684,13134536697925339783204),(1685,262470492037476332790507159556),(1686,14093884491596093464663),(1687,7768477347008829157950831796592706),(1688,1720444884026662999),(1689,1044931881915957381),(1690,954848886466486293),(1691,13909417055807471452239),(1692,92919001415815),(1693,136903493099668),(1695,8449599694789079015572),(1696,17614096571487847391846150224063021060),(1697,990909029500002437),(1698,8560081978854747472005),(1699,8560081978854747611269),(1700,66498890031625530464845957),(1701,12618144951404268347417),(1702,136902687924377),(1703,69827108970525),(1704,1612356293946564646),(1705,4685981958111746596937),(1706,102767402575407289396273172),(1707,14647106653327127003140),(1708,38387896287281850478157897),(1710,2292182188181057955849465059819566),(1711,1720480069539733607),(1712,1013427024415490181),(1713,118210990252185),(1714,4464535452037144649753),(1715,15089828501747556081668),(1716,972895731106242695),(1717,208915733028965),(1718,12101528030949210136644),(1719,7969961829224957935750),(1720,115465624213973144219402278),(1721,18777597050402363529304283675741339692),(1722,614085967227608361769584795801),(1723,208915732987964),(1724,92919269892229),(1725,208914457518133),(1726,4685968447312595968073),(1727,314473646385412920765866827801),(1728,1612345298024652847),(1729,186931137388564),(1730,12544240880419607224340),(1731,1720444884228038750),(1732,1878068120661958733),(1733,1612380483202375750),(1734,954875284611965065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721262,get4 s2721262 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721262 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x331459782d10e9d 0xc2217dc1c50bfe 0x2644e382f50a36 0x53c0bb81730982) (w 0x19f4135825f12d2 0xf41bd45df8ff6 0x191c1e8846b0cfb 0x163434884f1105e)) (q (w 0x18ac11884ab0c36 0x177c16889df0c4e 0x38406984eb0fb6 0x223419282fb109e) (w 0x840d488bd1406 0x23fc36684450646 0x1d243a989451206 0x23241dc86070e96))) (q (q (w 0xc4fc842d0196 0x2c9c35a80250242 0xd2c03981f68353 0xee64b4830485f7) (w 0x4c37944ab85ea 0x2cc57f44eb801a 0x13c630284630886 0x25a22efc1c103ed)) (q (w 0x1ad6187830905e6 0x1e0a3a7cbad1591 0x1584635482f80f2 0x1eac06e884091b7) (w 0x126c03f8780938f 0xd6e1ad846a8f03 0x14e24fcc49b174d 0xbf41564ac98a52)))) (q (q (q (w 0x1ed406e884a85fb 0x1e5c070879e965f 0x3743d64a139426 0x2eb62b38b4e974f) (w 0x1d02635c0a3016d 0x822675c0e701e6 0xd6a12cc25904c6 0x714514435b823a)) (q (w 0x6f44434d1b8bfe 0x20744464d3d8536 0x53c1dc481d92b2 0x30c46b283aa8773) (w 0x97c5bd43ab964e 0x13c628484f092b3 0x525bdc0e70275 0x356e00680130022))) (q (q (w 0x236a0c7c14d031d 0x186436748db838a 0x363e1f9837c9acb 0x1fba6c8c5611085) (w 0x25326c9c7e71422 0x10b430387490f46 0x108c2b385d2929b 0x181c58584669b2b)) (q (w 0x13ae00884ea9617 0xa8a6cbc2f30411 0x213c5888117170e 0x6a43dc82b10f72) (w 0x20d427888bc9b33 0xd6446944f19b32 0x6a440e842d1616 0x20d46cc84f10a12))))) (q (q (q (q (w 0xeae26c83aa8353 0x13c626c81230a1d 0x1ed21d5c3ab0351 0xb3c54387ad150a) (w 0xb3e06587ab0f32 0x1f4413c82e51a79 0x10b418a87f5075e 0x33c065874911fe)) (q (w 0x240c1678a9f01b6 0x1d2c4a280250c2e 0x6a427683ab0c0e 0x2a8c6b387f4875f) (w 0xb3c06d83af08d6 0x13b41d58025085a 0x23fc3a589030c2e 0xb3e0d486070e92))) (q (q (w 0xa6c0de8279110d 0xebe0ed8b628757 0x12aa167c2cf164d 0x5de0bb84ab829e) (w 0xbe42bd83af13bd 0x1e7c3f08a9f0f82 0x13b42678025059e 0x6a4303874b128a)) (q (w 0xf2c1358098859f 0xbd40bb8173060a 0xfac6ca41778956 0x2c5a1d7c26d0ace) (w 0x12ae16781a914ba 0x243432386b10fa9 0x2c443a48119022e 0x33c06d88370c0e)))) (q (q (q (w 0xb3c2558b270f3e 0x30b41d542cf8352 0x193445443ab8352 0x2c9c06583aa8957) (w 0x15844b481f68757 0x92358c1c50882 0x34425543ab8756 0x76c0f340d181be)) (q (w 0xab406fc305026e 0x1f8461681e785f2 0x6a4167802509da 0x97c17a43ab8756) (w 0xeaa255c309061e 0xbdc6cb43ab8166 0xa6c0f583048fab 0x2c5c1758137185a))) (q (q (w 0x9416783ab0352 0x160c56941eb8166 0x118c2218afe8feb 0x280c4a6481d8c0a) (w 0x9416783ab103a 0x347a059c0b303d6 0xcac6a041eb8936 0xeae2d5862e859f)) (q (w 0x2ba240ec42d10bd 0x287c104485f8c7a 0x18f44d948a985ea 0x277c2bd494d85f2) (w 0x277c1dc457b85f2 0xb4406581e68773 0x287e0d48b09164e 0x1f9c3fb852f0359)))))) (q (q (q (q (q (w 0x3624501885f1b26 0x34c071873f128a 0x1eec3a587490196 0xb643038b27051a) (w 0x6a421686171612 0x138c2768a1f0166 0x6b640e83130352 0x1f3457f898319d5)) (q (w 0x181c3a5894513fa 0x181421684630886 0x13b40d687ed0166 0x1cba0d6c1a909b2) (w 0x15ec3cb481d8562 0x16ac2e0457b96a2 0x133c158857a9407 0x1d2c216894513fa))) (q (q (w 0x15ee05981ad0c0e 0x13b42bd82b10f31 0x9405981a9035a 0x34c0718c88835b) (w 0x2c242248cef1956 0x119c4a88047047a 0x251448188ff121a 0x182c588874b0e92)) (q (w 0x10b430b8b170c0e 0x2ce0d680b30352 0x1eba0d4cc770411 0x1b4a0d6c1d7168e) (w 0x1534465457b8d0e 0xaac2bb857503ae 0x2cc3038749134a 0x7145d488c08c17)))) (q (q (q (w 0xac43d84a1f8366 0x1b54139860a94bb 0x10b42bc86070e96 0x2832059c0b30aee) (w 0x2bb2139c6b51856 0xde2305c9fd05b2 0x12643084a3b9476 0x35c3db4a878ad2)) (q (w 0x12644a04aa38fb2 0x150414c803895db 0x26260f489889617 0x27dc38284f111dd) (w 0x105c19e839089e3 0x2d140de8b369623 0x2c9e0658279110e 0x1ce613c8739110d))) (q (q (w 0xbe464b4b378bf6 0x13b442087e10c76 0xadc5164ba989b2 0x97c42282eb141a) (w 0x1d0c14088870552 0x3344420813700e6 0x10b469c8a891076 0x28b631d8272856f)) (q (w 0x8f4355c2170d55 0x189c31182bd1857 0x1dcc30b88ed12a2 0x28b442084f10eca) (w 0x57c5d482b70f3e 0x334442042b78196 0x1c145c244f189b2 0x1f843b98d2f0332))))) (q (q (q (q (w 0x210c17582f911da 0x20dc2f585f70552 0x1dfc1688a909753 0x342548ccd303ce) (w 0x11c1aa89451aca 0x253c3b586ff02c6 0x1f840cc850f1412 0x20dc06586171522)) (q (w 0x2ea4671883b085a 0x284c2788cd11082 0x2c9c42682b70f82 0x30a44de40d18196) (w 0x9e447285fb053e 0x2cc068884f0196 0x58e31b880481a3 0x18440fb83890945))) (q (q (w 0x1f5415342b78a82 0x26f43ea899686ab 0x24345b4438985c6 0xbac17c86dd0ff2) (w 0x239421682a30892 0x6f45b644f18166 0x9e42788389110e 0x28cc2e644f181a2)) (q (w 0x9b42b2894f860e 0x1614313884b05a2 0x24343b28583145e 0x185c36e899d1482) (w 0x28be2fb88430892 0x212c2af85851085 0x28ce31d81630c1a 0x361c6568d130f89)))) (q (q (q (w 0x210426c86571a62 0x1b74520890d1466 0x10b423184490c2e 0x28bc059884d108a) (w 0x213c059884d085a 0xe4a068c0d109e2 0x2a9c42244f186de 0x245e48b8afc945f)) (q (w 0xb94475897d02ed 0x12e625c875882ef 0x21d24bec4fd0eb1 0x24ac5084a3380ce) (w 0x69c3c9492b885a 0x4dc03988749523 0x291c5424b279a72 0x2ea60338706948f))) (q (q (w 0x151a63bc60903ed 0x294264bc75b121a 0x172a528c4030b0a 0xd6440583770b42) (w 0x280e11a8a028b97 0x822656c20d0b81 0xa7c14d827b037a 0x34be0ce876a9a27)) (q (w 0x3572543c5fb150d 0x332418d4d3d8b16 0x2bc422248db91b6 0x26742eb8a8e95e3) (w 0x2a3e2c2844515e2 0x4f2697c4db1a5d 0xd2c4d643f787ee 0x357624e860e9a83))))))) (q (q (q (q (q (q (w 0x2d626b3c49d1a0d 0x157c4ff4b59893a 0x172c2c18af09b27 0x1b744d283290a52) (w 0x10b450886e30d96 0x1e0421188de9b2f 0x130425c478193f2 0x237e1948af08973)) (q (w 0xdba4fcc49f1281 0x2bc61ca839907c6 0x32826ccc3591715 0x15026cdc4e906be) (w 0x36762b081c70686 0x63a6cfc4170eb1 0x4ec593851b0a2e 0x2c9e17a80368a2f))) (q (q (w 0x293a6d0c5691105 0x6cc3be4a4f8d8e 0x3696567831c9b47 0x278229dc42d0a75) (w 0x14fc18d83c500e6 0x20542f882810a86 0x1b2c53f8136902b 0x1be432d86ef0196)) (q (w 0x145a53fc359085a 0x145e6bc8983180a 0x1fe42768d5911a1 0x222c54a87d90a2e) (w 0x238447286171072 0x2cc06888bb0c7a 0x277c54a87cc8a2f 0x2c9c4cb825f060a)))) (q (q (q (w 0x20e645e861705f2 0x15a403f838107ed 0x274c43f892706a6 0x20e43f684ed1ab2) (w 0x22f445c86171166 0x110c28b863b0c72 0x2cc09080d1085a 0x168c1ac874c87ef)) (q (w 0x1d3606e8cae8a2f 0x24b241cc5851519 0x6440c6826b09fa 0xee64ef83b9060a) (w 0xee2602c2d91599 0xee617c8b63132e 0x1fe23a6c1170e99 0x30143ec874d0772))) (q (q (w 0x2cc21687b711ca 0x357c15643b981a2 0xee631d83b8932f 0x256617c8959164d) (w 0x30143a687cd0fda 0xfdc1dc87ab117a 0x2dba1dcc0d1085a 0x189c47683f785a2)) (q (w 0x2a3e1948a8e8e9b 0x267448687650e99 0x2bfc06584490dba 0x185c21684630886) (w 0x239431f84d904da 0x2cc1dc87b70a12 0x9b41fb86268e9b 0x18fc30b84d911da))))) (q (q (q (q (w 0x1b74486850911ca 0x374224899d0eca 0x3441dc874d085a 0x1ecc2c9474d8166) (w 0x2fb40c089108f67 0x100c3a288e69223 0xd3403c87908e8b 0x24c40658a89026e)) (q (w 0x2a543eb4b6f958a 0x18e4471861712b2 0x1a442d78d7c995f 0x38c54486471112) (w 0x2c926afc0d10196 0xb5c6af86571a9a 0x46c08e891105a6 0x233c5b78caf0fee))) (q (q (w 0x118c3da88e309b2 0x46e001863901a2 0x234c446840314fd 0x2e1c3dc8a6719c6) (w 0x20ba53fc4db09b2 0x1eba417c1371512 0x20bc3dc8617154e 0x27dc20184090ee6)) (q (w 0x2b1447789310196 0x31dc39d493194fe 0xc14383822300e6 0x2c9c154825f0502) (w 0x2d745c387b91306 0x29fe23184db09b2 0x1d146388815117d 0x2b2a40ac42d151e)))) (q (q (q (w 0x205444687c701c2 0x97c18282d10446 0xdc154895919c6 0x18e421682f914ce) (w 0x244414681fa902b 0x118422289ed06b6 0x251447f87f111a6 0x1d1428686ff0dfa)) (q (w 0xd920fdc42d0806 0x298463489350b52 0x1f9c1a6819f023a 0x185c2168a89105e) (w 0x34c0718a89111a 0x290208ec6390196 0x10b430b8d310b76 0x15a424f8d0086b7))) (q (q (w 0xd4c1f9835b111a 0x243437f84670a1a 0x112436e894511fe 0x10b440a81fb023a) (w 0x4761dc874d01a2 0x112406980e31391 0x1db402389451b12 0x2a9c6ac89d30a62)) (q (w 0x1ee430b87af0b46 0x46c4988a7f023a 0xc3a680d1085a 0xd6c286411b8772) (w 0x1b744a2890d0dfe 0x1f5a08ec42d0892 0x238c3fb8cdd12b2 0x374224899d0eca)))))) (q (q (q (q (q (w 0x136408e41fb885a 0x69c2048512823b 0x17dc0d982b686b7 0x176c46482970abe) (w 0x18ac31385830b0a 0x9ac5c3830505a2 0x7ec08e835b0f2a 0x196437f8765172a)) (q (w 0x11243738945133a 0x142421684630886 0x21220fdc0dd0242 0x1bbc4fb87210ee6) (w 0x18e40fd811a856f 0x46e06883b90e9a 0x185c54a82730fb1 0x2cc08d80d111ca))) (q (q (w 0x14342d08c9086cb 0x185c26c8d310c46 0x106620c85d48773 0x2a323a6c26b0ead) (w 0x172e29485cb0b06 0x20e240ac55f0dc9 0x368463888cf0652 0x5d60a88174905f)) (q (w 0x13443a78c1f0af5 0x384173483989ae 0x1f4416883290b0a 0x28b435a8883119e) (w 0x22cc3d78aed1ace 0x183c4c4813e85cf 0x365a488c629093a 0x315c3da89318aca)))) (q (q (q (w 0x24445168a130f2e 0x24d61948529050a 0x22e24c4c2730f99 0x26240708c571262) (w 0x24c62948329126a 0x250443f89110f49 0x24c41734911924e 0x344059842d1222)) (q (w 0x234a173c3650236 0x2446467826d0772 0x21a4498c58317e9 0x243408d891090d3) (w 0x1d944a286ff0dba 0xb9c5478a11133a 0x20e429d4911885a 0x269429483591256))) (q (q (w 0x284437187150dba 0xb9c0018911085a 0x1ebc4fc88829073 0x24bc57487c69223) (w 0x27e43ab87e7111a 0x168c298475784da 0x1d5c444888d126b 0x26d23abc91113f2)) (q (w 0x26d62e9895f0716 0x26d42d085310f71 0x25042b4852f04da 0x34417387570f4a) (w 0x14c61b2811b1072 0x14c43da89350f71 0xb9c41c89110eae 0xb9e1b2811b01a2))))) (q (q (q (q (w 0xb64305853310d1 0x1c5436586e70cb2 0x14c6194844b0dc6 0x14c4299ca2d0fa1) (w 0x9b406e842d0c2e 0x118c2b286130946 0x234c09083710886 0x1b744d285650b96)) (q (w 0xca422586e30d96 0x14ca298c0dd085a 0x20bc2c285d70c16 0x37421688b3119e) (w 0x34408d82e70a62 0x2d8c3fb45cb86ca 0x2a3408b81d70b0a 0x2694294892b16aa))) (q (q (w 0x10b4194844b0dba 0x3014469475781ba 0x184c251842d0a66 0x172c090844308c6) (w 0x46c1b885310eae 0x14c606882e706ca 0x924299c4130b6d 0x22322e5c5cd0baa)) (q (w 0x10b451687c7180a 0xb9c1b280d110fe 0x30144c445318a62 0x14c457688bd085a) (w 0x34417383650236 0x175460081f08a63 0x15341cf840f03ae 0x14bc46985b70a52)))) (q (q (q (w 0x269412485a104da 0x10b406e84490dba 0x17ac297826d136a 0xee4309860d0946) (w 0x118c221856504da 0x142409083650236 0x251437f86dd121a 0x14c4224899d0eca)) (q (w 0x34421682e701ba 0x14c40fd83648493 0x7ee12480d105ce 0x2a5440a82730f9d) (w 0xd9408d80d10c2e 0x20540fd88c903f6 0x34aa08dc3650236 0x119a0fdc36106be))) (q (q (w 0xde2124c359056e 0x243442440198032 0x1f40fb42e7934a 0xee624e852286cb) (w 0x103e24f855d0c25 0xb3a298c1ff1919 0x205401242cf8626 0x74611181d08eaf)) (q (w 0x7d2417c07f1361 0x1bfc286483992d2 0x26944868d709093 0x244617c87f890d3) (w 0x4c00680110ded 0x23e647c877c926b 0x2bec68f8b7b0e0d 0x26d64868bb69313)))))))) (q (q (q (q (q (q (q (w 0x35ca0d4c2f50351 0xc5c43349f98b4a 0x299e2198aaa90cf 0x1ff2072c00301c9) (w 0xc33347fd8626 0xdd618a83748ccf 0xdfa3c0c49b0f01 0xc4c5b3437f8c02)) (q (w 0x236e2ff88da94ff 0x7ea544c5731a79 0x15d44fc41fb862a 0x27e60708c56862b) (w 0x2722546c4331a21 0x1041ba49c990ce 0x63e073818e8083 0x288a1bac1171a5d))) (q (q (w 0x7fc65d4a238ae6 0xec414f81d30212 0x158c53e410984f2 0xec627b897c83a7) (w 0x13de17a8b411151 0x20ea4beca530f49 0xaa2529c7c701c2 0x105428f4a7d8be2)) (q (w 0x147e55e80ba882b 0x2aae045810102f5 0x7525a0c0a50329 0x2d9e0f88d33044e) (w 0x16fa121c2430411 0x88c1044b6f87fe 0x10cc30e84ae96f7 0x161c5b744af89c6)))) (q (q (q (w 0x1d0a5b7c34f073a 0x3bc5344bf581de 0x30062468cf294d3 0xd1400880130635) (w 0xc7c22f43458692 0x440068ac70026 0x1ae635c8336958f 0x138c602c43308d1)) (q (w 0x3ac07d874098af 0x323604f80b898e3 0x16ca519c0731465 0x3ac38545b38d2a) (w 0x32be03f89b69923 0x222a65dc1bd0539 0x206a679c79300be 0x124c4a04d01902a))) (q (q (w 0x26945818b549a23 0x34ae24b86129607 0x1eba697c8f71b45 0x1eea69ec7d10346) (w 0x8a461d4d5f8346 0x6043334c3b8176 0x35642ec82488303 0xcfc24a84568493)) (q (w 0x356624a8cca8ccf 0x246a030c061026d 0x11626b8c5a506be 0x17bc2a24d7381ee) (w 0x1f6c0cc87fa9b13 0x36862d1834e9b2f 0x32426d1c2ef0c65 0x125409f4c9181f6))))) (q (q (q (q (w 0x36a607587069b4f 0x23c6d5c7d50609 0x1fc2b083989b5b 0x232a6d7c33f092a) (w 0x1e6a6d8c5751016 0x1caa3cdc5730aea 0x202c5aa868f0476 0x6c19b472b9b62)) (q (w 0x193219bc37b06ee 0xe4a066c0d9019a 0xae26d9c561067e 0x15844e542b985ce) (w 0x36de006831e9b6b 0xe3a6b9c4951ae5 0x2ea26dcc399009e 0x2ea639d813f01d6))) (q (q (w 0x11b25eac05d17a9 0x204a6ddc11906c2 0x200452f4813886a 0xd8454d4a5f86b2) (w 0x75c5b14dbd8232 0x370613583049b7f 0x1bf447f89a514bd 0x4ea52fc05900ba)) (q (w 0x370e6398c919922 0x1e6a5fdc32917f5 0x20b26e2c8d50806 0x14c1564dc79962) (w 0x10dc23c846e9b93 0x22de59988b69b97 0x652599caf508e1 0x133c31943ed87da)))) (q (q (q (w 0x18ce15689ab05d6 0x35a41f48c9b1059 0x17cc308847108e6 0x326e24582a90bd6) (w 0x15d42bb8b611195 0x373664d82eb03ae 0xd4c46589d10a9d 0x15e46e684cf08ea)) (q (w 0x75c24585770aea 0x1db22a7cc9b05d6 0x122c2a786330ca2 0x153e2ba85790ae6) (w 0x153c319c8b711b1 0x19462ad80248a9f 0x2f1a4e8c5670049 0x2ae45ce4bc78652))) (q (q (w 0x230444b82d1178e 0x1b642af8a1d14aa 0x9e42fd89790c22 0x120c31d85229937) (w 0x373e2f4846e9b9b 0x18ec6e6860f07c6 0x237445b88d90906 0x1c4c5e348b7914e)) (q (w 0x2f1c6e38884978f 0x25044164bc78ec2 0x232c5c588d50c6e 0x22126e3c3530906) (w 0x211c06e8dc70d4a 0x26943708bc70bf6 0x15cc311875b0ec2 0x2f1e24184750af2)))))) (q (q (q (q (q (w 0x11d436080531355 0x225c5e388c10906 0x153c3d886331632 0x18ce45b88a711ba) (w 0x27e20f1c1e3060d 0x221446088b78652 0x250440a87d3112e 0x15dc31d8a2d1472)) (q (w 0x26ae0128d0711aa 0xdb44428ac11935 0x9e42fd89791962 0x26ae01289ab108e) (w 0x23644fccb0f12a1 0x2eda4d5c5751356 0x120c46c8a2d961e 0x18cc26784f91356))) (q (q (w 0x28b2319c8a711ba 0x26ae5c087f309c2 0x1db447b8a1f1059 0x2db415182eb0c5e) (w 0x26ac46c85750af2 0x13844da875a9357 0xb445c087f3173a 0x11da4d5c8b51356)) (q (w 0x297442349b58856 0x18cc46e854f1356 0x133c60b4a1f914e 0x1f4c2f981a308ee) (w 0x15d42bc895916fe 0x67427089c48af3 0x15cc41685790fe6 0x75c2aa88ca8af3)))) (q (q (q (w 0x29144d282f9055a 0xd4c2bb85750ae6 0x1fcc5f1889701ba 0x155642384cf09c2) (w 0x15d44658cd9176d 0x15e42aa83530aee 0x22d44d58a1f11b2 0x23742a787b10c66)) (q (w 0x16144e24555914e 0x4cc06c86468aef 0xf5402180af0da6 0x62c47d88130a22) (w 0x19d433d89cf0e0a 0x1dd43b787730f0a 0x1f24318879d1436 0x67449786171216))) (q (q (w 0x1fa45ae889f022e 0x2dfc17582f705e6 0x223c42a88970552 0x2be16c8a088087) (w 0x21a0c5c4fd0829 0xf4449e43bb8776 0x14041b643d59842 0x2dfa20ac47108e6)) (q (w 0x19c37d84fd8502 0x227a2bcc13f00e6 0x2d54390877116d2 0x7a41758a251126) (w 0xaac154888f03ae 0x21ec14086d7112a 0x1cc03f80670df6 0xc522bcc5790fd2))))) (q (q (q (q (w 0x1c843be880b036a 0x11ac37586ef11ee 0x18943c785d90c32 0x1c3c60f83590b0a) (w 0x171c40a446b8eb6 0x18ce16f825c8b8f 0x22b233dc24515b5 0x221a377c7a90562)) (q (w 0xd9c23745318a62 0x20b61948bb28f1f 0x1e3e27c84810f1d 0x25745778bfd063d) (w 0x120420683670f1e 0xbbc1d5493d89f2 0x120427c8c3c9357 0x287e2b080249437))) (q (q (w 0x92512c1ef0049 0x9a405f4a2d80d6 0x9fc4b44269884a 0x181c4914a5d8556) (w 0xd1425e845695b7 0x17ac2f983c2973b 0x10fc14080c88787 0x2ff62f9846e978f)) (q (w 0x30f618e831f08dd 0x208a5b9c40116e5 0x2cdc1cd82ab03be 0x18e45244c9b84f2) (w 0x371e26c82489493 0x926e6c63915d1 0x9fc12e4dd19ace 0x1bea6e9c2a9061a)))) (q (q (q (w 0xdc14082631a8e 0xde2b289810552 0x96462c8d330df5 0x966140827f054a) (w 0x1f243f4892f113d 0xdc12c8dcd16fe 0x326c41e88230aca 0x30da01bcdd11122)) (q (w 0x15e409f42598aca 0x371c44f45799046 0x12744918c811122 0x225409086050af2) (w 0x7ba01bc0371136 0xd6453b4579837e 0x270612989c094ef 0xc22235c52908d5))) (q (q (w 0x2ac43074c3793be 0x326e2b2861098b3 0x208a699c6390c1d 0xdc428484a31936) (w 0x227c6e3889b08c6 0x18e40214c9b806e 0x326c2f585fb107a 0x118c4498dc71136)) (q (w 0x225444f80370f4e 0x326e26789508087 0xb440eb89611129 0x2c9c15581bd1452) (w 0x22524b0c5fb04f2 0x25843f484ed0492 0x22442fd81631136 0x227c44988230086))))))) (q (q (q (q (q (q (w 0x11ac16884aa92c3 0x215444d8b1f1536 0x18ec4a6889506b2 0x18ec3a64d479122) (w 0x1fa428b84070f0a 0x164326451789da 0x254c1ce851700ba 0x1c3c4fb88010df2)) (q (w 0x366c54d872309c6 0x226c58f8d991942 0xdc3d3889710aa 0x145e44a83590a52) (w 0x24fc2768d470fd1 0x58c2f582ab03ae 0x58e44a88910a2e 0x92432684e916dd))) (q (q (w 0x1b34399877117aa 0x366439189a50e42 0x1fa44a6889b163e 0x58c0898119022e) (w 0x225c42a889506b2 0x227c01b87a71126 0x20f441180431122 0x120c683404392c2)) (q (w 0xae01589e08227 0x4661cf83bd1979 0x158419f8d1f15e1 0x15944cf416380fe) (w 0xe2465d87d48a2f 0x344a326c2a304f2 0x155c37246f9937a 0x16142de83368aaf)))) (q (q (q (w 0x1b962b386f28b7b 0x10dc1038c6d08e5 0xd5c1bb420788fe 0x1304678474d9842) (w 0xf5e1eb89768983 0x1122054c0d30151 0x52400c0d30862 0x18e40e9493f85b2)) (q (w 0x254e486899683a7 0x288226fc4df0a19 0x162c47849618806 0xd8c2a548f1864a) (w 0x175c42943638a9a 0x288631d8aec90a7 0x168c30b89170b81 0x12dc29049178b0a))) (q (q (w 0x26e458e4a9b89ea 0x2bc6241846e95db 0x21a258ec3730a69 0x243439689871692) (w 0x2f564c3872c96df 0x308618f831d08e5 0x31b618f831d08ed 0x21d437b840318f1)) (q (w 0x121424584891a4e 0x133c1d083ad074e 0xc7c18e84771842 0x33c06d864a98f3) (w 0x328615888748c97 0x326e237890d1935 0x11e46e5851508ad 0x151468183048a2b))))) (q (q (q (q (w 0x203422081c512d2 0x30f424086f716ae 0x1d244868951099e 0x16e428a86fb0c0e) (w 0xc7c18e831b0642 0x21d439685a305d6 0xeb41d386f3156e 0x120464d45158742)) (q (w 0x2d5c30389350e92 0x18042ff86fb0dea 0xc7c18e851516af 0xe9c55b88750b46) (w 0x145639683a1075a 0x168c18f831d16ad 0xeb41d38ab710ea 0x28a25abc72d0742))) (q (q (w 0x9e41c482a703c6 0x1bcc28a8b5703c7 0x181c43a451585d6 0x100c4d08935090e) (w 0x18545538d7f0ede 0x14142fa84e1187a 0xc845c082790fca 0x1cb463c872f063e)) (q (w 0xe841d385151a4e 0x185c3ae4515875a 0x1bd43aec6070c2b 0x14542fd85ff10ea) (w 0x1d0c63c881c8a2b 0x1aec1b14b578a2a 0x10042178c9b8da6 0x29044d283f90806)))) (q (q (q (w 0x14a42c28a45187e 0x1bec37a861701ba 0x2d5c3ac85f90bee 0xe9c1d683110db2) (w 0x31e439784630742 0x14543a1872d0b46 0x316438f8c9c99e3 0x133c37a8d870ede)) (q (w 0x2bc431d84830bee 0x168c175831f063a 0xe9c6788d270e5a 0x1cbc65083ad0742) (w 0x145628a874318f2 0x16fa578c55f1359 0x2dbc39984030b0a 0x32c457886f70dea))) (q (q (w 0xc6c19085b90de6 0x2ad4693872d0b46 0xe9c28a8b570eb2 0xc744ee83ad0742) (w 0x25643794515863e 0x1cbc37d87bd1ab6 0x122c23e84cf0a0a 0xc74284847308ee)) (q (w 0xeb41d38515063e 0x120c23945058742 0xc7c18e85051a4e 0x14161d083ad074e) (w 0x1ef6184898f061d 0x2f524eec60108ad 0x11dc26786071252 0xc7428a850510ea)))))) (q (q (q (q (q (w 0xe2468d4505863e 0x4c609885128a2b 0x24a624389410049 0x115a282c5050e0d) (w 0x1b8a5abc5f9097e 0x214e2248a4110a6 0xc842fe85611359 0x125440e887496df)) (q (w 0xe9c1d689350926 0x240c3154bd58742 0x181c16c85850e96 0x32846538d73002a) (w 0x2f5422b85f910ea 0xc6c2dc8b6f0dea 0xe9c1d68935063e 0x329a5b7c6f30742))) (q (q (w 0x17e422a8ca119da 0xe841d383ad126a 0x10a222acb6f0de6 0x31661c7839500fa) (w 0x21d426480f71039 0xc6c2dc8c590ad2 0xe9c1d68935063a 0x31e65b786f30742)) (q (w 0x1bd42c28c3f0e0d 0xe441ca83f30ac2 0x31e425f810700fe 0xc7c18e831b08ba) (w 0x2dbc3798285126a 0xeb41d083a708aa 0x46a22ac72d17aa 0x1bec3798b6f8db2)))) (q (q (q (w 0xeb428284550e62 0x1cc222ac3a70742 0x2a1c62c4b6f96de 0x15a418e831b0b72) (w 0xe841d383ad126a 0x1bea543c4550e86 0x1b64543849301a2 0xeb449a85050e62)) (q (w 0x2a1e22a83a1074e 0x161443181cb0c55 0x26b45eac6f50397 0x1d2c48186010b72) (w 0x181c36c80d10df6 0xc8418d84550e86 0x2a1c43a85050e62 0x31661d083a7075a))) (q (q (w 0x240c62c856117a9 0x180449a86070e96 0x2a1c43a80d10df6 0xe841d385050e62) (w 0x11543a186d9075a 0x72e48181ca88ab 0x1bca49ac49308ad 0x171c406445588aa)) (q (w 0x276437f80550396 0x72e20185fb140a 0x72c0d18bd71ab5 0x1cbc39683590642) (w 0x1b6406886fb1656 0x115418d831f050a 0xe841d385050e62 0x326469341cb875a))))) (q (q (q (q (w 0x1b6406886fb0396 0xe841d385050e62 0x72e3798285075a 0xe841d3850516dd) (w 0x88c56a45c7875a 0x1bca111c22d0a8a 0x2fec527422d8b8e 0xa2c31245458806)) (q (w 0x23dc48186d50efa 0x161430b8d990e3a 0x1cc439687070a52 0x11541d683a70a0a) (w 0x2bc437a81cb0e86 0xe8411686fb0bf2 0xa2e2dc83210636 0x11ac2478b57127d))) (q (q (w 0x9244d28d2708ca 0xc442d18d991afa 0x1414398831f0636 0x1d0c1d683a1074e) (w 0x115411686fb0396 0x17e457886f50e0e 0x1bec14585b90642 0x1cb41d0831b045a)) (q (w 0x269462d41cb8de6 0x181c3a4822d921a 0x72c43a84550517 0xe841d385050e62) (w 0x72e383872d075a 0xc4620184d10a19 0x237a22ac5a912a1 0x1172232c5d90bae)))) (q (q (q (w 0x240c6b5446b81f6 0x171e23286228a0b 0x1b5607480f90e19 0x1bce03380730e19) (w 0x28fa398c0651919 0x194c14b85db0bc2 0x23dc18184448bc3 0xff42894303928a)) (q (w 0x2fc1f380b68ca7 0x155e31c855687cf 0x4fa406c25b13bd 0x26ea46fc8e5092e) (w 0x239441a88df03da 0x6fc27e870691bf 0x370227ec983164e 0x2dc17a80a313be))) (q (q (w 0x9ac014802f037e 0x13f627e8834816f 0x29b22edc5db15f9 0x159445e88e3033a) (w 0x22342fc860d155a 0x22bc46981171a22 0x24fe3fd87b91472 0x67408b8a6d11a5)) (q (w 0x24e438b49d98f72 0x16145f1877d099e 0x29d42af88d31192 0x223420189d9115e) (w 0x22f4471819d19c2 0x6cc49f863b0c72 0x20d447287fb0f72 0x13f644f84fd11be))))))))) (q (q (q (q (q (q (q (q (w 0x1c5e443827f0411 0x130c25d83e70019 0x130c25d800c87cf 0x24e63008c0a91bf) (w 0x4ea0fcc4bd03f1 0x276623f893f9752 0xac442786010c99 0x227c41a89d90f72)) (q (w 0x77c383464d89fa 0x18041c482a712f6 0x18f41ef42a784f2 0x70c3ea82a687bf) (w 0xac441a884f037a 0x12ce259815c854f 0xa9e27e82a7113d 0x18aa49cc43b1271))) (q (q (w 0x2fa4ecc2db0b1a 0x33e41f9879500f2 0x181c3a987050a1a 0x22340ea821b044a) (w 0x181c56c8748947f 0x1f5415688d303ae 0x223426d8a3f0382 0xfcc05f8794947f)) (q (w 0x16142868cf9178a 0x1d2c3a988630e0a 0xbc0e388c90c0e 0x136c0d98a3f0052) (w 0x22f40a08495111a 0xcc6d44a3f927e 0x260c15681e5026e 0xce51f87fb170e)))) (q (q (q (w 0x227c0198491127d 0x1ee432688af09fa 0x10f2019c835054e 0x176c14b42a789ea) (w 0x1c6438a86590ec6 0x11aa21ec5850efa 0x105c4f043418682 0x11ae1a18d9d0732)) (q (w 0x106227ecbf10d25 0x156c2ea44198b32 0x11ec62745958b2a 0xe7c1d484c88bb7) (w 0x210c2ae8d0a8c9b 0x1c6626c8bea8abb 0x24fe57583670019 0x245e48b8b3512e1))) (q (q (w 0xb441758c970c49 0x245c129830f061a 0x206a312c6170b0a 0x157c40d49179ace) (w 0x25c62fb849d0c22 0x20b2127c24f0155 0x9251fc7610e26 0x15a440d4a4f80e6)) (q (w 0x18ec312884494db 0x212c42789711086 0x1fc40d4917922e 0x2a1e0738cd092e3) (w 0x82256ac5650049 0x18745534aeb849a 0x1afc35d868f17e6 0x2e445d88c9a8d1f))))) (q (q (q (q (w 0x2bc62678be28d7f 0x2e4a57ec009020d 0x3402209c413083a 0x44c40d441d8c76) (w 0x2c9c312884a964f 0x1074421863b108a 0x20f442380d0883b 0x107441f881b0bf2)) (q (w 0x2c9e2b2881a883b 0x206c2af86251085 0x18ec4228b271096 0x2c9c20e8a80964f) (w 0x124402f879e883b 0x133c366852106f6 0x12dc3038b170ea6 0x104c41d87a30efe))) (q (q (w 0x104e1f98423084e 0x17542e9822b15d5 0x104c41e4521858a 0xc3c175852101a2) (w 0x2134423826d061a 0x151a209c81b083a 0x2bae4228a81961e 0x2bac1758c2d0611)) (q (w 0x107442684131096 0x2bae12f81d48827 0x161441d8daf1085 0x17043bf83f3080e) (w 0x2b94129826b0b86 0x254a593c2eb1096 0x14f2595c55303ae 0x360419f85fd0a4e)))) (q (q (q (w 0x1614544883b1086 0x1dfc2e086c90b06 0xaf41828dc104a6 0x2c9c3cf8b0905a2) (w 0x18bc6c382eb09d2 0x26944868965069e 0x20dc30387490ea2 0x1f144258617108a)) (q (w 0x104c31e80b3107a 0xd3e40d841d109a 0x16245a5820d0ef9 0x104e5108024841b) (w 0x26943898b1d1235 0x1b26294875b0ec2 0x20b220ec41d109d 0xfcc38a85d50b06))) (q (q (w 0x21ac0d188710dc6 0x34441f848b0f3e 0x17e4421883d0652 0x159430988470bee) (w 0x107442088450c1a 0x2c7631c856504da 0x67443887ff18d1 0x14ec41f848b0f3e)) (q (w 0x211419484e10c26 0x17dc2fc8843107a 0x1f044a187e10c1a 0x18e42b2826d163a) (w 0x20fa3ffc41d1082 0x344267835308ee 0x210c41e89610a8a 0x211c2f485f70bf2)))))) (q (q (q (q (q (w 0x2f641a989b490e3 0xaa4a1c5850a8a 0x71c29f8543078a 0x11dc2f98b7e8057) (w 0x13843f084cf06a6 0x31224dac4d9107e 0x20dc324834b0766 0x13742af8371108e)) (q (w 0x213420e884109a6 0x285c11384f68767 0x68c096877f0f82 0x1d94382851306b6) (w 0x1e7c1d985830c46 0x157c43886110916 0x20f430b89431086 0x136441f84e10fc2))) (q (q (w 0x1ffc4258403099e 0xece426841d1082 0x1b34382813106f5 0x21143e2854b0e46) (w 0x4c642584030a4e 0x26d4098802b0765 0x157c308848b0f3e 0x185c41e89431086)) (q (w 0x133c3ff884b10e2 0x107442084d9107e 0x136441f8be3109a 0x213420e8841099e) (w 0x4c630b89f48057 0x243451743b38806 0x2112324c6170dfa 0x1ffc425802b0766)))) (q (q (q (w 0x213c426841d1082 0x353440d402b9036 0x136456243b39076 0xfcc542855c883b) (w 0x157630b86490a1a 0x1572324c5851765 0x240c4e7846d06a6 0x212c553876d0ede)) (q (w 0x20f448e88451a1a 0x20ec20988410c2e 0x1daa2aec84d0056 0x1574216841d025a) (w 0x104c42083b30f3e 0x1576426802b1076 0x206a391c42d128d 0x1c8c41e87ff99c2))) (q (q (w 0x1e7c2ae8129024a 0x20ec20988410766 0x2112092c84d0056 0x4b4522890d1b0e) (w 0x32cc42185770b0a 0x4a461c884a8253 0x20fc24387ff107a 0x21041d9879f024a)) (q (w 0x2134015883b0826 0xd4c5c58844824b 0x373c53686108253 0x121c3ad89a50252) (w 0x4a665988431096 0x2a12096cce10049 0x210c61c884b0252 0x136441f8cb3090e))))) (q (q (q (q (w 0x210430b8125099e 0x2134015883b0826 0x10b41ba402b909e 0x4a64f2850c824b) (w 0xece48485d9128d 0x1f842aec2f91665 0xd8a3ffc4cf09c2 0x1a3e4d2890d0d1e)) (q (w 0x1c62438ca3f0b8d 0x203442b491d85a2 0xfec286480d941a 0x1c94393868d17e2) (w 0xa0c06443fb8b26 0x17f45ce8b928507 0x11c425a85f48e4b 0xfc412740c5818a))) (q (q (w 0x20fc059883c849f 0x11c21f8c4850922 0xc9422744b58912 0x36bc01247278196) (w 0x13fc2808b929287 0x860108a7e936b 0x279612d80a31875 0x14424fac07d0049)) (q (w 0x152a50bc4e1033a 0x10ac2ee846f06a6 0x1260248cf6945f 0x1afa51fc07518cd) (w 0xfd428646bf970a 0x30ac4a84a6d89ba 0xaf4481890d0c46 0x2c5c584874b0e92)))) (q (q (q (w 0x7ca58ec6170c0e 0x1112575c1f515d6 0x117a06dc0db10ce 0x17f419f843b01de) (w 0x2c9e140888688bf 0x235e138863d11ad 0x16b44738d570da5 0x11ec4ca4b3389b2)) (q (w 0x25c441d4b35886e 0x25c41b8820692e3 0x2d2e03c802492e3 0x11fc5abc04f189d) (w 0xd4c5e0497192e2 0x116419184730c0e 0x13544bb4b6f886e 0x11fc4b8813e973b))) (q (q (w 0xae302802a92e3 0x30c25d4c10117e9 0x2ec626187c10346 0x2ec44da8c950fc1) (w 0xac42689710f3e 0x12f45c94bb1899e 0x12c45d8884109f2 0x11cc02982ae9763)) (q (w 0x2e4c19c8b1705d6 0x116426784f509f2 0x10dc5d8845b0bd6 0x212a5e0c02b109a) (w 0x2fc40d840304de 0x2dbc1a9805506ee 0x20ec5de877f08e6 0xc8c1de83c70672))))))) (q (q (q (q (q (q (w 0x181c3a986cd08b2 0x10dc4b8879f1082 0x26d466a87e096df 0x181c3a9870516de) (w 0x133c5d88bc11082 0xac42689710f3e 0x68c58e46ed8dda 0x2dbe2708cd4936b)) (q (w 0x1d4c3828d090a1d 0x21043e081a30c0e 0x1e7c21b84bd0986 0x2ec6015884d12e2) (w 0x1d4c38289b50a1d 0x32ac17849b58c0e 0x185c3188951047a 0x26d2359c6970d66))) (q (q (w 0x10dc4238471099e 0x213442089710f3e 0xd4c5604bbd8056 0x1dfa1bcc6cd06f2) (w 0x15440d805f0d42 0xef41e3810706f2 0x1e7c0af8323006a 0x133c4bf8b1686f3)) (q (w 0xde422b85eb08e2 0x1bb4015884d12e2 0x2d4a1bcc4371762 0x1dbc155871f03ae) (w 0x11c4267897f11da 0x176c2f5884506a6 0x2ef4392884312ae 0x176e1d18437073e)))) (q (q (q (w 0x176c41d837919c9 0x7e21bcc02b109a 0x2c6c57545db8c7a 0x942ed81df0ad6) (w 0x1f045d48101166a 0x10dc5de872506f2 0xe8c1cf86ed0056 0x176e56b891a86f3)) (q (w 0x1ffc350c8471369 0x25c43cf802b109a 0x1c960078afc8ddb 0x2c6427a84f91725) (w 0xde61bc86ed1082 0x1a820bac4bb02e9 0x213423c884109c2 0x25c43cf837908fa))) (q (q (w 0xfb41b646ed8fc2 0x11dc1f6c2f91306 0x11ec21b80250dda 0x277c18246ed86f2) (w 0x2134350879e92af 0x2af44ef81788d43 0x133c350417984b6 0x11f423c88410dda)) (q (w 0x213c1bcc97106f2 0x17f41a48bba8d43 0x24d62fc89348ddb 0x2ba4bfc3f5184d) (w 0xf1c1a540af8c2e 0xf3c1ea40318062 0xb1410e82428697 0x11cc1c38ade8487))))) (q (q (q (q (w 0x106c3984387999e 0x1ea406a87ca879f 0x1d2c48189fa87ab 0x10cc5dc8b328837) (w 0x14e4473846d065a 0x23dc4e7871f183e 0x14a426c876d0ede 0x62398cd7d06b2)) (q (w 0x1142198b33065a 0x239c405846d183e 0x13641ac873116aa 0x27544e7876d11ee) (w 0x66294876f0e3e 0x26842a48a6315b5 0xafc13b4549939e 0x189c14a801f0182))) (q (q (w 0x23bc1b084490bc6 0xc56d854b085a 0x240c4a284d90c2e 0x1c7c4e789a10eda) (w 0x9da00fc76f0a92 0xcc406082bf051a 0x14e422485e30c4e 0x7c21688ef06c2)) (q (w 0xc2a48adb0a96 0x23dc4a284d90c2e 0x273c4d0876d1206 0x7e294876f0e3e) (w 0xa34198816501c9 0x178c22286270182 0x143c47783610892 0x251456d8551085a)))) (q (q (q (w 0x273c4d0876d1206 0x1dcc382876f0e3e 0x136430b801f0a52 0x7c6d88018803f) (w 0x663b7871f0006 0x17cc1a98d8b055d 0x1d3a00fc47108ea 0x23fc23684670bba)) (q (w 0x45432340c1934a 0x299418d40e58222 0x72c38541118a86 0x17fc08881cf02cb) (w 0x1f544de8a368223 0xfc442642778bfe 0x2134059883e851b 0x10bc6b242af907a))) (q (q (w 0x12dc25e84ea857f 0x11d613f898e87e3 0x13ae07580fb10e9 0x140a29cc2bd0d55) (w 0x35ba281c39f0746 0x36c227454992f2 0x1e7c42383ff06e6 0x113a06dc35706ba)) (q (w 0x1d2c4a2837d025e 0xb72097c7530d9a 0x30242a38b090b1a 0x192c16786ad109e) (w 0x219c4d180d7019e 0x36c09783250656 0x20dc423835d06ae 0x24343a58903128a)))))) (q (q (q (q (q (w 0x33e3cf86070e92 0x36e58d843f0e85 0xf4c2c9832d06ed 0x4be2ba869707c2) (w 0x240c4fd83b71625 0x181c3a986cd0e96 0xf4c33e864685bb 0x10cc21a8977025e)) (q (w 0x1ca44a8846d08ce 0x1a4c34a86911796 0x2542097c90d11fe 0x1d62196c8ed047a) (w 0x64a1abc4b7097a 0x8641dd4193829e 0xeee300897a8433 0x32ea2f1c4fb1631))) (q (q (w 0x18f43c0464785c6 0x199e2fe86668c97 0xa3213bc2f704ed 0x90c290428d922e) (w 0x14862b985388487 0x46229cc5750b65 0xca41814119878a 0x58e24a81628607)) (q (w 0x4221e2c4cf18d9 0x1dc23541098bf6 0x16ce5db86b288d7 0x230a33ec0ef12d5) (w 0x8217dc1c105f6 0x8622284491742 0x132a0aac28102a9 0x340b244cb873e)))) (q (q (q (w 0x1ab654489fa8d57 0x27fa359c5fb1961 0x1cc62b2870b8c72 0x11a23a7c5eb16fd) (w 0x305c3b78123139e 0x48e26c85a3154e 0x220a3c0cc511041 0xf7c175862f15ae)) (q (w 0x185448688890f02 0xb4416a82db0e92 0x214430b8b090c0e 0x113c1978449085e) (w 0x26bc0af8c5112fa 0x16ec1e9853887bf 0x25442868ad7047a 0x2441e74781962e))) (q (q (w 0x20ec24e8aa0879f 0x3bc67a48ef8c76 0xf4c1e88950922f 0x25ee5f3854287a7) (w 0x17c413f8bef0411 0xd96135836492fb 0x268e11c823d0aa5 0x357251bc387027d)) (q (w 0x132c2834a658e9e 0x12741dc85250962 0x251447b8ac28773 0x141e25f8cc08997) (w 0x2a8621c84b70d35 0x714220896903e1 0x201631c88049587 0x7da56dc0771a89))))) (q (q (q (q (w 0x80c34e4adf838e 0x2af40a981728d3b 0x100c63f4aeb816a 0x10bc21882ce95fb) (w 0x347a589c44f0892 0x2d742874b1b8912 0xb440d9864e9667 0x193e2c2829f0542)) (q (w 0xbcc3ea89690af1 0xcd654283348af3 0x2cd628781991639 0x23dc2c882131aed) (w 0x58458e42139206 0x2684257850f1612 0x2e4e26c87530e0a 0x144a5d4c4d90659))) (q (q (w 0x213a5d8c409033e 0x1a1c0604bb989b2 0x49c1a583fd0da6 0x2ee4473846d0866) (w 0x23fc4d286cd0e0a 0x211c30387490ea6 0x49e1ac879f106e 0x18642c583151011)) (q (w 0x2ef6313862b0bae 0x25da199c68d0665 0x301a1dac3b51812 0xf2c0b94bc180ee) (w 0x2f562c78ad6978b 0x13161cf83a90989 0x278e37f85d913c5 0x1ca41ce85931811)))) (q (q (q (w 0x27ec29086268b27 0x13b45da47298c2e 0x17ac4be4bb5822e 0x2f662018c7a92fb) (w 0x11da00fc2eb003d 0x9bc0124beb95ea 0x21345878d3084df 0x47a5f7c7c50056)) (q (w 0x239c3358045086a 0xff4285839d15b2 0xedc311404591fe 0x1384427411f8a1a) (w 0x211c59a884e876f 0xede1db802b109a 0x19ae01586071099 0x19ac3a98705076d))) (q (q (w 0x27c1b68bea876f 0x2ee441f8195014a 0x144c26784050efe 0xedc3f082f90a1e) (w 0x19ae1b887530e0a 0x11dc02883ed03c1 0x65457a82ad16a2 0x9c4572405185f2)) (q (w 0x1014201877f1096 0x144267850d109e 0x1c141db87e105f2 0xac42683710ea6) (w 0x114090812680a3 0x239c586834b0866 0xedc41b88470a1a 0x1c143a489a511fe)))))))) (q (q (q (q (q (q (q (w 0x20fc33588450ea6 0x2ee4015884d00a2 0x16ca022c051107e 0x185c08f86271726) (w 0xedc41b884707a6 0x1d24486874b1206 0x21343a987050a1a 0x1465dc884f0056)) (q (w 0x16cc2908161057d 0x23b44fd86270b5e 0x213c1e9861712a2 0x20dc287850d17a2) (w 0x240c4a283b7108a 0x1c143a4890d0e96 0x20fc350883d0ea6 0x2bd425a412780a2))) (q (q (w 0x27c5c6874282c3 0x1dfc0a68271084a 0x7860d181a70f82 0x2b5c15d825d0609) (w 0xfec35d852906c6 0xb4410b840b17e6 0x137430b89fb0c4e 0x25142898bd109a6)) (q (w 0x1e7c0f0884f1206 0x133c0c8819502c2 0x20fc350883d024e 0x20dc423884b00a2) (w 0xedc3f082f9108a 0x1c143a489a50e96 0x146022883b0ea6 0x168c01085dd0d7d)))) (q (q (q (w 0xf4442784d31ad6 0x1a8441e85131722 0x251441b8847107e 0x1d244d2874b1206) (w 0x211402287530e0a 0x213c5f78d8700a2 0x16e43a4890d108a 0x18fc139402180a2)) (q (w 0x68c3e0881b0056 0x14428485b90042 0x20fc24487fe8043 0x1e7c4278bef1b0e) (w 0x20ec02885b90042 0x21143a4890d008a 0xb244be82a88043 0x14603b8ade808b))) (q (q (w 0xac42680210c0d 0x1163ea80448043 0x84c176812f0835 0x1d4c366890d16d2) (w 0x8ec3a588f7183e 0x26945aa85291012 0x210c42786070e92 0x159c2ad883b0f46)) (q (w 0x21344228837108e 0x21044a687e10056 0xd3c42741278042 0x206c0108841024e) (w 0x1d0c0638386824f 0x1f0c09d813f0e76 0x164a097c841090a 0x160c4a741618d2a))))) (q (q (q (q (w 0x9b4313862305a2 0x210430b863d1036 0x24343a589030042 0x324c42141e18e92) (w 0x2514097855b0f3e 0x2134303874b03c2 0x217c3e080250056 0xde441e80211082)) (q (w 0x181a093c127107e 0x49c41d856703c2 0x213c015884d004a 0x1f846df8552824f) (w 0x1f1441f82cd0f46 0x24344d288ff06f2 0x211409386070e92 0x11b2097c02b109a))) (q (q (w 0x4bc42741e1822e 0x213c3e28b2a825f 0x1e8c3038749134a 0x4bc3cf8971107e) (w 0x2134093884b108a 0x1cec06d412f8056 0x210414687c3027e 0xac09782af0042)) (q (w 0x49c3e2884e81b7 0x75c4cb884e8477 0x2694093884b0aa6 0x21143038749121a) (w 0x33c11d802b109a 0x2134093884b108a 0x4bc41e883b0056 0x7c2a340cf81b6)))) (q (q (q (w 0x49c42588450f8a 0x33c01088410902 0x133c3a4890d134a 0x213c303874905ce) (w 0x212c4228443055e 0x7e015884d024e 0x7e00f86a11079 0x213c1a786151b21)) (q (w 0x212c01088410c0e 0x33c015884d024e 0x7e40d801f107e 0xef411782ff0b29) (w 0x70446182fb0062 0x2fa2010c26d0b2e 0x1741be402b86a6 0x1f5c06b87b48063))) (q (q (w 0x9f40748cd680bb 0xc24319830c819f 0x93418640db8c72 0x9b42b28d9312be) (w 0x9b43d0895e824f 0x43c379412f85c6 0x3f40a086650922 0x156c4518c51111e)) (q (w 0x934657887d025e 0x49c456830d0cf6 0x9b44b689bd05c6 0x7f435182b2824f) (w 0x85c16a823d025f 0x27146348a0913e2 0x22bc30b88a70332 0x1f2a11dcb5d0fd6)))))) (q (q (q (q (q (w 0x30b4583823b1aea 0x21f403f85671362 0x9b4090828518a2 0x223c31c88ad115e) (w 0x49c31e88a10282 0x156c37981f6824f 0x49c451875f038a 0x26f400f412784da)) (q (w 0xa36220801e8477 0x2a6a157c423075d 0x5e463542b388f2 0xbd40c6417993be) (w 0xb9e13588288577 0x2f4a17dcc5513bd 0x18bc1ee89770756 0x53417d434b91da))) (q (q (w 0xb9c18242fb85f2 0x2122173c2f905f6 0x112452089450b76 0x99417a819285f7) (w 0x17644f34193957a 0x1bfc4a282d913fa 0x74c44642658a26 0x2cdc529434f91c6)) (q (w 0x127c6e6891f0196 0x7c66e834e86c7 0x11244ce87651492 0x10b46e687c706c6) (w 0x18144c8849f1112 0x1594410434f923e 0xd3c44486390c26 0xde6510883086c7)))) (q (q (q (w 0x5941c3c2810a61 0x347c0e98d4d0e76 0x20c21a7c34f06c6 0x34cc30888890ad2) (w 0x292c02e43638bf6 0x226c471841d0196 0x1fda1d7c8b91156 0x22ac1d7811716fe)) (q (w 0x121c2498a490f6a 0xebe13c85fb0932 0xd8c1d78a491111 0x22221b1c01f069e) (w 0x3bc0b2437986f2 0x1bfc5b743af8202 0x25643fb43b7928a 0x233a1eec4e1077b))) (q (q (w 0x31a42278a2715ae 0xb4c21789451206 0x28244a382170dfe 0x185c43789c50a1e) (w 0x15a44e6889b01ba 0xfb40ce83bc87db 0x18421dec8e307ba 0x1fdc45584870e9e)) (q (w 0x68c16c892f0e32 0x20c42b483bd0fae 0x1ed41bc88b911c6 0xde61b1834f1112) (w 0x26dc28b824516f5 0xc3c16282430716 0x18e41368941061a 0x90e1bc80250ac6))))) (q (q (q (q (w 0xbe43f3892f1119 0x18e457487c71ba6 0x9161b1824306f2 0x2082162c2d10bc1) (w 0x258c45e438b9a0e 0xef61228379111a 0xf762ea85330b99 0x160c410826d0aca)) (q (w 0x120c43e842d0c16 0x80c43d86170716 0x2ba453d8aad0f8e 0x9141de824310fe) (w 0xd8c14283790c72 0x90e26c87228407 0xb4c11e80471911 0x34c07189f105ae))) (q (q (w 0x185c38c8c690ed6 0x10b426c824314c2 0xd8e524801e848b 0x25aa1bcc42f15ad) (w 0x2c6c0b2438b897a 0xef62448c4718fa 0x1ac209cc0e90271 0x331c56143ed80fe)) (q (w 0x102e15888e087f7 0x594140843f15cd 0x122458d8d630e76 0x107613980248837) (w 0x22e431f892f0fae 0x124e68f81648883 0x1106101844111c5 0x9044de86b51061)))) (q (q (q (w 0x181c47044998c7e 0x110424c801e896b 0x347c64844418406 0x2cc44d4499892a) (w 0x106c45584990a2f 0x7a298c8e10933 0xa8c00f45338562 0x1ed417c840b0ac7)) (q (w 0x145a205c7f70a62 0x5e228bc279103e 0x632298c0710116 0x102a0c8c19107de) (w 0xfbe44482030882 0x226c37c8b2f0895 0x10ac19180351852 0xe445fe8dcb1b9e))) (q (q (w 0x300c20684f90f1e 0x1dc0908abf1622 0x158423540358902 0x77c07881648817) (w 0x1f5416482ad0df2 0x2cc44d86010c8e 0x2bba220c27911c2 0xa8c0b282eb1786)) (q (w 0x22ac240897911c6 0x110613c88e10882 0x2e9421783530bb5 0x2eac4d28449006a) (w 0x1744a289030426 0x23ac3a587490fae 0x14a44718389096a 0x22ac44d88cf118a))))))) (w 0x1dc28b8a1d0d62 0x94158801f0882 0x21bc1f784990f6a 0xd610188e11112))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,548888),(2,98967322140813),(3,1769950938648330244),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(12,948327659004252305221149712408),(15,1474612),(16,4888635187877106481868554301153433),(18,168),(21,122060220293191),(24,12101424440460393521157),(25,11073994836),(26,16107044936),(27,136903425990740),(32,3689691127350883926025),(33,9187505485976468881481),(34,132506520486057),(36,3911029531088892821543),(40,8560320685028630929541),(41,113263121064103),(48,84122572824711),(54,15385431333716292706377),(84,14647097636781151133702),(87,4685909895566684586013),(89,8120885333),(91,6235742678274056265861),(96,15238334719805694337094),(97,999886538451083406),(98,604183051560720600715033223315),(102,15089733919008555704326),(103,1121499673456222355),(104,761166616981053492),(109,136905372450997),(111,7010609517659516248212),(114,14647012049144898576388),(132,616563056158103674262595535000),(133,954862087519273109),(135,8412688192242479177875),(136,594281345004146896828609216646),(137,1121528813467656361),(140,8892375591354717569198),(141,92915846799445),(142,4685981954812272091156),(143,14021110830164813267021),(145,2576168111189302646917832766595093),(146,436896998315253785),(147,8892294513365406130262),(148,549492487162036284),(149,30528587061584317322043412),(150,16711852233),(151,3910970980995202121752),(152,4685981958111478136912),(156,7933005274737353629843),(160,1008923426667438233),(170,120407060545683),(171,75564874335441879278280851),(172,711654512695975969),(176,63140601692132627302043686821589008428),(177,8449572673190710550681),(178,131951194325124),(183,8154397711225463095432),(186,8080633258427125235852),(187,815244451958202516),(188,66497893664223128965972104),(192,19041799252138310980648964),(195,703178656626871830444914221076),(197,8302025743848468373649),(199,8191345248066774179987),(200,113812205461658),(201,8191151593282797183118),(212,11678351519),(213,15089819494550180372486),(214,13208620941484076343320),(215,13245334269153927553118),(216,16040730798),(220,1315079681447600132),(221,1315106069726666756),(229,80273342496881),(230,8707908163811694452869),(232,851279296895164548),(233,136905372541081),(236,161631296610310),(240,12617996332615759814681),(241,1153055657777602729),(243,846769649349763220),(245,123708548259975),(252,9445818456959042101453),(253,262474421489161483201370275844),(254,1769972931565568044),(257,16711024712),(258,92919001415813),(259,968391031296041094),(260,12483674284),(262,111234310058345647269781549),(263,1711563578248929325),(264,1657386792661942317),(265,1878070870380658733),(268,1207024624592855044),(273,604183958513357732669514031252),(278,15237582624166085582921),(282,1720444884831576111),(285,12685000756),(287,124825649438156246720233486),(288,2097327),(289,4685909891720541372436),(290,314468810091766587698415312928),(291,756691608481308705),(292,4685981958111276752969),(293,65289853509024612403519621),(295,131402243891334),(296,140749636362385),(300,136905372663977),(302,16174760113),(306,3579051200252001648669),(308,8892235962170593083528),(311,16174686353),(313,17181253789),(315,15369494709),(321,945858736420978835),(325,4686017992406457835593),(326,125906632122420),(329,108504818994115355989278773),(332,16108069005),(333,103366241058964),(337,1556661),(339,123709756735703),(343,633898146196754210506172563625),(345,1153045214363574485),(347,1544804498760589406),(348,572023680713678942),(349,94568671559822),(351,1878052727767605274),(354,851227062374268948),(355,66498963570875804693971084),(356,1433769),(357,1153024870847832212),(358,115465033918161135172050969),(359,262470492295739760873408970758),(366,572023678297514054),(371,8412431456273836417124),(378,12819202207),(381,302091525835650985559698587668),(382,11745411231),(385,1878056575655551012),(392,12987016787981838770249),(394,279808000370424893023302664236),(396,1121517267924459668),(397,108311694327940),(398,109411205955716),(399,116008275722372),(400,124804368744580),(406,210015244501039),(409,2150158272584468679683760567369732),(410,940932357349792296415783329796),(411,812186592452325406393152118854),(416,73752444949314405024342149),(418,1031444175731146949),(421,4259615216634682837613041472982907440985489452),(422,1080973868241920017),(423,136899466231880),(424,574473094970082794893887996036),(426,11946786982),(427,9150598491986426708088),(429,1585329197751148561),(433,16712081460),(434,1044945625811288209),(438,113263121064070),(439,117661570228358),(442,436896998113927193),(444,2576140873485459673672115334627372),(447,66498779337646440900370566),(448,136904567234713),(451,11275493510),(452,12685058217),(453,8302007727800557576340),(461,815235655193903188),(462,15053020595190753755202),(464,112709740839044),(466,86321931550853),(467,113809252466820),(469,14093884496544566591535),(470,120406322233476),(471,1080981019094589574),(472,9150598493085333971064),(473,3984933620767869108244),(474,63140520562488470297687296346612416556),(475,1535797298431516697),(476,5192913420684365262571315674710169),(477,117110606307475),(478,1080982121559269529),(481,972894631259168916),(482,968354193227153503),(487,7564070381167729320071),(489,210015244394575),(490,7895909108658213396501),(491,2150170653798176453410861072367660),(493,68629144009654251201440942259461283910),(494,77380144848956865694269614),(495,4564037391546841717282148956413981),(496,15237582624165011775561),(498,1031445275377049801),(499,547233879157993619320214716549),(501,72241877984119475637133508),(502,1031434827734524057),(504,1013431426489106600),(507,11811676221),(509,1044961020316393641),(517,72543998799092186361438341),(519,1153058409174081689),(521,16711950537),(522,7969961829224554946694),(524,77380144830927622167199917),(525,131955825385625),(526,2097309),(528,8892253978219175354504),(542,34155954888289009623400468),(547,3468379745758919294996),(550,114851937815019989032730644),(554,1720444884227965007),(556,990910679573102740),(559,8449599694788474675347),(560,186922815889428),(562,554002134573162569),(570,105015374389413),(585,8855410043411284246660),(597,140750106206367),(599,1891581668591591450),(601,995397782834733202),(604,9150598491985956544632),(608,8302034751047589240989),(610,123160135106767),(611,123160135106716),(613,15385039467770273890324),(614,4501491996077509025817),(623,1585320400517718047),(629,9150544411403207360632),(632,574468863434539216914525257862),(633,2555846082063747991168796903096350),(635,999893685947834513),(638,2576128492272046993798201285656620),(641,123160269340877),(642,229256698142821),(643,8302007727800288780421),(650,15369412777),(655,936850986806395020),(656,4021673968383801278492),(661,1031441426146336915),(662,1868003),(664,66498336521189987133300869),(665,12080586777),(668,33854018585804027250196524),(669,3800484194429417726025),(672,1062977070777794724),(674,4169419077552741883974),(675,1720444884228038718),(676,65289927305010855410024617),(679,118207768682603),(682,876630),(683,16712081637),(686,122060287959199),(689,1556532),(695,3579091736497408442390),(696,881483432162743517769810878562),(699,4685981957011966509088),(700,860280448701497477),(701,10884056434532395089986),(702,14094852773211485651023),(703,8191322758109472555142),(704,12618144960200965808201),(718,131957301805228),(719,130307430383788),(729,7748194933777994114737284500135966),(730,118210990121096),(731,16040706222),(734,6653432569299380998138330962509873),(739,1711427238807380041),(741,77380144848956865694286000),(751,8560320671284534255752),(752,382838957232390164),(753,123709488275615),(773,4501491989479634149405),(778,207266465587301),(783,1720444882952609823),(784,16846110911),(786,1152991331179356261),(788,136904768757913),(790,14093884496543895789647),(800,1751936540138848260),(801,12617908383),(802,1751958533056086060),(803,1098977826827509929),(804,1603343596663906372),(805,1085491218744680601),(806,123160135065756),(807,73751153519569167631310949),(808,16175145189),(809,1585320400316342304),(810,3022969),(811,4685909891720541683732),(812,3547445),(813,3800421139085892173844),(814,14315015698960621871108),(816,3350797),(817,3514641),(819,8449599694789079015577),(820,140754200207513),(824,2892057),(825,198092471764557110219083251720),(826,3547417),(827,3350811),(828,3547421),(830,66498890031623881197068435),(832,32038674276312695781498884),(835,3252519),(837,3350823),(838,14352044320389790793794),(839,37726427264749947154098793598728608058268772270146),(840,1783483730447679532),(841,1819512527466643500),(842,1842030525603495980),(843,14942340130748496445506),(844,15237560095721782919194),(845,8449622216635707965641),(846,1153020472398766236),(847,990891434361176217),(850,1531279404348022804),(852,122058542743711),(853,8855419053362740609158),(854,940872817421031300909836484654),(856,1031434827734524040),(857,1121514518205604009),(859,3252549),(860,14315123807345938309124),(864,136904567431369),(865,14497161369),(868,115154243088435036375621705),(869,3481929),(870,3514697),(871,15385134048311459332122),(872,1117003217701371920),(873,14610298737421724516418),(874,7896021699202881994838),(875,118761685844115),(876,80273342496875),(877,122060220833993),(879,229253879201852),(880,3449173),(882,8892380092751898787972),(884,38387158345452511361024053),(886,8449599695888791535749),(887,1117010365533306933),(888,1711434936193818669),(889,7895967656007152246870),(890,1026900988382969956),(891,900800198816596040),(893,954843394345042004),(898,3514721),(899,80273342496894),(901,136905372795061),(902,963850593599782998),(904,1878060425020088388),(905,3449189),(906,3481957),(907,1425580),(908,572010484828962848),(909,3121511),(911,3449191),(912,3481959),(913,3579091736499086163988),(914,810733705035423879),(915,1531305792627122249),(916,14020097487810041593884),(917,487305287043602413890328299680920874065986),(918,80273342496870),(919,684627416702812184),(920,136905372377257),(923,118761551241363),(924,16376045716),(925,14496768133),(927,1860053722890649650),(928,1008886589873487968),(930,34155954870293305093668937),(931,657604719426961424),(934,108210962383546307593183300),(935,2007199),(939,17181909221),(940,1117012568181407864),(942,69827109462117),(943,1031423831812808851),(948,1724940787072729168),(949,3579091736498884837398),(958,1603340847884836900),(960,4259921471595922575937708439724141971866337324),(967,1013428127752904905),(973,202326246514768),(974,436899197472735254),(985,277331515939669825596911108140),(990,140750106345637),(991,4169401052158310711328),(993,118761685459079),(1002,1564844),(1006,9150490364358582894712),(1010,711649014467035166),(1018,71632581495862568285667336),(1022,30225949719762040749342724),(1024,186922681409555),(1025,1026930674659663941),(1026,136905574195369),(1027,4169419077551936471072),(1029,13208364209366677250121),(1030,17181155473),(1031,66527097954324),(1032,161631296610313),(1033,1540282755445891091),(1034,140754200338601),(1035,4169419077551936274464),(1036,8412706189046654935193),(1038,5608467797629438206005),(1045,125352446664771),(1046,13134568225872584286281),(1047,8560194573243746951321),(1052,1044937379474096264),(1065,3984951630218374971412),(1067,17181409425),(1069,68916889132202542184505492),(1071,16175079581),(1073,229255422976036),(1075,32039670540121858879045636),(1076,15237582624166085640230),(1077,1531270607113789465),(1078,12101573072442572177416),(1080,486445391383535689),(1082,1116972980930379896),(1084,15385431333716292706372),(1091,1458348),(1100,1657386792527716423),(1108,999894786331893917),(1115,34155881087815661140746269),(1121,1085493417432424617),(1126,208912377225276),(1131,1085498367919530129),(1133,69218419579299602711494788),(1135,995412629462950021),(1139,12618036868861838114889),(1140,12618036870511105556559),(1141,846776247090651269),(1142,210015244501054),(1143,9187491968584946090036),(1144,14021056782020677050441),(1145,954862087519248519),(1146,1720444882952806462),(1147,3416421),(1148,34156213174254881670037540),(1149,12618009843414641926169),(1150,1031423832416821401),(1151,3383639),(1152,60450460408816211336028227),(1153,3416445),(1154,3121505),(1155,549498534677430352),(1156,549498534677430304),(1157,4501460470880117825568),(1158,3383679),(1159,3137917),(1160,136352260620318),(1161,123709488226505),(1162,968391031363379333),(1163,9003002018649833971859),(1164,549501284329029712),(1165,1612349146651205702),(1166,851250155071660064),(1168,977365239832674376),(1169,977347095474798616),(1170,1121515614495309896),(1171,977347096280104984),(1172,140754200223945),(1173,3800484190580992712726),(1174,113260906021007),(1175,572010482547023901),(1176,9445818460804647592017),(1177,3137889),(1178,9187469457737461080260),(1179,977365238222061640),(1180,972894630655205523),(1181,977365238222078024),(1182,1044958823038181577),(1183,981902929958609095),(1185,1031441426616492185),(1186,3416405),(1187,3579091735399373209620),(1188,73753182891143743537709225),(1189,29319661241973535297241117),(1192,210015244632158),(1193,1860077914092871783),(1194,968384434159108228),(1195,104465417224349),(1197,210015244632126),(1198,999917878962102407),(1200,4169419077553345962057),(1202,3481969),(1203,689132662241525788),(1204,12483698857),(1206,140753663131817),(1207,7379386762146062336052),(1209,1121530462131003561),(1210,9150274193224595308596),(1211,262470492037476332793191841836),(1212,11946762375),(1213,604184865318402917431044767892),(1215,12986944720490987782175),(1216,12752068743),(1217,11342700679),(1218,1556627),(1219,14093884491596093440062),(1220,972888030967963774),(1221,134153036538004),(1222,959366236432547868),(1223,105015844151461),(1225,2924885),(1226,972895731106521223),(1228,572019281996062800),(1229,3579051200253008281620),(1230,3514709),(1231,1085495064887853192),(1232,3449209),(1233,1612345296145604655),(1234,3383655),(1235,959376134184804486),(1236,1720444883154198590),(1237,14093884496544566468639),(1238,73753330478608783041462468),(1239,2793593),(1240,1044934630963486856),(1241,140753663148201),(1242,38387859362265207132291097),(1243,1085478022457639048),(1244,8120852540),(1245,136904768659609),(1246,12685058222),(1247,118760745934993),(1248,1873594759349370960),(1249,12617900199),(1250,572016532814282784),(1251,8264952076524132671509),(1252,462801633311871894194208710472142482882564),(1253,8560320698775009566884),(1255,3449175),(1256,16175145161),(1257,314473646385412919117069566022),(1258,3449161),(1259,29319919473868721810046984),(1260,208914792947741),(1261,29319919473868721944264712),(1262,8117540287063797563573),(1263,12685000861),(1264,8855504636049311998088),(1265,23690108988),(1266,62871669742819338093822097),(1267,549492486222348320),(1268,11990861078954968186946),(1269,1878068120527716429),(1270,12618144956902162448454),(1271,2793801),(1272,4686022487209387999264),(1273,9924825742699498405954),(1274,13490069641),(1275,3514711),(1276,69827109437534),(1277,25502408812),(1278,1531270608053510173),(1279,140754200363189),(1280,486442091439161376),(1281,115465993148859566883962927),(1282,1585329197751541792),(1283,1531271707766464537),(1284,549492487161872416),(1285,188572754493472),(1286,17181311133),(1287,12987016787982039646225),(1288,1531279404348096585),(1289,810733705034899477),(1290,3121493),(1291,12987079838375883300889),(1292,1711554781082255380),(1293,1153045214095073481),(1295,15638241481),(1296,136904298799273),(1297,6896299072636811322396275812499462),(1298,96768164659336),(1299,208915397189701),(1300,134153036538020),(1301,1031442526463664276),(1302,13490004103),(1303,108207052182773762571952211),(1304,544988886124961809),(1305,9150346253019401756792),(1306,1026930671908069381),(1307,1049457474863251609),(1308,140754200223957),(1309,6653234534863066328966780940763144),(1310,12101573072442572193860),(1311,950370032562618505),(1312,549498533872025620),(1313,25502253139),(1314,226506643775508),(1315,14021128839616258678852),(1318,4169459609949052469280),(1319,10268778629),(1320,34155881087822258210652228),(1321,7379508363184359145493),(1322,1098981675319574661),(1323,3407993),(1324,900799097895395409),(1325,1585320401456832537),(1326,11879653542),(1327,874016801191287242531287539721),(1329,12618144956902162473030),(1330,1153058408905302169),(1331,1540281106178498585),(1332,8117526762517597233299),(1333,7674638263315883761806),(1334,1585336894332985417),(1335,7379409246058533036055),(1336,1657386790648406055),(1337,117108659953811),(1338,136904768676053),(1339,279805582297442755326731616278),(1340,1585336894333050960),(1341,17181843644),(1342,1859774),(1343,262473514794756239832910438404),(1344,572023680713678910),(1345,14093884491595489370191),(1346,208915397484645),(1347,1121520012810723475),(1348,34156176199688194714189870),(1349,1855527031841275972),(1350,3579078225700204052500),(1351,508962288934993993),(1352,9150233644883486449689),(1353,4685981960860659859504),(1354,549486988999696413),(1355,103367843513964111937658905),(1356,1612349146651058246),(1358,1878100557194502212),(1359,1531271707766267929),(1360,1031448024424554697),(1361,9150287705672744869909),(1362,9003002018649834406021),(1363,14093884496544566927454),(1364,2150128559605231334346751075393563),(1365,8117526762517462917253),(1367,16711950549),(1368,16443228326),(1369,1535771458297954312),(1370,136905574064343),(1371,136904298913973),(1372,3121509),(1373,196271013724220),(1374,12483698833),(1375,1013430327178879174),(1376,118761685827731),(1378,423386199433068564),(1379,4949472510447885535449209307201684),(1380,1603338098971279396),(1381,572003887423651860),(1382,4685855845774556110873),(1383,13356122247),(1384,815232904535613541),(1385,32644723813290777401393160),(1386,16712081641),(1387,314470321470415540720478142508),(1389,8560194570494967881861),(1390,4685981958111746195494),(1392,815243900054413407),(1393,15101141145),(1396,17181843613),(1397,56826044376436179616276617),(1398,66526158225428),(1399,122060287959187),(1400,136903627808863),(1401,85837090770293658451419156),(1403,9445818456959042117839),(1404,9445746396066469306525),(1405,972888030967963781),(1406,544997683828957216),(1407,74961665921338910543388820),(1408,140748159950993),(1409,15237812302249389121609),(1410,1013429776953188487),(1411,103365905580191),(1412,8523817020),(1413,594281345004011761899538546821),(1415,3137657),(1417,102762605759835960454053894),(1418,7969930299079226622021),(1419,69827109306430),(1420,123709958054101),(1421,118210990121095),(1422,4686017988557562871836),(1423,1080980467325198420),(1424,572023678968512543),(1425,117661972086867),(1426,8855401035659521876039),(1427,1409171),(1428,118211795427476),(1430,846776246755074181),(1431,8855247886883912065045),(1432,968391031027835033),(1433,1585384727182581792),(1436,140753663074477),(1437,7822131125819338842196),(1438,74959230559257430262792252),(1439,13208364209365737611302),(1440,999912929481711761),(1441,5030552625516973389041000359534712),(1442,1482927),(1443,1612349146651205670),(1444,516135),(1445,10268844169),(1446,11946737727),(1447,77380144848956865694474416),(1448,14899601567),(1449,1612345298226036774),(1450,13208332683068834390054),(1451,972895731307323527),(1452,136904298635417),(1453,4685864854623078293529),(1454,117658348167263),(1455,16175079605),(1456,38387453520385336395939878),(1457,1360031),(1458,118761685925959),(1459,71637415128336662732808358),(1460,1720444882482872351),(1461,125355601207437),(1462,136901815607460),(1463,1585336894332592153),(1464,123314603042287727034376258),(1465,13577312605488041173069),(1466,1585320401255530527),(1467,968373436022988947),(1468,1116994974048518160),(1470,572010485298741280),(1471,1458335),(1472,1482911),(1473,136351589531678),(1474,1585336894333083680),(1475,12818825246),(1476,38386973864499874327953428),(1477,13208440776058035019846),(1479,6494033123002691993736),(1480,1585329197751574560),(1481,933445177480538992480870916148),(1482,1585320400987086873),(1483,9187469459386929922181),(1484,3137817),(1485,207266130042957),(1486,17614238573113873849913672600012554271),(1487,1711437684973281340),(1488,3113067),(1489,25501859899),(1490,25501851677),(1491,8412399899736201928725),(1492,1720444883154165807),(1493,229254953082957),(1494,77380144848953015792959657),(1495,1612345298225864751),(1496,1585329197751197713),(1497,1603340847884836932),(1498,12618144958001673658393),(1499,210015244607582),(1501,9003002018100078477460),(1502,63145591182227193189355895193898270764),(1503,572023679639601183),(1504,70125667467949770584432773),(1506,8154384221867863130260),(1507,118207835963539),(1508,1720444884026376251),(1509,2576128491667288936085707345477676),(1510,118211593625671),(1511,83571340419125),(1513,2271899778577775274351287710793772),(1514,2576140875299512566953202514608172),(1515,14295670941),(1516,12987016787980630335513),(1517,549494686453735501),(1518,572008833883742237),(1519,140749300031549),(1520,9150670547930928717944),(1521,136904097587413),(1522,604183655912936430039030988932),(1523,1022438075987951764),(1526,572010483016794143),(1528,122408425186410819356295234),(1529,119688342092277903713206338),(1531,977398225181523992),(1532,227057674731582),(1533,1878063173799157833),(1535,99516809453716),(1536,8449622216635707891860),(1538,1540282755714834454),(1540,25502253147),(1542,25502916716),(1543,1860056473280561214),(1544,1531270608053510169),(1545,711638567697113118),(1546,99517077397599),(1547,4686022494356415168544),(1548,38387896287281850679541792),(1549,6493970066010503446663),(1550,1531270608053313561),(1551,1603336999258398793),(1552,972895726811005060),(1553,7379269648765816537155),(1554,936845489248256133),(1555,12986944721041146249247),(1558,12684615801),(1559,2891897),(1560,66526963810336),(1561,1044931881915711623),(1562,1585329197751713865),(1563,140750240465053),(1564,136905372664009),(1566,8191327264453851922564),(1567,572019282331623504),(1568,8191282197671789592710),(1569,3579091735397427052573),(1570,9187451443338951557268),(1573,1482918),(1574,14496768021),(1575,118761685950662),(1576,815218059786231881),(1577,118759403790489),(1579,1540300897656692758),(1582,81304430810679363213336642),(1583,17181409439),(1584,118761685328007),(1585,17181311037),(1586,15089778950056423038980),(1588,572017632325910560),(1591,7969961829224555274374),(1592,8265100695865148883040),(1593,118757524643975),(1594,13208377720165357969481),(1595,77682671366166519336960136),(1597,1585320400517308441),(1598,118759403757715),(1599,66526963695648),(1600,1121515609998917656),(1601,9150292209824074612856),(1602,1008928926910234782),(1603,4686017986908497043529),(1605,7674638263315883761800),(1607,1458351),(1609,12544240880419002884121),(1614,1612380483202375781),(1615,77380439978843247753101464),(1616,9150242659781671559193),(1617,75264524646612467344539800),(1618,11812462653),(1619,981897982155882520),(1620,38387896287284599861264464),(1621,1720444882952626235),(1622,13577312605488510509093),(1625,136904567349449),(1626,4685864854621132103700),(1627,14094316844858177626215),(1628,9187383869000824160409),(1630,72846488539933675269521582),(1631,12987016787982039638033),(1632,8117540287063193264261),(1633,544988887534264349),(1634,1031427680908943508),(1636,1031423831812767891),(1637,8449581680390569533588),(1638,38387564200851427920691238),(1639,118761685926095),(1641,92919001415825),(1643,1121499673456427156),(1644,1724939137335443526),(1645,208915396993053),(1646,208915732537373),(1647,1026882842816749635),(1649,1121530461124108441),(1651,8560081976655523029127),(1652,12987016787982039588881),(1653,8264848494286016135264),(1655,208915396993069),(1657,9150485859658302169097),(1660,12986944728737324982289),(1661,13577312605487772540976),(1662,8449581680389965119635),(1663,74961665921338909469606033),(1666,136904567357609),(1671,1585320400987095071),(1673,9002857884217687482516),(1674,1360019),(1675,8302007728899733217417),(1676,10268770325),(1677,125906699329705),(1678,118758598451335),(1679,118760745934983),(1680,4169401049959085899784),(1681,1585336894332600351),(1682,136905372795093),(1684,13134536697925339783204),(1685,1153058409375506585),(1686,14093884491596093464663),(1687,1878091761571389541),(1688,1720444884026662999),(1689,136905574195416),(1690,954848886466486293),(1691,13909417055807471452239),(1692,92919001415815),(1693,136903493099668),(1694,702645111599407137),(1695,8449599694789079015572),(1696,4949502224636011730339409711136900),(1697,990909029500002437),(1700,66498890031625530464845957),(1701,12618144951404268347417),(1702,136902687924377),(1703,69827108970525),(1704,1612356293946564646),(1705,4685981958111746596937),(1706,102767402575407289396273172),(1708,8449568167941815607444),(1710,1153058410180911257),(1711,5829873742162616893465),(1712,1013427024415490181),(1714,1878052727767580698),(1716,972895731106242695),(1717,208915733028965),(1718,12101528030949210136644),(1720,13208377720165559361615),(1723,208915732987964),(1724,92919269892229),(1725,208914457518133),(1727,314473646385412920765866827801),(1728,1612345298024652847),(1729,186931137388564),(1730,12544240880419607224340),(1731,1720444884228038750),(1732,9003074083390563582116),(1734,954875284611965065),(1735,1477295581642129416),(1738,77380144857960215047700649),(1739,711654511488016417),(1740,108203546837467422882717769),(1743,74961702832839809687953528),(1744,14093884491596093415511),(1745,14093884489946221633567),(1746,109413353537668),(1747,117111478493320),(1749,12617908396),(1750,846773497506177165),(1753,69218862422772157221511304),(1754,8449626716386238996644),(1755,8043730788922128744582),(1756,8560262142083443753095),(1757,12618036868861837647879),(1758,15237506057473787895815),(1761,8855410050008354005104),(1762,1657456611449118793),(1763,4685981958111478079561),(1764,113263121064126),(1766,16712081565),(1767,1103503968993730758),(1768,136905372737689),(1769,17181843646)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721262 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1445e08adb0b3d 0x1761368567169e 0xfbe211863d004a 0x176211863d00b9) (w 0xa8c156869d0e2d 0x240c6bb44418faa 0xf242cf444b8f72 0x126624083ee88d7)) (q (w 0x208a20cc2670831 0x13c225ac8250166 0xe7c004856700ee 0x2cc3d4433d867a) (w 0xcf425a44f18f4e 0x352219ec4990846 0x123425e851786de 0x24211839f067a))) (q (q (w 0x12341f7433d8932 0x148c258852487df 0x164e059889e8a47 0x1442cf4595915e) (w 0x9b42b38bad15b6 0xcf41f784b50c7a 0x1f22028c0350932 0xab219ec7cb0166)) (q (w 0xcfc15743ef809a 0x9e430086470b3e 0x123431e826d175a 0x123419f83ea855f) (w 0x6b4225871c8933 0xb6424c8b670f5a 0xabc00f82b10f2e 0x159c139864b0846)))) (q (q (q (w 0x2eb42c18d950b42 0x6b631e802504da 0xac4157cb5f003d 0x9432581ad09e2) (w 0xc6c1c741ad806a 0xa9c49f80110026 0x24fa225c481127a 0x12662408ac1054e)) (q (w 0x120415389130021 0x112c24c86e4896b 0xd40d684b50846 0x1064220405180a2) (w 0x6b631e856704e6 0x99c2cc85b70ba1 0x18f442f844103fe 0xe2a133c39f0846))) (q (q (w 0x2cc44a438b891a 0x142220c8a50833 0x78a028c03504ce 0x9e430086470faa) (w 0x1e9431e88210a66 0x99e139882083c7 0x78e02881e30069 0x3ac37b80671041)) (q (w 0x24dc39d813f0276 0x1440f185090886 0xd431e826683c7 0xf7c446426780a2) (w 0x208429985151102 0x21ec3d282670f8e 0x3082133c05103c6 0x1f0c39d813f1a2e))))) (q (q (q (q (w 0x2cc43e8267090a 0x14602881e310f6 0xafa0f1c2d915d9 0x143c08f878102fe) (w 0x185c2708b171956 0x1d4c3828749121a 0x1d2c48189fb042e 0x2604012417f8c0e)) (q (w 0xb44584888c84cf 0x25da15fc26d060a 0x2c3c31843df9af6 0xbac17c87e709c2) (w 0x20844468617057e 0xafe028887f006a 0x11c2225cbd7003d 0x9b418244b59b06))) (q (q (w 0x27c416882eb004a 0x14ce0d186171412 0x303a1fdc3fb1a35 0xb543a482eb15ae) (w 0x14a41518bdb05b6 0x1fbc63f8b090c0e 0xfec5c087e30fe2 0x13840d186170ace)) (q (w 0xd42998c1509a6 0x11da1fdc01f057e 0x10fc4d88385870a 0xa8c3f287d515de) (w 0x1eec4bc82e511d6 0x2e04267827916ba 0xd42708ae10ace 0xb943214533857e)))) (q (q (q (w 0x16de3e989b48b33 0x24244f8823d0a41 0x185c0ce8bed182e 0x16643f98b1c8a43) (w 0x148400f826d0b6e 0x16de5c0801e8b33 0x14cc2cc85210fbe 0xfee00f803507f6)) (q (w 0x148617682ef12ed 0x11ec4ca898d08b5 0x1e6222dc601086e 0x2c74299c4e11702) (w 0x1e022ccc01f0f62 0x243438289fb023e 0x1d243a98b931206 0x181c16d82d50e96))) (q (q (w 0x1e622ddc6171612 0x16642998b811986 0x7245964533803e 0x166662981588393) (w 0x133c577895d1879 0xbac0e4859913e2 0x2d141518717137a 0x185c2448b81137e)) (q (w 0x8f410b812e8ba3 0x242450482bd0aea 0x4be30b89f1182e 0x17445ae89bf0b32) (w 0x91a10bc01f0a66 0x2c22123caff19fe 0x9c41fbcb1707ee 0x4bc12380f502b2)))))) (q (q (q (q (q (w 0x17445ae8217092a 0xd45c0801f0a66 0x80c02882bf003e 0x2cc448412f87f6) (w 0x91e2b3882e842f 0x11c210bc601042d 0x228458b84cf070a 0x191c4d885e9042e)) (q (w 0xbac13c88870ace 0xd409788270546 0x4be00f82bf00a2 0xd544de81db1069) (w 0x143a10bc27905c6 0x1ee45a9819d179a 0x191c12388d30bd2 0x1f540eb883504f2))) (q (q (w 0x269413b88c9170e 0x181c3a987050e92 0xcc3008a28848f 0x91c1514385913e) (w 0x312c1c280b3115e 0x14415f8217117a 0x4be00f812f006a 0x7f60fe86af05e1)) (q (w 0x1e9a10bc9ef089d 0x34140124247806e 0x71e0e380248547 0x21ea15fc90d1a61) (w 0x282c23640438086 0x2aac53481ca85e3 0xfee50a85c6870b 0x11ba236c42d151d)))) (q (q (q (w 0x2a3c1a984cf0856 0x72a237c54512c2 0x34c2299ccc1122e 0xfec64945458ed2) (w 0x3dc69d43fb8b0a 0x171e0d280ae8b33 0x37436e82fb057d 0x185c26c842d140e)) (q (w 0x10e021888e857f 0x14e217dc9ff003d 0x8ac2cf43d987b2 0x17462688c048a73) (w 0x161447b8903148d 0x10dc23e84568bb7 0x40c5ff46338bf2 0x1bc41ef4643803e))) (q (q (w 0x1ea431488a087bf 0x1614232860a8c53 0x14d42ee8a8e88cb 0x59229ac7610e26) (w 0x335c00f42e785ce 0x199606b8a408c8f 0x105c2068b051b6d 0xefc03284288cd7)) (q (w 0x26a33dc38f072a 0x26e05e80b9043e 0x87e00980110d55 0xca42c285351ad5) (w 0xd361a687908a6b 0x1a762688619120d 0x2a22350c0111b6d 0xc8c62245a98b52))))) (q (q (q (q (w 0x105e20b821e8d47 0x1ae2355c26b061d 0x16e410146af8d1a 0x1ae601183328d6b) (w 0x1aee6c3890f173d 0x1afe00f85fb12e5 0x2202372c9730f49 0x18ec312863b102a)) (q (w 0x223444186b51112 0x1be631d86248d6b 0x245a3a1ca210d69 0x10ec335477f897e) (w 0xcfc550869b0732 0x1d6c200868e8f03 0x168c2c28a851232 0x1fc2347c6170a52))) (q (q (w 0x1a3a3a7c6110e9e 0x2dbc3a7868f8c5a 0x1d9418b890d0e0a 0x2a145208a450aaa) (w 0x80c30b8585057e 0x141438e431781ba 0x133c6e783531716 0x2ebc1da45059b0e)) (q (w 0x2e2c2e085bf1132 0x25945d986f11af6 0x1dc447b89030e3e 0x2284282876d0ede) (w 0x168c30b85850236 0x22cc42e88b50c22 0x80c2b48743062e 0x185c34743178d7e)))) (q (q (q (w 0x22645d783de876b 0x30245c58b730b82 0x1dc4481871f12ca 0x7c1da876d0ede) (w 0x225c42a888f0d66 0x185c44a87431122 0x302435c45058b0a 0x23dc4818bb30efa)) (q (w 0x15143b6840107f2 0x22442c285051a62 0x215444a8897163e 0x30e41018743062e) (w 0x10b4091811c862f 0x2dfc3f741238c2e 0x18442f58d8709c2 0x80c3a188b1117e))) (q (q (w 0x2dc17345458ad2 0x1fbc3c5899506ca 0x33745b7835b0f9e 0x1db43b989030e0a) (w 0x184400f85e90a8a 0x22fc09188a30d66 0x1d0c18b88b11126 0x30e42b482031a0a)) (q (w 0xb9e6a687ac816f 0xed218bcc390835 0xd9600187af0f62 0xc5c45383b51149) (w 0x1d6c486800306ca 0x185c10185850c46 0x13645db811a862f 0x188c3ad890d062e))))))) (q (q (q (q (q (q (w 0xb9c10186170b0a 0x2eca173c0b71a0a 0xfcc47b83990646 0x185c6c38ca90eda) (w 0x75c56e43178b0a 0x15a465c81f304a6 0x32740fa436580fe 0x23e43878253134a)) (q (w 0x1fc1b281b30efa 0x22c43d585a30b0a 0xc5a1b2c5691166 0x1e9c03f850509b2) (w 0xb9c44a8b1f1126 0x80c61c80b706ca 0x2de2b487431a0a 0x15b2173c42d0889))) (q (q (w 0xc5e309860f0bee 0x7321b2c3531629 0xb9400f41cd8442 0xd161a2845685cb) (w 0xcde2c2858b066d 0xed61da890f1ad5 0x11162ee8c751625 0x19f2282c5d9182d)) (q (w 0x7a2a2c4c308f6 0x5fc584456d94aa 0x1624656853682ff 0xd1c0ba8ac68b13) (w 0x237c0458bbb0dda 0x3061ac80c082eb 0x7a081c103003d 0x3d400f43478c9e)))) (q (q (q (w 0x9f613e801e81eb 0x17066c3890f19b9 0x184637387671431 0x5aa327c5611065) (w 0x7a33ec6110cf2 0xa7400f41bd837a 0xa86150801e853b 0x7a14fc29f003d)) (q (w 0xb8c00f42df85be 0x3f607e801e85c7 0x7a14dc29b003d 0xa14083468f91d6) (w 0x3fe07f801e820f 0x7a086c2850219 0x3a400f40ed81da 0x3c6078801e81d3))) (q (q (w 0x7a07cc0f9003d 0x17ec00f4105820a 0x180e14286028bf7 0x7a300c601003d) (w 0x70c00f45ff8bfe 0x9e613c801e8387 0x7a174c28505d1 0x71400f427b84f6)) (q (w 0x73e0e7801e838b 0x7a0eac28503a9 0x2db400f46b39452 0x1afe59c801e8d73) (w 0x7a376cb31003d 0x2e0c00f474f968a 0x1e7e43c801e8f17 0x7a3d0ccc9003d))))) (q (q (q (q (w 0x43c00f47a39316 0x946128801e821f 0x7a3e0c85b003d 0xb2c00f47c5998a) (w 0x1f7e5bb801e8597 0x7a1cdc39b003d 0x245400f469f8d3e 0x1d7e3af801e8fc3)) (q (w 0x7a1bfc37f003d 0x31f400f41418282 0x1ffe628801e8fe7 0x23ca404c9a7003d) (w 0xa14085481b850a 0x206640c801e8217 0x7a40fcc4b003d 0x1ce400f482795a2))) (q (q (w 0x20a614289c68e73 0x7a1c4c389003d 0x1ac400f482f91fa 0x20c61428a128d63) (w 0x7a41ac285165d 0x5dc00f48379a36 0x20ee46d801e82ef 0x7a41ecd13003d)) (q (w 0xa1452941098212 0x21064ee801e907f 0x7a0e8c28503a1 0x24e400f4843956e) (w 0xeee1dd801e908b 0x7a002c2850009 0x145400f427784ee 0x1cc6398801e8a2b)))) (q (q (q (w 0x1c92088c111003d 0x2d6400f4285850a 0x211e596801e8e4b 0x7a1dec3bd003d) (w 0x36c00f470b8e16 0x1b5636a801e81b7 0x7a093c127003d 0x72400f445b88b6)) (q (w 0x33e067801e8393 0x7a09cc139003d 0x1b400f43ed87da 0x7e54e801e80db) (w 0x96e12d89df15d5 0x20da424c64b0049 0x1d744514837985a 0xabc2ca88ab106e))) (q (q (w 0x280c1ef4837804a 0x185c2c28d371812 0x1d24486874b1206 0x2bb2425c75112ca) (w 0x29ec19e82d101c2 0x212c455863d10be 0x229c303874b1756 0x212e2ca888f10b2)) (q (w 0x192c4d980210fa9 0x37a010c0250c7a 0x27f419e89df01ce 0x1c340eb854d0bba) (w 0x151c1758981055a 0x9416488a50b46 0x25142ca86050dde 0x1d2448689a50e96)))))) (q (q (q (q (q (w 0x37e44788370c0e 0x4dc19e80cb03c5 0xcf601280731af2 0x148627784e70a41) (w 0x1814377833d01bd 0x8206fc88f106e 0x228c06f88ab0ab6 0x20dc37780251096)) (q (w 0x90461b40218c0a 0x12ec261821e81bf 0xcf62ee854c8483 0x4fc07586f31049) (w 0x228401084910276 0x22ac37c88ae8977 0x17dc45188a50aca 0x18a4412863b1aba))) (q (q (w 0x228409084bb115a 0x19412588748977 0x159632789ac8497 0x92056c0ad0da1) (w 0x103420b45958e86 0x2be46cf8524881b 0x105e50d84810972 0x11e421b85fd0689)) (q (w 0x4442f78cca868b 0xe3c1cc804f1012 0xa646c444b9908a 0x41401c845d0533) (w 0xe64228875039e 0x113222ec9e50475 0xc72226cbb31572 0x19ac1c78285004e)))) (q (q (q (w 0xcfc3c08c010876 0x1eb2314caa10d36 0x14415887af0d76 0x20ca325c2d906e2) (w 0x234435d8035035a 0xdc416c864b118e 0xce4420893507ca 0x2bbc26780eb086e)) (q (w 0x23920d6c38b0902 0x210449a81ad179e 0x120407584370672 0xac43cb41ad8716) (w 0x3ac0d687d90c97 0x210449a838b0a8a 0x6b621b84810672 0x72c2838d430c95))) (q (q (w 0x1f621c5c37100a2 0x116c1c588750a0e 0x2abc2408437132a 0x350c5e787e08717) (w 0x26541b880510396 0x239222dc481086e 0x103222dc45b155e 0x15162408d49157e)) (q (w 0x192e5c5871b173d 0xb6415887af0f5a 0x15146a187e106a6 0xdc402885b90396) (w 0x120421b899507ca 0x192a335c45b0716 0x20ca325c8d106a6 0xdc4325803500ba))))) (q (q (q (q (w 0xb641f288c708b6 0x19ac43a838b0fc2 0x2abc2408437132a 0x3524211854480bb) (w 0x2654335887500ba 0x1765578481086e 0x17602e81ad0931 0x6b602e84bd0931)) (q (w 0x12dc21b878f043d 0x1e3a1c5c05d097a 0x159c1f8445b886e 0x3418e831b071e) (w 0xe2c211845b0022 0x17425b84bd035a 0x1fc1b2405d8902 0x1c4c411891b0c92))) (q (q (w 0x1d6c3b083f3134a 0x185c58f8d6b1232 0x1a020d6c89b0b0a 0x218c2ed8ba50046) (w 0x22aa1b2c5851206 0x46a093c825024e 0x9221c5c83311b2 0x2cc1c543f189da)) (q (w 0x126628a883288b7 0x1a6225bc1bd1b55 0x1a5c554842f09ce 0x2d1c3a68c1f0b5e) (w 0x1b1c38e87150d4e 0x1e7c36e86e3056a 0x14a430b8329089e 0x1a3c0768874856b)))) (q (q (q (w 0xa6c06582b50fb2 0x20cc4bc81bd11a2 0x126446388730aaa 0xb8c105881f03ae) (w 0x239413c845b110e 0x12660cc8d22856b 0x20c20f80930a3d 0x333c05585490eb2)) (q (w 0x10fc24282a7027e 0xa04443820103fe 0x6645c4409390ea 0x21d220fc4e101c2) (w 0x2fe437e4387870e 0x4dc03c879319f2 0xe1c20f87d91906 0x22ec27082a905d6))) (q (q (w 0x23941b8817d0126 0x20ca049c8750502 0x110c0af810d1a72 0x67c5c44387801e) (w 0x2de45c7441f89c2 0x15aa28fc2010f26 0x8943c980bf0b92 0xbac0f7841f0382)) (q (w 0x297441c88e50196 0x2604139827f0e2e 0xb240ef8a331a72 0xe1c3ec883312f2) (w 0x3c3e184851176 0x20ca049c3710126 0x24bc47243879af2 0x22ec1c387d9083f)))))))) (q (q (q (q (q (q (q (w 0x22b4049873b090a 0x28cc09f409388b6 0xbc04c43878fe6 0x15840e2854088b7) (w 0x176e29488b68a8b 0x21c2325c5090975 0x228c640866b8b0a 0x1a0645288150c1e)) (q (w 0x1b52347cd190bc1 0xe243d1827912f2 0x1bcc09b46998bf6 0x31da34dc2ab0502) (w 0x1c34183813d037e 0x97c14082a50de6 0x70429f413d83be 0x2d8445185270abe))) (q (q (w 0x4f415482eb199a 0x21a439985bf0b06 0x2d742d1869b03ae 0x79c1648717115e) (w 0x22ac32588a10806 0x2294671887d100a 0xa04379413d915a 0x1a0417f81370552)) (q (w 0x22ac671887d0242 0x4f609e88ad100a 0x1f2a0f3c7151591 0x33345ee88ab1b9a) (w 0x22bc5ae81d705d6 0x228445282ab0552 0x17ac5bf86990c96 0xa9645685f71146)))) (q (q (q (w 0x97c2ef413d827a 0x14d416487171146 0x22bc64081350c12 0x2014455813d0d02) (w 0x4841528ce310fa 0x2664451413d915a 0x100c457813d1a0a 0x338c402887d1156)) (q (w 0x192c45088a5054a 0x19ac1da413d915a 0x4f609e8824854b 0xaa2293c2f90d51) (w 0x356229fc27904ee 0xf8c35045df81ee 0x15844a483950782 0x17bc24a833f0bfa))) (q (q (w 0x250c2958a3f0872 0x14ac24943e3804a 0xf8c2fe84950682 0xe3c034831c8927) (w 0xdac0b1464b8732 0x1a42498559072a 0x1a6012833f092a 0x108c03483ad0991)) (q (w 0x124c2ac864b077e 0xf8c2ef86670682 0xcfc2fe852b092a 0x94461804480d3) (w 0x7140124045867e 0x10ec21c86a082c7 0x943ee86b08683 0xefe136802486d7))))) (q (q (q (q (w 0x117c43a87dd1865 0x21d43278db887c7 0xcfc2fe85070efe 0x22ec550840d091a) (w 0x41c1b54439808a 0x2428b436b80d2 0x11640c5843b06d6 0x123419f85fd08ae)) (q (w 0x22ec550840d00ba 0x1e4c0cb87f9008a 0x1edc21c87d90342 0x1414c418b80d2) (w 0x5bc05c826b1996 0x240388c250072 0x1034246833f0bfa 0xd5c05280451542))) (q (q (w 0x6843c988bb0316 0x10e43ec81970ff2 0x33f2002c0690f6e 0x26c03281650186) (w 0xd5c1d880a5000a 0x1fe43c9818b097a 0x10e43ec81970342 0x22ec2468aa1081a)) (q (w 0x1603487b7008a 0xe4201cc0ef19f9 0x2d0c0c983e90496 0xd02038c411014a) (w 0x90422b8533079e 0xcfc2fe803900e2 0x69c3c9804511c2 0x68c3ec819d0ff2)))) (q (q (q (w 0xe603487b7000a 0xaea038cdb31065 0x19410f851f02a2 0x1e4c022809f079e) (w 0x1f640ce87f9034e 0x1a43db80050346 0x59429883848137 0x10441b48070813f)) (q (w 0x238404f80650136 0x1fe40d38793008a 0x140d187d9033a 0x1c2032c0690f6e) (w 0x53c1f48173016a 0x2d0c55e819305c2 0x9042298411014a 0x69c3c9804500ca))) (q (q (w 0x68c3ec819d0ff2 0xe403487b7000a 0x64c1f480708073 0x9040528411017a) (w 0x68c3ec803908be 0x1fe40d38793008a 0x1a43db8005033a 0xbd431f830a80cb)) (q (w 0x96c05d8a6b02e2 0x90420880a500ca 0x1f6401c80ef08be 0x6740d187930ff2) (w 0x1140028509034e 0x15ba002c0690f6e 0x19d4099883b0522 0x2ec426d81170e12)))))) (q (q (q (q (q (w 0x3bc0408a2b115a 0x1a43db800b001e 0x23843c98055000a 0x2e25f88bb008a) (w 0x15bc1688291053d 0x159408b84db0be2 0x2e5438486750266 0x17f451588ad022e)) (q (w 0x1403487b7067e 0xe625f88bb008a 0xe4032c1010fb9 0x2e1cf80550016) (w 0x2b4005845f00c9 0x88c22d89ca8073 0x11645f382c7071a 0x17f4005845f0072))) (q (q (w 0xea41cf80ad067e 0x243ee400b8ff2 0x1dc4194039801e 0x1c4539887480e3) (w 0xb92005c00b0072 0x21d40bd806b03a2 0x272c29e8029079a 0x34fc5f3838d0682)) (q (w 0x117c19f85fd08b2 0x194022800b0482 0x114005824108be 0xbe459e88e48017) (w 0x26b416c8a7d05d6 0x158425c8629097a 0x1742068025115a 0x11419f85fd1542)))) (q (q (q (w 0xe600587d900d2 0x1f41b78429071d 0x19600780250db6 0x19443a804f0cf5) (w 0x1934258864f004e 0x17bc66584570992 0x2c022833f0bfa 0xcfc2fe85650072)) (q (w 0x70438b4039808a 0xf242b085410592 0x17f421d8457004a 0x1dc012404f867e) (w 0xe402787dd00cb 0x79453e8db48073 0x33a2027cb6305f2 0x45c26d81330ce2))) (q (q (w 0x94368804f0ff2 0x1403487b701aa 0x22b400587d900aa 0xe424688bb08f6) (w 0x20ca005c04511c2 0x1f7400580f10f42 0x9e46d2400b80ca 0x442007c00f0012)) (q (w 0x11645f3843b0706 0xcfc007880906fe 0xf044f0400f808a 0x20cc022833f0a8a) (w 0x2c19f864f0726 0xf244f0400f801e 0x3c41985610a8a 0x3e0058045067e))))) (q (q (q (q (w 0xe626c85a318d1 0x2a84206864f0731 0x11419f88bb091a 0xd9c1ca404f8016) (w 0x234401c88ad08f6 0x2c00288e1067e 0x11412088e5009e 0x133c36d406b8c9e)) (q (w 0x234401c8d87115a 0x1f6466e875b121a 0x11447088e500d6 0x3e027800f000a) (w 0x2fc035c26b0049 0x269454c846680e3 0x135c2d2835f11fe 0xf041b78db280fb))) (q (q (w 0x158402289e1073e 0x20453e89488103 0xcfc2fe82f91306 0x20cc00783e50016) (w 0x162c52183748017 0x136c21a876a8103 0x2414040409b822e 0x2392040c4db0a1e)) (q (w 0x238437e890d1b0e 0x1fe426d88d1008a 0xf94456804f0016 0x9ac1f1409f801e) (w 0x32fc52d87930fb2 0x1144708017013e 0x13c00587f909b6 0x158400783e5115a)))) (q (q (q (w 0x27e03487b7004a 0x26c26d81fb05e1 0x1e7446888d90102 0x238400587f9022e) (w 0x1a43db804f008a 0x1400783e5115a 0x13642dd4005813e 0x3e270861e8017)) (q (w 0xdda027ca711aa1 0x3542034c32507fa 0x2c4a04dc2350466 0x2a4589409f8076) (w 0x176465b8a2e8153 0x95c01240ad8b46 0x2e635a8820816b 0x1e9a061c4f50eb1))) (q (q (w 0xa6a077cd351062 0x6bc5c540f18386 0x5460e180248223 0x1a9419481e70dc5) (w 0x5c6080817482df 0xf4c2d684e907b5 0x151a0bac90d11fe 0x168c5a387210ee2)) (q (w 0x64e0e080248317 0x75c66641af845e 0xf0c552810683a3 0x15242f582790502) (w 0x329c25e802504e6 0x17421b82a7199e 0x2c843d441e788f2 0xbe43cc82eb03ce))))))) (q (q (q (q (q (q (w 0x1dc2bc41e78f72 0x1eaa03bcd150e5e 0x1e640f38223977e 0x1edc3dc82eb05f2) (w 0x1eac00c8b6883cf 0x183c55787af0f52 0xbac0f385f91472 0x1eb417c87990f72)) (q (w 0x1eac6e387b48033 0x18ec31c87af1246 0x181c3db41e78c0a 0x92e22181e70467) (w 0x1ed46cc86e50049 0x8cc2fc86390f5e 0x1dbc4d0871f0496 0x8ce3d687b916d2))) (q (q (w 0x32a401284030dc9 0x1eac3da84e10b0a 0x18ec31c8c810f5e 0x92e22186170bf2) (w 0x1dc0eb8b650aa1 0x23b43b780250e3e 0x11ec4ca87ab09c2 0x1ea421b87a500ba)) (q (w 0x1e6400c82eb0466 0x1ebc29487b905f2 0x15c401240778f5a 0x62c3b681d711ee) (w 0x1ed42b585470b0a 0xdc45df87ab0c7a 0x1edc3d7852900ee 0xbac18082330496)))) (q (q (q (w 0xbe43cc87ad0032 0x156c1ee40198f72 0x18f412e8597004a 0x1dc54087b480ef) (w 0x643d78aaf0f6e 0xbac17b82f30faa 0x88c3dc40778f72 0x34140f38c808317)) (q (w 0x1ee40c587b7102a 0x6403b80250886 0x6617c879905d6 0x277c117808f0eed) (w 0x27c43cb81c1033e 0x9742cb8bdd004a 0x5fa03bc4e10c2e 0x1e6400c87a70006))) (q (q (w 0x1e920c5c7b905f2 0xd843fe41e7986a 0x298c17380d301c6 0xdc465987a908c2) (w 0x1c14311858b03ce 0x1dcc4a28903139e 0x1ebc4c3876d0ede 0x1dc3da818b0f6e)) (q (w 0xbcc17b82eb09c2 0x185c17c87990faa 0x14bc00c87a70f72 0xa9c653407784ee) (w 0x24f42a083c70317 0x25a40e08561045e 0x166c0c541c18902 0x942b081c1127a))))) (q (q (q (q (w 0x12045ee879713be 0x1cbc20580248317 0x62c2678aef12ba 0x16e4028418b8902) (w 0x1b043db84f10316 0x336c3cb418b86e2 0x18bc3b6890310be 0x19442e641c18c2e)) (q (w 0x9742cb81c10b42 0x1f543dc82770c7a 0x1dc3d582eb05e6 0x25dc16986268383) (w 0x240c48688f10756 0x1d2427784e7128a 0x1ed43038b170e96 0x1e643d880030382))) (q (q (w 0x1e9c30b820b05f2 0x1dc3d5818b0f4a 0x1f543dc801904ee 0x70617582f705e6) (w 0x1ebc3da83f10f51 0x1edc2ab85f7156a 0x1eac0c587a50382 0xbdc175827700ee)) (q (w 0x1e643dc87d505e6 0x111a03bc01905f2 0x44c3d484ed06b2 0xca441880250f5e) (w 0x8ec39881088227 0x1ed4101885f0226 0x1e9c31d87af0c4a 0x336c3ff41098f5a)))) (q (q (q (w 0x1d2c481885f0f2e 0x1e9c2dc80510c0e 0x24342a387ae8227 0x1ed430b8a850eb6) (w 0x185c08487b70226 0x2fe43ad41098f5a 0x1e5a089c617150a 0x18e44f8819915d2)) (q (w 0x1eda0c5c7b509c2 0x1384089818b02fe 0x1dc3d681090f56 0x1e6430b80190f4e) (w 0xc17b82f90f72 0x25fc5ce401985d6 0x35ec34940778a1e 0x44e0d285128213))) (q (q (w 0x24b40c6418b8812 0x14144a3418d8322 0x7063b4862e8323 0x49a0f3c1410049) (w 0x181c3a589031ad6 0x22bc29f88a3027a 0x49c07e8b28824f 0x8ce0fb80248447)) (q (w 0x81607c82050049 0x59431e8c2d12d9 0x1fcc4218875004a 0x12143f98707090a) (w 0x17fc616829e8497 0x96e172829a84af 0x95c135c7ff1161 0x224445e80e904fa)))))) (q (q (q (q (q (w 0x92c3a087f31276 0x95e0938223040a 0xa661688b091179 0x1fca153c1bd0049) (w 0x1d0412b88bb0916 0x81609382050496 0x4fc125c0670049 0xaee2af802484af)) (q (w 0xa7a163c48b0f85 0x9aa164c5e70be2 0x1b4458426b8bfe 0x1d2c0128969051a) (w 0x21fc14c83050c0e 0x224416388bb1636 0x9ae13586b280db 0x9ac0d984cb14ad))) (q (q (w 0x13445881370196 0x2c6c43f881f04ee 0x1b444882c71176 0xa640938223040a) (w 0x81409382c71176 0x1b4242825680db 0x1f6a036c127040a 0x81644687951462)) (q (w 0x722111c0f504b5 0x2efc44f41c985c6 0x16dc2b187e905d6 0x9ae52c834c84b7) (w 0x9de3f3817f1119 0x23243e784990fdd 0x1f9c24c87c68533 0x73e0e78846858f)))) (q (q (q (w 0x1ac40e1895506a1 0x122403f8567133e 0x284444641398272 0xb864dc88c9113e) (w 0xb442ad8b09135e 0x3e40e180f1133e 0xb8207cc5090282 0xb6c56b41c39612)) (q (w 0x10bc192854d174a 0x203c3e788c9117e 0x25143ff8449089e 0x1d244d2874b1206) (w 0x13f41fb42e18c0e 0xb6c5a3858f0b5e 0x224c44a89fb174a 0xc170889f0f92))) (q (q (w 0x2e843a489a50242 0xb86303874b1206 0x18b401d8a3510cd 0x112422786171756) (w 0x223444088830dee 0x32c07482e112de 0x2e840e182d10536 0x1d244a28903121a)) (q (w 0x156c0eb86070e96 0x3e4136899f03de 0x940a081270272 0x223207cc06d0a12) (w 0x1ffc14c42c7858e 0xb4458382c704b6 0x1d4c4a287050386 0x71412dc6070e96))))) (q (q (q (q (w 0x4e413680f9037a 0x9409385090282 0x3d409b40f980da 0x6f412d40f981f2) (w 0x50409c826d0536 0xa6607487a10a12 0x96e14c82e304b5 0x14240a0813904da)) (q (w 0x1f9214cc0e90f42 0xb1e38386fb02fe 0x11ac2cf83cd02f5 0x93463f83f30b9e) (w 0xc140de81ed0412 0xa64172822302a6 0xb1c07487df0f42 0x50413681210006))) (q (q (w 0x9407c807300ce 0x5ee0368509024e 0x1d1a0bbc0f502ed 0x5600a86f71462) (w 0x96a0bdc5b702f5 0x5dc00a80e90f42 0x14240a0813904da 0x5603c807300ce)) (q (w 0x88a039c27710f5 0x540ac82e5096e 0x3e403c826d02f6 0x56093806d004a) (w 0x227c44d8b1f19f5 0x23240bf87ee80f3 0x1cc32a80790ffe 0x25a416f828d0956)))) (q (q (q (w 0x18fc090800304a6 0x1e628481410c0a 0x1d2c4a28c630385 0x3a628481410c0e) (w 0x1cc3fd8d9700ed 0x186c2c5858d04a2 0x189c31588e3040a 0x240c3828ba11612)) (q (w 0x18fc303874b0ea6 0x8ec11886050a12 0x714111830f05a2 0x484001807901d2) (w 0x1814284863f0282 0x49c0128015077a 0xed4441401580da 0x2214446888100ef))) (q (q (w 0x11bc61f889480f3 0xf12074c4030b0a 0x4fc3f9873b00ce 0x50407488bf0262) (w 0x3a624584030a12 0x3a444f846f1191 0x3a628481410916 0x22744728535118d)) (q (w 0x484001807901d2 0x541de85090282 0x59203cc12700da 0x1fcc033c73b00ce) (w 0x1e4470848b027e 0x1e628a8015024e 0x22740bb82b50ff1 0x50409c87311116))))))))) (q (q (q (q (q (q (q (q (w 0x2e945ea40e98a12 0x23445a389a9105a 0x269448687150eca 0x1b74371899d03ae) (w 0x32c09a86a503de 0xbac10581bd0536 0x4840018305160e 0x50444e82b50ff2)) (q (w 0x101408940f98a12 0x1a940658cd30f26 0x189c37f87610dc2 0xca407c82d10dbe) (w 0x14240a0889d0c2e 0x156c51981f681f3 0xe1a089c75f038a 0x1f6408988c701f2))) (q (q (w 0x1cc4472888b01d2 0x49c03c826d0272 0x1b42848141002a 0xc2413d898e802b) (w 0x88c417806d861e 0x5600a802480f3 0x143a074c7c50049 0x1cf207cc65309e6)) (q (w 0x140c0ca41138cc6 0xb9400a846308ba 0x1c62051c23b0146 0x23941688015034a) (w 0x4a2093c2e50fb2 0x49c3c980a307e6 0xb4417182f50c2e 0x239400a84d90a12)))) (q (q (q (w 0x33fc1dd88748147 0x11844ba406180c2 0x1db44a280610196 0x185c0e482eb0c62) (w 0x14241388b07060a 0x18fc00a84d908c6 0x28c472850904a2 0x28e26c8b1680c3)) (q (w 0x54231814115fd 0x17b414f4127804a 0x209c44d41298bca 0x224a09cc0b31126) (w 0x12cc40c41418166 0xa8c458417782e6 0x13640cc857682f7 0x1fe43ec88e5118e))) (q (q (w 0x191c2ff88bb11c2 0x65600a82790f46 0x540ca81e70271 0x1aac04c40e981d2) (w 0x5cc0178b6b0796 0x1ef416582010d3e 0x339a017c29b00f2 0x5944e1813b0c12)) (q (w 0xbc078883d12d2 0x191c13d80cf0bf6 0xa6c5b5817680f3 0x5745e2869e8133) (w 0x125c3048d410746 0x2640e7813b093e 0x191c067827b00f2 0xbc164863f0bf6))))) (q (q (q (q (w 0x9e4443407981d2 0x33e14d8099837a 0x146c3e08279105d 0x1e4067813b005e) (w 0x56c1d480aa805f 0x20c064851d0176 0x86c02681650f7a 0x1d3c15580290402)) (q (w 0x17fc5b58137110e 0x126c13c87a30bd2 0xbc03c829b0276 0x55a017c29b0132) (w 0x2c1c0b2896904fa 0x6f40788d3905ea 0x94017829b0252 0x118c0f384a0805f))) (q (q (w 0x1b2026c13b002a 0xa6c02686470c72 0x74c093404d805e 0xbc157802f009a) (w 0x2cc46c80d0805f 0x1b61c48024809b 0x9e40178c8f0475 0x227c145896e805f)) (q (w 0x3f415781eb1136 0xbc00a80b30736 0x20e12c802480f3 0x1e400a838b12e9) (w 0x1fe203cc725005e 0x6940cc879300c2 0x1f644ba88e50486 0x32c00a812f1176)))) (q (q (q (w 0x1e41a7802f01ea 0x2dc46e406186e2 0x5402680d1093e 0x941b8802f01fa) (w 0x127c0d6889e8133 0xfb444980610b72 0x9401780fd0132 0x181c30a889e8157)) (q (w 0x26444980ab12ea 0x3f401283ed00c2 0x31cc3c24061805e 0x12841cd89671462) (w 0x5403c889108c6 0x1844b7897501fa 0xbac5be4099805e 0x3f401b80988157))) (q (q (w 0x268c1a54099805e 0x162c5e589a5121a 0xb6c16a86dd09c6 0xd64124866b1482) (w 0x1f3443f8acb08c2 0x10b430b811d116a 0x237408d80248193 0x32c09080030192)) (q (w 0x18403c802f01ea 0xbd2064c0150132 0x1fb4067c0db0d7e 0x1b7447f88e709da) (w 0x32c32b88b908c2 0x1e404c842d005e 0x54064834f06b2 0x36e03c88bc81a3)))))) (q (q (q (q (q (w 0x136c3fd80cf11c5 0x118436e88ff11ce 0xbc06580d101b6 0xd3c00a8099085a) (w 0x195c47140cf8192 0x33c31c88b901a3 0x32c064834f06b2 0x5404c8079005e)) (q (w 0x33e05988e48193 0x195c1ac80b31115 0x26401780cb019e 0x186064801500c2) (w 0x32403080b31175 0x18600a80790132 0x13600a804d0049 0x3f402680611129))) (q (q (w 0x1fc2026c725005e 0x251437f84990b6e 0x3f444a80cb08c2 0x5401780f50fa2) (w 0x234c030804d1166 0x2c0c545401580c2 0x17dc1f987cf0652 0x29946ae83b90bd6)) (q (w 0x110c3e887c706b2 0x9cc18b402f88c6 0xbe24e802f1b9a 0x1f443ed86250f9d) (w 0x7ac5438164809b 0xd3c026849d15f6 0xbc1b881d3081e 0xbc20e87cc805f)))) (q (q (q (w 0x14ec2ab87ce805f 0x1f6c6e384d90fae 0x1074030c7d10f8e 0x313408e4079805e) (w 0x103c24f804d1312 0xbc03c8371069e 0x13624f813a805f 0x1f5c08e80610196)) (q (w 0x18e431d87cd0fb6 0xcd41734061805e 0x6ac4a289030d7a 0x4c41b0876d0802) (w 0x10b46e389d3154e 0x47407184d90c2e 0x100c026888280f3 0x18c40238180809b))) (q (q (w 0x1bf447f890d08d2 0x1ba4122804d14f2 0x34c07180791196 0x185c26c811d0196) (w 0x11e21681210006 0x1aa2026c49f1311 0x136c5ae811b170e 0x1344468745099e)) (q (w 0x5402388d311ba 0x11e030842d08c6 0x29b45d48cab02c1 0x1bf43b9862719de) (w 0x23fc4fb890313d6 0x13644f6853b0dd6 0x233c46a83590c2e 0xc023834f11c6))))) (q (q (q (q (w 0x18e421680150242 0x149c3f64047805e 0x92408d84cf09da 0x18e445c88b51166) (w 0x2dc012404d8c76 0x22f4026892510fe 0x110c017863b008e 0xb642168aca805f)) (q (w 0x54017804781c2 0x23242ed8594809b 0x234c31d8d5d0bee 0x54017804d117a) (w 0x22f46e888e2809b 0xbc00a804d008e 0x1cac2c7882c809b 0x239c2ab84d11192))) (q (q (w 0x484001834f11c6 0x23a43718715134a 0x26743b28cdd11a6 0xbc4fe86dd11fe) (w 0x136026842d002a 0x23241c08bbd1119 0x27643158ba50b0a 0x1d9466e88d3009a)) (q (w 0x27f436e899d134a 0x484001802f05b2 0x106a017c42d002a 0xbc09e834f0b72) (w 0x1cec0e5404d8c0a 0x122c02687c30dae 0xd3c302802f027a 0x18604188e2809b)))) (q (q (q (w 0xbc09e848b0105 0x18ec45e40798c0a 0x4fc36b80668133 0xbc09e80250916) (w 0x1e402683710c0a 0x1364b98024805f 0x592017c02f006d 0x125c07580fb1a3a)) (q (w 0x34ec0174037805e 0x28da01bc5b9006e 0x19e53a8437092e 0xdc0124079805e) (w 0x2de2cc802e806f 0x20a064c5690049 0x1f5a067c02f092e 0x370c05b87910b8e))) (q (q (w 0x13640178497002a 0xdc3028079027a 0x1e601784970106 0x1e40678aaf1171) (w 0x18401bc02f006e 0x1c1a030c02f092e 0x4fc4c2873b07de 0xdc0178497170e)) (q (w 0x14442cc8d9680f3 0x100c03c817d09b6 0xdc01786690132 0xb64315407980c2) (w 0x1e44b9888c816f 0xdc01785f9092e 0x204203cc0250e06 0xdec34e8a710af6))))))) (q (q (q (q (q (q (w 0x2d546b8832706b2 0x223420185850c92 0x34144b980991192 0x237409080030cd2) (w 0x17e424b803711a6 0x1c543658061005e 0x9403c89650e42 0xdc033813c806f)) (q (w 0x92017c02f0c0a 0x26dc012403783e6 0x19e4e8839480c3 0x2bb203cc2bd1791) (w 0x68c4f3409981ae 0x35e2c58c3e819f 0x9206dc0b30f4d 0x2d2c09b40e992f2))) (q (q (w 0x3a613c80e881e3 0x234a07ac1df0049 0x3ee47188c90c92 0x3f623e85f91a65) (w 0x1eca08dc63d1ba5 0x31c06241278ae6 0x31e2b98bd2818b 0xf9a094c3130665)) (q (w 0x8dc04d41398116 0x55e2d585a88137 0x5d2040c19d0101 0x162c2de415b86be) (w 0x58612f802482bb 0x920b9c2610049 0x6fc012417584c6 0x1fe03f802482ef)))) (q (q (q (w 0x92037c06f0049 0x7a4012406380c6 0x6060ed802482fb 0x920cac1dd0049) (w 0x7c4012419983ca 0x960fa80248357 0x58e2ff81630a85 0x21d20d6c3bf0049)) (q (w 0x1c1a0dec1650aae 0xefc23b84cf07ee 0x6f418f831d02ca 0x122403f8394837b) (w 0x72c158812e837f 0x27440df872f0387 0xc740b2831b0dee 0x19e03f8066837f))) (q (q (w 0x59456a85f90c19 0x71643a863910ea 0x136400a89b5194d 0xeb41d086d90e0e) (w 0x7263a08875074e 0x13841688b070fc9 0x1c1c4da8b09077e 0x21d43a081650db2)) (q (w 0x1c343768ca7054e 0xeb41d0831b0392 0x125403341c9874e 0x73e059870c80cf) (w 0x1c1c64382070e19 0x5920e9c3710e5a 0x2c8438341db877e 0xbe43f241dd85d6))))) (q (q (q (q (w 0x308438641dd83ba 0x76c31e830d03ba 0x1bdc0e987410922 0xc6c0b2831d00ce) (w 0x58e328816280cf 0xc0c36f82950d49 0x295c0e9c329128a 0x6fe0df81bd0dea)) (q (w 0x5403386fb039e 0x1a6034872a80cf 0x19e033802f10e9 0x363c65e41cf903a) (w 0x60402a8583074e 0x6ac119844d0d96 0x1a940d9828f0dc6 0xefc101832902de))) (q (q (w 0x19c39780dd0396 0x59456a81bd0dea 0x6f60e788750e5a 0x154416893106f9) (w 0x1bea0edc2330e2a 0x3f60b281bd01fa 0xc140dec18113bd 0x77e17c81dd855a)) (q (w 0x19c39780fd1941 0x79656a8d2481fb 0x1cbc0b282b10389 0x4ac37a41c580ce) (w 0x1bec06e81650aae 0xd64033872f038a 0x1c3439681cb0406 0x4ae0e7887501fa)))) (q (q (q (w 0x71631b8ad50c25 0x21d40b2812b06c5 0x4ac15781648397 0x79e09585b6839f) (w 0x72c30281c90539 0x72609582790c02 0x7241688bed0e0d 0x1bec0f387e5033a)) (q (w 0x19c39781cf0e82 0x58c3ff86f48393 0xc8418d81650386 0x72c09580670e5e) (w 0xbe408d40678392 0x70e68a806682c7 0x1bc05f41c9949e 0x2bca046c08d02e6))) (q (q (w 0x1eba0e7c7d91546 0xfe461341e7805e 0x71c1a18b0a83d3 0x92c0be81c283d7) (w 0xca422641c3949e 0x22b41ac81e083db 0x13e406141ef9116 0xa4013897a8187)) (q (w 0x12c05d40278bfa 0x8e40244029817e 0x168c2a3854d0a96 0xb4c16b890d134a) (w 0x293c6b0404b8ae6 0x4fc125806683e3 0x1e920f8c73703e2 0xae43d741f394de)))))) (q (q (q (q (q (w 0x304c3fb41f589da 0x1e620fbcb6912b6 0x12ba0fac2b103ea 0xbb43568c57030a) (w 0x240c47f83e105de 0x1d2c3a489a1162e 0x1fc4441860709da 0x6160fa81210006)) (q (w 0x24342a98b4903ed 0xd643038749134a 0x16e415c84ed0fce 0x37220c2c1850b46) (w 0x7d621b8c4f199e 0x8ca0a9c1530505 0x31bc62741f784de 0x280c17680488403))) (q (q (w 0x1db42a5854d0a8e 0x185c2d1871d0e6a 0xa24143843c840f 0x2434056873e8437) (w 0xfa402940ad934a 0x88e2fd804c80a7 0x2612100c4370401 0x11d4012423785d6)) (q (w 0x28ea11cc2ad0556 0x17f402a817d0332 0x2d4c63888b1026e 0x29f415681d701ea) (w 0x30427687ed05f2 0x160416e839d0d16 0x224445a885d06b2 0x56c4d288ff0166)))) (q (q (q (w 0x181c3a986cd0e92 0x1b0a0bec02f1176 0x2cc0be887f126e 0x6b20bec02f1176) (w 0x5f445941ad81ea 0x306a121c8bd02fb 0x8e401b424d80c6 0x8e607a8a2d006f)) (q (w 0xf5a0fbc06f03ed 0x18bc48d89511b02 0x94630b852915ae 0x2aec2c881b50a6d) (w 0x36ea12cc2d70b22 0xa9c3ea425b89b2 0x28b44e881ac84bf 0x2b040298aee835b))) (q (q (w 0x744f9821880a7 0x8660b4816b0292 0x4c008800d00cd 0xa0408383c2801b) (w 0x4e0fc800c8023 0x4a0f8c49103e1 0x4e23c8af70566 0x1b4183825f0d65)) (q (w 0xf2400641f9877e 0x120450d85230a4a 0x92c527812a84bf 0x88411382328497) (w 0x89e6e288848443 0x2282130cb4b1915 0xfd426f42438486 0x244050821e84c7))))) (q (q (q (q (w 0x2cfa050c029017a 0x25c117421f83ae 0x9b663a82ce812f 0x3f607e824b0749) (w 0x1c5a0f1c0e103c5 0x7aa139c161016a 0x1ac18241eb943e 0x9dc0de802484ef)) (q (w 0x1e5a0dec06b13ea 0x78c3e6427d83c6 0x1ac4fa82328507 0xa2612187aa850f) (w 0x1e943da846f0f59 0x23c0b980be8517 0xa3600a87ac82e7 0x59214ac2d31745))) (q (q (w 0x932031c06300de 0x5c400680670122 0x287c0e3823282cb 0x154512417180ca) (w 0x2614095424d84a6 0x94e03f85b48257 0xa664fd8cef018d 0x238c0e9861714da)) (q (w 0x1c143298afd1136 0x181c3a587531206 0x1c1a159c0030952 0xdea15ac0e701e6) (w 0xae02a824b0056 0x9ac5a5817309ed 0x13843fb8c7f07e6 0x54a0b9c8e3099e)))) (q (q (q (w 0x22c0df843f01ce 0x2fc053808f0412 0x2d2c03580a1017a 0x5cc28883f304d6) (w 0x1ed430387530e0a 0x238a050cafd1136 0x1ac05e40a795fa 0x9ac3fb8b4b014a)) (q (w 0x1f5c63f849907e6 0x1d4c3828afd0f6a 0x3405080a70c0e 0x18fc58040a18566) (w 0x142430284e10fce 0x31fc135850f111a 0x29e30387530e0a 0x59c0b582c10295))) (q (q (w 0x19dc03580bf010a 0x1e0c1f98b711696 0x62c63f88010932 0x2e1405387c7107e) (w 0x1d4c33c89450e0a 0x1e9430387550e96 0x21ec442888d1112 0x21615880030142)) (q (w 0x1c2050c2f904cd 0xfcc1358b4b0122 0x2bf43da807198fe 0x1e92048c2b1010a) (w 0x21404882b100e2 0x226c0f187d680e3 0x1f1a042c07115fa 0x214048c87b03c6)))))))) (q (q (q (q (q (q (w 0xad409b407180e2 0x135436980a90076 0x12a4006408591ba 0x2143fd80f9014a) (w 0x2d2c1378421017a 0xfcc20283f50f2a 0x251446e846318fe 0x1d4c38286530e96)) (q (w 0x1d4c382850f0c0e 0x1c444f87b90c0e 0x176414c40a58006 0xc2dc86a50892) (w 0x181c3a58903128a 0x131462040a789ba 0x92c3bd818f029a 0x29c06581371696))) (q (q (w 0x14245f980a90076 0x2e143a589450006 0x181c3a987050ca6 0x31fc20284dd099e) (w 0x77a053c54f09c2 0x29c3cc80a9877e 0x143c052807109c2 0x29e30387530e0a)) (q (w 0x2f627080a90fd1 0xbac13b816d026d 0x2d2c13780bf11da 0x14441f984050f0a) (w 0x1c1405387a7017a 0x181c3a48753121a 0x2961588071014a 0x223427080a90fcd)))) (q (q (q (w 0x181c3a987050a1e 0x1f6a052c071014a 0x33743dd40a783c6 0x185c0e98298817b) (w 0x1374303874b1206 0x194c00185b909a6 0x29c30387530e0a 0x1c142878071014a)) (q (w 0x1c615886070ea6 0x3e63e48d4f113d 0x29404880a500e2 0x4dc393808480e3) (w 0x1d2c4a284cf0056 0xad2042c7530d9a 0x24601581370142 0x27e065809f0569))) (q (q (w 0x214048c0910ff5 0x1d4c36684cf0006 0x27a042c7b90c0e 0x98c048409f91ba) (w 0x1d4c3668705010a 0x1ee4267850b0c0e 0x1e5404f80f0810b 0x1c14286840507ea)) (q (w 0x181c3a58753128a 0x3f2042c7b9010a 0x24613382a90502 0x3cc589803b037d) (w 0x4da01dc0cb01ce 0x133c285802b8056 0x296078826a813f 0x294073c3bf07ed))))) (q (q (q (q (w 0x155401d809f0a1a 0x1b343a5894508c6 0x181c3a9870514da 0xc1201dc071010a) (w 0x27e616801904e6 0xee03880850076 0xc04882f900e5 0x77a01dc03b0f4a)) (q (w 0x1ce3fd879500d6 0x98201dc2b10075 0x67c286878507e6 0x1f543f4816109c2) (w 0x8ca042c09105f2 0x2143d340a58326 0x181c3a9870500e2 0xee158803b113e))) (q (q (w 0x181c3a589030179 0x1e345a0836c810b 0x15c01f855105f2 0x10ac23b835306f6) (w 0x206c40784491626 0x1d2c4a2802b0196 0x1d4c3668749134a 0x20c425a402b8c0e)) (q (w 0x1814042802b094e 0x181c3a589450a12 0x142c27084dd099e 0x118c2aa8071014e) (w 0x2d042bf402b8076 0xbe405087830856 0x1f1c3f381a513fa 0x251426784e10056)))) (q (q (q (w 0xec05386070e96 0x8dc47a402b80e2 0x32c0168449021a 0x9f45a58137017e) (w 0x1d2c4a2815900d6 0x14341f98749121a 0xb630387530e0a 0x604104816107ed)) (q (w 0xbe45bf82ad04fe 0xec053802b005a 0x17cc20a402b80e2 0x129c3dd8b7f0142) (w 0xac090819d0346 0xec03885090c0a 0x632015c03b01f2 0x368c4bb402d829e))) (q (q (w 0x8f40fe403b95ae 0x3c22a8976807f 0x308c432400f89c2 0x3429680c480af) (w 0x80466783e50672 0x2e5c2fc8285020e 0x10dc319847d0632 0x17540c081b0801b)) (q (w 0x6cc2c181ab0b9a 0x168c0e04071905a 0x69c02f89d6810b 0x1eb2053c0350f22) (w 0xbe406f40c59aa6 0x9417581d081bf 0x3ce4fa806b037a 0x2d4407cc1611151)))))) (q (q (q (q (q (w 0x100c4e040fd83be 0x35a4512858511ee 0x232407d888d16ae 0xa8c1d788e30066) (w 0x3409683230106 0x10dc319847d0632 0x1bc0bc40fb8886 0xd12037caab0116)) (q (w 0xc2045c4f509f2 0x4456740318656 0x30c1008c4f0012 0x28340b087d48013) (w 0x41e04987f88023 0x8ca086c3e5118d 0xed4086414d80ca 0x1d943828a051116))) (q (q (w 0x21cc46c846319ba 0x13c4bb410d8346 0x26944b28c75062a 0x175c30c861b0b1a) (w 0x279c50086fd0e06 0x222c2018a050f7e 0x2392027c87311b2 0x2384468889d021a)) (q (w 0x21c2568c5c821b 0x102410a801d02d2 0x310c2f086790802 0x43430882650cfa) (w 0x238443988d905b2 0x1f6406a88bb0346 0xed4472410d8f6e 0x13c1b88005118e)))) (q (q (q (w 0x21cc46c846311a2 0x43426382d90346 0x238445d87b70fb2 0x58405a81a8809f) (w 0x138460c40b583be 0x2384472810d8c2e 0x234405a87f9033a 0x201c1478816829f)) (q (w 0x1edc0a7804e82a7 0x19740b5404f9176 0x19e41fe84050d1a 0x1d9c4f384d309ba) (w 0xb6466e8617015e 0x236444588e5029f 0x27440a6415990e6 0x5c0bb820b02b2))) (q (q (w 0x9fc0c081cb0412 0xbe45bf82ad0502 0x1fe20a6c3bf0142 0x22ec0d1814d083e) (w 0x13c3db87d901aa 0xb4c16b869082b3 0x2540bb822e82c3 0x604140871700ce)) (q (w 0x25613382ad0552 0x241c16885830156 0xefc270861717da 0x101405a87f9033a) (w 0x59e44588e50f26 0x1fe427080ab04ed 0x173a055c8e5016a 0xec2d084a917c2))))) (q (q (w 0x242c468862d182e 0xefc43988d9118e 0x160c5f682d705a6 0x274427086171212) (w 0x2e2417580948077 0x59c01d8045113a 0x2dbc37e890d077e 0x185c48485830156)) (q (w 0x23945f682d109c2 0xa4405a87f9033a 0x2d43fc819d17da 0x1edc027815911ca) (w 0x3b9176 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,548888),(2,1117018615965098104),(3,1769950938648330244),(4,337597497046464603213508837032293900943413),(5,314473343895676572980377714717),(6,75263749806794126671413301),(7,519972560441801815532257888515025644388383),(8,17181434013),(9,1153054010859249877),(10,1253428),(12,12819038232),(15,1878056575655510068),(16,1013427578130604118),(18,127555161342088),(19,70126147137343280271925381),(20,936845489248239751),(21,7933054824775393484853),(22,7010605012959840411792),(23,2039961),(24,12101446962307156615173),(25,11073994836),(26,16107044936),(27,15570616456),(28,4685981958111478079520),(29,9150593985084170108981),(31,4095654600562530680862),(32,3689691127350883926025),(33,9187505487084370067540),(34,132506520821961),(35,572004987136548893),(36,3911029531088892821543),(37,1022576860013951981192141578293),(38,136905573990601),(40,123703179214920),(41,972895730435154067),(43,900789752046420035),(46,123709488275657),(48,132504641388680),(49,131951194415241),(50,13490004101),(51,9798992004),(52,267917366304869875928554838273348683944487705041748034),(53,1450129),(54,1548340),(55,8117526746574544314501),(56,59155838706044514298656725910738772005),(57,86320118743056),(59,4056796391656378140153069695467586),(60,1720444884026368059),(62,15237519568273341603919),(63,13490135177),(64,4169401057656137048089),(65,16712081624),(66,38387896287284599861149758),(69,8449622218285445210325),(70,114360820310149),(72,968378384026640437),(73,74959046060272253382598687),(75,71334187369106840803901597),(76,544982288182779929),(77,14094924830806597050415),(79,83571407527960),(80,1302663),(81,572023679639806014),(82,1044961019443912840),(83,594254744318996231959079321625),(84,16174538909),(86,8377170021389559996151295428542514),(87,4685909895566684586013),(89,8120885333),(90,1302685),(91,208914457468957),(92,136904298790984),(94,14020237150530813992990),(96,15238334719805694337097),(97,9150598493086072537208),(98,564546601781260719374117445656),(99,277331515718263861816842534956),(100,16712016073),(102,15089733919008555704326),(103,4501442447133477412889),(104,72539681684447259737505812),(107,572019281995890765),(109,954846692007141400),(111,17181171869),(114,14647012049144898576388),(115,132499674964062),(116,1105972),(118,86321663205428),(119,954848893110493205),(120,10268868753),(121,4706016727398668808901124619542622),(122,1368199),(124,999896435733553309),(125,616560638417257483491450036277),(126,14899470493),(127,86321663090740),(129,117108525670452),(130,117107988668468),(131,74959230676351020440297525),(132,122115527793020603333984300),(133,954848893111279669),(134,4685981958111477628959),(135,8412688192242478899252),(136,38387896287281850947977286),(137,3023121),(140,8892375591354717569198),(141,16175079614),(142,4685981954812272091156),(143,14021110830164813267021),(145,38387564200849228427862041),(146,436896998315253785),(147,33853944789819433645621292),(148,262470492258846274375459053572),(149,104462598307893),(150,16711852233),(151,66527970263092),(152,4685981958111478136912),(156,66801010639403517983391877),(158,117658012811350),(160,1026937271394009175),(166,5030634316863778803568922744561684),(167,172881056634355380323889549351077944655876),(168,11074052148),(169,4169419077551936413728),(170,120407060545683),(171,38387564236884622717763642),(173,1860056472005304399),(174,812186592932053344499106627633),(176,1783483730649063470),(177,16175079583),(178,332151815938966568806694159245406914101393),(183,3800484189480675475476),(184,125907571703941),(186,16174686381),(187,11611185285),(189,1121519467013898336),(190,1008890437694128215),(191,4686017983609156681759),(192,1433767),(194,60452120723882431667167285),(195,703178656626871830444914221076),(197,1585329197751181329),(200,38387453493361539004235796),(201,15369347237),(202,11745419399),(204,11208532105),(213,127555161342116),(214,16174882951),(215,8707894630471481794700),(220,1315079681447600132),(221,1315106069726666756),(222,1044945627220517009),(225,15637618825),(226,136905372737752),(227,15369281669),(228,91269733884038),(229,80273342496888),(230,8560320682279919001733),(231,47192624274229454968162743225090834463),(233,1878056575655551029),(234,1026915284114505781),(236,161631296610310),(237,4739354847693342189129569081392198222720081988),(238,12752126109),(240,12617996332615759814681),(241,66526158168093),(242,16712081621),(243,16710942744),(244,12987016787981033013279),(245,8855468590206104436869),(246,32644797613784468392738836),(247,6937198167393267421107041014636569),(248,15101239449),(249,7379409281793667956759),(250,972895731307839678),(251,1085495064552153221),(252,140753864892468),(253,262474421489161483201370275844),(254,3910993502291873857566),(256,972895731307839622),(257,16711024712),(258,7379400270198984351841),(259,8437796866045212761223268288266271),(260,12483674284),(262,111234310058345647269781549),(263,1711563578248929325),(264,1657386792661942317),(265,1878070870380658733),(267,180875367579668),(268,25942869597529531806139987013556648433904695541776),(269,4169428086948872216596),(271,13208620918393862283337),(272,130307698565256),(273,136903694819380),(275,1657456617690325089),(278,15237582624166085582921),(281,127555161325704),(282,1720444884831576111),(284,15570903175),(285,12685000756),(287,124825649438156246720233486),(288,1080985420899664029),(289,123159664861280),(290,314468810091766587698415312928),(291,136903425425432),(292,4685981958111276752969),(293,84122438541365),(294,91270471360521),(295,131402243891334),(296,520010942184133841243005992726611813154860),(297,14430052505),(299,14496768135),(300,549494686453506093),(301,103367843513969610435272711),(302,16174760113),(303,9445800442560465469641),(306,3579051200252001648669),(307,1556615),(308,8892235962170593083528),(309,1080973871396167761),(310,487303126926414804873430434729844025737222),(315,12752224401),(316,1466420),(317,12550823988),(321,8264843973090645549109),(323,127556839047313),(324,123159664394264),(325,4868342870824242295097859718684696),(326,125351036878872),(329,108504818994115355989278773),(330,25501851701),(333,103365100077108),(334,1098981675118133300),(335,1098981675118002228),(336,1098976176620339252),(337,16711983320),(338,2576145826152975343767179863171138),(339,11611185204),(343,16175079476),(347,1544804498760589406),(348,572023680713678942),(349,16712016101),(351,38387564173822132971020313),(354,851227062374268948),(358,115465033918161135172050969),(366,572023678297514054),(370,12684861492),(372,851282595698409525),(376,3579091736498079531030),(381,140754200363060),(382,11745411231),(392,12987016787981838770249),(394,279808000370424893023302664236),(406,210015244501039),(411,812186592932053344499576414278),(414,1612349146651058214),(419,73751042703977494428295220),(426,11946786982),(429,1585329197751148561),(434,1032476148829575898319234105373),(444,2576140873485459673672115334627372),(462,15053020595190753755202),(471,1080981019094589574),(473,3984933620767869108244),(474,2576145826152975343767179863064642),(475,1535797298431516697),(477,117110606028852),(479,1974449),(490,7895909108658213396501),(492,33854018585800178959499308),(495,517249470738941896732370571442872218198062),(501,72241877984119475637133508),(504,4685981958110806876191),(509,4169419070954866450457),(521,16711950537),(523,77380403053824954267312248),(524,116556353552471),(526,2097309),(544,117661972242534),(546,59489849110446716093517368600440242182),(549,14295474228),(560,186922815889428),(562,34155881029267216717488157),(566,508962289069236297),(567,65289926868103960281653321),(605,117658012614742),(608,8302034751047589240989),(613,15385039467770273890324),(614,4501491996077509025817),(629,9150544411403207360632),(656,314468810017930061362114166815),(662,1868003),(666,572019281861713993),(668,130307430383805),(669,3800484194429417726025),(671,1876020),(672,1062977070777794724),(675,1720444884228038718),(682,876630),(683,16712081637),(686,122060287959199),(694,1098981675117879348),(702,14094852773211485651023),(704,12618144960200965808201),(708,111234309995293603084910637),(713,116556689252439),(718,131957301805228),(719,130307430383788),(729,7748194933777994114737284500135966),(731,1302580),(736,4685981958111276474397),(739,4685909895566684561425),(741,77380144848956865694286000),(744,1540284404982276118),(749,34155954888302754861064221),(752,382838957232390164),(753,123709488275615),(765,16712114228),(768,16443416628),(769,1117027413064843317),(773,4501491989479634149405),(776,237500216344596),(783,1720444882952609823),(784,16846110911),(790,14093884496543895789647),(800,1751936540138848260),(801,117108995498036),(802,1751958533056086060),(804,1603343596663906372),(806,123160135065756),(808,16175145189),(812,3547445),(813,3800421139085892173844),(816,3350797),(818,4501491989479633952793),(821,508963389520388169),(825,198092471764557110219083251720),(826,3547417),(827,3350811),(828,3547421),(830,3136216726102398369804),(835,3252519),(838,14352044320389790793794),(839,5645316222837716328484),(842,1842030525603495980),(843,14942340130748496445506),(849,9187451443338951163973),(850,1531279404348022804),(854,940872817421031300909836484654),(855,2150183033198864486649485104529412),(857,134153036398644),(859,3252549),(860,136901815468084),(861,4685981958111746572348),(865,14497161369),(868,115154243088435036375621705),(869,3481929),(870,3514697),(871,15385134048311459332122),(873,14610298737421724516418),(880,3449173),(888,1711434936193818669),(892,9187491928450087575653),(898,3514721),(901,136905372794932),(902,963850593599782998),(904,1878060425020088388),(905,3449189),(906,3481957),(907,1425580),(908,572010484828962848),(911,3449191),(913,3579091736499086163988),(916,14020097487810041593884),(917,487305287043602413890328299680920874065986),(923,118761551241363),(924,16375775284),(930,34155954870293305093668937),(934,108210962383546307593183300),(939,17181909221),(942,69827109462117),(958,1603340847884836900),(965,136347495333918),(973,202326246514768),(974,436899197472735254),(977,134153036267572),(1002,1564844),(1006,9150490364358582894712),(1018,71632581495862568285667336),(1023,544991085953884212),(1025,1026930674659663941),(1029,13208364209366677250121),(1030,17181155473),(1033,1540282755445891091),(1039,1359924),(1043,666599272888442932),(1044,8264825944947502260245),(1045,125352446664771),(1046,13134568225872584286281),(1050,8855121764102300934165),(1057,136904298913844),(1060,132506252288153),(1065,3984951630218374971412),(1067,17181409425),(1071,16175079581),(1077,1531270607113789465),(1078,12101573072442572177416),(1082,1116972980930379896),(1126,208912377225276),(1131,1085498367919530129),(1139,12618036868861838114889),(1142,210015244501054),(1143,9187491968584946090036),(1144,14021056782020677050441),(1147,3416421),(1149,12618009843414641926169),(1151,3383639),(1152,60450460408816211336028227),(1153,3416445),(1154,3121505),(1155,549498534677430352),(1157,4501460470880117825568),(1158,3383679),(1160,136352260620318),(1163,9003002018649833971859),(1166,851250155071660064),(1168,977365239832674376),(1169,977347095474798616),(1171,977347096280104984),(1172,140754200223945),(1173,3800484190580992712726),(1175,572010482547023901),(1176,9445818460804647592017),(1177,3137889),(1179,977365238222061640),(1186,3416405),(1187,3579091735399373209620),(1189,29319661241973535297241117),(1193,1860077914092871783),(1194,968384434159108228),(1195,104465417224349),(1197,210015244632126),(1198,999917878962102407),(1202,3481969),(1211,262470492037476332793191841836),(1225,2924885),(1228,572019281996062800),(1229,3579051200253008281620),(1230,3514709),(1234,3383655),(1237,14093884496544566468639),(1238,73753330478608783041462468),(1242,38387859362265207132291097),(1244,8120852540),(1245,136904768659609),(1250,572016532814282784),(1252,462801633311871894194208710472142482882564),(1255,3449175),(1256,16175145161),(1257,314473646385412919117069566022),(1258,3449161),(1261,29319919473868721944264712),(1263,12685000861),(1265,23690108988),(1267,549492486222348320),(1268,11990861078954968186946),(1269,1878068120527716429),(1272,4686022487209387999264),(1274,13490069641),(1275,3514711),(1276,69827109437534),(1277,25502408812),(1281,115465993148859566883962927),(1282,1585329197751541792),(1283,1531271707766464537),(1284,549492487161872416),(1285,188572754493472),(1286,17181311133),(1287,12987016787982039646225),(1288,1531279404348096585),(1291,12987079838375883300889),(1295,15638241481),(1297,6896299072636811322396275812499462),(1298,96768164659336),(1299,208915397189701),(1302,13490004103),(1310,12101573072442572193860),(1314,226506643775508),(1318,4169459609949052469280),(1320,34155881087822258210652228),(1327,874016801191287242531287539721),(1329,12618144956902162473030),(1331,1540281106178498585),(1334,1585336894332985417),(1337,117108659953811),(1338,136904768676053),(1339,279805582297442755326731616278),(1342,1859774),(1343,262473514794756239832910438404),(1345,14093884491595489370191),(1348,34156176199688194714189870),(1350,3579078225700204052500),(1352,9150233644883486449689),(1353,4685981960860659859504),(1354,549486988999696413),(1355,103367843513964111937658905),(1356,1612349146651058246),(1359,1531271707766267929),(1361,9150287705672744869909),(1363,14093884496544566927454),(1367,16711950549),(1368,16443228326),(1369,1535771458297954312),(1370,136905574064343),(1378,423386199433068564),(1380,1603338098971279396),(1381,572003887423651860),(1382,4685855845774556110873),(1385,32644723813290777401393160),(1386,16712081641),(1393,15101141145),(1398,66526158225428),(1399,122060287959187),(1400,136903627808863),(1412,8523817020),(1413,594281345004011761899538546821),(1417,102762605759835960454053894),(1419,69827109306430),(1420,123709958054101),(1425,117661972086867),(1426,8855401035659521876039),(1427,1409171),(1433,1585384727182581792),(1437,7822131125819338842196),(1443,1612349146651205670),(1445,10268844169),(1446,11946737727),(1447,77380144848956865694474416),(1448,14899601567),(1450,13208332683068834390054),(1453,4685864854623078293529),(1454,117658348167263),(1457,1360031),(1460,1720444882482872351),(1463,1585336894332592153),(1464,123314603042287727034376258),(1466,1585320401255530527),(1470,572010485298741280),(1471,1458335),(1475,12818825246),(1480,1585329197751574560),(1484,3137817),(1485,207266130042957),(1487,1711437684973281340),(1490,25501851677),(1491,8412399899736201928725),(1492,1720444883154165807),(1495,1612345298225864751),(1497,1603340847884836932),(1498,12618144958001673658393),(1503,572023679639601183),(1507,118207835963539),(1516,12987016787980630335513),(1517,549494686453735501),(1519,140749300031549),(1521,136904097587413),(1522,604183655912936430039030988932),(1526,572010483016794143),(1528,122408425186410819356295234),(1531,977398225181523992),(1533,1878063173799157833),(1540,25502253147),(1542,25502916716),(1544,1531270608053510169),(1547,4686022494356415168544),(1550,1531270608053313561),(1551,1603336999258398793),(1559,2891897),(1560,66526963810336),(1562,1585329197751713865),(1567,572019282331623504),(1570,9187451443338951557268),(1583,17181409439),(1584,118761685328007),(1586,15089778950056423038980),(1594,13208377720165357969481),(1597,1585320400517308441),(1600,1121515609998917656),(1602,1008928926910234782),(1603,4686017986908497043529),(1609,12544240880419002884121),(1615,77380439978843247753101464),(1617,75264524646612467344539800),(1618,11812462653),(1620,38387896287284599861264464),(1621,1720444882952626235),(1625,136904567349449),(1626,4685864854621132103700),(1644,1724939137335443526),(1646,208915732537373),(1647,1026882842816749635),(1652,12987016787982039588881),(1653,8264848494286016135264),(1655,208915396993069),(1657,9150485859658302169097),(1660,12986944728737324982289),(1671,1585320400987095071),(1674,1360019),(1679,118760745934983),(1680,4169401049959085899784),(1684,13134536697925339783204),(1685,1153058409375506585),(1686,14093884491596093464663),(1687,1878091761571389541),(1688,1720444884026662999),(1690,954848886466486293),(1691,13909417055807471452239),(1694,702645111599407137),(1701,12618144951404268347417),(1705,4685981958111746596937),(1706,102767402575407289396273172),(1711,5829873742162616893465),(1714,1878052727767580698),(1717,208915733028965),(1718,12101528030949210136644),(1727,314473646385412920765866827801),(1728,1612345298024652847),(1730,12544240880419607224340),(1731,1720444884228038750),(1734,954875284611965065),(1744,14093884491596093415511),(1747,117111478493320),(1750,846773497506177165),(1756,8560262142083443753095),(1758,15237506057473787895815),(1763,4685981958111478079561),(1767,1103503968993730758),(1768,136905372737689),(1769,17181843646)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2721262 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x188c2178325018d 0x25144818449089e 0x151c0c38aa6809f 0x178c3fc88d1032e) (w 0x1d9c3ad8679121a 0x238447286170c4e 0xec16c87b701aa 0xd7458940958fb2)) (q (w 0x2694370854b18ea 0x1d6c3b085a30157 0x2b2c66e88d10bba 0xb6447088d911ca) (w 0x22743ec80d5018f 0x25644587b7012a 0x2342045c08b1631 0x238458c84cf1b0e))) (q (q (w 0x231c6b5875b121a 0xec25f88e10116 0xc2045c8e5012a 0x12a018c32b042e) (w 0x240c22486230bba 0x185c337866d128a 0x152a025c6750c22 0x10c419281330082)) (q (w 0x113c0c481830bba 0x1b843178aa70892 0x1d6c3b089a5121a 0x44c05840418b46) (w 0x58404482550b86 0x4cc01880e50cbe 0x1e4c679819b080e 0x374445887311b2)))) (q (q (q (w 0x1f5404781ae8113 0x224047c06b04ee 0x188c16885830b16 0x12c02086f10c4e) (w 0x2d43fc88d10b46 0x239430b8535118e 0x222c04a815f11c2 0x1edc045889d01ba)) (q (w 0x1c7c22284488113 0x361c3b6876f128a 0x25627d855c8117 0x5c42a081cd0b39) (w 0x72c1a181c7143e 0x1204260895d15de 0x160c0cc80968163 0x1940f540978faa))) (q (q (w 0xcbc0da82508227 0x16144688bb30efa 0x56643988d9118e 0x287c089823900cd) (w 0x50c0a38bc702b2 0x24343898169039e 0x1d6c3b08679134a 0xb6466e81970ece)) (q (w 0x37447087d90216 0x23943db805d113a 0xec24080950ff2 0x14a410d80ac8217) (w 0x231c6b588d10eb6 0xbfc04b40ad8c2e 0x4ac3118d150602 0x1db403289030fba))))) (q (q (q (q (w 0x2a9c19d83991b72 0x234426780c30a32 0x105c0568a1f0162 0x238447286170216) (w 0x17444e80dd0902 0x1763db803b0112 0x10dc23c800908e1 0x2601d805d10be)) (q (w 0x8d404e85b1047d 0x190434681d705de 0x194433f81ab0c8a 0x7410a81bb064a) (w 0x178422788c70366 0x514004889d1926 0x5a40b581470292 0x1b840b187f9032e))) (q (q (w 0x1d6c3b08679121a 0x21cc46c86270ece 0x1edc06a888b077e 0x17442f87d905b2) (w 0x235a004c03b0c2e 0x8ac01480bb049e 0xc3417c87d50452 0xa631e842710ae)) (q (w 0x2d3a004c00911c9 0x2421189d104be 0xec02e863d077e 0xee075824a8013) (w 0x118c0908bf70401 0x4842318bf704ae 0x31a044c00900bb 0x222c044889d01c2)))) (q (q (q (w 0x94c00440898fb2 0x292044c089012f 0x17240fb409d943e 0xba43c98177011a) (w 0xc1418681a500ce 0x2241df80a1029a 0xa0417c87d901c2 0x24c3fc8b7f04fe)) (q (w 0x222c02e889d0012 0x41a046c8bb0012 0x22740048485012a 0x224046863d0026) (w 0x740a740139116 0x22633e85e1042a 0x4e00482530025 0x17405a81071139))) (q (q (w 0x2644580130012 0x29b2009c24b026d 0x2202ec62d1266 0x23c44bb4009812e) (w 0x2364a28903052a 0x170c0d981d70499 0x168c0b78b4710da 0x34f44d286cb12ca)) (q (w 0x1a944cd86dd0dc6 0x64204bc4030652 0x23140ce85a309c2 0x2e9c3d688bf0fde) (w 0x13840ce8190814b 0x2c616c80ce815b 0x1fa405880b50f91 0x21ec20186171afe)))))) (q (q (q (q (q (w 0x2ee3d388951136 0x30e69e82650fa1 0x26c3cd82110119 0x134c4d2890d12ca) (w 0x1bfc37e870309ba 0x100c5028191149a 0x32942f0408d8b46 0x2fc42c686830376)) (q (w 0x4c406b8c3f00d6 0x1f4c3dd8779012e 0xc404681a3034e 0x100c06185a3015a) (w 0x6cc3708d54818f 0x17842c187610576 0xb6461f8cdd0f5a 0x30c0638797012e))) (q (q (w 0x25e004840300ae 0x1b8400e8a7f10d5 0x19f41e884d30802 0x305c05887610bc2) (w 0x185c66e81a305b2 0x220c3e385a3076a 0x25c3d28851110a 0xb64044409788c6)) (q (w 0x235401a87d70346 0x3bc04b87b510de 0x226004847d0176 0x1fc421781570159) (w 0x240c05a84490c46 0x279c37f82d3128a 0x185c06e8403140a 0x67405a87f08163)))) (q (q (q (w 0x23c3bd40b18162 0x178416880b5014a 0x16345f886830376 0x35c61f85730b06) (w 0xc40d3866b0262 0x2c42d1808d015a 0x1e62018c40301ba 0x1ebc09884e1016a)) (q (w 0x2ec20180570062 0x2d43f3403188fa 0x220c06e85a3015a 0x11f405d80310f4a) (w 0xca416b804e8063 0x144c4cd89e70dfe 0x67405a87f6809f 0xb4c16b83788187))) (q (q (w 0x13845f680ad128e 0x13c1fe80b50fee 0x20d430b805d0186 0x1ed4467886f006a) (w 0x11f405d80890062 0x177405540318012 0x3374566875b0ec2 0x2262d180dd05b2)) (q (w 0x2a2448682ef0a8d 0x22c51184e70dba 0x45402c86728157 0x13bc055405986ba) (w 0x10414a80590116 0x185c33580b50fda 0x2243e6885d0096 0x22e61f80dd116a))))) (q (q (q (q (w 0x189c02080b50fd9 0x37402586170cd6 0x10645a80890f9a 0x1fb40cd808f0f11) (w 0x30fc2c1808b016a 0x2243e6866b1162 0x12e02082d1116a 0x113c22483731531)) (q (w 0x1db43b789450e3e 0x1e2413b82eb0a8e 0x104168804b080e 0x22cc45c80dd0b46) (w 0xc43d5887f1122 0xc6004848308fa 0x9b2020c1a304c9 0x1774217843100b2))) (q (q (w 0x269405a84490ff6 0x266c37f86fd128a 0x1f6c06e88dd140a 0x1ca025c4030082) (w 0x1f6c025819d034e 0x223444f84030082 0x1ee446988bd11c6 0x24241847d0062)) (q (w 0x106559844e8063 0xca422789930c91 0x1614578890680b3 0x234c45f84030c2e) (w 0x1f3a039c8cf112a 0x3ea045c7db1aa6 0x133c28081310482 0x100c151808b17c6)))) (q (q (q (w 0x90448b8164811f 0x1ac5f1850109fe 0x1fec6a987ee8157 0xa8c0ce81a3011e) (w 0x30e17c81f4811f 0x343268c8517c5 0x232408687ee801b 0xa8c04780c302a6)) (q (w 0x9ac35180a6811f 0xbac1338277075e 0x13845f68b7d05a2 0x142406187f7001a) (w 0x3604788e3086e 0x1fdc3eb80ab0f21 0x340ce81a3034e 0x227a006c5f9011e))) (q (q (w 0x34039408f8176 0x25a006c08f0546 0x219446788d30162 0x24018800d01ba) (w 0x374046804a80e7 0x68c05a808a8097 0x22c23787ee8117 0x100c66f804b033a)) (q (w 0x337405a87d68097 0x26745b787650fee 0x23140e986a50dfe 0x374039804b11c6) (w 0x2401882a3001a 0x1ed406287b8801b 0x24151800d0f5e 0xa8c440400d8062))))))) (q (q (q (q (q (q (w 0xc4231888d076a 0x24441888510a2 0x1a92006c00d1112 0x30fa025c8911052) (w 0x1ce2c28d6b0d92 0x22f4458808b8b46 0xa8c2fc8ab51166 0x23455a88b8811b)) (q (w 0x24018800d0bf2 0x224429a817a811b 0x14d444a408f917a 0x16204bc8d3117e) (w 0x29e44f88c901ba 0x1cc44980890f9d 0x29c2d18555083a 0x118c31d82a3012e))) (q (q (w 0xa8c3d64073811e 0x1cc3d787b90116 0x234004800d0062 0x1b4c072813280e7) (w 0x5a410c814900be 0x1fdc3eb82d9032e 0x21bc31d8095083a 0x20b460f81b711aa)) (q (w 0x1b2c38a874d1a52 0x1b8c33a8679134a 0xca422786e70dba 0x37415188c50a52) (w 0x1ed446788b91136 0x24006803100e6 0x2e443f4031811a 0x3600680090062)))) (q (q (q (w 0x36006802f0011 0xc624385f90099 0x225c44f83b51125 0x1d943828b6e80e7) (w 0x22fc5bf8d6b0fe2 0x1ca044c1e711a6 0x240c103407390aa 0x161412c87e3011b)) (q (w 0x29429482a51ad6 0x118c2aa861716fe 0x2ac41808024811f 0x25542a8806503ae) (w 0x133c6e78aef06a6 0x1fec4d2819d0766 0x14a42c28b7f148a 0x23c3dc88c901ba))) (q (q (w 0x24a42f5808900e6 0xdc4231804d1966 0xc601880c9090e 0x161412c808d0fd9) (w 0x185c5bf85291ad6 0x17ac45988bd1162 0x155402680311966 0x24a2018c48708c6)) (q (w 0x3400480310c76 0x360068371006a 0xd4c2678cd91b0d 0xc62d1847308e2) (w 0x36004802f0019 0x8cc2a081191b19 0x7fc0ba85970326 0x16bc1fe8126809b))))) (q (q (q (q (w 0x1fc2032c2d305ae 0x3745bf86a5076e 0x29d430688950bd6 0x220c46988bf0c72) (w 0xeca039cad503ce 0x1740278bed00ca 0x3740ce84e1015a 0x232444987ef0c2e)) (q (w 0x2df2027c7ad10c2 0x6742708bed17be 0x1d9450680bc80cb 0x1fa406e86a5133a) (w 0x64186406580ca 0x1b2c0ed401980ca 0x1a940b786e30366 0x1ee444f80dd0652))) (q (q (w 0x17ac5bf804f0032 0x80c31c8a750c1a 0x1cc56a85b9077e 0x66004800d0aae) (w 0x1b8c38a80711591 0x22cc448804b0652 0x18e453a84831162 0x16e41df80830406)) (q (w 0x342ab801915aa 0xdc410140198012 0x2400685b90032 0x254a004c009005e) (w 0x4ca006c9a5043e 0x663c98cf30342 0x26946de81d90a99 0x1b4c34383df0eb6)))) (q (q (q (w 0x277c07c83048097 0x3f43fc404f85f2 0x274a032c4cf09da 0x442038c35f09d2) (w 0x1ce30b835f09d2 0x2a4c3b7871f175d 0x185c26c8d310096 0x1cc29485850b46)) (q (w 0x13b415b8d4a8097 0x281c44e4073885a 0x189c006875a8113 0x222c006c5a30c2e) (w 0x13a046c009115a 0x13b43fc84cf0462 0xffc042408f8492 0x185c4bb81fd1512))) (q (q (w 0x2404788ac810b 0xb4c16b87d9010a 0x13a4276808d05b2 0x21cc445824909c6) (w 0x21600488ad11b2 0x1df45ed80230251 0x161429489990c92 0x23642218005118e)) (q (w 0x13a404483710c2e 0x243437087131b0e 0x24456875b0ec2 0x24340328d868047) (w 0x37421684490dba 0xb6400287d9113a 0x8c6b58627118e 0x234404286170f6e)))))) (q (q (q (q (q (w 0x23844728009115a 0x14608889c8047 0x25144818d6b118e 0x8c2198da10eda) (w 0x22b43db88d1010a 0x1647088e50012 0x22ea011c4cf01f9 0x1c6447240658236)) (q (w 0x255c3ec82d90346 0x141df82ad0302 0x2445687b705f2 0x19617c800500ca) (w 0x1fe43db819d1665 0x23fc37e800900ca 0x136c3db88d103de 0x2445680650ff2))) (q (q (w 0x2468788ac810b 0x1edc0ce86750e12 0x9a2044c0650ff2 0x8cc3c981d5044a) (w 0x364099805500b6 0x176448581fb002e 0x23ec533881308d2 0x1edc0ce811711b2)) (q (w 0xefc4e887f909b6 0x2403288ad11a2 0x2140228089118e 0x1edc0ce8a0b000a) (w 0x19445687f909b6 0x37456240178012 0x1edc08b8017113a 0x22b403287f909b6)))) (q (q (q (w 0x2a5c47240178012 0x35400c866d11fe 0x234442f80290fb2 0x22b403287f9022e) (w 0x5c45d87b70012 0x6600283bf1116 0x18d202dc42d0c15 0x15417581331732)) (q (w 0x167c29c8221060e 0x11424683eb0672 0x185c276805b113a 0x160c00488ad022e) (w 0x27442e985a1169e 0xefc31e80190846 0x217c3ec819701aa 0x1fe400b88bb000a))) (q (q (w 0x1647287b700ca 0x5e66e89051869 0x170c19b85a513d1 0x369c00240198b8a) (w 0x196490813e808b 0x347c03a873710e9 0x13ac09b4075827e 0x5c06f87d8810b)) (q (w 0x1424472863f09b2 0x22600488ad11c2 0x100c28689e30e89 0x1e4c5a58084811b) (w 0x136402385c7113a 0xefc4ab88e50fb2 0xab407a81810112 0x22b4445800505f2))))) (q (q (q (q (w 0x67c4ed40478012 0x1545a58793080a 0x24bc3ec80f7026e 0x14049889d09b6) (w 0x2445688d106b2 0x222c02387f911ca 0x32c08e88e4808f 0x22b4022889d026e)) (q (w 0x116002807f0012 0x6cc002868f00c9 0x23841df89d10466 0x11c1b8807f008a) (w 0x441844045800a 0x9c46d640118c7e 0x9c4016825c80cb 0xb617c82ad060a))) (q (q (w 0x1f6416885090021 0x1d203fc04505b2 0x19405f4075892a 0x1e4c03d842504e2) (w 0x1d444e8245033e 0x21cc472802d0ff2 0xb4400488ad11b2 0xb643ec807f008e)) (q (w 0x4a022c005008a 0x3592009c0f714e6 0x4fa023c4e50292 0xbac133403b8076) (w 0x22ec0f8889c80cb 0x1f6203ac005008a 0x92454a84cf009e 0x239446881810c2e)))) (q (q (q (w 0x24c3fc82f9055a 0x1d444588e1000a 0x22ea027c009115a 0x14027804515c6) (w 0x374c0498910809f 0x140f8863d113a 0x222c02780451176 0x22ec424800480eb)) (q (w 0x160278075008a 0x1f1a022c2d913cd 0x1f5c3e887db1b8e 0x1e246e38782809f) (w 0x1e1c3c8878d0f2a 0x1f2c00b887c80eb 0x223200bc8ab115e 0x2bc46988e3011a))) (q (q (w 0x2400b804f05b2 0x21f42018044802f 0x22bc30b88ab0f96 0x11426c8016808b) (w 0xa8c46440178012 0x1ea40d1804480f7 0x175c52f40458f96 0x100c0678a051a42)) (q (w 0x238c44682d906b2 0x5c3dc88d310ee 0x5e0048045009e 0x1e9403fcdc70f71) (w 0x5c0d18d3d0f6a 0x5e0048045009e 0x1f3445982d90019 0x22e443f88bd1142)))))))) (q (q (q (q (q (q (q (w 0x140178009002e 0x21c10a8296801b 0x19840a5800104ea 0x62c5c88b710cee) (w 0x138416c81a318f6 0x361c2a382c3095a 0x2434382816b02d2 0x1d6c3b286590cf2)) (q (w 0x22ac4578cdd0ece 0x68c45288a710b2 0x2416c813d0f52 0x6004813d07aa) (w 0x1ee200bc02f0f61 0xbc3d64045805e 0x21e26c85c0810b 0x2dc400e821518c9))) (q (q (w 0x19f42f084090802 0xb64070894b151a 0x226096889e803b 0x1c6443b88dd003a) (w 0x141b8803505b2 0x11200ec001001a 0x68c01a81e7010e 0xdc40028001003a)) (q (w 0xe43ed4001801a 0x243e587d70fa2 0x6cc162401d8002 0xa1c3e48d35060a) (w 0x1e5c064812d00d6 0x1eec3bc82f9005e 0xbc3cb819d034e 0x340028001003a)))) (q (q (q (w 0x22445ad88bc8003 0x22843e682d9025a 0x2400680010512 0x1d5c4514001800a) (w 0x18ec557888f0bb6 0x2445588a510fa 0x1194464400d800a 0x10c5ad888d085a)) (q (w 0x2431d8aaf0eae 0x76006800505b2 0xc24186821d0e2d 0x1fdc26782f916a2) (w 0x196c47f811711ce 0x226c2168a9f0dba 0x233c01a863b155e 0x1406a800d003a))) (q (q (w 0x4f43d4400d8002 0xe601787b4803b 0x91c2ed87570109 0xbc31d8aaf0f4a) (w 0x14006803903ce 0x104c002400d8002 0x1f3a006c001001a 0x104c3e3875700b2)) (q (w 0x1f24077863b0fa2 0x4002802f155e 0x1a000c00d0fae 0x1a146b684350036) (w 0x23fc06089d511ce 0x144401e86fd0e02 0x1e201835913b6 0x3625182a30085))))) (q (q (q (q (w 0x130c2288a7d1359 0xd240138b0a807b 0x1c32013c101038e 0x29cc01e802704ce) (w 0x1fac15182bb05f2 0x354c30b8d7f1146 0x1445285f90002 0x21f445784030012)) (q (w 0x24450812d0012 0x2840334027800a 0xcb4007403d94e6 0x1bf4481890d0de2) (w 0x20450b879d0dfe 0x136430b8117033a 0x23b414a81fc801f 0x240c48686f1065a))) (q (q (w 0x69c50786ff0dfa 0x100c00784d90c2e 0x1bc031813880b3 0x16403a406380d6) (w 0x1fc4539803d00c6 0x22cc4418403001e 0x400488651196 0x154012400f804e)) (q (w 0x22040eb81330576 0xe74025854d019a 0x17440ce81e90bba 0x4840f987e708d2) (w 0x47c12d871f1202 0x136430b876d1206 0x1dbc4e787730e0a 0x168c69887750cea)))) (q (q (q (w 0xf2012cdc7110a 0x9401eca7300c6 0x1c14674878300d6 0x13646e38d310ee6) (w 0x289c4f440258b46 0x185c6b685bf066e 0x13a427183590b46 0x1ccc362875b0492)) (q (w 0xf41168075080e 0x21fc12484ed0fda 0x3c012885d116a 0x110c00080050012) (w 0x3e002812d004e 0x245ae80fd0001 0x1c53b4025899e 0x1fec01e8074800f))) (q (q (w 0x24003819d034e 0x3c46980251202 0x3c4468001004e 0x3c45e8005025a) (w 0x3e26c88e2800f 0x45c16982d7007d 0xbc450489f1182e 0x3c46a88e30c2e)) (q (w 0x1fdc01e8790801f 0x2c94007819d034e 0x2445588cf0002 0xd2007c0071172) (w 0x1e003800f06e2 0xa2426c80450009 0x3e0038009003a 0x248c012c07f0f5d)))))) (q (q (q (q (q (w 0x742218005092e 0x9e00480070512 0xc8c622842b0e89 0xa8c042852914a2) (w 0x79c1ac802501ee 0xf601787a4804b 0x740008005004a 0x3c00480070512)) (q (w 0x3e002812d004e 0x1c00780390009 0x1e62003c005155e 0xa8c451400f805e) (w 0x2294447887d0cd6 0x2409084a3000a 0xa8c45f4025800e 0x9c6e3817a804f))) (q (q (w 0x21fc091887a805f 0x1ec013802f007f 0x2409084a3000a 0x220a013c025000e) (w 0x2fec38e402f812e 0xfc6e3880b1122 0xbe297802f0b46 0x12e44a846d1105)) (q (w 0x37441689931b09 0x484004800d085a 0x94013804b0b0a 0xbc4468005000e) (w 0x360038025004e 0xf40f38dc70089 0x240068289003a 0x8c0c8400d800a)))) (q (q (q (w 0xbe40de8787034e 0x22bc2d180ad0fd6 0x37445280010192 0x140048007111e) (w 0x9600680091142 0x9e44a82bf11a5 0x3cc3ea809d1125 0x1e1403589f5037a)) (q (w 0x2a9c3b9870519d2 0x227c017c61709b2 0x1e52013c0270192 0xd6c0648b87037a) (w 0x281c09289450dfe 0x40028027057e 0x9e012800d000e 0x1b7448680231b0d))) (q (q (w 0x22cc03987ed0892 0x22f421681211052 0x401280271122 0x35ac4e44023800e) (w 0x10041b089451206 0x38c09889d30eda 0x13640388d3101a6 0x10b430b85a3023a)) (q (w 0x91c00b81e7008a 0xc004801d000e 0x8c144800506e2 0x342006c00d0012) (w 0xd401c835901ba 0x244558005119e 0x3400388b91136 0x18ec20e8000800f))))) (q (q (q (q (w 0x1072000c007000a 0x79400040078c76 0x36004888f000a 0x7b402f89310081) (w 0x1f2c3c3832905b2 0x155c00380291146 0x20c1df83710946 0x4842dc86390406)) (q (w 0x3742218009114a 0x140008ad5001a 0x241b88c9e801b 0x431c8ad50242) (w 0x42dc8203000a 0x155c0214017800a 0x240418413091e 0x5e00b8001000a))) (q (q (w 0x14a4194805f15a5 0x1f443e7877906b2 0x17ac2e5858300b6 0x10742ab80290c1a) (w 0xefc0068ad50c2e 0x110c09080830946 0x16e410183710012 0x1fd2011c0050002)) (q (w 0x172c1ac852900be 0x234c46488030f2a 0x155c014860d0bd6 0xefc1b884a30046) (w 0x16e400482030106 0x140008ad50242 0x18e400b800d0886 0x327a006c001000a)))) (q (q (q (w 0x2b5428486391a56 0x91c00480050002 0x5e0028371001a 0x8e26884d70e55) (w 0x344dd812d0f49 0x5c002800115aa 0x5e0068005048e 0xa2424781c50001)) (q (w 0x5c0028009001a 0x946e887a6804b 0x400280170512 0x1a200bc009001a) (w 0x134426b89a50d96 0x284429d86dd0dc6 0xc0f3808506b2 0x2ea40934025885a))) (q (q (w 0x1dcc14a8cef0c46 0x1bac4fb890313d6 0x140228a630c2e 0x7421680010b72) (w 0x9e00b8009001a 0x14bc29d84d90049 0x140f38359004e 0x3400e80010b72)) (q (w 0x1d5a012c0170012 0x3401282890c6e 0x9e00080050012 0xaac0eb829316a9) (w 0xca4294860d0bd6 0x2b543d780270f5a 0x7400b842d1ba2 0x3401282890c6e))))))) (q (q (q (q (q (q (w 0x80c00080050012 0x600280010b72 0x83c08440058562 0x1abc35b8baf02ba) (w 0x6c36986970032 0x1242a6400986f6 0xac452400d8a96 0x223a00bc0011166)) (q (w 0x6600088910056 0x445e802b115d 0x1404f87b88037 0x23341bb40058002) (w 0x2a0c2be401d87fa 0xec09d402589d2 0x1ac1194027800a 0x3c43ca40299696))) (q (q (w 0x4c3fd8b5d19f2 0x140f8824301ee 0x239c01188c88077 0xa400e89b90ca2) (w 0xc3ed820505b2 0x1d2c48180050242 0x1b343a489a511fe 0x16e400086070ea6)) (q (w 0xec469888d06b2 0x90c2218033111a 0x7c430387530e0a 0x1f6a011c001000a) (w 0x7405b82d10022 0x1f451e80090b16 0x238c1ac83110806 0x8c11388d3111a)))) (q (q (q (w 0x2694366870512ca 0x1d4c3a888f71206 0x1814303874b0e92 0x90c22181210006) (w 0x26000800503e2 0x24008c495004d 0x233a004c8af000a 0x1f44009818501ce)) (q (w 0x181c3a5890319ba 0x7626c8001000a 0x240c66e81dd0f8d 0x28c30382eb0e96) (w 0x136415c8035077e 0x44000801d190e 0x1400481f10486 0xbac03581dc803b))) (q (q (w 0x2d7467c8bbf0f0e 0x33743e580130fd6 0x1d2c3a989030e0a 0x24000887d0c0e) (w 0x4400e80050976 0x42c98009800a 0x2420c80008023 0x33740ee87c88027)) (q (w 0x181c175874b1206 0xd41df80090146 0x464384d90572 0x405980130022) (w 0x30417c8b3a803b 0x18f41df8689061a 0x8b42c0889b0d2e 0xb743a488ff02b6))))) (q (q (q (q (w 0x48400183590c0e 0x2cc44b80130022 0x4002801d0486 0x1b0c43d40118012) (w 0x2cc0048011126e 0x460008005003a 0xb4406f802d0c7d 0x78c58487eb0f96)) (q (w 0x484001860502fe 0x40028243115e 0x2444780010042 0x4fc00240098022) (w 0x92c02981c88023 0x14361801118c2 0x132c45840118012 0xdc51286510366))) (q (q (w 0x4dc0658ceb01ea 0x180c2fa4013877e 0x55402686210a5a 0x4d40e18281087e) (w 0x24400987d50496 0x21fc30281e30f9a 0x121424480190056 0x1d2c231800508fe)) (q (w 0x400480110c0e 0x244175895a8027 0x4c45c85a3121a 0x1d2423180170036) (w 0x11fc244802b0c0e 0x2400884850002 0x118c00c8283000a 0x11fc244802b090a)))) (q (q (q (w 0x400280090022 0x2c5d487288003 0x1d2c48187b10146 0x160008749121a) (w 0x190a004c433008d 0x136428740118002 0x1ab2009c7530e0a 0x2da400489ab05da)) (q (w 0x2d32004c9030c2e 0x4385401783ae 0x6e000829c8033 0xa7a00ec0010541) (w 0x414d40218002 0x9e00081028047 0x6e2014c0010209 0x42fd402b8002))) (q (q (w 0xce0008600805b 0x9ea01bc00104f1 0x4359403b8002 0x10600086b8807b) (w 0xbea021c0010475 0x43c540458002 0x12600087a2808f 0x15b2025c001021d)) (q (w 0x43ff404d8002 0x156000881e80a7 0x1ce202cc001104d 0x4157405b8002) (w 0x18e000884280bf 0x26d2034c0010775 0x4477406b8002 0x1c6000834680df)))))) (q (q (q (q (q (w 0x2a03ac001025d 0x4225400b8002 0x1f600080ec80f7 0x16da00fc001003d) (w 0x4172407f8002 0x20e00080fe8103 0x52042c00106c9 0x40a840158002)) (q (w 0x23600082a6810f 0x88a047c0010a7d 0x40fc40918002 0x25600080e88127) (w 0xa32036c00100d9 0x28b41cb40018002 0x20e0418066813b 0x3072010c0810041))) (q (q (w 0x1d244a289a5067a 0x1bc44540a18e96 0x524367406f8f4a 0x28e30e84e7085e) (w 0x1482052c0631139 0x361c5cd809905b6 0x1d2448686170a8e 0xb440d980408133)) (q (w 0x1a40268066814f 0x21c00e404d8066 0x8a00ec0330052 0x2b603380ab810e) (w 0x186516819500c1 0xdc04a806d0099 0x2c600a87a7015f 0xa603380290155)))) (q (q (q (w 0x19a055c0690159 0x2540468087164e 0x225c270806a815b 0x1ac03f87e880d7) (w 0x82035c0b1015e 0xa2010c033004e 0x2bc448402980d2 0x5404f406980d6)) (q (w 0x2dbc6b587ee80d7 0x1d2c3a989030e0a 0x1ac03a8607011e 0x1f603e8082813f) (w 0x20e04780530fdd 0x20c0ce84e11861 0x1a403f806b013e 0x14c3ae807480d7))) (q (q (w 0x23c034806b1162 0xcbc2c3871080d3 0xec030820880d7 0x20401080ab011a) (w 0x1a5201dc0270022 0x2342030c2db05aa 0x269448682d504a2 0x2fb42c887d90146)) (q (w 0x271403e86ff0dfa 0x2274011890b0a1e 0x2b40ce84e100da 0x21cc0238095015e) (w 0x185c00a87b711b2 0x1a404788bb118e 0x25403e805a8103 0x20e040805b805a))))) (q (q (q (q (w 0x1eb43d782a50f69 0x27e0478c810f62 0x62051c4870121 0x1fc3fb401995aa) (w 0x7c37f8b6f0157 0x2314057889b0652 0x5410187b51172 0x1da00fc08f0032)) (q (w 0x23c4288881110a 0x27c145824680ef 0x26a04fc08f002a 0x293403089a5121a) (w 0x2f640d180cf0dfa 0x134c2b9839d0f9e 0x30fc02e808b01ae 0x185c20185a30262))) (q (q (w 0x15c04f8097011e 0x20c05780770806 0x20400f80190146 0x11f40184057811e) (w 0x16c3e64031886e 0x14a4018889107f6 0x22c445987ab10fe 0x28c00a801f00ae)) (q (w 0x328a00fc08f0102 0x80c455837115aa 0xc600f8081002a 0xa94447812d10f9) (w 0x229c45188a510b2 0x2284018808b011e 0x20400f88a51146 0x23c45f401f811e)))) (q (q (q (w 0x4e00986068063 0x2f9202bc18105f9 0x14303405b8be6 0x1600a80030f6e) (w 0xa202ec37100e9 0x1f640d681a3123a 0xdc401a803b00ba 0x21c02d403b800a)) (q (w 0xcc00880270042 0x4c00f4011811e 0x4c0ce8d5e8027 0x7403380f516c6) (w 0x1940334013806e 0xdc0d1801d16fa 0x12c00880130fb2 0x118c002803b094a))) (q (q (w 0x23c00f801509b2 0x5406d87b6800b 0x4e0d187228023 0x321c01880531129) (w 0x2a8c009402180ea 0x4943fc80a90fb2 0x4401088e1113a 0x5400f84d9000a)) (q (w 0x10404687d4800b 0x1401b806d0552 0x16cc5da8212800b 0x3024655811f12ee) (w 0x1c1411e8575173e 0x27e448188ff121a 0x1d243a98d37162e 0x136441586070e96))))))))) (q (q (q (q (q (q (w 0x4e04785850c2e 0x22fc0968dc71101 0x1ec3cb4021811e 0xc3db87b10016) (w 0x2c3e74003802a 0x218446088c700f6 0x13343ec400b811e 0x2c2c2801300f6)) (q (w 0x1400f84d90006 0x27401440038c2e 0xb441a983f30192 0x44465489230f4a) (w 0x79c2c28dc70d76 0x185c22184d90002 0x13a005c08f0c0a 0x1614266807b025a))) (q (q (w 0x185c2dc84d90042 0x7c00180150016 0x34b40f34003800a 0x1d6c02c890d0f6e) (w 0x1e9c08e8d6b0196 0x2e04780150002 0x860478141118d 0x1f644e2880d1521)) (q (w 0x842c28013099a 0x185c2dc84d90c7e 0x7c00280030016 0x224c09188be8027) (w 0x3240174021811e 0x371c091803f0f92 0x185c0108585099a 0xc005801309b2)))) (q (q (q (w 0x122005c01f000a 0x225408e806d0196 0xc009802d0016 0x22ca001c01f000a) (w 0x3d45b187ed152e 0x118c144801d00ce 0x23fc01b8003003e 0x181c25287490096)) (q (w 0x118c45d807506e2 0x23c001801f02fa 0x45c5bf87ec800b 0x2e01b84630512) (w 0xc45c80190009 0xc458875d000b 0x5c2a34013811e 0x168c4d2890d168e))) (q (q (w 0xdc00288b11166 0x1df200bc08f0006 0x1d6c3878b9f014e 0x4c45d88b3002e) (w 0xc45880050b0a 0x2c4954005811e 0x1a445d88b30406 0x1444888b1003e)) (q (w 0x1fb2005c08f0006 0x2c459807300fe 0xc14480051122 0x2312001c01f08c6) (w 0x16047800300be 0x112005c63d0125 0x1eda009c63715aa 0x17c0014017802a))))) (q (q (q (q (w 0x2bc029889a803b 0x7e00e8005006a 0x22ac00f806311c1 0xf6200ec003003a) (w 0xb340f0861f065a 0x84a00fc01d09da 0x7e6a5801f0bba 0x942010c58f13f5)) (q (w 0x12013c5290426 0x9a00fc01d003e 0x269447f8581174a 0x240c0108749121a) (w 0x1400e86070e96 0x1d2c54b801e8043 0x181c3a4890d11fe 0x2c001401f803a))) (q (q (w 0x7c3f4400b8066 0x7400180b300a2 0x1fe45518cb4803f 0x58c008801f113a) (w 0x74005801510be 0x2e00180130006 0x1ec3eb8021119d 0x2384059889b006a)) (q (w 0x2c46a886f003a 0x24ac08b80aa8023 0x2bc44d80350072 0x740058011119e) (w 0x19fc0154005800a 0x18c463400b8c8a 0x16240054011811e 0x14a41768d810662)))) (q (q (q (w 0x151c324877d0b46 0x2434389896511a2 0x1d6c3b08763134a 0x11c05780a51ad6) (w 0x442c2855500c6 0x181a005c0050006 0x224c3e788bf0132 0x1443080010fde)) (q (w 0x8c03e875d011e 0x254056806d0aaa 0x6002807f015e 0x1be4452400b8016) (w 0x2c4518001115a 0x604780050006 0x99c01480570085 0x243f7800b85f2))) (q (q (w 0x1d2447f890d004a 0x2341aa40098e96 0xcc026801b01ea 0x243034011806e) (w 0x14430807b0f9e 0x42004c08f0002 0x1d2c4818b9f05a2 0x2600280090c0e)) (q (w 0x14a410680790019 0x269447b88970b46 0x280c3a58903173e 0x161430b875112ca) (w 0x181c3a4890d1126 0x405980050012 0x118c0048441011e 0x1cc3dd40098002)))))) (q (q (q (q (w 0x400287c90fa2 0x1db4697803c801b 0x185c35d8aa705a2 0x2446380050b0a) (w 0x2c3fc4011811e 0x4468801109da 0x5a005c0330012 0x14004800100e6)) (q (w 0x24005889d008e 0x242005c00911a2 0xc284806f124e 0x1fba004c00b0012) (w 0x1444988bf00e6 0xa008c08f0002 0x22009c00b155e 0x40f3800f07e2))) (q (q (w 0x21ea004c0050016 0xc1f880730826 0x4c0058001000a 0x1994006400f8012) (w 0x1fa42168007800e 0x185c00580010006 0x4c00480110b0a 0x2c8c003400d800a)) (q (w 0x1614006800f112a 0xc00980090022 0x185c005800108c6 0x1b462f4001800a) (w 0x400580030c76 0x2e4403586fe8003 0x1d9460680408007 0x1184429899d0366)))) (q (q (q (w 0xdc01680710196 0x227a002c585085a 0x282003c001015e 0xb5430388d3062a) (w 0x75c3ed8b7505b6 0x1f40018c2f15da 0x8c0ce80cb00aa 0x254056806d0ff6)) (q (w 0x1c464887700fe 0x400a87b911ca 0x14c03a4003811e 0x1c46488e50006) (w 0x212001c08f0002 0x234c5a3874b0b4e 0x75c16d89a50c0e 0x161402a8aed148a))) (q (q (w 0x1b405680230196 0x14c02840098002 0x8c03e87db0012 0x22f404a80ad00da) (w 0x237446480070006 0xe047800111ca 0x22bc00280010112 0x28c10188d31192)) (q (w 0x23c000800306e2 0xe00c8002800b 0x1c001866b11c5 0x1446488d3111a) (w 0x8f0002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h44 h46 h52 h58 h59 h62 h64 h75 h80 h81 h91 h96 h115 h123 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2721262 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3989,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1062 85),Z2025,(R u121 Z2982 121)⟩,⟨⟨Z188,Z4106,Z188,Z188⟩,(R u121 (R u91 Z1277 91) 121),Z2254,Z3491⟩,⟨Z503,(R u96 Z1641 96),Z2426,Z3760⟩,⟨Z730,Z1848,(R u101 (R u85 Z2746 85) 101),Z3905⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4022 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1106 85),Z2053,(R (R Z3155 u126 126) u127 127)⟩,⟨⟨Z333,Z4124,Z333,Z333⟩,(R Z1338 u92 92),Z2270,Z3570⟩,⟨Z565,(R u101 (R u65 Z1704 65) 101),(R Z2484 u80 80),Z3789⟩,⟨Z788,(R u101 Z1890 101),Z2806,Z3926⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4041,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1156 85),(R u121 Z2109 121),Z3317⟩,⟨⟨(R u1 Z408 1),Z4142,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1455 21),Z2370,Z3645⟩,⟨(R (R Z617 u80 80) u92 92),Z1753,Z2590,Z3835⟩,⟨Z922,(R u101 Z1934 101),(R (R Z2881 u52 52) u64 64),Z3944⟩⟩,⟨⟨⟨Z172,Z4087,Z172,Z172⟩,Z1220,Z2169,Z3380⟩,⟨⟨Z478,Z4162,Z478,Z478⟩,(R u96 Z1529 96),Z2392,Z3710⟩,⟨Z674,Z1785,Z2689,Z3876⟩,⟨(R (R Z985 u81 81) u115 115),Z1983,(R u57 Z2928 57),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3997,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2031,Z3095⟩,⟨⟨(R Z272 u5 5),Z4110,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u28 Z1290 28),Z2258,Z3505⟩,⟨Z507,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2435,Z3764⟩,⟨Z743,Z1859,Z2766,Z3909⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4026 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1110 85),Z2061,(R u62 (R (R Z3183 u46 46) u58 58) 62)⟩,⟨⟨(R Z349 u69 69),Z4128,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2276,Z3587⟩,⟨(R u28 Z571 28),Z1726,(R u57 Z2490 57),Z3817⟩,⟨(R Z798 u32 32),(R u101 Z1895 101),Z2814,Z3930⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4045,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1168 85),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3322⟩,⟨⟨(R Z455 u75 75),(R Z4147 u127 127),(R Z455 u75 75),(R Z455 u75 75)⟩,(R u85 Z1482 85),(R Z2379 u126 126),Z3654⟩,⟨Z622,Z1758,Z2613,Z3858⟩,⟨Z926,(R u101 Z1939 101),Z2902,Z3950⟩⟩,⟨⟨⟨Z176,Z4092,Z176,Z176⟩,Z1224,(R (R Z2193 u44 44) u59 59),Z3427⟩,⟨Z488,(R Z1551 u126 126),Z2399,Z3716⟩,⟨(R Z694 u46 46),Z1798,Z2693,Z3880⟩,⟨Z1025,(R u101 Z1995 101),(R u121 Z2933 121),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4005,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1080 21),Z2044,(R (R Z3102 u92 92) u123 123)⟩,⟨⟨Z288,Z4115,Z288,Z288⟩,(R u28 Z1300 28),Z2262,Z3521⟩,⟨Z513,Z1659,(R (R Z2460 u44 44) u64 64),Z3776⟩,⟨(R (R Z773 u75 75) u80 80),Z1866,(R u62 Z2771 62),Z3914⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4030 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,(R u57 Z2074 57),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z379,Z4133,Z379,Z379⟩,(R u28 Z1410 28),(R u101 Z2304 101),Z3609⟩,⟨(R u28 Z582 28),Z1732,Z2547,Z3825⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R Z1904 u69 69) 101),Z2826,Z3934⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4079,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1180,Z2154,Z3331⟩,⟨⟨Z466,(R Z4151 u115 115),Z466,Z466⟩,Z1500,Z2383,Z3663⟩,⟨Z648,Z1763,(R (R Z2618 u52 52) u59 59),Z3862⟩,⟨(R Z930 u81 81),(R u37 Z1960 37),Z2909,(R Z3954 u115 115)⟩⟩,⟨⟨⟨Z180,Z4096,Z180,Z180⟩,(R u96 Z1228 96),(R (R Z2219 u75 75) u123 123),Z3434⟩,⟨Z495,(R (R Z1574 u27 27) u32 32),Z2406,Z3722⟩,⟨Z717,Z1818,Z2700,Z3884⟩,⟨(R Z1037 u92 92),(R u101 Z2000 101),(R u121 Z2943 121),(R Z3974 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4015 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1086 21),Z2049,(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R Z296 u69 69),Z4119,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1334,Z2266,Z3560⟩,⟨Z521,(R u37 (R u1 Z1678 1) 37),Z2469,Z3783⟩,⟨Z781,Z1870,Z2795,Z3919⟩⟩,⟨⟨⟨Z87,Z4037,Z87,Z87⟩,(R u21 Z1140 21),(R u121 Z2096 121),(R u96 Z3308 96)⟩,⟨⟨(R Z401 u80 80),Z4137,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R u28 (R Z1420 u20 20) 28) u32 32),Z2359,Z3632⟩,⟨(R (R Z613 u75 75) u80 80),Z1749,(R (R Z2565 u52 52) u58 58),Z3829⟩,⟨(R Z904 u20 20),(R u37 Z1911 37),Z2859,(R Z3939 u127 127)⟩⟩,⟨⟨⟨Z150,Z4083,Z150,Z150⟩,Z1215,Z2165,Z3339⟩,⟨⟨Z473,Z4156,Z473,Z473⟩,(R u62 Z1519 62),Z2388,Z3680⟩,⟨Z657,Z1773,Z2685,Z3868⟩,⟨(R (R Z957 u20 20) u27 27),(R u37 Z1970 37),(R u57 Z2924 57),Z3958⟩⟩,⟨⟨⟨Z184,(R Z4102 u127 127),Z184,Z184⟩,(R u121 (R u91 Z1265 91) 121),Z2250,Z3458⟩,⟨Z499,(R u96 (R u91 Z1585 91) 96),Z2413,Z3752⟩,⟨(R Z721 u80 80),(R (R Z1842 u44 44) u52 52),(R u37 (R u21 Z2720 21) 37),Z3896⟩,⟨(R u21 Z1049 21),Z2019,(R u121 Z2975 121),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3990,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1066 85),Z2028,(R Z2998 u126 126)⟩,⟨⟨Z190,(R Z4107 u115 115),Z190,Z190⟩,(R u121 Z1280 121),Z2255,Z3495⟩,⟨Z504,(R u96 Z1647 96),(R Z2429 u127 127),Z3761⟩,⟨Z734,Z1852,Z2753,Z3906⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4023 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1107 85),Z2054,(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z334,Z4125,Z334,Z334⟩,(R Z1340 u92 92),Z2271,Z3582⟩,⟨Z566,Z1712,(R Z2486 u80 80),Z3791⟩,⟨Z790,(R u101 Z1891 101),Z2811,Z3927⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4042,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1157 85),Z2117,Z3318⟩,⟨⟨(R u65 Z437 65),Z4143,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1461 21),Z2373,Z3651⟩,⟨Z618,Z1754,Z2591,Z3837⟩,⟨Z923,(R u101 Z1936 101),(R (R Z2884 u52 52) u64 64),Z3947⟩⟩,⟨⟨⟨Z173,Z4088,Z173,Z173⟩,Z1221,Z2170,Z3397⟩,⟨⟨Z479,(R Z4164 u127 127),Z479,Z479⟩,(R u96 Z1537 96),Z2394,Z3712⟩,⟨Z677,Z1787,Z2690,Z3877⟩,⟨Z1016,(R u101 Z1985 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3999,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,Z2034,(R Z3099 u123 123)⟩,⟨⟨Z284,Z4111,Z284,Z284⟩,Z1293,Z2259,Z3506⟩,⟨Z508,(R u96 (R Z1656 u80 80) 96),Z2444,Z3773⟩,⟨Z749,Z1862,(R u62 Z2767 62),Z3910⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4027 u20 20) u115 115),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1111 85),Z2064,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R Z352 u69 69),Z4129,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R u37 Z2290 37),Z3598⟩,⟨(R u28 Z573 28),Z1727,Z2511,Z3820⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1896 101),Z2815,Z3931⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4046,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1169 85),(R (R Z2141 u44 44) u58 58),Z3325⟩,⟨⟨Z459,(R Z4148 u115 115),Z459,Z459⟩,(R u85 Z1487 85),(R Z2380 u126 126),Z3656⟩,⟨(R Z644 u5 5),Z1760,(R (R Z2615 u52 52) u59 59),Z3859⟩,⟨Z927,(R u101 Z1940 101),Z2906,Z3951⟩⟩,⟨⟨⟨Z177,Z4093,Z177,Z177⟩,(R u96 Z1225 96),(R (R Z2194 u44 44) u59 59),Z3430⟩,⟨Z489,Z1553,Z2400,Z3718⟩,⟨(R Z697 u46 46),Z1800,(R Z2694 u115 115),Z3881⟩,⟨Z1027,(R u101 Z1996 101),(R u121 Z2934 121),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4006,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1081 21),Z2045,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z289,Z4116,Z289,Z289⟩,(R u28 Z1302 28),Z2263,Z3524⟩,⟨Z516,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3778⟩,⟨(R Z774 u80 80),Z1867,Z2776,Z3915⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4031 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1130 21),(R u57 Z2076 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z385,(R Z4134 u115 115),Z385,Z385⟩,(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),(R u101 Z2311 101),Z3611⟩,⟨(R Z587 u44 44),Z1734,Z2548,Z3826⟩,⟨Z883,Z1905,Z2829,Z3935⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4080,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,Z2156,Z3333⟩,⟨⟨Z469,(R (R Z4153 u115 115) u127 127),Z469,Z469⟩,(R u62 Z1507 62),Z2385,Z3665⟩,⟨Z650,Z1765,(R (R Z2619 u52 52) u59 59),Z3863⟩,⟨(R Z932 u81 81),(R u37 Z1961 37),Z2910,Z3955⟩⟩,⟨⟨⟨Z181,Z4097,Z181,Z181⟩,Z1235,(R (R Z2220 u75 75) u123 123),Z3436⟩,⟨Z496,(R u96 (R u91 Z1580 91) 96),Z2408,Z3733⟩,⟨(R Z718 u80 80),Z1819,(R u37 (R u21 Z2710 21) 37),Z3885⟩,⟨(R Z1039 u92 92),Z2011,(R u121 Z2944 121),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4017 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),Z2050,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R Z298 u69 69),Z4120,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1335 u92 92),Z2267,Z3564⟩,⟨Z525,(R u101 (R u65 Z1692 65) 101),Z2473,Z3784⟩,⟨Z782,(R u37 Z1878 37),Z2798,Z3920⟩⟩,⟨⟨⟨Z88,Z4038,Z88,Z88⟩,(R u21 Z1142 21),(R u121 Z2100 121),(R u96 Z3309 96)⟩,⟨⟨(R Z403 u80 80),Z4138,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1447,Z2362,Z3635⟩,⟨(R (R (R Z614 u75 75) u80 80) u92 92),Z1750,(R (R Z2567 u52 52) u58 58),Z3830⟩,⟨(R Z906 u20 20),(R u37 Z1915 37),Z2862,Z3940⟩⟩,⟨⟨⟨Z152,Z4084,Z152,Z152⟩,(R u96 Z1216 96),Z2166,Z3341⟩,⟨⟨Z474,Z4157,Z474,Z474⟩,(R u62 Z1520 62),Z2389,Z3689⟩,⟨(R Z668 u69 69),Z1774,Z2686,Z3873⟩,⟨(R u91 Z967 91),(R u37 Z1971 37),(R u57 Z2925 57),(R Z3960 u127 127)⟩⟩,⟨⟨⟨Z185,Z4103,Z185,Z185⟩,(R u121 Z1268 121),Z2251,Z3467⟩,⟨Z500,(R u96 Z1587 96),Z2415,Z3756⟩,⟨(R Z723 u80 80),(R (R Z1843 u44 44) u52 52),(R u101 (R u85 Z2736 85) 101),Z3897⟩,⟨(R u21 Z1053 21),Z2020,(R u121 Z2976 121),(R Z3980 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3993,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1068 85),Z2029,Z3052⟩,⟨⟨Z247,Z4108,Z247,Z247⟩,Z1288,Z2256,Z3500⟩,⟨Z505,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R Z2432 u127 127),Z3762⟩,⟨Z736,Z1853,(R u62 Z2764 62),Z3907⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4024 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1108 85),Z2056,(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨Z335,(R Z4126 u115 115),Z335,Z335⟩,(R u91 Z1378 91),Z2274,Z3583⟩,⟨(R u28 Z568 28),Z1723,(R Z2487 u80 80),Z3810⟩,⟨Z792,(R u101 Z1892 101),Z2812,Z3928⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4043 u115 115),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1166 85),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3319⟩,⟨⟨(R u65 Z440 65),Z4144,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1475 85),(R Z2376 u126 126),Z3652⟩,⟨Z619,Z1755,Z2592,Z3840⟩,⟨Z924,(R u101 Z1937 101),(R (R Z2885 u52 52) u64 64),Z3948⟩⟩,⟨⟨⟨Z174,(R Z4089 u115 115),Z174,Z174⟩,(R u96 Z1222 96),Z2183,Z3412⟩,⟨⟨Z480,(R Z4166 u127 127),Z480,Z480⟩,(R u96 Z1538 96),Z2395,Z3713⟩,⟨Z683,Z1788,Z2691,Z3878⟩,⟨Z1018,(R u101 Z1987 101),(R u121 Z2931 121),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4001,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1077 21),Z2042,(R (R Z3100 u92 92) u123 123)⟩,⟨⟨Z285,(R Z4113 u127 127),Z285,Z285⟩,Z1294,Z2260,Z3517⟩,⟨Z510,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3774⟩,⟨(R (R Z771 u75 75) u80 80),Z1864,(R u62 Z2768 62),(R Z3911 u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4028 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1112 85),(R u57 Z2067 57),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z353,Z4130,Z353,Z353⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R u37 Z2291 37),Z3603⟩,⟨(R u28 Z577 28),Z1728,(R (R Z2537 u81 81) u115 115),Z3822⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1898 101),Z2823,Z3932⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4047,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1170 85),(R (R Z2142 u46 46) u58 58),Z3327⟩,⟨⟨Z462,(R Z4149 u115 115),Z462,Z462⟩,(R u85 Z1488 85),(R Z2381 u126 126),Z3658⟩,⟨Z645,Z1761,(R (R Z2616 u52 52) u59 59),Z3860⟩,⟨Z928,(R u101 Z1941 101),Z2907,Z3952⟩⟩,⟨⟨⟨Z178,Z4094,Z178,Z178⟩,(R u96 Z1226 96),(R (R Z2195 u44 44) u59 59),Z3432⟩,⟨Z491,Z1569,Z2401,Z3719⟩,⟨Z714,(R Z1814 u115 115),(R Z2696 u115 115),Z3882⟩,⟨Z1031,(R u101 Z1997 101),(R u121 Z2941 121),Z3972⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4009,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1082 21),Z2046,Z3105⟩,⟨⟨Z290,(R Z4117 u115 115),Z290,Z290⟩,Z1305,Z2264,Z3525⟩,⟨Z517,(R u37 (R u1 Z1672 1) 37),Z2464,Z3780⟩,⟨(R (R Z775 u75 75) u80 80),Z1868,Z2791,(R Z3917 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4033 u20 20) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1131 21),(R u57 Z2080 57),(R Z3237 u59 59)⟩,⟨⟨Z391,Z4135,Z391,Z391⟩,(R (R u28 (R (R Z1416 u20 20) u27 27) 28) u32 32),(R u101 Z2316 101),Z3613⟩,⟨Z606,Z1735,(R (R Z2562 u52 52) u58 58),Z3827⟩,⟨Z901,(R u37 Z1906 37),Z2830,Z3936⟩⟩,⟨⟨⟨Z141,Z4081,Z141,Z141⟩,Z1192,Z2162,Z3335⟩,⟨⟨Z471,Z4154,Z471,Z471⟩,(R u62 Z1510 62),Z2386,Z3668⟩,⟨Z651,Z1770,(R Z2620 u59 59),Z3864⟩,⟨(R Z934 u81 81),(R u37 Z1962 37),Z2911,Z3956⟩⟩,⟨⟨⟨Z182,Z4098,Z182,Z182⟩,(R u57 Z1245 57),(R (R Z2221 u75 75) u123 123),Z3439⟩,⟨Z497,(R u96 Z1582 96),Z2409,Z3735⟩,⟨(R Z719 u80 80),Z1822,(R u37 (R u21 Z2716 21) 37),Z3886⟩,⟨(R Z1040 u92 92),Z2016,(R (R u121 Z2945 121) u123 123),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4020 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1104 85),Z2051,(R u57 Z3117 57)⟩,⟨⟨Z319,Z4121,Z319,Z319⟩,(R Z1336 u92 92),Z2268,Z3566⟩,⟨Z530,(R u101 (R u65 Z1698 65) 101),Z2478,Z3786⟩,⟨Z784,(R u37 (R Z1888 u5 5) 37),(R Z2803 u126 126),(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4039,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1144 21),(R u121 Z2102 121),(R u96 Z3310 96)⟩,⟨⟨(R Z404 u80 80),(R Z4140 u127 127),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u21 Z1449 21),Z2366,Z3641⟩,⟨(R (R Z615 u75 75) u92 92),Z1751,Z2588,Z3831⟩,⟨Z920,(R u101 Z1932 101),Z2875,Z3941⟩⟩,⟨⟨⟨Z156,Z4085,Z156,Z156⟩,(R u96 Z1217 96),Z2167,Z3372⟩,⟨⟨Z475,(R Z4160 u127 127),Z475,Z475⟩,(R Z1521 u32 32),Z2390,Z3707⟩,⟨(R Z670 u69 69),Z1775,Z2687,Z3874⟩,⟨Z968,(R u37 Z1972 37),(R u57 Z2926 57),Z3961⟩⟩,⟨⟨⟨Z186,Z4104,Z186,Z186⟩,(R u121 Z1271 121),Z2252,Z3475⟩,⟨Z501,(R u91 Z1596 91),Z2417,Z3758⟩,⟨Z724,(R (R Z1844 u44 44) u52 52),(R u101 (R u85 Z2742 85) 101),(R Z3900 u20 20)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2022,(R u121 Z2980 121),(R Z3981 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3995,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1073 85),Z2030,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z270 u5 5),Z4109,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u28 Z1289 28),Z2257,Z3501⟩,⟨Z506,(R u96 (R Z1654 u92 92) 96),(R Z2434 u127 127),Z3763⟩,⟨Z740,Z1854,Z2765,Z3908⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4025 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1109 85),Z2057,(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z336,Z4127,Z336,Z336⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2275,Z3586⟩,⟨Z570,Z1724,Z2488,Z3816⟩,⟨Z795,(R u101 Z1894 101),Z2813,Z3929⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4044,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1167 85),(R (R Z2139 u44 44) u46 46),Z3321⟩,⟨⟨(R u65 Z441 65),Z4145,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1481 85),(R Z2378 u126 126),Z3653⟩,⟨Z621,Z1756,Z2593,Z3854⟩,⟨Z925,(R u101 Z1938 101),Z2900,Z3949⟩⟩,⟨⟨⟨Z175,(R Z4090 u115 115),Z175,Z175⟩,(R u96 Z1223 96),(R (R Z2191 u44 44) u59 59),Z3424⟩,⟨Z486,(R u96 Z1540 96),Z2398,Z3715⟩,⟨(R Z693 u46 46),Z1796,Z2692,Z3879⟩,⟨Z1021,(R u101 Z1988 101),(R u121 Z2932 121),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4003 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1078 21),Z2043,(R (R Z3101 u92 92) u123 123)⟩,⟨⟨Z287,Z4114,Z287,Z287⟩,(R u28 Z1299 28),Z2261,Z3519⟩,⟨Z511,(R u96 (R (R Z1658 u80 80) u92 92) 96),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3775⟩,⟨(R (R Z772 u75 75) u80 80),Z1865,(R u62 Z2770 62),Z3913⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4029 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1128,(R u57 Z2070 57),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z360,(R Z4132 u127 127),Z360,Z360⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R Z2299 u46 46),Z3608⟩,⟨(R u28 Z579 28),Z1729,Z2541,Z3823⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1901 101),Z2824,(R Z3933 u115 115)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4049 u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1171 85),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3328⟩,⟨⟨Z463,(R Z4150 u115 115),Z463,Z463⟩,Z1496,Z2382,Z3661⟩,⟨Z647,Z1762,(R Z2617 u52 52),Z3861⟩,⟨Z929,(R u37 Z1959 37),Z2908,Z3953⟩⟩,⟨⟨⟨Z179,Z4095,Z179,Z179⟩,Z1227,(R Z2217 u123 123),Z3433⟩,⟨Z492,Z1573,Z2402,Z3721⟩,⟨Z715,(R Z1817 u115 115),Z2699,Z3883⟩,⟨(R Z1036 u92 92),(R u101 Z1999 101),(R u121 Z2942 121),Z3973⟩⟩⟩,⟨⟨⟨⟨Z35,Z4011,Z35,Z35⟩,(R u21 Z1085 21),Z2048,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z293,Z4118,Z293,Z293⟩,(R Z1313 u58 58),Z2265,Z3536⟩,⟨Z519,(R u37 (R u1 Z1677 1) 37),Z2467,Z3782⟩,⟨Z778,Z1869,Z2792,Z3918⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4036,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1133 21),(R u121 Z2093 121),Z3307⟩,⟨⟨(R Z400 u80 80),Z4136,(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),Z2356,Z3620⟩,⟨(R (R (R Z612 u75 75) u80 80) u92 92),Z1737,(R (R Z2563 u52 52) u58 58),Z3828⟩,⟨Z903,(R u37 Z1908 37),(R (R Z2858 u115 115) u127 127),Z3937⟩⟩,⟨⟨⟨Z148,Z4082,Z148,Z148⟩,(R u96 Z1213 96),Z2164,Z3337⟩,⟨⟨Z472,Z4155,Z472,Z472⟩,(R u62 Z1518 62),Z2387,Z3670⟩,⟨Z656,Z1771,Z2684,Z3866⟩,⟨Z936,(R u37 Z1969 37),(R u57 Z2923 57),Z3957⟩⟩,⟨⟨⟨Z183,(R Z4101 u127 127),Z183,Z183⟩,(R Z1256 u27 27),(R (R Z2222 u75 75) u123 123),Z3449⟩,⟨Z498,(R u96 (R u91 Z1584 91) 96),Z2412,Z3737⟩,⟨(R Z720 u80 80),(R (R Z1839 u44 44) u52 52),(R u37 (R u21 Z2719 21) 37),Z3895⟩,⟨(R Z1041 u92 92),Z2017,(R u121 Z2974 121),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4021 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1105 85),Z2052,(R u57 Z3118 57)⟩,⟨⟨Z331,(R Z4123 u127 127),Z331,Z331⟩,(R Z1337 u92 92),Z2269,Z3569⟩,⟨(R Z533 u27 27),(R u101 (R u65 Z1703 65) 101),(R Z2483 u80 80),Z3787⟩,⟨Z786,(R u101 Z1889 101),(R Z2804 u126 126),Z3923⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4040,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1154,(R u121 Z2106 121),(R (R Z3311 u126 126) u127 127)⟩,⟨⟨(R Z405 u80 80),(R Z4141 u115 115),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u21 Z1452 21),Z2368,Z3644⟩,⟨(R (R (R Z616 u75 75) u80 80) u92 92),Z1752,Z2589,Z3833⟩,⟨Z921,(R u101 Z1933 101),(R (R Z2880 u52 52) u64 64),(R Z3943 u20 20)⟩⟩,⟨⟨⟨Z159,Z4086,Z159,Z159⟩,(R u96 Z1219 96),Z2168,Z3375⟩,⟨⟨Z477,(R Z4161 u127 127),Z477,Z477⟩,(R u96 Z1527 96),Z2391,Z3708⟩,⟨Z671,Z1782,Z2688,Z3875⟩,⟨(R u91 Z970 91),(R u37 Z1974 37),(R u57 Z2927 57),(R Z3963 u20 20)⟩⟩,⟨⟨⟨Z187,Z4105,Z187,Z187⟩,(R u121 (R u91 Z1274 91) 121),Z2253,Z3488⟩,⟨Z502,(R u96 Z1636 96),Z2421,Z3759⟩,⟨Z727,Z1846,(R u101 (R u85 Z2745 85) 101),Z3901⟩,⟨(R u85 Z1060 85),Z2023,(R u121 Z2981 121),Z3983⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
