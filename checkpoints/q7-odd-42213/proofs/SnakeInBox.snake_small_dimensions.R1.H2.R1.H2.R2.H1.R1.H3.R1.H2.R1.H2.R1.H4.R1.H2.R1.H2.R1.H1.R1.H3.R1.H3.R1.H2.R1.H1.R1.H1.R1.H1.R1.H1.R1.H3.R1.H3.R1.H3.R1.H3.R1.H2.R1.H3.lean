import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s2596662 : Store4 := (node (node (node (node (node (lf 57349) (lf 103915996946589) (lf 1859763) (lf 15034138710)) (node (lf 936845489248239752) (lf 1794255) (lf 3416479) (lf 936845489248239752)) (node (lf 221207) (lf 1108003719927611542) (lf 3408255) (lf 221207)) (node (lf 16040468655) (lf 15168209060) (lf 1925155) (lf 16040468655))) (node (node (lf 9463472261) (lf 680003) (lf 2056315) (lf 138553901154406)) (node (lf 117108257235091) (lf 7449731143) (lf 3522869) (lf 117108257235091)) (node (lf 12148056197) (lf 123709890978005) (lf 1278104) (lf 12148056197)) (node (lf 483379) (lf 843817) (lf 11275165736) (lf 483379))) (node (node (lf 11208351879) (lf 14295801989) (lf 141304224653501) (lf 11208351879)) (node (lf 188435) (lf 941365585509941392) (lf 3162443) (lf 188435)) (node (lf 101716168335525) (lf 9298167940976811278492) (lf 17046896766) (lf 101716168335525)) (node (lf 846776247694688404) (lf 8389501005) (lf 13422362691) (lf 846776247694688404))) (node (node (lf 92919001391241) (lf 7896134315035445444742) (lf 9408965512754617893054) (lf 92919001391241)) (node (lf 101165338640520) (lf 120960574963908) (lf 3359091) (lf 101165338640520)) (node (lf 1532079) (lf 1144037465621479630) (lf 11274616867) (lf 1532079)) (node (lf 12685107355) (lf 1076488969238724782) (lf 17047249022) (lf 12685107355)))) (node (node (node (lf 1204357) (lf 851282596235411612) (lf 16712130791) (lf 136353804124246)) (node (lf 10403094675) (lf 7315628109) (lf 3383707) (lf 10403094675)) (node (lf 811043) (lf 14967087323) (lf 1245328) (lf 811043)) (node (lf 16040583343) (lf 6913024039) (lf 16912449571) (lf 16040583343))) (node (node (lf 11074117765) (lf 1728707) (lf 8523833403) (lf 16912449643)) (node (lf 86321931657349) (lf 14027448463) (lf 3506487) (lf 86321931657349)) (node (lf 6912548903) (lf 121510733455517) (lf 12080840756) (lf 6912548903)) (node (lf 12550824083) (lf 991305) (lf 139649252048936) (lf 12550824083))) (node (node (lf 13356032135) (lf 56630687883271) (lf 1153060609606779068) (lf 13356032135)) (node (lf 5838659591) (lf 14430150867) (lf 3391829) (lf 5838659591)) (node (lf 101716168319113) (lf 8523604059) (lf 12080873524) (lf 101716168319113)) (node (lf 20804157462) (lf 15906480301) (lf 14362001475) (lf 20804157462))) (node (node (lf 7379454313395251101828) (lf 114912455614661) (lf 141304224751841) (lf 7379454313395251101828)) (node (lf 120409073885339) (lf 120960574849172) (lf 3375481) (lf 120409073885339)) (node (lf 7315234853) (lf 141302345474257) (lf 1335363) (lf 7315234853)) (node (lf 16845856923) (lf 1007667) (lf 126457259802696) (lf 16845856923)))) (node (node (node (lf 1335431) (lf 1135011022027194524) (lf 16577781975) (lf 1835115)) (node (lf 14161240211) (lf 14832738501) (lf 3227941) (lf 14161240211)) (node (lf 1859747) (lf 16846151899) (lf 1179715) (lf 1859747)) (node (lf 401453) (lf 1108016365720846534) (lf 98967321215016) (lf 401453))) (node (node (lf 13221798021) (lf 11953832472922519257092) (lf 17114816731) (lf 139654620758136)) (node (lf 117108257235077) (lf 16040845519) (lf 3375425) (lf 117108257235077)) (node (lf 96218610196615) (lf 123709890928797) (lf 14228324436) (lf 96218610196615)) (node (lf 1387141674136125460) (lf 893035) (lf 116560312827956) (lf 1387141674136125460))) (node (node (lf 92919001325703) (lf 113812943986823) (lf 1720444884832075870) (lf 92919001325703)) (node (lf 117657878806662) (lf 14430134419) (lf 3490135) (lf 117657878806662)) (node (lf 828755251310133384) (lf 8523604047) (lf 14228357204) (lf 828755251310133384)) (node (lf 101716973658265) (lf 8523735119) (lf 15435874371) (lf 101716973658265))) (node (node (lf 918828891648401540) (lf 110514207752328) (lf 141304157634784) (lf 918828891648401540)) (node (lf 981886983818403986) (lf 1540282755446358038) (lf 3539321) (lf 981886983818403986)) (node (lf 12684992677) (lf 140752589668560) (lf 14227767331) (lf 12684992677)) (node (lf 8389107771) (lf 2056439) (lf 139651399532616) (lf 8389107771)))) (node (node (node (lf 873787397950718084) (lf 21475328048) (lf 140754200477880) (lf 17047486590)) (node (lf 1243022085866012676) (lf 15906480269) (lf 3309867) (lf 1243022085866012676)) (node (lf 99517145063557) (lf 9224371956933029675162) (lf 1835152) (lf 99517145063557)) (node (lf 97318457409704) (lf 1108016365720617126) (lf 116559507521576) (lf 97318457409704))) (node (node (lf 9597689991) (lf 117111478853765) (lf 1711436586065690684) (lf 9597689991)) (node (lf 117110136348821) (lf 123709085556937) (lf 3547567) (lf 117110136348821)) (node (lf 783718705347707014) (lf 139103053717709) (lf 1245291) (lf 783718705347707014)) (node (lf 101716973625493) (lf 1958123) (lf 15772057652) (lf 101716973625493))) (node (node (lf 92918464454789) (lf 127008023109831) (lf 141304358887647) (lf 92918464454789)) (node (lf 828746454143238280) (lf 51132995510293) (lf 3228003) (lf 828746454143238280)) (node (lf 1417379) (lf 140202833862871) (lf 1925276) (lf 1417379)) (node (lf 101716906541208) (lf 140203773452495) (lf 16644595832) (lf 101716906541208))) (node (node (lf 792713258540826760) (lf 1695949) (lf 3252619) (lf 792713258540826760)) (node (lf 990878240020267148) (lf 135804653068439) (lf 3441021) (lf 990878240020267148)) (node (lf 15906218125) (lf 1892579) (lf 1835043) (lf 15906218125)) (node (lf 68723570810925) (lf 2056419) (lf 15772319828) (lf 68723570810925))))) (node (node (node (node (lf 155655) (lf 139100905971885) (lf 1728691) (lf 126458199326806)) (node (lf 1204243) (lf 1794243) (lf 3449251) (lf 1204243)) (node (lf 303139) (lf 1108007568553853078) (lf 3441023) (lf 303139)) (node (lf 12819226791) (lf 129757540286628) (lf 1925283) (lf 12819226791))) (node (node (lf 10000343173) (lf 811075) (lf 8523849851) (lf 139653412798566)) (node (lf 99516339626131) (lf 14027448519) (lf 3359031) (lf 99516339626131)) (node (lf 6641602578041397330052) (lf 139103322218715) (lf 1245219) (lf 6641602578041397330052)) (node (lf 417811) (lf 8121016393) (lf 15771959336) (lf 417811))) (node (node (lf 13355835527) (lf 7822338331541218279556) (lf 141304224522429) (lf 13355835527)) (node (lf 5838659603) (lf 1008921229322190992) (lf 3244363) (lf 5838659603)) (node (lf 101716705222823) (lf 1826911) (lf 1277987) (lf 101716705222823)) (node (lf 846777897163456660) (lf 8389500973) (lf 13423370312) (lf 846777897163456660))) (node (node (lf 110511187435657) (lf 8486430125394151096454) (lf 141304359002361) (lf 110511187435657)) (node (lf 101165338624136) (lf 120960574963860) (lf 3391859) (lf 101165338624136)) (node (lf 1053944579064430754) (lf 1144036915530088654) (lf 11275624488) (lf 1053944579064430754)) (node (lf 12819325107) (lf 1144045712696787118) (lf 116561655005256) (lf 12819325107)))) (node (node (node (lf 1335429) (lf 1135011022429913260) (lf 16712130775) (lf 138552827412566)) (node (lf 10403111059) (lf 14027432133) (lf 3178773) (lf 10403111059)) (node (lf 1351843) (lf 16846135515) (lf 1335440) (lf 1351843)) (node (lf 16040452239) (lf 6912794663) (lf 16912769148) (lf 16040452239))) (node (node (lf 13221601413) (lf 1859779) (lf 17114833147) (lf 16913358972)) (node (lf 99516339658901) (lf 14966972615) (lf 3522871) (lf 99516339658901)) (node (lf 6912598055) (lf 139103053766813) (lf 1245251) (lf 6912598055)) (node (lf 837768498751226002) (lf 991273) (lf 12080144436) (lf 837768498751226002))) (node (node (lf 7305658333200028598407) (lf 98531217785703672605851654) (lf 1139548160517701820) (lf 7305658333200028598407)) (node (lf 118207768879251) (lf 14698586323) (lf 3539285) (lf 118207768879251)) (node (lf 6789194545579406164104) (lf 69825364418639) (lf 1278019) (lf 6789194545579406164104)) (node (lf 170427658059798) (lf 1135037413930401964) (lf 14362894422) (lf 170427658059798))) (node (node (lf 86321394720901) (lf 110514274869385) (lf 141304291885304) (lf 86321394720901)) (node (lf 102265051635858) (lf 1761367) (lf 3408249) (lf 102265051635858)) (node (lf 11879686309) (lf 1153045214564942032) (lf 1597603) (lf 11879686309)) (node (lf 9224227824150620029082) (lf 811059) (lf 15772221512) (lf 9224227824150620029082)))) (node (node (node (lf 1597575) (lf 12819316910) (lf 2039929) (lf 1925344)) (node (lf 1220629) (lf 15906480325) (lf 3309861) (lf 1220629)) (node (lf 1351717) (lf 14967070875) (lf 1597584) (lf 1351717)) (node (lf 401449) (lf 1108016365720846502) (lf 11274838056) (lf 401449))) (node (node (lf 7231862348606289805445) (lf 117111747322053) (lf 9372081034554964132026) (lf 139654889193596)) (node (lf 117110136316053) (lf 16040714383) (lf 3408193) (lf 117110136316053)) (node (lf 127005338443943) (lf 139103322218701) (lf 14362542166) (lf 127005338443943)) (node (lf 1387137825643986964) (lf 876643) (lf 117659824472116) (lf 1387137825643986964))) (node (node (lf 110511187370119) (lf 127008023060679) (lf 210015244730478) (lf 110511187370119)) (node (lf 101715094462613) (lf 14698569875) (lf 3539287) (lf 101715094462613)) (node (lf 828759099802157192) (lf 123710025195735) (lf 14362574934) (lf 828759099802157192)) (node (lf 136901614280873) (lf 8523735087) (lf 15436636262) (lf 136901614280873))) (node (node (lf 918828892453707908) (lf 114362699792520) (lf 3162371) (lf 918828892453707908)) (node (lf 119859250946194) (lf 1540278906820018198) (lf 3375485) (lf 119859250946194)) (node (lf 11611185293) (lf 140752589652176) (lf 14228414548) (lf 11611185293)) (node (lf 4094074925) (lf 2023651) (lf 117661971955796) (lf 4094074925)))) (node (node (node (lf 1089541) (lf 1597507) (lf 140754200477880) (lf 15435915366)) (node (lf 1243039678052057092) (lf 8707854109071898083468) (lf 3326251) (lf 1243039678052057092)) (node (lf 12148088997) (lf 1810525) (lf 15436218470) (lf 12148088997)) (node (lf 97318457409680) (lf 9076870067985174806694) (lf 117659019165736) (lf 97318457409680))) (node (node (lf 10134560903) (lf 13490495621) (lf 1711436586065559612) (lf 10134560903)) (node (lf 117110136283269) (lf 114912724066449) (lf 3178821) (lf 117110136283269)) (node (lf 1035923583015338118) (lf 121510330736797) (lf 1925272) (lf 1035923583015338118)) (node (lf 846777897163571364) (lf 1925347) (lf 136351522422836) (lf 846777897163571364))) (node (node (lf 92919001325701) (lf 118211393151111) (lf 9445881521099734106334) (lf 92919001325701)) (node (lf 84122707067016) (lf 1531274456545771588) (lf 3342691) (lf 84122707067016)) (node (lf 1532077) (lf 140202833862863) (lf 16644276344) (lf 1532077)) (node (lf 136351858458792) (lf 140203773452463) (lf 16912449603) (lf 136351858458792))) (node (node (lf 936828446616682632) (lf 1679555) (lf 3293443) (lf 936828446616682632)) (node (lf 990895282651873428) (lf 1108007568553951430) (lf 3539325) (lf 990895282651873428)) (node (lf 1433647) (lf 15906414757) (lf 1835171) (lf 1433647)) (node (lf 103916399665309) (lf 2056403) (lf 136353669906516) (lf 103916399665309))))) (node (node (node (node (lf 9518817198302440767492) (lf 139100905971869) (lf 1126035161941164210) (lf 14362173526)) (node (lf 1543675923) (lf 1053962173398220994) (lf 3514795) (lf 1543675923)) (node (lf 319523) (lf 9076798001593970114710) (lf 3506559) (lf 319523)) (node (lf 11745419407) (lf 15839297700) (lf 16643981347) (lf 11745419407))) (node (node (lf 11074084997) (lf 1614019) (lf 8389615707) (lf 16643981419)) (node (lf 117108525670547) (lf 14966989007) (lf 3408183) (lf 117108525670547)) (node (lf 1368103) (lf 123709890977949) (lf 1335448) (lf 1368103)) (node (lf 12550840499) (lf 8121016361) (lf 136350717116456) (lf 12550840499))) (node (node (lf 11208417415) (lf 1630279) (lf 1153060609606910172) (lf 11208417415)) (node (lf 188423) (lf 1728595) (lf 3293515) (lf 188423)) (node (lf 101716168335497) (lf 69825364451415) (lf 1335452) (lf 101716168335497)) (node (lf 3422871575) (lf 16980484301) (lf 14227767363) (lf 3422871575))) (node (node (lf 110512261177481) (lf 8486466157489704943750) (lf 141304359002337) (lf 110512261177481)) (node (lf 1269787) (lf 117112082825364) (lf 3539315) (lf 1269787)) (node (lf 1417261) (lf 141302345490653) (lf 12080021539) (lf 1417261)) (node (lf 12819325083) (lf 7449976881) (lf 117661166649416) (lf 12819325083)))) (node (node (node (lf 1597573) (lf 1135011022429913244) (lf 17114783975) (lf 139652339056726)) (node (lf 14161207443) (lf 14832771277) (lf 3227925) (lf 14161207443)) (node (lf 1368227) (lf 14832853147) (lf 11275468840) (lf 1368227)) (node (lf 1450033) (lf 13208364209366475784230) (lf 17046683683) (lf 1450033))) (node (node (lf 11074183301) (lf 1613893) (lf 16980599003) (lf 17047576702)) (node (lf 117108525703317) (lf 16040714439) (lf 3359035) (lf 117108525703317)) (node (lf 6912532487) (lf 123709890928845) (lf 1597592) (lf 6912532487)) (node (lf 1482805) (lf 598057) (lf 13087703092) (lf 1482805))) (node (node (lf 84122371432583) (lf 118211393167559) (lf 1153060608667254972) (lf 84122371432583)) (node (lf 118207768879239) (lf 14295916691) (lf 3359063) (lf 118207768879239)) (node (lf 828759099802173604) (lf 6376054863) (lf 1597596) (lf 828759099802173604)) (node (lf 20804059158) (lf 1957999) (lf 1835075) (lf 20804059158))) (node (node (lf 112710479126669) (lf 114362699792580) (lf 141304291885280) (lf 112710479126669)) (node (lf 119857237680274) (lf 52232641470487) (lf 3424633) (lf 119857237680274)) (node (lf 12685025453) (lf 123709958095056) (lf 13422362659) (lf 12685025453)) (node (lf 1548349) (lf 679987) (lf 136352864600136) (lf 1548349)))) (node (node (node (lf 1335443) (lf 17047216314) (lf 3080313) (lf 16644833400)) (node (lf 46732801122323) (lf 13758931085) (lf 3309863) (lf 46732801122323)) (node (lf 10773096719422698307588) (lf 14698569883) (lf 14228258900) (lf 10773096719422698307588)) (node (lf 97318524493969) (lf 1071983720075411622) (lf 13087604776) (lf 97318524493969))) (node (node (lf 2617434119) (lf 13758963909) (lf 2072701) (lf 2617434119)) (node (lf 99516339626117) (lf 123709085573321) (lf 3440961) (lf 99516339626117)) (node (lf 127004935774343) (lf 123709890863261) (lf 1835160) (lf 127004935774343)) (node (lf 1387141674136010772) (lf 1007723) (lf 15033860148) (lf 1387141674136010772))) (node (node (lf 110512261111943) (lf 118210990497927) (lf 210015244730462) (lf 110512261111943)) (node (lf 101715094462601) (lf 1744981) (lf 3318163) (lf 101715094462601)) (node (lf 10994736881380318609442) (lf 140202833862875) (lf 1835164) (lf 10994736881380318609442)) (node (lf 136901614280857) (lf 69826438291535) (lf 1925187) (lf 136901614280857))) (node (node (lf 113809185431687) (lf 114362699776136) (lf 3187075) (lf 113809185431687)) (node (lf 121506572230805) (lf 12617996332616565440534) (lf 3391869) (lf 121506572230805)) (node (lf 15906218149) (lf 1859683) (lf 14362001443) (lf 15906218149)) (node (lf 8389107765) (lf 2023635) (lf 15034122324) (lf 8389107765)))) (node (node (node (lf 2483200005) (lf 565315) (lf 16712122552) (lf 15772467302)) (node (lf 86321931657363) (lf 1695823) (lf 3375413) (lf 86321931657363)) (node (lf 11342749829) (lf 68725718605909) (lf 16644178040) (lf 11342749829)) (node (lf 1466419) (lf 991335) (lf 15033761832) (lf 1466419))) (node (node (lf 11208302727) (lf 14295867589) (lf 1711436585126035516) (lf 11208302727)) (node (lf 6641530511650192507012) (lf 123709085556881) (lf 3227975) (lf 6641530511650192507012)) (node (lf 1384489) (lf 139103053717661) (lf 16644243576) (lf 1384489)) (node (lf 846777897163571348) (lf 2056427) (lf 138550545711156) (lf 846777897163571348))) (node (node (lf 110511187370117) (lf 127007486173319) (lf 9445881521099734106302) (lf 110511187370117)) (node (lf 101165338640532) (lf 1531274456545771540) (lf 3408231) (lf 101165338640532)) (node (lf 1925293) (lf 140202699612375) (lf 16912711804) (lf 1925293)) (node (lf 11585104750433446281242) (lf 131407143362735) (lf 16913031292) (lf 11585104750433446281242))) (node (node (lf 936845489248256140) (lf 1794253) (lf 3326211) (lf 936845489248256140)) (node (lf 990895282651873420) (lf 999917328870719638) (lf 3359103) (lf 990895282651873420)) (node (lf 11879702695) (lf 15839543492) (lf 15435874339) (lf 11879702695)) (node (lf 139100906021045) (lf 2056371) (lf 138552693194836) (lf 139100906021045))))) (node (node (node (node (lf 1106053) (lf 139100905906333) (lf 17114800375) (lf 15772336214)) (node (lf 10134659219) (lf 7315497029) (lf 3547567) (lf 10134659219)) (node (lf 417827) (lf 6376104027) (lf 3539327) (lf 417827)) (node (lf 16040452263) (lf 1892455) (lf 16644333688) (lf 16040452263))) (node (node (lf 13221568645) (lf 1630403) (lf 8389615675) (lf 16644923512)) (node (lf 117110136283283) (lf 16040730831) (lf 3424567) (lf 117110136283283)) (node (lf 2751782919) (lf 139103053766869) (lf 11275534376) (lf 2751782919)) (node (lf 12148170899) (lf 6912811049) (lf 138549740404776) (lf 12148170899))) (node (node (lf 13355901063) (lf 47833655336967) (lf 1153060609606910140) (lf 13355901063)) (node (lf 712727) (lf 5839167571) (lf 3342667) (lf 712727)) (node (lf 101716705222821) (lf 6376087639) (lf 11275567144) (lf 101716705222821)) (node (lf 20804157478) (lf 16980484269) (lf 14228676692) (lf 20804157478))) (node (node (lf 110512261243017) (lf 1646665) (lf 141304358969569) (lf 110512261243017)) (node (lf 120407060603027) (lf 990909030104334484) (lf 3252619) (lf 120407060603027)) (node (lf 3288703013) (lf 141302345490641) (lf 12080930868) (lf 3288703013)) (node (lf 12550824091) (lf 1007699) (lf 15034024008) (lf 12550824091)))) (node (node (node (lf 1204359) (lf 1135011022429847708) (lf 17114783959) (lf 15436873830)) (node (lf 12013756563) (lf 15906513101) (lf 3293461) (lf 12013756563)) (node (lf 1466531) (lf 14967070931) (lf 12080775220) (lf 1466531)) (node (lf 401455) (lf 127008828350631) (lf 17046986878) (lf 401455))) (node (node (lf 13221666949) (lf 46734412161093) (lf 16980598971) (lf 138555109113976)) (node (lf 99516071190661) (lf 13893165199) (lf 3391803) (lf 99516071190661)) (node (lf 88859811084653856798556166) (lf 139103322218709) (lf 13423018056) (lf 88859811084653856798556166)) (node (lf 1387141674136125476) (lf 8120770601) (lf 109963242962996) (lf 1387141674136125476))) (node (node (lf 92918464454791) (lf 127007486189767) (lf 2089087) (lf 92918464454791)) (node (lf 83573018345606) (lf 14698602707) (lf 3424599) (lf 83573018345606)) (node (lf 792726454291169416) (lf 8523604055) (lf 13423050824) (lf 792726454291169416)) (node (lf 170427658059798) (lf 8523735143) (lf 1835203) (lf 170427658059798))) (node (node (lf 112710479093893) (lf 936859236700815496) (lf 141304291852512) (lf 112710479093893)) (node (lf 119859250954395) (lf 1540282755446358086) (lf 3449251) (lf 119859250954395)) (node (lf 15906250925) (lf 140752589668572) (lf 13423108168) (lf 15906250925)) (node (lf 4094124085) (lf 1666398938913718322) (lf 138551887888456) (lf 4094124085)))) (node (node (node (lf 1597587) (lf 17047216302) (lf 17181909238) (lf 16913268860)) (node (lf 46732801122309) (lf 15906611405) (lf 3244331) (lf 46732801122309)) (node (lf 11611218085) (lf 16846119067) (lf 14362476630) (lf 11611218085)) (node (lf 97318390276241) (lf 1108012517094375590) (lf 109962437656616) (lf 97318390276241))) (node (node (lf 4765048839) (lf 14295834821) (lf 1711436586065690716) (lf 4765048839)) (node (lf 117108525670533) (lf 123709085573265) (lf 3522881) (lf 117108525670533)) (node (lf 127005338427527) (lf 139103322218653) (lf 15436284006) (lf 127005338427527)) (node (lf 103916265447589) (lf 1941739) (lf 126455917625396) (lf 103916265447589))) (node (node (lf 84122371432581) (lf 127007083520135) (lf 210015244632158) (lf 84122371432581)) (node (lf 101715094446217) (lf 51132995624981) (lf 3514795) (lf 101715094446217)) (node (lf 1433773) (lf 123710025162959) (lf 15436316774) (lf 1433773)) (node (lf 136901614182553) (lf 69826438291503) (lf 16643981379) (lf 136901614182553))) (node (node (lf 113261375774854) (lf 12175328519692063703106) (lf 3227907) (lf 113261375774854)) (node (lf 846763051944411276) (lf 122609976533143) (lf 3416479) (lf 846763051944411276)) (node (lf 15906349229) (lf 13060772241828601151522) (lf 14362632278) (lf 15906349229)) (node (lf 8389107757) (lf 2023603) (lf 126458065109076) (lf 8389107757)))) (node (node (node (lf 4630683653) (lf 581699) (lf 17181909176) (lf 136354877866086)) (node (lf 99516071190675) (lf 6375989319) (lf 3391797) (lf 99516071190675)) (node (lf 12148121765) (lf 68725718556749) (lf 16912613500) (lf 12148121765)) (node (lf 434227) (lf 843849) (lf 126455112319016) (lf 434227))) (node (node (lf 13355786375) (lf 13758931077) (lf 141304224653533) (lf 13355786375)) (node (lf 1237015) (lf 123709085524113) (lf 3342663) (lf 1237015)) (node (lf 26940786663461) (lf 139103053652125) (lf 16912679036) (lf 26940786663461)) (node (lf 828761849185206420) (lf 1941613) (lf 139650057355316) (lf 828761849185206420))) (node (node (lf 110512261111941) (lf 127008023044231) (lf 9445881521099733975230) (lf 110512261111941)) (node (lf 828746454143238280) (lf 1531270608053633044) (lf 3424615) (lf 828746454143238280)) (node (lf 1433763) (lf 140202699579599) (lf 17046929534) (lf 1433763)) (node (lf 12819341499) (lf 1144045712696983758) (lf 17046683715) (lf 12819341499))) (node (node (lf 936845489248256136) (lf 1695939) (lf 3350935) (lf 936845489248256136)) (node (lf 990895282651824268) (lf 1108007568553951382) (lf 3383707) (lf 990895282651824268)) (node (lf 11879702671) (lf 15839543460) (lf 15436374118) (lf 11879702671)) (node (lf 139100906021021) (lf 1859795) (lf 139652204838996) (lf 139100906021021))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbc231ac42308a9 0x5cc07b4637858e 0xf9c16d463982e2 0xf9c22a463b886e) (w 0x18fe14a80708c7b 0x1906207835f05f5 0x128a266c4ff0999 0x13dc27a464389fe)) (q (w 0x191e1e784528c8b 0x19261fa83fb08b5 0x3fc325c1e101e5 0xfa40e4464d81f2) (w 0x121428184a908aa 0x120e26784d10906 0x7221f6c3ed05e1 0x1946063864f833e))) (q (q (w 0xbfa329c42b0889 0x13fc27e4655881e 0x196606382f28caf 0x120c178465b858e) (w 0x197616380c7069e 0xbf617e83f50605 0xb92181c357049a 0x194a32fc0bb0472)) (q (w 0x74c20e466188c6 0x19961f884448cc7 0x105427e84ff09d1 0x19a605982e28ccf) (w 0x107a335c1d5083d 0x16f4234866d83ae 0x19be2dd85b50b22 0x1122338c4f70965)))) (q (q (q (w 0x13841f746738856 0x7542d244e18912 0x954025467583a2 0x19e6321849c8cef) (w 0xe5a33dc4f70991 0x94c180467d84a6 0x1a0611982e08cff 0x19d42c881d70b75)) (q (w 0x1a0e21584468ceb 0x107a342c25505f9 0x13fc258468783a6 0x19ce23286728d13) (w 0x1a2e2ad81d70a8d 0x6ca346c23305d1 0x2cc2de468f833e 0x2cc2ff46918bfa))) (q (q (w 0x135426246938b7e 0x13160aa82770932 0x6f234ac40b0835 0x95400c4697834e) (w 0x55423f849a8d33 0x127c27b84ea8937 0xb24171469b882a 0x1a7e10284488d3b)) (q (w 0x9ca350c33d05c5 0x127a351c2710516 0x176400c46a589ee 0x1a2427e45d98b0e) (w 0x1066231841889fb 0x542344c2270d31 0x13b234cc10b021a 0x13aa25ac4b509de))))) (q (q (q (q (w 0xb7e20a82df0cf6 0xd4c34246a7858e 0x1aa621683188d0b 0x106a24cc49902a9) (w 0xcbc33946ab880e 0x16740eb86148d5b 0x1ac619b869e8d5f 0xb4e16980e70631)) (q (w 0x179231ec63d05e1 0xe02359c259049e 0x13bc27c46b5805a 0xcee19d868c89f3) (w 0x13ca346c23705c9 0x108c21d81c70c86 0x1ae6147837c8d6f 0x19c427a46bb8516))) (q (q (w 0x1af605480e28ce3 0xe0235fc2930795 0xeb429746c1846e 0x133a362c5270d87) (w 0x1b1e28184cf89de 0x129a364c42b08b5 0x72a253c50309de 0x4f409c46cb818e)) (q (w 0x5d41e546cd821a 0x58a367c37d0702 0x10ea368c1fd0406 0x6ba369c48109ea) (w 0xf141be46d5833e 0x1b661e2837e8daf 0x1b6e0d4842f0809 0x58a36ec19f038d)))) (q (q (q (w 0xdfa103c1ff040e 0x61403b46df8236 0x11f623f847c830b 0x54c1c0816f0d7d) (w 0x11fe0e9811b06fe 0x12435fc10d0271 0x135e26b84d08dc3 0x12ec11846e38952)) (q (w 0x8c613b84c108ea 0x101225dc0a30d2d 0x108c21d44c1885a 0x1b9620484168d2f) (w 0x1b72373c2c705dd 0x1942244c4890946 0x121626884850952 0x10e2251c6e30395))) (q (q (w 0xf9421c44d18786 0x11e423b80048dc7 0xefc089838488ef 0x1ba6018812288f3) (w 0x12aa143c287086d 0x4cc0b144ab890e 0x121e24384a08dd7 0x552250c3ad0b51)) (q (w 0x130c13b4155892e 0x8040fd8162892f 0xb6c1f3843a83f7 0x80624084c909ea) (w 0x1072240c2d10db5 0x23c0d544c38812 0x6ae1f48454811f 0xdfa264c06b01fd)))))) (q (q (q (q (q (w 0x11cc00244f5878e 0x128c179447388ea 0x128e204866288eb 0xe02376c22d05b5) (w 0xeb42f746ef8482 0x122624484b08de3 0xb82379c23704e9 0x15c03d46f5846e)) (q (w 0x1be60eb841c8def 0x13dc37dc4a50db9 0x1bde03586f68dfb 0x38a37fc1e10415) (w 0x1c0e0eb870180ce 0x842382c1d50839 0x6c2106c20d02b6 0x1bf424f42118cf2))) (q (q (w 0xe04149837e8cf3 0x13dc24f81af0226 0x18cc0fa82190966 0x16a40c9819f08d2) (w 0xdfa37ec41d03ae 0x1bf41e586cf0dd2 0x10740eb813902ae 0x11a43168049021a)) (q (w 0xe3c2048541035a 0xdb209cc6e50c32 0xe3e19882ab0546 0x1502374c3ad0be1) (w 0x102409c85bf0e0a 0x7d424482188273 0x64c30b81250b6a 0x119c23184090e0a)))) (q (q (q (w 0x179a244c6e50272 0x12cc10c46fd875a 0x127e0d8849f09ee 0x4e423384890a69) (w 0xb2417244898dca 0x14d4357841c8e0f 0x4e423384090826 0x115209cc4890dca)) (q (w 0x5ac0dd4455869e 0x5ae0b7844707fa 0xe5a223c3cf08a1 0xbea244c40906f2) (w 0xd4c17d46af86ae 0xab41f14709859e 0x1c360b980fe8e17 0xdca387c34f0c69))) (q (q (w 0xdba388c3330572 0x1af2389c353064a 0xd3c31946bd80ba 0x13e427647158c16) (w 0x133427444ed8876 0x1c5e363863689f3 0x1c661d783a50bd1 0x31c1a787170e1d)) (q (w 0x1c7601f83968e37 0x6ea38fc0b305c9 0x10341cb47218802 0x1c9620081be8e47) (w 0x12393c2c90e3d 0xd4c17e447d88fa 0x1cae1ac82fc8e53 0x1952396c25704e5))))) (q (q (q (q (w 0x135c17a472f86b2 0x12e425b45058a0a 0x115436382f0896f 0x137a22ac423069e) (w 0xcbc17144b989de 0x13be1a1836e89bf 0x18fa363c42308a5 0x1040c2463f8056)) (q (w 0x6161de84328083 0x9921efc3b907bd 0xee41f04265844e 0x98e113826287c3) (w 0x90a130c22704c1 0x43409d4243844a 0xf8e1dc83e28277 0x48a1e5c3b70795))) (q (q (w 0x102c20b41238216 0x23e0f3808e8867 0x1c2a0f3c40b0839 0x414097470b8772) (w 0x92e10f824a825f 0x4521bbc3b306ed 0x31c0e641158206 0x5ae101816a8e63)) (q (w 0x772002c47b0009 0x12bc0ee4203895a 0x9de263827683bb 0xdda23dc4d906ed) (w 0x138c1f7437789b6 0xfbe27283ee895b 0x772101c4ff0405 0x13dc25641dd89ee)))) (q (q (q (w 0x1236273848c895b 0x12f2248c4e70921 0x139c23d44af89ce 0x123e26a848e88f7) (w 0x62002c4d50009 0x8a400c427f84fe 0x89611280188453 0x6210dc21b0031)) (q (w 0x8ac00c4227844e 0x9ee13d80188457 0x62141c2830031 0x170c00c44bd8b2a) (w 0x13562e38018898f 0x6226cc5dd0031 0x172c00c44db8bc2 0x13962e9801889c7))) (q (q (w 0x62273c52d0031 0x16b400c44f78b9e 0x144e289801889ff 0xa1200cc54d0031) (w 0x15ac1424017802e 0x3600682848a5b 0x14b2009c0130509 0x43c04742858b06)) (q (w 0x86e2b4821a811f 0xdda115c1110455 0x42423d43778212 0x12f62b184bc88f7) (w 0x1352263c56f098d 0x162c26c44d58ae6 0x136e2c784da89b3 0x1392271c57709c5))))))) (q (q (q (q (q (q (w 0x149427344e58afe 0x13de2bd84f689cf 0x144a27fc56709fd 0x151400c450b8a16) (w 0x144e0fa855c8033 0x3400980170bb1 0x31c0e4452d8c4e 0x141c25581c88a8b)) (q (w 0xd541ad80128a9b 0x46c0d381be8ad3 0x117c0c482128ad7 0x15222b9c42b0d92) (w 0xb34112458383ea 0x67c10886508b1f 0x165624186368423 0x6ea25ac4b50829))) (q (q (w 0x10ac22f45ad805a 0x68e0d181c88b87 0x1a022e3c24d0c81 0x4c26d45cb8672) (w 0x18a22e7c62d001a 0x174e1d883b50872 0xb6a21bc3b5086d 0x10da2eec221043a)) (q (w 0xff422444378762 0x94c1c843fd8382 0x18a601882248bc3 0x18a2399c2c90cfd) (w 0x5c11346298216 0x3400984e28e6b 0x1a3239bc607002e 0x94c1394739814e)))) (q (q (q (w 0x18b400b85ce8e77 0x1a0e23186828b9f 0xc1618283ff072d 0x1cd612682550e69) (w 0x1cf625886430391 0x197a39fc0a7044d 0x61c35f465f8592 0xb0a3a0c3970722)) (q (w 0x9ca3a1c2730d46 0x9b23a1c743054a 0xb923a2c273004e 0x16b40de4747814e) (w 0x1d260c483e08b5b 0x11423a5c2d10451 0xa9c1f144518846 0x1d3e2ee85c48e9b))) (q (q (w 0x10523a8c35d05f5 0x17762ee867b09d6 0x4e61c881390725 0x10e23a9c407089e) (w 0xbdc130475583ea 0xdc217bc0470556 0x12b42804757856a 0x101c1f0845c8eb3)) (q (w 0x106e234841a87c3 0x85a22ec06301c5 0x1aaa10ac21502c2 0x2bc071421788ce) (w 0xcbc17446ab80ba 0x1d7602b82c08eb7 0x1c723afc3bf0709 0x1b4c280471d807a))))) (q (q (q (q (w 0x15c07146d38846 0x8a23b1c0a90ec3 0xaac131476580a6 0x102c168830105fe) (w 0x1da61e784568ecf 0x1dae06e803b01c5 0xb9a3b6c3f30701 0xde41bf476f86f6)) (q (w 0x1dce1bc837c8ee3 0xba23bac2c90601 0xb241704777846e 0x1dee20385c28ef3) (w 0x199e211866708a5 0x1df60828107038d 0x13a23bfc4f90829 0x10123c0c4150c86))) (q (q (w 0xbec131840586f2 0xe842c947838816 0x1e1e067878583ae 0x1e1a3c4c19f0361) (w 0x94c2e882ff0116 0xc4c18a840b05f6 0xc4c06782fe8f0f 0x1e0a3c5c40b062a)) (q (w 0xc5418b82810f0e 0x1e0e0d6808f0626 0xc4c18a808b05fd 0xbc17147878816) (w 0x1e1c3c5478d85c2 0x1e0e3c185ab03aa 0x79a3c3c67b05b5 0x69c31447838f06)))) (q (q (q (w 0x19423c5c1c3037a 0x120c17a478f8956 0x2a42a54791869e 0x1b8c22947938a56) (w 0x140427986e38432 0x7d425684e10966 0x108c1118221033e 0xdb43ae80e28f2b)) (q (w 0x1e542d581d50d56 0x119c23485df0bb6 0xa043c984170b9a 0x14ac186831304fa) (w 0x86c169854a8ebb 0xc4c18683170eba 0x1c3c1a7850485a7 0x1416110821f018e))) (q (q (w 0x176c2e6846906dd 0x177c18683130a0a 0x1e0c2e482d3080e 0x1d76057821a85a7) (w 0x105427484cd0cb5 0x2dc11c82e88f07 0x1e5e1d485c08f27 0x1966110821f0cb1)) (q (w 0xdb43ccc2bf0f2d 0x173418683130a22 0x1962169c2d30bae 0x172420a84e9099a) (w 0x1e763bf82f28f37 0x10341ec824f0721 0x74408d81c28f3f 0xe8e1d185d08f43)))))) (q (q (q (q (q (w 0x19323d1c5c10822 0x3b400687a580de 0xb7a3d3c5d50436 0xad41b642df8126) (w 0x2a43d347a986ae 0x1e9e3d4821b01da 0x17861bc84110bc1 0x22c06d80630a21)) (q (w 0x1e9e3cb87a70112 0x31c110821f0f21 0x88410f82f28f23 0x1eae1d785928f53) (w 0x17343d386590b91 0x86a3bfc77f05a6 0x17723d3c017001a 0x8ec13745dd8636))) (q (q (w 0x4840ed80e28f5b 0xffc1c18025023a 0x9040ad82e50796 0x86e169821b01e2) (w 0x24417282370f2d 0xcbc19683310436 0x1dfc20985dd0b8a 0x3d42a5421b8b9a)) (q (w 0xc0207ac77f0436 0x5d4091421b8822 0x1e5e1d585928eff 0x1d7233fc4110cfd) (w 0xcf4225475d8112 0x124624881148f5f 0x1b023d8c42b0d61 0x3d429547b386f2)))) (q (q (q (w 0x1ed61e2844a81eb 0x105a3dbc4ab0a89 0x1eee23187b9880e 0x36a2d6c1d50b59) (w 0x1ef605480ff0042 0xcdc224842f01e5 0x1734076864b08d2 0x192e07a85d705a6)) (q (w 0xdc23dfc4690d61 0xaac18047c1856e 0x102c17f47c385fe 0x17543e180168f8b) (w 0x1f1e205808b0122 0xccc14b868306c1 0x22c04882ff0f6a 0x1a0e3e382790816))) (q (q (w 0x152a3e3c1d50379 0x177a3e4c5cd066e 0x112423187cb8f22 0x1a0e34185c90f92) (w 0x5c19983c50899 0x1e442e482ff06ae 0x22c04885d508d2 0xc0415583608f93)) (q (w 0x177c3c885c905fe 0x177c04580910f92 0x121624282f48f23 0x1a0c1f8842b0f21) (w 0x1dee231877a8d07 0x151425484d70cb1 0x3bc10285ab033e 0x118c1b040ef83c2))))) (q (q (q (q (w 0xc04155841708d2 0x22c048840b05fe 0x192c34180ef0b92 0x24607a85d705a6) (w 0x3be171829105c9 0xaae089818d029d 0x117a169c1290db9 0x164a1b0c1e903ca)) (q (w 0xe7c1d085c10e06 0x1c143ae84090ba2 0x192e2ed87950b56 0x101c341c467082d) (w 0x192e32585df0e07 0x1724242c0c70909 0xd0c110821f06b2 0x108c3ac86348ebb))) (q (q (w 0x8841a1875d0bbe 0x17323acc19f0446 0x3d42eb80910c96 0x3d60cf84ac8123) (w 0xbfa048c0910a55 0x3b2325c2fb008e 0x96c17e475d815a 0x198e33185aa84b7)) (q (w 0x1e4620582c90c95 0x102c29587850839 0x4dc15883e28f0b 0x4a3e4c3970722) (w 0xc0417e82a5059e 0x11420582730d46 0x1f2417e47cd807a 0x97c1cb80450e56)))) (q (q (q (w 0x116420b47cf8816 0xe4402282fd0f92 0x174412f8379072e 0x116620580910f0a) (w 0x116c22f83db0425 0x3c1b080f3062e 0xd8623384090122 0xdcc3c2c2bd0a21)) (q (w 0xc4c2b480ed066a 0xd84233800f0baa 0xf2409143618122 0xd842e647d18702) (w 0x1f4e1d6859286c3 0x4dc3eac74d04e5 0xde4244871d0722 0x1f4a3ebc40904ae))) (q (q (w 0x1f5c2e084c303a6 0x11a42ed87950b56 0xd8437285df0b9a 0x12ac36543618122) (w 0x1f661fa84168fa7 0x7941f047db89be 0x3cc1b1816103d2 0xdbc1b98313054a)) (q (w 0xe7c2e841e5801e 0x116c3a4845e86c7 0x7960f285cc87c3 0xdc42b485050bbd) (w 0xcd42ed8013056a 0x79418680ed066e 0x17042e6800f0baa 0x176a0f2c5c906c6)))))))) (q (q (q (q (q (q (q (w 0x119c23485df0a0a 0x2442e685c903ca 0xdf20f2c36108b2 0x24c0d84361846e) (w 0x116616485ca86e3 0xc5e217831701e1 0x36a22dc0ad0d41 0x141610e822105be)) (q (w 0x1702076c31301d9 0xe8e12a825f0746 0xb8a3a4c79b0bad 0x3aa3cdc315061a) (w 0xfcc36040eb83c2 0xc54334852a8fbb 0x7840bb80f10412 0xcbc18b8449088a))) (q (q (w 0xc5e12b827081e3 0x3c43efc4650f95 0x3c62e68091001e 0x1f2a075c00f01d5) (w 0x17142ee80eb0ce6 0x175c04880f10b9a 0x13bc17740eb83ca 0x87c20a84e9099a)) (q (w 0x3ac19b85cd0442 0x1f7c0f285d70b9a 0x4d439140eb8b9a 0x192a078c25706f2) (w 0x1ed2277c3f107f6 0x4c19b81e103d2 0xc4c1ab80ed01e6 0xbf20f4c00f0baa)))) (q (q (q (w 0x14ac0f480cd0746 0x175c04880eb0b92 0x1e8a075c5cd03ca 0x334325872904aa) (w 0xc4c18a85d70e92 0x2ac2d541e98a56 0x36c17e875901da 0x14c00780cd04aa)) (q (w 0x1a9c3ae85c481db 0x3b42e4821d0126 0x86218ac52b001e 0x1a9425881af0556) (w 0x19440ed84a50c86 0xaae0d6819f03ea 0xaac2d581d10f2d 0xc5407180db008a))) (q (q (w 0x14ac02980ed0b92 0x3ac0f485d70bb6 0x3b604881e50b9a 0x172420a84f90f51) (w 0x1e220f4c0bf019a 0x2cc05685ab0b06 0x36c28280930b8a 0xaae20a84f1090e)) (q (w 0x7a415580510f55 0x176c07685c10a56 0x2440f285d701d6 0x3ae15c836c8123) (w 0x3b615c823504dd 0x13c20f2c3cf0ccd 0x4a0f4c4150f6e 0xb8a155c3030d0a))))) (q (q (q (q (w 0x4c3d34315859a 0x33412d43a38baa 0x95407682aa84b7 0x542076c053019a) (w 0x5e41e542ab808a 0x1416166868c89f3 0x1aa22eec3790701 0x88416f468586a6)) (q (w 0xe8a16fc5c5043a 0x17242e2c35306ae 0x1e641b6834305de 0x1aa6110821f0a22) (w 0x3e4354806d0a21 0x13343a7831b0a96 0x105427584e90cf6 0x1aa216fc2df0122))) (q (q (w 0x2b417480f9052a 0x13a426683310122 0xb7e29582df082a 0x14461aa84310631) (w 0x9b216fc2df0a95 0xcd42a546a9846e 0x1c8e02e87ac8a97 0x9923a4c06704e5)) (q (w 0x9d4136840b00a6 0x1d3e0ea84c30e0a 0x1d3a3acc40b0e09 0x17441cf85c1046a) (w 0x1d3e0ea82790986 0x11a42ef87950bb5 0x16ac1b9875d88ce 0x13422a5c54b0e9e)))) (q (q (q (w 0x152c29544d183ee 0x14aa2a5c2df0bae 0x4a43a7c59303ae 0x177c2e883cf071a) (w 0x88c10f84070812 0xb7c37285d68f2f 0x12b426e87968f33 0x67c11182210846)) (q (w 0x107c1d0874e89bb 0x1e642e882df0bae 0x88410f84848e9f 0x5dc1e544858686) (w 0xfdc1bf81bb0f2f 0x74c08d841d07e6 0x33a3ccc3a10b26 0x1c1429540cf8012))) (q (q (w 0x16ac3cc85d10812 0x152c3a784690eba 0x862295c2df0bae 0xb3c325454b8326) (w 0x1e8e1d685c08e9f 0x1b3c3eb82690e81 0x105c23383a10ba2 0xb7c2eb85d50f46)) (q (w 0x1e9e21a813d0a56 0x1e8e1d182b50f45 0xffc18c8369082d 0x1e8c04887a707f2) (w 0xfe616f85d70a56 0x175c20483a10ba1 0x105a1fcc3f905be 0xfe42ed87a788d2)))))) (q (q (q (q (q (w 0x1e8a3d4c2df0bae 0x1e8a3d5c0910632 0xfc41fa87ab0646 0x14ac1fc85db0f52) (w 0x1e8e204840487f3 0x724094819d0ba2 0xbd426984ab039a 0xe8c1878311018e)) (q (w 0xd0c2e282a50b92 0x175c110821f07f2 0x16aa0e6c52b05be 0x198a110c1d3090a) (w 0xb7c2eb84170eba 0xd8a187c1cd0b26 0xc8c2ed43118812 0x16ac1d184dd0632))) (q (q (w 0x170434382b5083e 0x164c29580910622 0x177c1fa83f1039a 0xb7c2eb830f080e) (w 0x1d743cc85aa8123 0x10242e8809108d2 0x24616f85d7061e 0x2441b38221083d)) (q (w 0x164c187840b0b92 0x14ac16f85d7039a 0x6ba048c52b0f0a 0x2442e641cd83ea) (w 0x88625882188123 0xb7e24487cd0e81 0xb7a187c2d10cfd 0xde416fc2530816)))) (q (q (q (w 0xd8e0e981e68623 0x1a321b3c0bf0391 0x2b434e43a387ea 0x1216164868c87f3) (w 0xbf402982a504dd 0x4d40a844dd819a 0x164e16486f48a57 0xbfa2d5c0b30d39)) (q (w 0x1dfc1be45c1859e 0x14122e2c3ff0702 0x14c07045058142 0x173619782e08b93) (w 0xcbc2e8c4650ca5 0x177e05981be8bb7 0x6fa329c1df0899 0x48a331c11b013e))) (q (q (w 0x5c26a417382e6 0x1a1e2fc8013001a 0xbf417f825f0e95 0x1b407c474b8822) (w 0x6041f1475d866a 0x46c0d281ba8eff 0x1e66163879c8f0b 0x9da3cec40d0721)) (q (w 0x1cca144c289060e 0xc409143078822 0x25404b847c8063 0x4c00b84e68e67) (w 0x1a123d4c53b001a 0x4a342c323059e 0x58a3d5c2b50572 0x1124222817703be))))) (q (q (q (q (w 0x7423e828883bf 0x6bc21d81b10872 0x103c16787508513 0x1a0619686808ea3) (w 0x1ed60ab81610415 0x13340e5803705e5 0x32427884e90956 0x40c08381cc8f97)) (q (w 0x12a426b8636839b 0x1f5e32880c70f9b 0x1f7e32384c30af9 0x7342c484690af1) (w 0x1f8e3c081c68fc3 0x6fa3f2c469083d 0x1f4c27847e78806 0x11a43f185848fa7))) (q (q (w 0x1df23f4c107020a 0xe842be47eb8f02 0x74c2b084170812 0x1fac2c287e9083e) (w 0xffc36047e98af2 0x1fae3f585848fdb 0x130a3f7c4150b09 0x75434a47f183aa)) (q (w 0x1fce25384528d2b 0x1f7a3fac2930485 0x141c10b858d0846 0x1fa42c4877d0956) (w 0x16340ea85228b1b 0x41c08286ca8b1b 0x10741fb85de8efb 0x1fac2c685788bbf)))) (q (q (q (w 0x1ce616687388b1b 0x41c08287d30829 0x1a940e645858b0a 0xb9a0e6c58d0aca) (w 0x12943be42e7846e 0xc6c37641cd839a 0x108425686fa8ddb 0x15940848107020a)) (q (w 0xcdc2bc41098b1a 0x6bc0f685430892 0x41436e84a50d4a 0x15940848103020e) (w 0x7342c482c70b1a 0x16343f085648213 0x16342b281050cf2 0x4262c281090843))) (q (q (w 0x150a2bcc3370891 0x6bc0f68449067a 0xfc40e384a50d4a 0x15940818107020a) (w 0x162408485710b1a 0x40e2108417039a 0x36a082c69b035d 0x40c3f7410780ce)) (q (w 0x40e3be864309d2 0x9c2084c2a506e5 0xc442be41cd848a 0x15841d683a10ada) (w 0x1604291841d03ae 0x40e08185750816 0xc3a152c35906dd 0xb2426f430f8196))))))) (q (q (q (q (q (q (w 0x148e19882e28843 0x11ea081c1030fd5 0x88c1bb447b8446 0xa6614c84f88447) (w 0x10621bbc2c90f89 0x7443314419880e 0x150e0ea85de89f3 0xe622b0c00f0ecd)) (q (w 0x13e21cac39507e6 0xfec3b74399834e 0xcf4224844d07fa 0x1b221fec0b9040a) (w 0xcac34f44f988ca 0x29c2b54565885a 0x2ee05d873e8ad7 0x19ec18f828705b5))) (q (q (w 0xa6401942878c8a 0x31c1a7863c8067 0x426084836e8adb 0x10522b8c3370895) (w 0x1cf410c44ed89da 0x12417e4575833e 0xfc17e457d808a 0x94c38445818076)) (q (w 0x12fc12545858822 0xaf415b800c897f 0x16361e384448b13 0x11f2239c10308e5) (w 0x40c23b447d8206 0x16081800488ef 0x126a24cc1030931 0x40c0aa449b8206)))) (q (q (q (w 0x131608184c482ab 0x1cca144c1030511 0x2a42ec41038206 0x125409745df813a) (w 0xfd437a412f800a 0x198e0818276892b 0x1a6e08a80050925 0x1a7e20384090c45)) (q (w 0x5c006801309ed 0x1fcc36e46fb8c26 0x3fa095c12b07ae 0x1baa0bcc17902ee) (w 0x160433b43d7821a 0x1a6a2bec0cd0afa 0x19de0d781b1003a 0x4d434dc25f072d))) (q (q (w 0xedc1b046eb8822 0x12bc12543618776 0x21c071424b892e 0x108c32344af81c2) (w 0xf0e1e184c48e13 0x15b2399c39d0c4d 0x13a42b6c4cd0cae 0x11f425f473d882a)) (q (w 0x18ac3d7855888fb 0xdfc018837c897f 0xeec1db815d0063 0x2a404e822682bb) (w 0xedc36f473f81b6 0xb242e646df8776 0xcbc164878c8ecf 0x7b40fa84be8edf))))) (q (q (q (q (w 0x112a25fc3b7077a 0x17e4163837d0dda 0x7b40fa84bf0c56 0xede1dd83b7077a) (w 0x6621dec06304e5 0x2ac2ac44bf827a 0x1bb61fb81ba8ab3 0x88632181930441)) (q (w 0x14ea3bec1d70a75 0x1df63be815d03aa 0x107a3e2c4230871 0x11a4309477d8efa) (w 0x64c2d147d38efa 0x72404286768fbf 0x4b40cf82d30362 0x108c0fa86dd09a2))) (q (q (w 0x191428384870956 0x1f7a169c7090a02 0x1f1a268c2190dbe 0x16e41fb81ed0ab2) (w 0x18b4204861d05a6 0x1f4c315861308ce 0x16e426885d50efa 0x1c2428384b705a6)) (q (w 0x18b42ea84090c3a 0x18ac3be861308ce 0x49436e44d18fa6 0xee61dd83b90726) (w 0x134438286f902b9 0xeee36f85a282bb 0x15320aec15d0a75 0x7b410c43ed87da)))) (q (q (q (w 0x1c2427e821889a3 0xd141a584968a77 0x156615f836c8a9b 0xa1a2d1c22d0d4d) (w 0x1e3c2784287858e 0x189c1d583ba8c27 0xeac31343bb82ba 0x574399462b82ba)) (q (w 0x19dc0b381ae8c5b 0xedc06181678432 0x12ac243867b0392 0x13c427587cb096e) (w 0xd842fc82c7082a 0x67c2ea83a90bd6 0x57431383bb0b72 0x1e041dc43618c56))) (q (q (w 0x18741b086070822 0x16e40ae86270c5a 0x12440aa415d8776 0x1b7409f81ae82ab) (w 0x12dc25584870432 0xd8623285c2827f 0xd2c17782a108a1 0xbbe21284ec8543)) (q (w 0x1d521dbc33501fd 0x1ec21dcc3b1076a 0x1504290853f08ca 0x13821ddc5290a6a) (w 0x125a1d9c3b50766 0x153a1dac31f063a 0x80a228c5e7066e 0xa40b941018202)))))) (q (q (q (q (q (w 0x10341ed84f88053 0x30e06181a282e7 0x58a0d1c3c70245 0x57423f416382ba) (w 0x81e0ae82068407 0x1b3a0fdc15d03f5 0x574368447f82ba 0x360ae800c8923)) (q (w 0x5a009c15d0025 0x5742b4401782ba 0x15a60ae8734892f 0x77a076c15d01d9) (w 0x57416f41df82ba 0xc460ae831085bf 0x16222dcc15d0f55 0x5741eb458982ba))) (q (q (w 0xf5e00684fe82bb 0x342e1c01709b1 0x175615c82b50b72 0x17ae15c82b50b9d) (w 0x3400b801309c9 0x5c00983d68bf3 0x43c08581be8c0f 0x3400b84bc821f)) (q (w 0x189e0fa843c8c3b 0x170a315c3e9035d 0x12622e1c00d0026 0x10ea0f7c1ef03e6) (w 0x6742a241f38c56 0x2fc0e682f28933 0x18ae08d85dc839b 0x13da316c46506dd)))) (q (q (q (w 0x62367c09d0152 0x6600680170026 0x1872368c06704e1 0x7ec0e0461d8026) (w 0x87610e823083f7 0x262118c3d308a5 0x2ac38040018002 0x1b7e38583928133)) (q (w 0x1152019c0330709 0x15e222ac2c7017e 0x45c27a457988d2 0x1cd6192852c8e67) (w 0x1df615b82bd0a59 0x58a3c0c0510bb1 0x13d40b1478f878e 0x5f424887850e42))) (q (q (w 0x19c27ac15102a6 0x14426d47858236 0x16c02884d88f57 0x1f1e14983ca8f63) (w 0x1f1a3e5c38106fe 0x1f1e1c0837f02ee 0x1ec438283f30405 0x7f42b947d38732)) (q (w 0x7f60df83f70386 0x13d23efc3cd0725 0x11f227ac11b0d32 0x1f1c0e14037806e) (w 0x1fd223ec11b0e4a 0xbe1c0837f005e 0x1c961f983f7037e 0x14aa3e3c11b083a))))) (q (q (q (q (w 0x8d43cb47e180aa 0x1bb41c087e986fe 0x1fae08d841d07e6 0x1faa1e1c3c10785) (w 0xcd400b47eb8fca 0x19742df47ef864a 0x1fd6121847e8fe7 0x1fde1ec840d09f1)) (q (w 0x14b239ac3350e69 0x4a3fcc35506b6 0x24c108425184a2 0xae429647fb81c6) (w 0x12dc24381668ffb 0x1ffe0eb84c282cf 0x40e081822307dd 0x2a404e87ab01c1))) (q (q (w 0xda111c1d701ba 0xbcc31b81cb053e 0x5f409d4037858e 0x5f60a981510277) (w 0x13120e5c7b709a5 0x14b2179c31f063a 0x190c32844d386aa 0x72e0e5865a8f57)) (q (w 0x151232dc7b90a81 0x197431845458f9a 0x65c0ca81628f6f 0x4b412484748f73) (w 0x185438885ec825b 0x11d60eb82168493 0x1512096c0c90259 0x15160cf80c7069e)))) (q (q (q (w 0x68e1be81a30701 0x1c4611d81210701 0x165a3e6c045072d 0xeac2a348018756) (w 0x20161d585a89007 0x1a62403c3ab0ac5 0xe4a2b7c56f00ce 0xeac2c8469987b6)) (q (w 0x202e1d5859e9013 0x203611d811d0bb9 0x131a2d0c3ab0b41 0x203e00b800d0026) (w 0x187a408c39d0b6d 0x57434c4813873e 0x1b5a34cc40d02c6 0x5c41bf46d7846a))) (q (q (w 0xcac22548158062 0xcdc339444b885a 0x1ec0bf8198902f 0x140f748198102) (w 0x7be217878e800b 0x105c3c7c3a10d3d 0x11a423186189037 0xcfc222481b9036)) (q (w 0x1eec2d4481d878a 0x207e2a2881b9036 0x208601380250701 0x164437283a10b6d) (w 0x118c3f94823903e 0x11323f9c81f1046 0x7be103844903de 0x11a4372444d866e))))))))) (q (q (q (q (q (q (q (q (w 0xaec036829a903f 0xa6e1e28235067e 0xdbc084824909a5 0x156c30a8465066e) (w 0xaee3f986310493 0x36a264c0a90991 0x1ad406d44d38bbe 0xaea35ac05d0476)) (q (w 0xaee3f985bb0a8a 0xaea411c31301e5 0xaee3f985a5075a 0x195c35281ab0361) (w 0x6ae10c84b10966 0xe5a24fc19f093d 0x102c20d482584ba 0x2660e880988837))) (q (q (w 0x1e12182c4110609 0x74c23e478583a2 0x87e10f824a88fb 0x732125c3b10785) (w 0x196401b41cd81aa 0xf0e0e987ea806f 0x196631183a10b51 0xe423f5c65d1035)) (q (w 0x75c29a481b8546 0x11a432d48278fd6 0x196e3f581d7104e 0x196c20c87e50c31) (w 0x19bc294465b8a8a 0x1fac09e84350cb6 0x15ec3c285348cb7 0x74c20f84690bce)))) (q (q (q (w 0x1f1a2bdc7eb0cb6 0x15ec133865b03a6 0x15022bdc2d50fd6 0xd3c3b4465b8e06) (w 0x129e32884a70cdf 0x9ca3b4c57b0c29 0xad400647eb80a6 0x15ec3db48278572)) (q (w 0x10ac358855a9053 0x15ec12488289057 0x20a61ad87568493 0x1222416c3a10c3d) (w 0x186209bc257026e 0xe84311482f8cba 0x20ce02b80da9063 0x1d4e1bc83d90ea5))) (q (q (w 0x1d4c41ac3a10c1d 0x15542b2881d0df6 0x167415d84630856 0x105a2b2c82f0c2a) (w 0x1efe23487bf07e2 0x15943df865d0abd 0x1efe2b287030fe6 0x1efc15d882b0ac9)) (q (w 0x1eda15dc7bf0f6e 0x1efc2b282bb08ca 0x125c00b83d68577 0x1a621ebc35b06aa) (w 0x7bc1bc858d02c2 0x10ac232839f0c3e 0x161c12485450c62 0x15ec2ad83370576))))) (q (q (q (q (w 0x9262bd85bb0ed2 0x156c10288170f6d 0x81612487690af6 0x2002124c3ab0b39) (w 0x49439842bb8752 0x13c412284ab072e 0x103406384150f32 0x202c1bc8805092f)) (q (w 0x95c1134565873a 0x19742b282048af7 0x1604b80048acb 0x8142c6c6130829) (w 0x197424b85be8c27 0x125e10283790c26 0x2042309c0bf0c9d 0x12ac24b87318ca2))) (q (q (w 0x125e102841509e2 0x125c10285a30c55 0xe7430745a38aca 0x6b421a83ba8ed3) (w 0x8921ddc4970cba 0x13d4087805b00a2 0x24c1dd839903a2 0x125c2b2862b0b46)) (q (w 0x168e1ce853689eb 0x1e143dbc39d0bd1 0xea41dd81d10ade 0x125c2b2820509ea) (w 0x68c016875a840b 0xeee1bc82370d82 0x125e05282cd0d41 0x13d61bc811d0ddd)))) (q (q (q (w 0x159619783370aa1 0xb82350c6f50b5d 0x207c29a46c1859a 0x4c00b82248f0b) (w 0x1efe120823d050a 0xffc36b47f38596 0x8260f082089003 0x244239848b0135)) (q (w 0x14a42c6853c88e7 0x64c286448b8f0a 0x1a2c39e855e8a1b 0x76c09e848b015a) (w 0x36c02d87808d17 0x1a2c26f82cd0b1a 0xdb2345c48b03b6 0x16342ad47818582))) (q (q (w 0x1a2c06e8785815a 0x1cf42df468b8916 0x1a2e345873d8b76 0x205e14582a70025) (w 0x12a41a784d705e1 0xb142c686310ca2 0x2fc245878509be 0x1852178c73d0d16)) (q (w 0xbc42da868b8b1a 0x8a411285cc85e3 0x11406d45cd850a 0x9740388489009a) (w 0x1ebc27b86fb02f2 0x1e6c1fd802b052a 0x3fc22d849705d2 0x1554056833d01f6)))))) (q (q (q (q (q (w 0x31c2ba425d83da 0x1ffc2ce819304ba 0x122c178881f0b6a 0x8142c685b084bb) (w 0x207c102825d0bf6 0xbc6102825d0bea 0x1cf619382cb05c1 0x1444334845b0411)) (q (w 0x82619786730596 0x1eda339c3a90a5d 0x21c05e47858752 0x1ede15383908f37) (w 0x8a2415c3f10f4d 0x20ac224482f850a 0xe842f44449865e 0xe7c2cf482b875a))) (q (q (w 0x1fda41bc82b0b2e 0xfb431e47f786b6 0xfb61a780c70906 0x9d2128c25104dd) (w 0x9c231ec23700ce 0x19c28282370af6 0xea42f8457b89ea 0x1ecc085857a9073)) (q (w 0x4c40085ca8af7 0x1cf413882a304ca 0x99611b80670c7a 0x153a2e5c39d0aad) (w 0x3411448018752 0x15ec08d848a9077 0xfc136483d8f66 0x1a4c2a0483f84ea)))) (q (q (q (w 0x202e1ce880a8d27 0x42410487bf0eb5 0x176c1e3832f08ca 0x2c400985cc9083) (w 0x210408482090142 0xf1c1e2832f08ca 0x1fb437a40a18bb6 0x1542dc82748413)) (q (w 0x1cf4166811d09ca 0x1e1411b86f50412 0x202c1ce860f065e 0x173622088148413) (w 0x9722edc3a90bcd 0x176c104848b0142 0x1efc09a88248143 0xfd416682cb0452))) (q (q (w 0x13d41bc84df0eb6 0x43e0e880b3021e 0x19ca0c0c181029d 0x176c15d80a1021e) (w 0xeec12440a18412 0x43e0508209107a 0x824050883d0491 0x16e412b826c8493)) (q (w 0x1bd439e80a70452 0x484124832f0eee 0x1ecc11b810b021e 0xbea050c2090142) (w 0x119c372410f86b2 0x92616482fa8413 0x152212ec7bf0ecd 0xefc3aa43bb83aa))))) (q (q (q (q (w 0x3041a882888fdb 0x108c3278635018a 0xed423940c1833e 0x157a239c09108ee) (w 0x174c060855508ce 0x195c35286450aba 0x86425884b30c86 0xeec28980910326)) (q (w 0x114c1f287548183 0x1274243865709f6 0x108c0cf81b1093e 0x75c060854688ef) (w 0x174e1ba837e8183 0x1b861c986e10721 0xb0240ac3f308fd 0xdba412c27d0502))) (q (q (w 0xea42f1483d8646 0x16c410285b29083 0x28410284d49087 0xd5c12682fa89ab) (w 0x1d5e1ab8756908b 0x211e39b82050d0d 0x104417d83ff0735 0x13e620784f88737)) (q (w 0x5c14282250ecd 0xaf42c486870026 0x16261ab87c0850b 0x16ba3e0c3531079) (w 0x103c08748498752 0x212e1ce84e4821f 0x1e761ec82590f39 0xd86207835906c1)))) (q (q (q (w 0x21363df832d05c1 0x92e21384250495 0x14ea212c1f50431 0x1fb41c244278326) (w 0x6d40d8811307d2 0x7d408241b183ea 0x4340888396820b 0x6d62bb841104a6)) (q (w 0xfa62d980a11085 0x66a2bbc2350795 0x5640a6817d00c2 0x57c086810b0022) (w 0x5f61d684bc829b 0x42c0ac84350f95 0x88436e41598222 0x74097419b83ea))) (q (q (w 0x532097c035010a 0xe1c1d0856303ae 0x1b7a0a6c5870a4a 0x5642c584890f76) (w 0x161c0a6857f0812 0x4460af8111021a 0x2c0a6c3a9098d 0x13e20acc0150022)) (q (w 0x109427f415f86b2 0x15bc0a781d1031a 0x2c00a880700ce 0x12dc086810b0022) (w 0x564133841509e2 0x162c26a81b48217 0x4400580150216 0x4441ce81590afe))))))) (q (q (q (q (q (q (w 0xcd4075400b8a4a 0x37408381da8023 0x3ae1cf84e4802b 0x18ea085c3a90bb1) (w 0xba2086c22f0782 0x1c0c38541118662 0x56620484890726 0xbea0dac4230dc5)) (q (w 0x5342ec42218816 0x8a411382210ab2 0x9b20a6c3370016 0x131e1d4880f057e) (w 0xbe426387a70a59 0x9ec13f82270506 0x176217cc00b044a 0x13e620584111096))) (q (q (w 0x142c0a682f90602 0x9fc11382830032 0x66005822904f6 0x103c27281e509b5) (w 0x8842ec82fb0822 0x13640058229044e 0x1c14296414d8032 0x12ac32784ff098e)) (q (w 0xc0405f86350a0e 0x136c3d4850b09f2 0x13640a6834306b2 0x89c11282830032) (w 0x2c114827b04fe 0x9ec13f82830df6 0xc7c08640198016 0xe440c383e2821b)))) (q (q (q (w 0x18ac25e414d872e 0xbe619882e08443 0x9ec115843508fd 0x1362263c00b044a) (w 0x89411584c70346 0x68e005813d035a 0x2c114822505c1 0x9c403282c2898f)) (q (w 0x89c112806584da 0x9ec13f8283101e 0x136e0d184bd0016 0x136c19886d10179) (w 0x8a4113822505ca 0x68c25e81ad101e 0xa0c13d827f098e 0x8ac23f41a38016))) (q (q (w 0x68c42384c7844a 0x9fc13d82830032 0xf0c03241a38016 0xa0c4078227044a) (w 0x13fc005827b04fe 0x135426340658346 0x1942ec80190e6e 0x2c13d827f0506)) (q (w 0x68e204874080cb 0xeac1d0852d09ca 0xa0c1158065097a 0x2c13d827f044e) (w 0xeb411084e480cb 0x1940058225073e 0xe0c0b8870c8443 0x1be4245422b82f2))))) (q (q (q (q (w 0x9ec26343838812 0xe0c07543c38016 0x6439b82210786 0x2c141827b04fe) (w 0x3ae032817d00ca 0x192a032c0650216 0xd4c325410b86ae 0xe0e232883c82fb)) (q (w 0xf0e13686b908fd 0x138a058c0b105c9 0x3aa172c05100b6 0xae42dc8017001a) (w 0xdbc084837306aa 0x93c32c40eb88ce 0x122e190832d0b9e 0x7ce352864503e5))) (q (q (w 0x16fa263c7d905c5 0x122c13644d58236 0x105c3bb823706d2 0x10721d1c1b90746) (w 0x1ba42d483a30f1e 0x16fc26a85a90c32 0x1bd21d1c5ff0c62 0x1ddc01682370b8a)) (q (w 0x17ac24586a8805b 0x12842f8802d0642 0x1e2016c619035a 0x122e04082a98552) (w 0x1092250c37908fd 0xd9c11144db8326 0x1b5424e855f0c86 0x1f94319819f03ea)))) (q (q (q (w 0xb430c811303ae 0x17fc1d185410c62 0x1a4a111c415005b 0x121404981130d1e) (w 0x88c27884870bfe 0xab415882fc8447 0xb411188388563 0xd9e3e687408447)) (q (w 0xe8e20882590d5d 0x3da271c18b07c5 0x3ca272c0870116 0xb343a344f9861a) (w 0xb409e88048a17 0x4160cf81048a4b 0x44c29285a909aa 0x18342ff80a10c66))) (q (q (w 0x3fa016c02d0446 0x148a07cc0f90dfe 0xd4c2e04223815a 0x121c32281b089ab) (w 0x1a9c27884eb045a 0x8e405841b1882a 0x8e619482e28163 0xb8a088c0ad0221)) (q (w 0x4e2194c2cd014e 0x48a09cc3790d3e 0x85c30b45238c72 0x1f9431944198832) (w 0x169a20cc4190c32 0x1a4423e4525874e 0x130c310456f8b7a 0x79c253860a8b0f)))))) (q (q (q (q (q (w 0x1f9426186210832 0xb8c013858e8833 0xcc4088876b01c6 0x1f9420c856e894f) (w 0xe84310441985aa 0x10642d384090adf 0xc0220cc41d0fca 0xa041a0458b8196)) (q (w 0x934006458f84f2 0x12040ae45698ad2 0x1044399867d09fe 0x20441bc880d0dd6) (w 0x21c24244819012 0x160c36986348b8b 0x16dc1d085908b07 0x11fa2e7c6e50cda))) (q (q (w 0xfd41f98681046e 0x7141a782f48bd7 0x14042118389095a 0x16f43848503099e) (w 0x71623385bf08d2 0x91413982bf0a1d 0xf3c0e783eb071a 0xe842c88067018e)) (q (w 0x141c25585030972 0x7120e7c5bd0e12 0x16c416381cf0716 0x16cc1cf85af0bd6) (w 0xe8433a841d0816 0x11a423385bf0826 0x134407f41c58b9e 0x1a4283806d096e)))) (q (q (q (w 0x2741a180db0c6a 0x3e20e7c0190e96 0x1be037823f0456 0x181c19a81cf0152) (w 0xde42de856709aa 0x1e920e7c5910326 0x3fa115c27d066a 0x18a4015837f0f2e)) (q (w 0x8ac303847f064a 0x73c06580d30032 0x1f3c16f874104b2 0x1ffc20484670b7e) (w 0x16dc26183bb06f2 0x73e2e78469038a 0xab41e581570dc1 0x8ec314826106fe))) (q (q (w 0xde41b3804708fe 0xcd4037427d8012 0x1392037c37904fa 0xdfc14982990f2e) (w 0x13fc04585230bba 0xd9c069804700de 0xeec1bc87ff0812 0x11a40e285b70986)) (q (w 0x90a037c1cf0b9e 0x1d041358261071e 0xa9c0a6427d8e3a 0x4dc12b86e104e6) (w 0x2b404e824309fe 0x119c23f827d01b6 0xeec1bc87ff0812 0x11a40e285b70986))))) (q (q (q (q (w 0x9f603781cf0b9e 0xc4024815702b1 0xde411a829304c2 0x1f443b9438984f2) (w 0x9f413c814d0712 0x1ffc20485cf08ce 0x73c0e285b706f2 0x2a441080da839f)) (q (w 0x130c1dd806f039e 0x1be0e285b706f2 0x16d20e2c0a901b5 0xb54421840b0f4e) (w 0x125420b41cf8b7a 0x16f4234832f04fb 0x16d42d781cf0b62 0x1c05e41cf873e))) (q (q (w 0xe2637285b6817b 0x16f42da8469039e 0xe2e38586e0839f 0x98a1c6c84d0c0d) (w 0x21221c7c7510e9e 0x12041f443bb857e 0x16d41dd850e879f 0xad42c286068777)) (q (w 0x120611b84a087d7 0xe2224ac6490c81 0x181c15a85af073e 0xeec2dd8369051a) (w 0xe2419285208713 0xe261dd85bb00de 0xeee15382a30929 0x9221c4c3890b69)))) (q (q (q (w 0x1d7c21e42498816 0xe241cf86a0887b 0x114a24ac5b10596 0xf3c2dd43e787ce) (w 0x8721e7c435039e 0x61c1cb401f803e 0xf8c208825306f2 0x1743b2421d87be)) (q (w 0x12861bc86ea87bf 0xb9a10dc25f0435 0x89a173c2cd014a 0x9243c88377010e) (w 0x3e00780bc810f 0x1b2205ec43107c1 0x10ac22f81df0312 0x1e34043869c8313))) (q (q (w 0x119c21940878592 0x24054822a83bf 0x9261bc87328457 0xdde01582950485) (w 0x16bc2a780ab0a5d 0x169c0eb853e8867 0xe5c13585dc895b 0x10241bc81450292)) (q (w 0xdfc0bb81c0828b 0x1bbc112411f823e 0x48403242258702 0xb3c2604225844a) (w 0x28c05a80648973 0x14c410285328147 0x13061d685ec816b 0x1822267c2bb0b4a)))))))) (q (q (q (q (q (q (q (w 0x114a268c5fb040a 0x13c425b821907ca 0x108c3aa84e90cae 0xf96275864503ea) (w 0x4840de81a700c9 0x11940c444e58386 0xb4427f4503866e 0x4e61c381388a47)) (q (w 0x1f6a1c1c3550705 0x11a4224456788d2 0x5f6167817c8893 0xeea2c5c2d10b15) (w 0x1e5416943bb86be 0xa1615b828485a7 0x9921f5c2b907d5 0xde40ac42658af6))) (q (q (w 0x15ee32d853c82b3 0x20403d817f00ed 0x16461d585a682ff 0x22e7c39d0c41) (w 0xed410f848d0006 0x8b416d831f063a 0x18dc122829f0786 0x99c16382050f32)) (q (w 0x13a426684eb0cf6 0x16840638091082a 0xde41028591073a 0xd0c37340019016) (w 0x11fc1e18011048a 0x4353822d1006 0x81420a84e9099a 0x7ca000c80b06f2)))) (q (q (q (w 0x8b416c862708f2 0x3fa001c1f50c8a 0xa601480f902e2 0x5c614c817901f1) (w 0xdfa0f9c63f01f1 0xc6c014821f82e2 0x6c4049800305b6 0xde400081ad1006)) (q (w 0x19ec163880b0b22 0x6102841509d6 0xe27884ab0e61 0x7cc00181170ee1) (w 0x1d2418d82bf02e2 0x1e64116824505b6 0x1c0408380bf039a 0x1334275867b058e))) (q (q (w 0x264102841509d2 0x6c42e740038002 0x8b413882571022 0x27405486a700ca) (w 0x81404c80030126 0x172c001c00100ce 0x1c4429582208133 0x15240e8811b0732)) (q (w 0xc000837900ce 0x67c01b41cd8132 0x25404b8107017e 0x7342ae81b10126) (w 0x133427884ab04ce 0x4102841509d2 0xe04c83870006 0xf2c0498499023d))))) (q (q (q (q (w 0xdfc11682350d4e 0x14a41bc811b0c56 0x105427884ab0b46 0x16340008003040a) (w 0xe12287828003 0xb6c16e8437003d 0xde2a285bc803f 0x7a04cc20109d5)) (q (w 0xea42f7401f850e 0x47e0068064820f 0x212408d80a303f5 0x104c267819d033e) (w 0x49409a81330d96 0x20042558003072e 0xde4206841509e2 0x104c00584cf0f0a))) (q (q (w 0x1c6c08340038002 0x40018839040a 0x6c632e86328007 0x7e43e281690da9) (w 0x13ac32284f1090e 0x73611d838082d3 0x7ce06580cd09ed 0x7e620883790cf9)) (q (w 0x11fa0fdc3a70bcd 0x8061bc82e9052e 0x1f1a143c66b0b5d 0x11f214fc5af03aa) (w 0x16bc234829f0166 0x38c0128220853f 0x12ec21981c30ed6 0x16bc0ea81ed0a9e)))) (q (q (q (w 0x1fc429d85e885b3 0xa7c2cb819305b2 0x85c2f884690bde 0xa1e14385af03aa) (w 0xc5214fc3590c59 0xaf42fc42d9814a 0x1c4c2c4837305bb 0x1f9405681d8862b)) (q (w 0xc5430182050bee 0x17da18ac33708d2 0xa1218ec2050142 0xa1619b83730e26) (w 0xc74301825d0bed 0xdb415f878484bb 0xc74301825d06a6 0x1e1430f425d866e))) (q (q (w 0x1c4c1b68469057e 0x814301833706a6 0xb7615b82dc876b 0x11a430f829b0f09) (w 0xdb41b983570bf2 0x180c19b83b505ba 0xd5c1b6429b840a 0x187c12e83b5856e)) (q (w 0xa6c19b828508d2 0x13c098814e84bb 0x7fc18a837b0f72 0xa0c224844d088a) (w 0xb7405b842d0e7a 0xdcc1fe82d9098e 0x180c050861f08d2 0x15fc14d85f704ba)))))) (q (q (q (q (q (w 0xae413141ff866e 0x9e41b584ef05f6 0x146a12ec3fb07e2 0x5a420a41ff83fe) (w 0x56c0b0819882d3 0x98e37286208333 0x19ba141c0c70c15 0x18cc31087150e2e)) (q (w 0x182c2d384750ffe 0xa0e2fe853f0506 0xa16261839f0c41 0xa142f785eb0839) (w 0xa0e25681e70506 0x10642fe82170361 0xe9c2c341b183aa 0x1b942928620850b))) (q (q (w 0xa6e141813d0182 0xb8c01483ff043d 0xa6c10fc0ad0662 0x14fc141813d03aa) (w 0x6c401b429b8bfa 0xa6c14240378a7e 0x114a01bc283006e 0x16520d8c393079a)) (q (w 0xe841314285818e 0x132428f42638506 0x15d426c81ed0a26 0xa6e05f80cd0196) (w 0xa6c26a85d50de1 0x98c20583690326 0xa1431942dd8506 0xd3c305826308ce)))) (q (q (q (w 0x182c13184670c66 0xe842c3428585ba 0x73e0e781d50506 0x9141de4285850a) (w 0x1c5417a851f048b 0xb1c01b85ef0c16 0x12a426b82850c16 0x119c31981cf0c9e)) (q (w 0x3ca16ec263017e 0x1ac40c80f702b6 0x2a428f832500ae 0x33406584d90536) (w 0x15d40f6851305ba 0x64c09e80bf039e 0x1e8a079c2850506 0x3fc0f0808f030a))) (q (q (w 0x19fc034806d0eba 0xe842ae8621013a 0x1f0c17f85c306ca 0xa0c09e84d905a2) (w 0x13541318467035a 0x1bc2034c40b01e6 0x174378418580a6 0x1a6141818500d2)) (q (w 0x15bc3e783ff0435 0x30404e80a909b2 0x3cc14180e101b6 0x712034c06904c6) (w 0x95c26c405d80ba 0x17406d8273013a 0x17743f78028830b 0x13640d1826b049e))))) (q (q (q (q (w 0x1ad40c2805301ae 0x102420e83790182 0x3cc1428283027a 0x182c01b85ef035a) (w 0x98c233863300d2 0xde0e782830ade 0x302034c3ff06fd 0x17f420c81d5043e)) (q (w 0xa0c09e8263006e 0x9840a640378a7e 0x46008856881af 0x3ce16583210de9) (w 0x185c01b80030c5d 0x9e400387f4830b 0x7161bc814d0e82 0x3e20e7c2910ee5))) (q (q (w 0x1dcc1bf8377022e 0x13620f0c37902e2 0x87e39c86ab0ed6 0x130c130c5910c5d) (w 0x75413042638c42 0xa0e2e7862e84c3 0x744071856b0f61 0xe9c13142858166)) (q (w 0x169c059821f0bde 0x87e1428261050a 0x61430583630505 0x7443f0821f0bfa) (w 0x46c057809f09b2 0x41c0e8806701c6 0x9843e9862e84c3 0x98e06685c884c3)))) (q (q (q (w 0xa0e06582d10e5d 0x18ba130c2610b21 0x61430582610eb2 0x181a10fc21f0bfa) (w 0x14a2130c17d04b6 0x17c13a406f80de 0x1bc2da42858476 0xa46054883280df)) (q (w 0x1bc2dd83cf1091 0xb761eb85b48537 0x1bc2dd82b51091 0x103420242ff8b6a) (w 0xb2c18c85b7011e 0xbfc3038431092a 0xc2d8838905ba 0x16d403785bb0b66))) (q (q (w 0xb7415c884885bb 0xb7603785bb0b6a 0xa1419686c109fd 0x2044240823701e2) (w 0x16c41f488091092 0x1bc2dd85b30006 0x3c62df82dd0b6a 0x3c42da83eb1091)) (q (w 0x16ec408806f0b76 0xa0405e42dd80de 0x19041e58068817b 0xabc0ed8197028e) (w 0x1ac37b80e30102 0x181c27f80570152 0x152419a832504c2 0xd64037828306da))))))) (q (q (q (q (q (q (w 0x16fc078840f0b6a 0x143c16e8529086a 0x1a614d85bc80af 0x8cc136405780ae) (w 0x10d424085b50572 0x1bc2dd884900d2 0xa14291884480d3 0x104437583eb029a)) (q (w 0x1a42d880030b66 0x16ec404884906f2 0x15c22785b500de 0x15e03785bb1022) (w 0x3cc1c682cd09fd 0x16cc00185b109ea 0x2124129824f04ae 0x16d403785bb1012))) (q (q (w 0x1bc2dd881100ae 0xd541ad873680af 0x5f4085801280d3 0x1034218845e80df) (w 0x10a40d081dc81e3 0x37403081da8217 0x30c04d414781b6 0x7408a8493091e)) (q (w 0x26e066821a803b 0x30e30581850bf9 0x19208ac35d0179 0x17ca05bc0b7014a) (w 0xd742e041a187da 0x98c03241dd881e 0x98e3c5870684c3 0x629880010a65)))) (q (q (q (w 0xa1630680030bfd 0xa6e2a980030aa1 0xabe39b80030d0d 0xb7630180030bed) (w 0x9fa17fc21f0a7d 0xc7430143158046 0x1afc3f581c48633 0x1b840ac870b0e9a)) (q (w 0x1b9423383790812 0x6e40db80fe82b3 0xf2c14b82930bba 0x8043b941b78532) (w 0x130c3d982370372 0x109433887548403 0xa661e58030852f 0x48c13c800701ad))) (q (q (w 0x1dcc2ee847f02ea 0x1f0206bc3790812 0x8fc006427988d2 0xc7601b8616847f) (w 0xc601882930531 0x1d0a14cc2bd06e5 0xffc17d830101aa 0xb7e20482df04a6)) (q (w 0x154a0fbc1f70935 0x15021adc551040a 0x7542a043638ffe 0xf43ea43658986) (w 0xde424481a3030e 0x55c01880d6807b 0x15da018c37902b2 0x5642ee837f02ae))))) (q (q (q (q (w 0x67c0d7811306f2 0x35c3d5849c81af 0xc402b860d03ea 0xd8c1b285410c32) (w 0xb543068205030a 0x35e23686e48063 0x56637483630b51 0x7e40a281330fa9)) (q (w 0x94c09c841d0622 0xc6204803102b2 0xc42ff802d0f65 0x134114402d8dd2) (w 0x1efa018c0db0522 0x1be42a0404d86a6 0xb6204802d0b52 0x7209cc1f50f11))) (q (q (w 0x9ca00ec4ab0322 0x5161388395102e 0x13cc09286570361 0x56621186970d6e) (w 0x121c10c801d035d 0x153200ec19f096e 0x10e431a847b0782 0x7427d850707de)) (q (w 0x67c0488387058a 0x760fa84770846 0x12ac27082ed0c9d 0x160c27d84f306ea) (w 0xc6c198869702b2 0x108c0cf801d05c6 0x15c0fa84770126 0x3bc19087a8803b)))) (q (q (q (w 0x14cc16483a30d3a 0x7d423b8093003a 0x11a4233831d005a 0x14c402b8535082e) (w 0x10240eb81d30a72 0x198a00ec4c3027a 0x8441a3834d048e 0x67c04887d70396)) (q (w 0x68e3ff8534830f 0x7402b85450059 0x6c43ff85328363 0x128c0d184090d06) (w 0x3d40b885d28347 0x4940a086dd094a 0x7d423b80930846 0x7e40f040f580ae))) (q (q (w 0x24c16b80f5103e 0x7416a84c308ee 0x7d40d1881f0636 0x207c18e852100ae) (w 0xb207ac4a30a6a 0x14d407a81418e06 0xb41bc815881eb 0x7d40cf84090412)) (q (w 0x14d407a84a300ae 0x12e40f1877a82b3 0x73c33041b186ba 0x1a640d887a9078a) (w 0xde40d184090ea6 0x6a43d141b18492 0x31400241a9885e 0x121c32781af0366)))))) (q (q (q (q (q (w 0x160cf80910956 0x132c28383e705b5 0xe4c0bd83cd000a 0xb440d4815d02c6) (w 0x44c11686290106 0x10241e286d90ee6 0x14e400e84a300ae 0x68c250837901ea)) (q (w 0x14fc0d8802d0492 0x14d2002c00b02b2 0xe4c1ee87a904f2 0xb440d4815d02c6) (w 0xde4204811d09ce 0x2c12481a30942 0x6a40ae81f88107 0x92400482d10486))) (q (q (w 0x58c0c083928013 0x15e429a40f582ba 0x5842178521040e 0x24273802701ea) (w 0x92400280830bba 0xb5420483790942 0x14fc00e800b0346 0x494182400582b2)) (q (w 0x2632786dd017e 0x192002c7ff0009 0x804361401d819a 0x149c40f84c303b2) (w 0xedc3fa4083800a 0xdfc1bb81210372 0xe2a07ac3790ee6 0x71407a81b702ae)))) (q (q (q (w 0xf207ac3790812 0xde420486e10e16 0x1ea4189836c807b 0x1fbc11a826901f6) (w 0x1d041108773049e 0x55c09b81b70146 0x102407a8711007a 0x113c2618379000a)) (q (w 0x15c0f685350106 0x50429f852103ea 0x14362403d8a6a 0x152c2b684b08107) (w 0x20c18885330af6 0x142938413007a 0xf629a881f0a6a 0x194430083110df9))) (q (q (w 0xc7421284b10c86 0x130c0ea80570f76 0x1e1a041c59d0326 0x61c252831f045e) (w 0xf2051c2c70ca2 0x35a041c0050106 0x4fa06bc083086a 0x11c1b340f5833e)) (q (w 0xac03882290062 0x1ebc14980ff02f2 0x116c17483fb07fe 0x1554056833d05b2) (w 0x7b420482050bea 0x66415488188057 0x3dc37d84f902b6 0x1324035832b067e))))) (q (q (q (q (w 0x3540f980cb0a32 0x9c3b9403181a6 0x2a43de80db087e 0x167416f86fc808f) (w 0x18c37e40718c02 0x1f22038c59d00e2 0x1b3c10d825f07fe 0x11c3a5807101b6)) (q (w 0x1b9420e85550062 0xac30081ed0812 0x15c0ce85ac8057 0x2fc0f9864f0392) (w 0x1bec1e287728063 0x9642e0874b047e 0x15c2e680090062 0xde42048759082e))) (q (q (w 0x4943ef84568013 0x102438282f08063 0xd0c01886dc808f 0x18043ac800900ae) (w 0xb42048379008e 0x86425886570c86 0xc742ce802b0326 0x2c002808301ae)) (q (w 0x644234009807a 0xcbc0068013002e 0x743a540198666 0xf440938288803b) (w 0x1a9431a84530dba 0x141c04283b10c86 0xa5c25884b309f6 0x64c26d80f50aea)))) (q (q (q (w 0x11dc0cf84230122 0xa4060402b83ea 0xc6c1bc86e506fe 0x108c3aa843b077e) (w 0xc740ea805703ea 0x6bc118812e8053 0x121c32b864f0dba 0xa427d84f30956)) (q (w 0x7d423b80930056 0x130c0ea8057033e 0xc7404883870846 0x1401e8009103e) (w 0x15a002c0090282 0x32c3a5400984c6 0xb2c11c401d803a 0xae38e872c8053))) (q (q (w 0x1f2016c8270e89 0xc63bf83e30316 0xae415a85b91075 0x95c38e8270807b) (w 0x1c6006882e808f 0x20e01d80450289 0xc94042c013023d 0x21206ac3350fde)) (q (w 0xd7c3644085802e 0x4c03840d787b2 0xc9c19c808480e3 0x47e15c808481ef) (w 0x212090c1f508ed 0xa641b7810906aa 0x3ac41480d4825f 0x74c02b40eb88ce)))))))))) (q (w 0x4fe19882d8826f 0x1bd413a82cd0079 0x16a20a0c23701e6 0x20da0a2c59d0e06) (w 0x159800a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8301998720051278184569),(1,123703179010133),(2,2040039),(4,64987621964039613358063668),(5,163),(6,119860593524869),(7,810733705035423879),(8,557140121105158536195325837469),(9,119860593524871),(10,9150490383051354456212),(11,119860593524883),(12,1139534415615705294),(14,8523395679379461972100),(15,4650222659586080175619220846754989846456549448),(20,120410818715796),(21,9076838540037796208775),(22,1013429776416292997),(23,1017930077441392789),(24,9372022464118428672140),(25,9298041808846465335429),(27,138555177050236),(30,68010121084113462272213138),(32,13825794191),(35,9076838540037326405767),(38,8302039254097997709509),(43,1474612),(46,905309847033135237),(50,9798992004),(52,9408852910117939150934),(55,9076811512392852275335),(56,981900731069595794),(65,8523377657286786998407),(66,14631420108),(67,9187478468785342161058),(71,12081062043),(72,67),(76,13909408032113662918716),(77,1040449725516685447),(80,139102516093015),(81,37782842964560689859362869),(88,959382182840967301),(90,139102583947416),(91,117108525670534),(93,7859209291242790887558),(94,9445881518899636977883),(96,9482761497894420971673),(97,138552828133500),(103,83573018247301),(106,123709890871453),(107,77380661434359820211380431),(117,1148554809278275741),(118,1013428127148482695),(119,117112082899092),(120,9445881510652762874046),(121,123709756711113),(122,238048294379561),(123,139103053717710),(124,76170444013856571673182348),(128,15237560077027937501207),(129,71780786478922563354044984573366018054),(130,68727597342756),(131,138551887888505),(132,140752589652175),(133,1878070867628875802),(134,14021056788617746817097),(135,1148541614467727558),(136,1013427027301343385),(138,9445881518899636953303),(143,1013429776953229513),(144,69827377405972),(145,810742502202318980),(149,572024229797994543),(150,463918595878305799),(151,1153061707440685201),(155,136901614182452),(156,169333179719700),(157,126455716831366),(159,123709353599123),(160,8302025742198798303368),(162,136900472979496),(163,9150395792615571357841),(166,9372054001961546662086),(170,32038674249289998237212676),(172,16711745704),(175,1148557009174143191),(177,102266259734690),(179,1072076023511010966559896256518),(180,572025880273395757),(181,9445872477612233072813),(184,9298226487219660759188),(185,9408979015306290380975),(190,1108009218089869447),(191,7674773355910401163398),(194,138546787311701),(196,77380661434359819607441570),(205,68723033841702),(208,117661972291668),(213,4685896366076104933396),(218,14095024016102882517052),(230,124258304163973),(238,140202431144086),(239,140204444491991),(242,69827377963111),(243,16711868600),(244,8120885298),(247,9445872497402972487837),(251,15089999660526044921902),(252,127008023060646),(253,123158724927529),(254,633902378470167534939766292628),(255,1139537164662710374),(257,9298280533713791295624),(258,16979255381),(259,1139514621251829917),(262,138551150149788),(266,2080959),(267,140204444491960),(269,1040449725516660871),(270,1144045711421718729),(271,138550613057660),(273,1013427028240867481),(274,8338887687554022391942),(275,896305396087570564),(276,950348591616016516),(277,1013422626637553797),(287,119860593467525),(289,954875284611965060),(290,936859233680498759),(293,4612240021110173220910),(296,65894131933376791251583111),(301,999917328669024391),(302,633901168695811224612172914893),(304,7933005276385547272324),(306,9335016388728769028249),(315,15053020595190753755202),(317,923326993851793540),(318,1153058408570200265),(319,932334193106534532),(321,1148541614467260563),(322,9371959417022582866041),(323,9187491968584946090036),(328,707149264204210309),(333,1013427578130890873),(335,1148557008301686999),(336,115465033918169381509677135),(338,1153061707440685271),(341,6789163017632228638855),(343,68010121097625910757654649),(344,131406069620886),(349,13423149177),(361,69827377815605),(366,8486515701484524347494),(370,7895967656007152246870),(371,990909029500035219),(375,563016480049553468),(377,2535563671855448907461402672087084),(379,122608969900183),(380,1013427028241186973),(382,122060220711062),(383,16912916604),(385,1013428127551529110),(387,1040449725718405270),(391,1040449724912705683),(394,7637681711578803675270),(395,1040442027995627655),(396,1139537163924217958),(398,16913473660),(404,120960574726291),(413,959379434061930644),(429,139102583947420),(432,1148557008301646014),(440,1387190602873348146),(443,116561655931021),(449,140204712927451),(455,631423777459952433327421112520),(458,130857387475110),(460,99517144965267),(461,8781690632659889864870),(465,1040455223410835663),(473,227056332455986),(474,1013430876867518609),(476,208915598762037),(477,1153061706769506511),(478,936859236700463249),(485,138554371571884),(495,7785431311701242953865),(496,77380661420849021262217422),(498,207266465685557),(502,1040471),(508,990910129816969369),(514,1126035162276708530),(525,1139547610023649464),(528,1139534415213011092),(530,175930249486384),(531,572025879065493545),(542,14020408291714566684732),(547,1720444884832018526),(549,1139540462795194525),(550,9445872500151751557277),(552,139103053611080),(554,680113371110629461),(556,1139528917520589001),(558,905324690440093841),(569,309517049787010546424902369284),(575,138553633374404),(577,188574767759382),(578,118211795820692),(579,3547445),(581,932341889620869256),(584,1139514621721690274),(587,139102516387987),(591,32988905996308),(595,68009936495049693761577108),(597,3547447),(599,101165338615944),(602,2629753),(603,3547457),(604,9335160511064878801074),(606,756685010740740136),(607,97318457409577),(608,136352864600105),(610,262470492037476332793191841836),(612,8117414155484079988869),(615,16644636840),(616,1139547059529613432),(617,74959193782879369118662776),(619,3514711),(621,175930249486377),(622,64987400661665223802036359),(623,1139534415078768788),(625,139654017433743),(626,846777897163325574),(630,563017031751532604),(635,123155101302916),(638,3137857),(641,77078356160943125211398301),(642,117111478493331),(645,117111143178387),(646,11275468849),(648,9408852908469007302810),(662,1117012568181407864),(669,572025879065493552),(673,1121513417351659673),(677,21475328041),(684,1013431976714641553),(688,9187514494832574906515),(690,139103322218580),(691,1139547610023633044),(692,8043748802220925706402),(696,9335178530961348853917),(697,9445881522749001416890),(698,32988905996310),(701,123705259704440),(702,8191322753158112985223),(704,122060220211335),(706,1040455223679312073),(709,1108003719121936531),(710,8120885301),(711,1135030266232430748),(713,120960709206217),(721,15436284025),(725,990910129817165977),(732,1013429776953188487),(736,1108007568822427798),(738,968391031363133587),(739,1148536116574019785),(741,15436316793),(744,1148557009039925468),(748,1116972980930379896),(749,15034024057),(751,9150292209824074612856),(752,130857387614409),(764,1035947774888738918),(777,20804984885),(782,981897982156013608),(787,1711436585126035509),(794,210015244755038),(798,959381083329470617),(800,1148536116574019782),(801,3383607),(802,3416445),(803,210015244730471),(806,8117549263472565567628),(807,20804182038),(808,20804460597),(809,9445872506202152755387),(810,1148539965200285846),(811,3383679),(814,8523538517),(815,968391031363379333),(818,1153060609405583580),(819,69827377963118),(820,990909030104211609),(824,3121473),(825,13423018105),(826,833250051756556328),(827,6247145584145743035067464222392326),(828,20737073190),(829,3416405),(834,1139534415481462938),(836,7933005284632488460420),(837,136354474942517),(838,117112082866324),(842,1153058408234393753),(843,1711437685778513980),(845,9076838540038265684103),(849,112713432350856),(850,3416373),(854,1148557008301629628),(856,9445872513899069612189),(857,1040445326731427912),(861,15168315597),(862,905324690708570245),(867,210015244755054),(868,9445881522749001547998),(870,95668719894569),(874,169328817643556),(875,139103389196489),(876,139103389196452),(877,9335160511064274591891),(878,20804182054),(886,1112492474403037348),(887,124259109470341),(889,117111948648584),(890,120960574963913),(893,123159933731020),(897,17114800353),(898,136905707921561),(903,210015244755031),(905,1153045214363574429),(908,126457259958313),(911,959382182505652377),(912,1022420481855627428),(913,936859236700463237),(914,9113646445497033334948),(915,968391031027835033),(916,1013430327111630998),(917,1148541614467629206),(922,9150598491985956544632),(925,1040449725382860936),(927,60150036978056947540492422),(928,9076838540037124849798),(930,114362699792517),(935,1108007568822427783),(936,140202431144134),(939,1153045214095073481),(940,136903627546777),(941,1139534415078654100),(944,828746454008995973),(945,828748653367795845),(947,1139534415213011140),(948,15436873849),(949,101165338624135),(950,16577495204),(951,1139534415213011077),(952,15839584420),(954,1108003720128938134),(955,120960574890132),(956,120960709206212),(958,9150598490336890331256),(959,139654017433777),(960,68010268698596799529156752),(962,15436677241),(969,990909029500035205),(971,138554371571901),(973,6641530511650326749316),(974,1148544913740849359),(975,1148544913740783817),(976,846776247090618516),(979,139104933036257),(982,936859236700323973),(985,127007888842916),(986,138551150149807),(987,9076838540037863366854),(988,837766848812695697),(989,17114833145),(991,119861063303365),(992,1153060607929049303),(993,1108003719927685270),(1006,135803981865124),(1009,8120582182),(1010,139104932864184),(1011,950360688592978068),(1012,9298176937179540332708),(1017,117112150016197),(1019,1148557008704381135),(1020,9408956494009484279928),(1021,6789090944640732332085),(1022,74961702832839809687953528),(1024,13423050873),(1029,15436415097),(1033,136354877866057),(1034,138555042660548),(1037,9076870067985174896847),(1038,1153060609606656157),(1041,122608030015634),(1042,120410550632592),(1045,15436677161),(1046,136354877866025),(1048,139653412798505),(1050,15436873769),(1051,15436677288),(1052,139651399532665),(1055,114362699776135),(1056,116561655308372),(1058,9076811512392852299977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596662,get4 s2596662 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596662 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xd7c32082ad0d91 0x2b4346415d881e 0x191433d801e82f3 0x3cc30e401f858e) (w 0x60626782b9056a 0x48a0c3c80b0b49 0xf2419684bd0652 0x9d41be847f004a)) (q (w 0x60411b87b306f2 0x1372012c5a51016 0x94267418b849a 0x66638185a4804b) (w 0x15a05cc0b900ad 0xd741c740ab8156 0x69c02b41a38502 0x6a60ea8056834f))) (q (q (w 0x15a0d8c1bb00ad 0x6f402b41b3837e 0x2ce0598056836f 0x15a0dcc1c100ad) (w 0x27c02b41bb8386 0x29e0538056813f 0x15a057c0af00ad 0x46402b41bd83a2)) (q (w 0x6960d280568233 0x76208dc11b00ad 0x6b40ed41bf835a 0x48e0d681228383) (w 0x82a0e1c1ad0419 0x19a402b41c5835a 0x73e10180568397 0x15a047c1ad011d)))) (q (q (q (w 0x1c7c02b41d18e0a 0x756393805683a7 0x15a0b5c16b00ad 0x1c8402b41d98922) (w 0x786358805683b7 0x15a0f1c7a100ad 0x6b43da41f38d2a 0x80e32f80568403)) (q (w 0x15a104c5ab00ad 0x150c02b420b8732 0x2ee05d8056841b 0x15a108c6ed00ad) (w 0x7f402b42218e4a 0x8be0d6879a83fb 0x15a00ac1ad0029 0x6b407c42318eb2))) (q (q (w 0x8e6285805681f3 0x3a112c22500ad 0x139402b400f835a 0x5c60d68170848f) (w 0x15a10fc21f00ad 0xbfc02b42498fce 0x51e0d6814680af 0x6b62fd80050bed)) (q (w 0x180a0e6c3790399 0x9362cd80050742 0xdca08fc2b5023d 0x1d5c39a87130ffa) (w 0x8941ff868c849f 0x9b413a803f0176 0x7c40fb40bb8472 0xbec1ff879e83e3))))) (q (q (q (q (w 0x171a0fbc2530822 0x8c11342258592 0xb3401e826d001e 0x1bd411b81410eee) (w 0x29413d400f81e6 0x1ca400940238f26 0xc0a009c2550606 0xcb419080170b8a)) (q (w 0x160418a40178b26 0xb2411b868d04de 0x21408f856906ae 0x164c19683210016) (w 0xccc2b44017802e 0x8140c2403d8646 0x50610e85e0814b 0x156a0c2c3f70365))) (q (q (w 0xf4423942278536 0x2a404e827a84c7 0x9e61d7859a84d3 0x73a126c24d0c11) (w 0x182c169820b05ca 0x107c20e846907e6 0x9340eb82170c1a 0x180430480050c06)) (q (w 0x91e3b58246839f 0x78e0e781e304f1 0x78c126c0ab0aa5 0x2ac07141e383da) (w 0x145c2a9806304f3 0x3620f1c1e30bca 0x36610582e5049a 0xb9406c82ab01a1)))) (q (q (q (w 0x73a068c11b0416 0x3442cd854b096a 0xf7c37940d183c6 0xd0206cc5050016) (w 0xa8c03841e3851a 0x8dc1be8271051e 0x2c1ef82cb07fe 0x942038c0d90a0a)) (q (w 0x8dc079832d0b72 0x141403280530dea 0x78a06cc0710162 0xbf413780f70612) (w 0x14c06682550316 0x1e408b80728317 0x8540f587b9029e 0x100423881c3017a))) (q (q (w 0x11fc184830d0616 0x12402182c3102a 0x9c42c7828d03c6 0x104c40582650c7a) (w 0x14c18b81d30016 0x141403280d90316 0x1c40bc86f50162 0x105c30a4049846e)) (q (w 0x1cc060861480e7 0x10742388072817b 0xa8c07b8815017a 0x12411b817901b2) (w 0x9c403886f5051a 0x2c4282806500a6 0x14c13a823700e2 0x2c411b850500ca)))))) (q (q (q (q (q (w 0x191421e404980e2 0x80c053806480a7 0x47c05d4071890a 0x1ce11b800b01e6) (w 0xb2411140b18c2a 0x2f600b82ba8177 0xaec0c08237107d 0x166c0508413004a)) (q (w 0xdaa012c59d017a 0x12429340bd823e 0x942d28005106e 0x5e61c38836804b) (w 0x19d4055845d0a19 0x104c29382d30a76 0x91a0bcc1790a8e 0x7d429386750156))) (q (q (w 0x5e40c0c1ed0a8e 0x16720bcc39d0b4a 0xe742d2840b0f4e 0x5e405285a70b36) (w 0x18720bcc0250b32 0xdac1dd83e104ba 0xe1c1ac840f022a 0x131417982ee822b)) (q (w 0x45423381868317 0x16740bc85a9070e 0x166c0018198822b 0x5e42d4859d022a) (w 0x133a08ac0250b32 0x5e608a859f000a 0x16942cd80030b39 0x61e0128599000a)))) (q (q (q (w 0x161408f802b0e81 0x666129841106f2 0x167c0bc81870b3a 0xd4413b4115822a) (w 0x56426741798692 0x1b7401a864e82b3 0x19140c08696806b 0x45418d84470a02)) (q (w 0x51421180050b3e 0x2942ce80030b4a 0x2920c0c0250b32 0x1404323401f803e) (w 0x99c08a831b003e 0x142cf80a50846 0x5140c0834b068a 0x166400185a502b2))) (q (q (w 0x202a00fc59d004a 0x167400f859b0332 0x102c3d3402582b2 0xcd4192861c828b) (w 0x105a0c0c59d022a 0x102c0f381450182 0x149c2ce801f0b36 0x30401285a48183)) (q (w 0x32c39184bc804b 0x6042b482b50606 0x3b40128335064a 0x167400f859b0a4e) (w 0x7e2b1811502b2 0xd6423283830179 0x661918018804b 0x14da05ec39d0631))))) (q (q (q (q (w 0x51429e40c18742 0x1a1404784b8822b 0x14b400285f8811f 0x6061a9852c82b3) (w 0xbf20c3c2a71035 0xf9420a40118022 0x17fc102860c8333 0x79e32e86088387)) (q (w 0x145a087c253021d 0x7a0f5c515040a 0x73c299411b8236 0x26604c84148417) (w 0x6da0a9c153003d 0x69c0d941b78806 0x3342ec409f813e 0x6dc18042158196))) (q (q (w 0xfe06680df007e 0x18620dbc13d099d 0x14400f422387da 0x91e1cf860e80a3) (w 0x32e00280cb0ac1 0x17b2126c0ad094d 0x54400f4251873e 0x946128861e82a3)) (q (w 0x1bea12ec30f00c9 0x1430142658d46 0xe7c1d4861e84ef 0x1474001851484f7) (w 0xd6403442818a2e 0x35e20680d680d3 0x7da0d1c40f0345 0x2c00e41f786be)))) (q (q (q (w 0x28e05180a4803b 0x107c0ebc1d7003d 0x65e0cb801e8513 0x7a0cac195003d) (w 0x18400f41438286 0x19e033801e80c3 0x7a02dc05b003d 0x13c00f405980b2)) (q (w 0x15602a801e809f 0x7a08cc119003d 0x4cc00f41318262 0x4d609a801e8267) (w 0x7a08bc117003d 0x17c00f411d823a 0x5260a4801e80bf 0x7a0dec1bd003d))) (q (q (w 0x52c00f4137826e 0x7e0a7801e8297 0x6fa091c13d0245 0x4f40e0414f827a) (w 0x6fe08d8380827b 0xdf41c081750245 0x5d60eb841c8247 0x19c13841c18816)) (q (w 0x60e0c186cc852f 0xce08e823b0065 0x1f20c0c3570301 0x178a01cc0810072) (w 0x1edc1b6407d8142 0xac3a280648533 0x17841bc821d054e 0x1bea10ec2530822))))))) (q (q (q (q (q (q (w 0x8e427b42a38ea2 0xa437d42038406 0x99205cc0b90676 0x183c12981f70ea2) (w 0x8e61d5839d00ce 0x185c132c1290335 0x101c20b823108c6 0xa9e30a80050c1e)) (q (w 0xaa602f805500c9 0x185400282470bcd 0x5d62038174848f 0xaae12b81350729) (w 0x1bba0eac24103a9 0x9ba156c379023a 0x116411982e103c6 0x89416487510df6))) (q (q (w 0x78c12a807083c7 0x8cc13582a283c7 0xec3ba4225844a 0x894101803b84aa) (w 0x8720f1c40f03c6 0x8963078203861e 0x6ea106c11b0419 0x6ca08cc0af0232)) (q (w 0xffc091426b8236 0x6f40d3826a8247 0xfb40ba861884d7 0x54c09d815084df) (w 0x107420382228277 0x25c04a84728447 0x4e434b82a1025a 0x17d405282c703ea)))) (q (q (q (w 0x191426b85070092 0x129425484ab0d4a 0x6a40cf8611038e 0x183c13782230252) (w 0x66c30b412d800a 0x88c09481a90f76 0x1864002860f04de 0x183c13781fb025a)) (q (w 0x2ac2aa4129800a 0x4b6094868a8157 0x6f40d9819d03d1 0x2ac09486150236) (w 0x4a430a83ab025a 0x8dc09182e08157 0xf7c3d680648247 0x194a094c2d10afa))) (q (q (w 0xdac0068573051e 0x641b0801d0f82 0x361ac840f01ae 0xacc0ae83bb0251) (w 0xf41ac815f0032 0xdfa012c00b004a 0x19201ec3c7022e 0x180206bc05100b6)) (q (w 0x207403441178156 0x1a621584650a06 0x212068c1bd01a1 0xe403f806d00ea) (w 0xaf415b808480eb 0x640c4407580ea 0x1af425782608033 0x14d411c87848253))))) (q (q (q (q (w 0x962328024825b 0x1942e580a90065 0xa0c033802501da 0x4b62d18785025a) (w 0xb720aec1170a69 0x4b60968769073a 0x2120c4c58d0be5 0x10ac0f041c786ba)) (q (w 0x13ac116805283c3 0x9e2029c4150132 0xe0204cc067037a 0x320f4c1dd047e) (w 0x184c0f4400d88ca 0xd433b41e9823a 0x7425581e8806b 0xea420a852f09e2))) (q (q (w 0xde43ce85db06b2 0x59401a41e9825a 0x5c41c2837701f2 0xdc402980950636) (w 0x4140fa81390226 0x103400580690186 0x67c0018091025a 0x13c4243829b0956)) (q (w 0xd60f485db082a 0x94c14b823b04b9 0x732029c1f9026a 0x1b6c034c065023a) (w 0xf40428163059e 0x4cc09a83790dae 0x14c29a403d83f2 0x7dc351808481f3)))) (q (q (q (w 0x41612980670ea2 0x57409680f90069 0xb44041822881f3 0x94c087872b005a) (w 0x1b5c157402d8b0a 0x1444157410f8706 0xe14046808b046a 0xcc0b880db00ca)) (q (w 0xa6c049811301aa 0x67c0338139035e 0x1e7c08780c303ea 0xd407c802d06f2) (w 0xa6a045c00b025a 0xb4033800b0e7e 0x184c09682570016 0x95c045849d0c86))) (q (q (w 0x3e41bc840d072e 0x22a046c035025a 0x23409281350cf2 0xd40168533025a) (w 0x3e4001800b025a 0xbc22081ba806b 0x22e1bc811b06fe 0x10341bc879f0079)) (q (w 0x1e5c0dd403d8016 0xdfc1c0802f0526 0x6f4046c3790236 0x1b640e381fc81f3) (w 0x46c045879d005e 0x6940d8408b86f2 0x414045821e821f 0x22e01a812d037a)))))) (q (q (q (q (q (w 0xd743a780cf0b81 0x1e7436c80850486 0x10341bc811b0702 0x41c09680350116) (w 0xd402b812d007a 0xd7410980f0807b 0xf2c042815702b6 0xdfc0df879d0526)) (q (w 0xd409683790236 0x104c01e843508e2 0x119400c403d82ba 0x1fdc00c408b86b2) (w 0x661ac840d08ca 0x7c0ce81250fc5 0x5dc12180270372 0xbc14983cb02de))) (q (q (w 0xde408d837f0702 0x2c0168019025a 0x6601e8035025a 0xd4013c0d10a65) (w 0x6600c803d0006 0xb442040358bea 0xd400c812d0016 0x33e00c8189007b)) (q (w 0x104c23281e1044d 0x3c601e8035019e 0x3c406780f90259 0x89a078c0190a62) (w 0x3c429884130132 0x6401e8035019e 0xd61bc86d68033 0x6201ec3c50ba1)))) (q (q (q (w 0xe8c04240198756 0x42067c3fb0862 0xba008c35903ba 0xac4045402f83b6) (w 0x1b32045c40f02be 0x7e41bc804707b6 0x11e20782350bc2 0x2cc221803f0011)) (q (w 0x16403240098412 0x5c3b4403f809e 0x1952027c7850032 0x13c4255864f017e) (w 0x16620a80190592 0x1a6a03cc19700f1 0x10140d38065026a 0x1e741c087bf0862))) (q (q (w 0x164156811b06f2 0x64164840f009e 0x2cc077404f8756 0x8c11740598592) (w 0x20c02f828d05c6 0x94c183827104da 0x8e400582330592 0xd7c1ae80850ed2)) (q (w 0x13c1ac83a90bce 0x78a011c3ab0032 0xea42f380230172 0x64027835906be) (w 0x13e1d385ec8047 0xe84041c1ff0c1d 0x1e9c29a40b9800a 0x106c2fa40ef8816))))) (q (q (q (q (w 0x2e407781d707f2 0x164c12340ef8636 0x3c41ab804c81e3 0x14c40058779010e) (w 0x21e23382a4809b 0x6b42fa82d30bfe 0x3bc18e804d07f2 0x2e40e0404d8636)) (q (w 0x2e620587a70a6a 0x70400282650c1d 0x3be05c831d0a6a 0x40a078c1f5084d) (w 0x3d424f812705ae 0x3c40c9819f0336 0x3d604881f50846 0x3d404382650c45))) (q (q (w 0xc7402680050636 0x14da026c0ef0172 0x150207ac00505a6 0x4a207ac0f5010e) (w 0x2a403240f980ce 0x35c07080e3019a 0x3d40eb80f90196 0x2e418e80ef009a)) (q (w 0x1e9c18e404d8636 0x157a054c5550816 0x21c054855705a6 0x134002831b0aaa) (w 0x21e1d081ac809b 0x14f2054c0051069 0x1ac03240b9809a 0x1d601f848b00ea)))) (q (q (q (w 0x1d4040806d0109 0x51a03ac03f0efa 0x18c41a181ab0126 0xd640c0822b042a) (w 0x1340c980b90c2a 0x58425f80388197 0x22441185df02b6 0x32c0f680fd01fe)) (q (w 0xd4c3be831b0172 0x13430a818100da 0xef41ca82508073 0x1ec0bf81430086) (w 0xe403080e10102 0xd5c3be806d0062 0x8ac10a835906a6 0x13405c86150302))) (q (q (w 0xe61fd85708063 0xc602680310a39 0xe8430f87630039 0x2e4018851d027a) (w 0x4f43b04043809a 0x68c0be801d0bbe 0x103c1b685590efa 0x1ee00e827a80c3)) (q (w 0x1a9408581550da9 0x15d40bd84a50322 0x2fc0f682070c9e 0x1ec00d82910992) (w 0x1df42f6868501ca 0x11ac1b686250ab2 0x1474005836f089e 0x1854021831b0062)))))))) (q (q (q (q (q (q (q (w 0x1e200dc04d0172 0x1ac10081c500ee 0x5f4074801d0992 0x1df416785110346) (w 0x103c1b68559076a 0x1ae14180d7053e 0x10c00d86310a3a 0x185418d80b90062)) (q (w 0x6e026855b009a 0x58a018c05f0065 0x2c0ec40338016 0x136005827e8087) (w 0x7ba02fc00b0899 0x2c00740778016 0x1e60058268801f 0x1a2203dc00b0499))) (q (q (w 0x2c01640898016 0x460058010805b 0x9ea005c00b0115 0x80c29e408b8822) (w 0x1d44023852c8173 0x35a05cc0b903ee 0x32e07080dd013a 0x177c04486a30025)) (q (w 0x19c02e8015013a 0x14f42ad861504a2 0x6042ac851c8027 0xcdc00982150456) (w 0x1854128824f08d6 0xc2009c53d0ab6 0x94008821501a6 0x185412880f90026)))) (q (q (q (w 0x46416853d0ab6 0x18542ad80bb0bf5 0xd5c14c40138a7a 0x134a012c41104b2) (w 0x1b6410a80cb0292 0x534296825f0456 0x10441bc808f004a 0x14f4006855b066e)) (q (w 0x3140e4400d8022 0x1a5c27d84ab02ce 0x1e02018c1f5033e 0x1cd4115806b80d6) (w 0x18c41ac879d003a 0x175c00d83790062 0x185429e855b0022 0x840714031812a))) (q (q (w 0xb4400e85df0c9a 0x861d1835704b6 0x127c10d81ed0071 0x85406e80930bbe) (w 0x84296822b078a 0x64c208813d011e 0xde429e855b066e 0x19c426d40218022)) (q (w 0x185201cc1f50d2e 0x20941b6400d801a 0x4c01881208113 0xe42006c00d0c5e) (w 0xe8c1ec825907fe 0x1cd403540138822 0xd6400e822b0026 0x156c008800d0c62))))) (q (q (q (q (w 0x84006c6150a7a 0x60c1cd40138c2a 0x10441ec825908c2 0x184044402186b2) (w 0x33c01087350a5a 0xd6400e80070456 0x4c31780390c62 0x1854008801b001a)) (q (w 0x14f2003c53d0ab6 0x36008800700a6 0x4400382530171 0x144154007801a) (w 0x4600280c0801b 0x1502009c29d0495 0x1f0a00ec53705a6 0x155a010c04d019a))) (q (q (w 0x188c01c862103fe 0x7418e4031800a 0x102c00285350f4e 0x1c0c29a401d800e) (w 0x183a00ec007003a 0xe840e080050062 0x77c15340318382 0x1c00e81c10062)) (q (w 0xfb430440078036 0x7631880070037 0xc60c680750a39 0xdbc1b9828b0ff1) (w 0x4fc0148030809b 0x134232862f084a 0x7432886430962 0x18241988111015a)))) (q (q (q (w 0x14f430a855b000e 0xa60fa80a2803b 0x17b400e85fb014a 0x7600386090c4a) (w 0x185429e80d90bf5 0x189c009843a8063 0x1fe42ac831b01aa 0x63c318808100da)) (q (w 0x109438782bf031a 0x191425885070a3a 0x194425286430956 0x19c01880a503ea) (w 0x18242eb855b003a 0x4e30a853d000e 0x1b1a00ec5ed075a 0x1ea018c21909fa))) (q (q (w 0x1c31784d1027a 0x13600986150a7a 0x1c304813d0ff5 0x156c02681f50026) (w 0x7429e851d00c6 0x141cf85568027 0x136003815c803b 0x11a400e827d0a9d)) (q (w 0xd6c2a980a50aca 0x1340098007063a 0xb4c381855e803b 0x7400980050aae) (w 0x65400f401d809a 0x1e4c091406180ee 0xdec01f806080d7 0xdcc40e82f90582)))))) (q (q (q (q (q (w 0xfc41fa86650212 0x9f402f84170262 0x2dc24b8469066e 0x2b40a7403f8ace) (w 0xdc3f28567007e 0xe842348288807f 0xdc041803f016a 0x4c0028007009a)) (q (w 0x5d42f84037803a 0x75c03d403f8a5e 0x119c097850880bf 0x14dc19882d30a82) (w 0x74009805f000a 0x20ac02fc04d006e 0x17a030c013000a 0x134198806100d6))) (q (q (w 0x1c105405f803a 0xb4c0ba85fe80c3 0x4c00285f70a62 0x188a035c03700be) (w 0x75c065845502ea 0x1ac16980050a6e 0x4c00e803700c2 0xecc27983b880db)) (q (w 0x1ac163819f0052 0x1b401f803700c2 0xb4c2fb40298026 0x24c090403f800a) (w 0x14dc0eb806701c6 0x1fea035c2d3000a 0x1ac2bd81d700ce 0x13400980610052)))) (q (q (q (w 0x20ac014c03703ea 0x98a030c013000a 0x25404b80310192 0x186c01c81210aea) (w 0x3c40c981f5000a 0x3ac4184031807e 0xa4030820b0062 0x740098005000e)) (q (w 0x1e026805f006e 0xc6431040138752 0x1aec0c38084803b 0x19ca014c379011e) (w 0x8c301403184ce 0x8c30c40378c46 0x20c2ab40398c02 0xb9c032403f8c42))) (q (q (w 0xeac003404d855a 0x18603e85e480bf 0x1ae2f280230be1 0x502036c0190bfd) (w 0x1cec15482d10746 0x1c0118585023e 0x168c29980130a5e 0x3a03ac535000e)) (q (w 0x47c196883f009a 0xde411b80f308fe 0x1d417580010142 0x6009852f000e) (w 0x14d400085a3000d 0x87416888448003 0x2007c4110282 0x1a000c0070756))))) (q (q (q (q (w 0x66414240138332 0x1c00080490032 0x1acc15a8272809b 0xaac271804a80eb) (w 0x5404e806504ae 0x193c09280bf00ba 0x19c00384130dba 0x10403f40158002)) (q (w 0x6340f5801f057e 0x19c36a82190226 0x3ea020c0010092 0x7a025c09d01ce) (w 0xaac18b877f06f6 0x112c0258069026a 0x1a94258804103da 0x21400a84a50c86))) (q (q (w 0xd42a9833700ea 0x19c00c804d0c16 0xea408b85e50092 0x32a00ac001000e) (w 0x1b6403c80db0292 0x534042825f05ee 0xa4228836d004a 0x200400985ef011e)) (q (w 0x8c41c841106f2 0xea400080530bce 0xfa00ac015000e 0x5400380370026) (w 0x4c2c680068027 0x1c3c28015870e 0x45a00fc0010092 0x5400f812d050a)))) (q (q (q (w 0x61f68001000e 0x12ac0c581010c9d 0x13c4274831f07aa 0x10540b484ed0cce) (w 0x108c095819f0122 0x180c30281f5000e 0x1c00a812d0c1a 0x6000801f0be6)) (q (w 0x406180150179 0x4a000c007003e 0x1c00082eb073a 0x1d6c3f984de8003) (w 0x602f8000800f 0x6f413581850041 0x75416480b30236 0x162c03240138002))) (q (q (w 0x56208809b04b2 0x5400980490e31 0x75410f820901ee 0x2200fc0010592) (w 0x40f981a90816 0x4c024804e8013 0x3dc0ea80150c3e 0x400482c90412)) (q (w 0x26000821f003e 0x28403083af01a1 0x24024821f05aa 0x410640158002) (w 0x185419781ca803f 0x46c0de8249003e 0x187a00fc0010166 0xfb431883a70fee))))))) (q (q (q (q (q (q (w 0x45c2b380070bda 0x73c02480b3003e 0x87c00480150002 0x1ecc08340078002) (w 0x41a004c39d003a 0x5630b860b002e 0x46c00a82eb0011 0x9c2004c3ab0002)) (q (w 0x8dc038825500aa 0x14cc33980158002 0xeac00380090142 0x409b841c8013) (w 0x95401d8270802f 0x4205823700e2 0x741d385ee803b 0x102c00b80050c42))) (q (q (w 0x5a00fc0090c5e 0x8e29e80218816 0x176411e808b00dd 0x10843b78767014e) (w 0x5401085ed0c2a 0x400f82c90012 0x2405884c0802b 0x20aa00fc001002a)) (q (w 0x5400f8005003a 0x9ea00ac0090036 0xf402187f902e6 0x18c430a832f0d5a) (w 0x18bc05885ed002a 0x14ba004c0010012 0x4dc1cf841d0fba 0x400285370236)))) (q (q (q (w 0x1e00480070022 0x21403283090e9d 0x8240ea8185013e 0x2605981bd0026) (w 0x9a008c6730a79 0x46c00440138002 0x2600080590002 0x1440a5804501bd)) (q (w 0x83c120816d00ca 0x1ec04f81d3034a 0x6f40dd82490366 0x46c00384350166) (w 0x403940158002 0x7e02481b68037 0x7c0048015022d 0x14bc3d985a28013))) (q (q (w 0x14f401880010236 0x2429e83ab0012 0x7400680208013 0x8f43cb400d8012) (w 0x8441f9876d06fe 0x10d408d8137002e 0x1e0008009000e 0x1400686030742)) (q (w 0x6c415400d8012 0xbac0ae8009000a 0x4ea003c007001a 0xca004c06500b6) (w 0x5ac0988043021e 0x4028815302a2 0x5440998042801b 0x194004805b0232))))) (q (q (q (q (w 0x36000809f001a 0x11c129875102b1 0x561d0861f03ee 0x6ea00dc13102a1) (w 0x760008007005e 0x2ba00fc007010d 0x40e840258002 0xa60008042804f)) (q (w 0x842017c00103e5 0x411040318002 0xd600081fc8067 0x15a01bc001050d) (w 0x40d4403b8002 0xfe0008230807b 0x46a020c001026d 0x40de40438002))) (q (q (w 0x11e000809e808b 0x9e2024c0010131 0x4046404b8002 0x11c07680088003) (w 0x6a026c043008a 0x74004802900a2 0x260218045008e 0x6e01f83a50c29)) (q (w 0xa601887e90ed9 0x1c01383f30066 0x72013c0450086 0x1143b8800d0882) (w 0x114000401d8086 0x19743004001800e 0x13e0f385fa808f 0x1140e0846f0019)))) (q (q (q (w 0x892006c44f0086 0x341d685e70036 0x3629a844f0076 0x179c0f8810d02f1) (w 0x195c2f081b50c6a 0xf4c25b867b0c8a 0x13ac274860f079a 0x10540f2866709e2)) (q (w 0x10d4236802f0c2a 0x113c0488535001a 0x11c30880070bea 0x72006c0070bea) (w 0x1342d1401b801e 0x11e3c2802f801a 0x11c007801d0ce5 0x76006803b089e))) (q (q (w 0x14f4004804d0229 0x51429e801b028a 0x34227803b003a 0x13401780228013) (w 0x704128401b801a 0x8400d80470a7a 0x3c00080108037 0x113c00484350036)) (q (w 0xeac004c00d0042 0x14bc01b85ec8023 0x187c01f85368037 0x7600483a10022) (w 0x74002800f0bd9 0xeb4008800d089e 0x1c0d040098012 0x4400180128023)))))) (q (q (q (q (q (w 0x1fa2008c009001a 0xfcc3b6803108d2 0x17ec0208017083e 0x7602180070bc6) (w 0x10400b83f30051 0x12411340238086 0x81401180298a7a 0x24003820b0036)) (q (w 0x6e0068011003a 0x440038009009d 0x761d5801a8023 0x912011c2770c11) (w 0xa0424182f5057e 0x1c29e80c7069e 0x7c1d08023058e 0x34004801b003a))) (q (q (w 0x12c031851a8013 0x155c29b8005007a 0x6c1d08009000a 0x17b400285e88013) (w 0x7400d83a10012 0x10401980168013 0x99c00380430022 0x2600483ad0012)) (q (w 0x132006c06d0bf5 0x640358541001e 0x1852007c013000e 0xb402640118072) (w 0x3c2f686310a7a 0x3e00480110026 0xe00c80030c31 0x18542f682eb0051)))) (q (q (q (w 0x24006800f0006 0x4e1d4800f800e 0x2c01a80250429 0x204a005c35908ca) (w 0x11400580018002 0x3c13380430a7a 0x4c31886090022 0x99c000400b8012)) (q (w 0x2c001800f040a 0x14f40048007001a 0x1c004800d0006 0x9c2a040018016) (w 0x840ae82170386 0x240008041000e 0x14d405580108003 0x3e1d580008017))) (q (q (w 0x3c31880150bd9 0x41d680010012 0x461d68000801f 0x4e29e80190a81) (w 0x3c30480190509 0x3e00380090016 0x5fc13a82950ff1 0xafc03185590056)) (q (w 0xbac140879f081a 0x1e7c06a8379000e 0xe8430f822706f2 0x3400186310bda) (w 0x2c009800f05d6 0x4400080070012 0x1e00080a90007 0xc00280091061))))) (w 0xc00387030002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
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
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h27 h28 h32 h44 h52 h56 h58 h59 h64 h91 h96 h108 h114 h120 h122
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u15 Z780 15) 16) 32)
  have u12 := (R u32 (R u16 (R u15 Z783 15) 16) 32)
  have u8 := (R u32 (R u16 (R u15 Z785 15) 16) 32)
  have u48 := (R u32 (R u16 (R u15 Z787 15) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u32 (R u27 (R u15 Z1559 15) 27) 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2596662 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1543,(R u121 Z2943 121),(R Z4124 u48 48)⟩,⟨(R Z405 u80 80),(R u101 Z1895 101),Z3331,(R Z405 u80 80)⟩,⟨(R u16 (R u15 Z725 15) 16),(R Z2220 u108 108),Z3882,(R u16 (R u15 Z725 15) 16)⟩,⟨(R u85 Z1159 85),(R (R (R u114 Z2591 114) u116 116) u122 122),Z4006,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z62 65),(R u37 (R u1 Z1677 1) 37),Z3105,Z4152⟩,⟨Z489,(R u37 Z1970 37),Z3570,Z489⟩,⟨(R u114 Z929 114),Z2356,(R (R Z3918 u12 12) u14 14),(R u114 Z929 114)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u56 (R u52 Z2654 52) 56),Z4028,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u65 Z126 65),(R u114 Z1758 114),Z3199,(R u65 Z126 65)⟩,⟨(R u27 (R u15 Z524 15) 27),(R Z2060 u120 120),Z3661,(R u27 (R u15 Z524 15) 27)⟩,⟨Z1017,Z2379,(R Z3939 u12 12),Z1017⟩,⟨(R Z1339 u122 122),(R u56 Z2767 56),Z4079,(R Z1339 u122 122)⟩⟩,⟨⟨Z184,Z1813,Z3263,Z184⟩,⟨(R (R Z616 u80 80) u108 108),(R (R Z2164 u108 108) u122 122),Z3833,(R (R Z616 u80 80) u108 108)⟩,⟨(R u85 Z1066 85),(R Z2432 u79 79),Z3981,(R u85 Z1066 85)⟩,⟨(R u85 Z1481 85),(R Z2855 u120 120),Z4102,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1547 u96 96),(R u121 Z3027 121),Z4130⟩,⟨(R u65 Z437 65),(R u37 Z1913 37),Z3341,(R u65 Z437 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z2304 101),(R (R Z3895 u8 8) u12 12),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1170 85),(R u52 Z2598 52),Z4013,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z67 65),(R u101 (R u65 Z1703 65) 101),(R u57 Z3118 57),Z4158⟩,⟨Z496,(R u101 Z1988 101),Z3578,Z496⟩,⟨(R u27 Z945 27),Z2362,(R Z3923 u12 12),(R u27 Z945 27)⟩,⟨(R u121 Z1280 121),(R u56 (R u52 Z2664 52) 56),Z4033,(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z130 65),Z1785,(R Z3207 u122 122),(R u65 Z130 65)⟩,⟨(R u27 Z532 27),(R u121 Z2093 121),Z3708,(R u27 Z532 27)⟩,⟨Z1029,(R u15 Z2398 15),(R Z3944 u14 14),Z1029⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R u114 Z2798 114),Z4083,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z190,Z1845,Z3302,Z190⟩,⟨Z654,(R (R Z2169 u108 108) u122 122),Z3858,Z654⟩,⟨(R u21 Z1083 21),Z2475,Z3991,(R u21 Z1083 21)⟩,⟨(R u85 Z1493 85),(R u57 Z2925 57),Z4107,(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1552 u96 96),(R u121 Z3039 121),(R Z4135 u48 48)⟩,⟨(R u65 Z450 65),(R u101 Z1936 101),Z3491,(R u65 Z450 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z2316 101),(R Z3904 u8 8),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R Z2641 u116 116),Z4017,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1735 u50 50),(R u121 Z3143 121),Z4166⟩,⟨Z500,(R u101 Z1998 101),Z3614,Z500⟩,⟨Z968,Z2368,(R Z3929 u12 12),Z968⟩,⟨(R (R Z1311 u28 28) u58 58),(R u37 (R u21 Z2710 21) 37),Z4039,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z175,Z1798,(R (R Z3232 u59 59) u64 64),Z175⟩,⟨(R (R Z564 u79 79) u91 91),(R u121 Z2106 121),Z3722,(R (R Z564 u79 79) u91 91)⟩,⟨(R Z1039 u116 116),(R u15 Z2402 15),(R Z3950 u14 14),(R Z1039 u116 116)⟩,⟨Z1434,(R u56 Z2814 56),Z4089,Z1434⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1868 u108 108) u116 116),(R (R Z3316 u96 96) u120 120),(R Z296 u69 69)⟩,⟨(R Z669 u69 69),(R (R Z2193 u44 44) u59 59),Z3864,(R Z669 u69 69)⟩,⟨(R u85 Z1107 85),(R (R Z2486 u80 80) u108 108),Z3995,(R u85 Z1107 85)⟩,⟨(R u32 Z1504 32),(R u121 Z2935 121),Z4113,(R u32 Z1504 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R Z3100 u116 116) u122 122),(R Z4140 u48 48)⟩,⟨(R (R Z480 u12 12) u14 14),(R u101 Z1941 101),Z3524,(R (R Z480 u12 12) u14 14)⟩,⟨Z923,Z2325,(R (R Z3909 u8 8) u48 48),Z923⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z2645 u116 116),Z4023,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z115 65),Z1753,(R (R Z3180 u58 58) u64 64),(R u65 Z115 65)⟩,⟨Z504,Z2048,Z3620,Z504⟩,⟨(R Z983 u91 91),Z2372,(R Z3934 u12 12),(R Z983 u91 91)⟩,⟨Z1328,(R u101 (R u85 Z2742 85) 101),Z4045,Z1328⟩⟩,⟨⟨Z179,Z1808,Z3245,Z179⟩,⟨(R Z612 u80 80),Z2135,Z3769,(R Z612 u80 80)⟩,⟨(R u85 Z1061 85),Z2414,(R Z3956 u14 14),(R u85 Z1061 85)⟩,⟨(R (R Z1441 u91 91) u96 96),Z2849,Z4098,(R (R Z1441 u91 91) u96 96)⟩⟩,⟨⟨(R Z400 u80 80),(R u101 Z1889 101),Z3322,(R Z400 u80 80)⟩,⟨(R Z719 u80 80),Z2215,Z3876,(R Z719 u80 80)⟩,⟨(R u85 Z1112 85),(R u121 (R u114 Z2516 114) 121),(R Z3999 u48 48),(R u85 Z1112 85)⟩,⟨Z1518,(R u121 Z2939 121),Z4119,Z1518⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1544,(R u121 Z2944 121),Z4126⟩,⟨Z406,(R u101 Z1898 101),Z3333,Z406⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2221 u108 108),Z3883,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1166 85),(R (R u114 Z2592 114) u122 122),Z4008,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z63 65),(R u37 (R u1 Z1678 1) 37),(R u57 Z3106 57),Z4153⟩,⟨Z491,(R u101 Z1985 101),Z3572,Z491⟩,⟨Z930,Z2358,(R Z3920 u12 12),Z930⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u52 Z2655 52),Z4029,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u65 Z127 65),Z1760,Z3200,(R u65 Z127 65)⟩,⟨(R u27 Z528 27),(R Z2061 u120 120),Z3665,(R u27 Z528 27)⟩,⟨Z1020,Z2382,(R Z3941 u14 14),Z1020⟩,⟨(R Z1340 u122 122),(R u56 Z2768 56),Z4080,(R Z1340 u122 122)⟩⟩,⟨⟨Z185,Z1814,Z3291,Z185⟩,⟨(R (R Z617 u80 80) u108 108),(R (R Z2166 u108 108) u122 122),Z3835,(R (R Z617 u80 80) u108 108)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2434 u79 79),Z3982,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u85 Z1484 85),(R Z2856 u120 120),Z4103,(R u85 Z1484 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1548 u96 96),(R u121 Z3028 121),Z4131⟩,⟨(R u65 Z443 65),(R u101 Z1932 101),Z3412,(R u65 Z443 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z2310 101),(R Z3899 u8 8),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1171 85),(R u52 Z2604 52),Z4014,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u101 (R u65 Z1704 65) 101),(R u121 Z3132 121),Z4159⟩,⟨Z497,(R u101 Z1995 101),Z3579,Z497⟩,⟨(R u27 Z954 27),Z2365,(R Z3926 u12 12),(R u27 Z954 27)⟩,⟨(R Z1282 u91 91),(R u56 (R u52 Z2665 52) 56),Z4036,(R Z1282 u91 91)⟩⟩,⟨⟨Z139,Z1788,(R Z3209 u122 122),Z139⟩,⟨Z542,(R u121 Z2096 121),Z3715,Z542⟩,⟨Z1036,Z2399,(R Z3947 u14 14),Z1036⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z2803 u120 120),Z4084,(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩,⟨⟨Z284,Z1848,(R (R Z3312 u96 96) u120 120),Z284⟩,⟨(R (R Z665 u69 69) u79 79),Z2170,Z3859,(R (R Z665 u69 69) u79 79)⟩,⟨(R u85 Z1103 85),(R Z2482 u108 108),Z3992,(R u85 Z1103 85)⟩,⟨Z1496,(R u57 Z2927 57),Z4109,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1600 u79 79) u91 91) u96 96),Z3052,(R Z4136 u48 48)⟩,⟨Z459,(R u101 Z1937 101),Z3495,Z459⟩,⟨Z883,(R u101 Z2317 101),(R Z3905 u8 8),Z883⟩,⟨(R u56 (R u32 Z1200 32) 56),(R Z2642 u116 116),Z4020,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨Z87,Z1749,Z3155,Z4167⟩,⟨Z501,(R u101 Z2000 101),Z3615,Z501⟩,⟨Z969,Z2369,(R Z3930 u12 12),Z969⟩,⟨(R (R Z1312 u28 28) u58 58),(R u37 (R u21 Z2719 21) 37),Z4040,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z176,Z1799,(R (R (R Z3233 u31 31) u59 59) u64 64),Z176⟩,⟨Z594,(R u121 Z2109 121),Z3724,Z594⟩,⟨(R Z1041 u116 116),Z2409,(R Z3951 u14 14),(R Z1041 u116 116)⟩,⟨Z1435,(R u56 Z2815 56),Z4090,Z1435⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1869 u108 108) u116 116),Z3317,(R Z298 u69 69)⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z2194 u44 44) u59 59),Z3873,(R (R Z670 u69 69) u79 79)⟩,⟨(R u85 Z1108 85),(R (R Z2487 u80 80) u108 108),Z3996,(R u85 Z1108 85)⟩,⟨(R u32 Z1511 32),(R u121 Z2936 121),Z4114,(R u32 Z1511 32)⟩⟩⟩,⟨⟨⟨Z35,Z1659,(R (R Z3101 u108 108) u122 122),Z4148⟩,⟨(R (R Z481 u12 12) u14 14),Z1957,Z3525,(R (R Z481 u12 12) u14 14)⟩,⟨(R u114 Z924 114),Z2329,(R Z3911 u8 8),(R u114 Z924 114)⟩,⟨(R (R Z1232 u96 96) u120 120),Z2646,Z4024,(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z116 65),(R u114 Z1754 114),(R (R Z3181 u58 58) u64 64),(R u65 Z116 65)⟩,⟨Z505,Z2050,Z3632,Z505⟩,⟨(R Z988 u91 91),Z2373,(R Z3935 u12 12),(R Z988 u91 91)⟩,⟨(R Z1336 u122 122),(R u101 (R u85 Z2745 85) 101),Z4047,(R Z1336 u122 122)⟩⟩,⟨⟨Z181,Z1809,Z3258,Z181⟩,⟨(R (R Z613 u80 80) u108 108),(R (R Z2138 u44 44) u58 58),Z3774,(R (R Z613 u80 80) u108 108)⟩,⟨(R u85 Z1062 85),Z2416,(R Z3958 u14 14),(R u85 Z1062 85)⟩,⟨(R (R Z1442 u91 91) u96 96),Z2850,Z4099,(R (R Z1442 u91 91) u96 96)⟩⟩,⟨⟨(R Z401 u80 80),(R u101 Z1890 101),Z3325,(R Z401 u80 80)⟩,⟨(R Z720 u80 80),(R Z2217 u108 108),Z3879,(R Z720 u80 80)⟩,⟨Z1129,(R u114 Z2586 114),(R Z4000 u48 48),Z1129⟩,⟨Z1532,(R u121 Z2940 121),Z4121,Z1532⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1545,(R (R u121 Z2945 121) u122 122),Z4127⟩,⟨(R u1 Z408 1),(R u101 (R Z1904 u69 69) 101),Z3337,(R u1 Z408 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2222,Z3885,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1167 85),(R (R (R u114 Z2593 114) u116 116) u122 122),Z4011,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z64 65),(R u101 (R u65 Z1692 65) 101),(R u57 Z3111 57),Z4156⟩,⟨Z492,(R u101 Z1986 101),Z3574,Z492⟩,⟨Z936,Z2359,(R Z3921 u12 12),Z936⟩,⟨(R u121 Z1268 121),(R u52 Z2656 52),Z4031,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z128 65),Z1765,(R Z3205 u122 122),(R u65 Z128 65)⟩,⟨(R u27 (R u15 Z529 15) 27),Z2064,Z3668,(R u27 (R u15 Z529 15) 27)⟩,⟨Z1023,Z2394,(R Z3942 u14 14),Z1023⟩,⟨(R u27 Z1355 27),(R u114 Z2796 114),Z4081,(R u27 Z1355 27)⟩⟩,⟨⟨Z186,Z1817,Z3293,Z186⟩,⟨Z618,(R (R Z2167 u108 108) u122 122),Z3841,Z618⟩,⟨Z1076,Z2464,Z3983,Z1076⟩,⟨(R u85 Z1487 85),(R u56 Z2863 56),Z4104,(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1549 u96 96),(R u121 Z3036 121),Z4132⟩,⟨(R u65 Z447 65),(R u101 Z1933 101),Z3415,(R u65 Z447 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z2311 101),(R Z3900 u8 8),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1182,(R Z2620 u59 59),Z4015,Z1182⟩⟩,⟨⟨(R u65 Z69 65),Z1712,(R u121 Z3137 121),Z4161⟩,⟨Z498,(R u101 Z1996 101),Z3589,Z498⟩,⟨(R u27 Z956 27),Z2366,(R Z3927 u12 12),(R u27 Z956 27)⟩,⟨Z1288,(R u56 (R u52 Z2666 52) 56),Z4037,Z1288⟩⟩,⟨⟨Z172,Z1796,(R Z3210 u122 122),Z172⟩,⟨Z547,(R u121 Z2100 121),Z3716,Z547⟩,⟨(R Z1037 u116 116),(R u15 Z2400 15),(R Z3948 u14 14),(R Z1037 u116 116)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2806,(R Z4085 u48 48),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z288,(R (R Z1865 u108 108) u116 116),(R (R Z3314 u96 96) u120 120),Z288⟩,⟨(R (R Z666 u69 69) u79 79),Z2183,Z3860,(R (R Z666 u69 69) u79 79)⟩,⟨(R u85 Z1104 85),(R (R Z2483 u80 80) u108 108),Z3993,(R u85 Z1104 85)⟩,⟨Z1500,(R u57 Z2928 57),Z4111,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z4138 u48 48)⟩,⟨Z469,(R u101 Z1938 101),Z3505,Z469⟩,⟨(R Z906 u50 50),(R u101 Z2320 101),(R Z3907 u8 8),(R Z906 u50 50)⟩,⟨Z1214,(R Z2643 u116 116),Z4021,Z1214⟩⟩,⟨⟨(R u1 Z102 1),(R u114 Z1750 114),Z3158,(R u1 Z102 1)⟩,⟨Z502,Z2042,Z3616,Z502⟩,⟨Z972,Z2370,(R (R Z3931 u12 12) u48 48),Z972⟩,⟨(R (R Z1314 u28 28) u58 58),(R u37 (R u21 Z2720 21) 37),(R Z4041 u48 48),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z177,Z1800,(R (R (R Z3234 u31 31) u59 59) u64 64),Z177⟩,⟨Z599,Z2117,Z3756,Z599⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2411,(R (R Z3952 u14 14) u48 48),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1436,Z2823,Z4092,Z1436⟩⟩,⟨⟨Z333,(R (R Z1870 u108 108) u116 116),Z3318,Z333⟩,⟨Z704,(R Z2196 u59 59),Z3874,Z704⟩,⟨(R u85 Z1109 85),Z2488,Z3997,(R u85 Z1109 85)⟩,⟨(R u32 Z1513 32),(R u121 Z2937 121),(R Z4115 u48 48),(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u37 (R u1 Z1666 1) 37),(R (R (R Z3102 u108 108) u116 116) u122 122),Z4149⟩,⟨Z486,Z1958,Z3563,Z486⟩,⟨(R u114 Z925 114),Z2335,(R Z3915 u8 8),(R u114 Z925 114)⟩,⟨Z1235,(R u56 (R u52 Z2652 52) 56),(R Z4025 u48 48),Z1235⟩⟩,⟨⟨(R u65 Z117 65),(R u114 Z1755 114),(R (R Z3184 u58 58) u64 64),(R u65 Z117 65)⟩,⟨Z506,Z2052,Z3645,Z506⟩,⟨Z989,Z2374,(R Z3937 u12 12),Z989⟩,⟨(R Z1337 u122 122),(R u101 (R u85 Z2746 85) 101),Z4048,(R Z1337 u122 122)⟩⟩,⟨⟨Z182,Z1810,Z3259,Z182⟩,⟨(R (R Z614 u80 80) u108 108),(R (R Z2140 u44 44) u58 58),Z3786,(R (R Z614 u80 80) u108 108)⟩,⟨(R u85 Z1064 85),Z2420,(R Z3959 u14 14),(R u85 Z1064 85)⟩,⟨(R Z1470 u31 31),Z2851,Z4100,(R Z1470 u31 31)⟩⟩,⟨⟨(R Z403 u80 80),(R u101 Z1891 101),Z3327,(R Z403 u80 80)⟩,⟨(R Z721 u80 80),(R Z2218 u108 108),Z3880,(R Z721 u80 80)⟩,⟨(R u85 Z1156 85),(R (R (R u114 Z2588 114) u116 116) u122 122),Z4003,(R u85 Z1156 85)⟩,⟨Z1533,(R u121 Z2941 121),Z4122,Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1546,(R u121 Z3026 121),Z4128⟩,⟨(R u65 Z434 65),(R u37 Z1911 37),Z3339,(R u65 Z434 65)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z2278 37),Z3886,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1168 85),Z2594,Z4012,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u101 (R u65 Z1698 65) 101),(R u57 Z3112 57),Z4157⟩,⟨Z495,(R u101 Z1987 101),Z3575,Z495⟩,⟨(R u27 Z944 27),Z2361,(R Z3922 u12 12),(R u27 Z944 27)⟩,⟨(R u121 Z1271 121),(R u52 Z2657 52),Z4032,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z129 65),Z1774,(R Z3206 u122 122),(R u65 Z129 65)⟩,⟨(R u27 (R u15 Z531 15) 27),(R u57 Z2067 57),Z3670,(R u27 (R u15 Z531 15) 27)⟩,⟨Z1026,(R u15 Z2395 15),(R Z3943 u14 14),Z1026⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R u114 Z2797 114),Z4082,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z187,Z1818,Z3296,Z187⟩,⟨Z651,(R Z2168 u122 122),Z3854,Z651⟩,⟨(R u21 Z1077 21),Z2469,Z3984,(R u21 Z1077 21)⟩,⟨(R u85 Z1490 85),(R u57 Z2924 57),(R Z4105 u48 48),(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1550 u96 96),(R u121 Z3037 121),(R Z4134 u48 48)⟩,⟨(R u65 Z449 65),(R u101 Z1934 101),Z3418,(R u65 Z449 65)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z2313 101),(R Z3901 u8 8),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2636,Z4016,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u65 Z70 65),Z1723,(R u121 Z3138 121),Z4165⟩,⟨Z499,(R u101 Z1997 101),Z3591,Z499⟩,⟨Z959,Z2367,(R Z3928 u12 12),Z959⟩,⟨(R (R Z1310 u28 28) u58 58),(R u52 Z2667 52),Z4038,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z173,Z1797,Z3211,Z173⟩,⟨(R (R Z559 u79 79) u91 91),(R u121 Z2102 121),Z3719,(R (R Z559 u79 79) u91 91)⟩,⟨(R Z1038 u116 116),(R u15 Z2401 15),(R Z3949 u14 14),(R Z1038 u116 116)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),(R u56 Z2811 56),(R Z4086 u48 48),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩,⟨⟨Z291,(R Z1866 u108 108),(R (R Z3315 u96 96) u120 120),Z291⟩,⟨(R (R Z668 u69 69) u79 79),(R (R Z2191 u44 44) u59 59),Z3861,(R (R Z668 u69 69) u79 79)⟩,⟨(R u85 Z1106 85),(R (R Z2484 u80 80) u108 108),Z3994,(R u85 Z1106 85)⟩,⟨(R u32 Z1501 32),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4112,(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z3099 u108 108) u116 116) u122 122),(R Z4139 u48 48)⟩,⟨Z479,(R u101 Z1939 101),Z3521,Z479⟩,⟨(R u114 Z922 114),(R u101 Z2322 101),(R Z3908 u8 8),(R u114 Z922 114)⟩,⟨Z1220,(R Z2644 u116 116),Z4022,Z1220⟩⟩,⟨⟨(R u1 Z104 1),(R u114 Z1752 114),(R (R Z3179 u58 58) u64 64),(R u1 Z104 1)⟩,⟨Z503,Z2046,Z3619,Z503⟩,⟨Z981,Z2371,(R Z3933 u12 12),Z981⟩,⟨Z1325,(R u101 (R u85 Z2736 85) 101),Z4043,Z1325⟩⟩,⟨⟨Z178,Z1801,(R (R (R Z3236 u31 31) u59 59) u64 64),Z178⟩,⟨Z605,Z2124,Z3763,Z605⟩,⟨(R u85 Z1060 85),Z2413,(R Z3954 u14 14),(R u85 Z1060 85)⟩,⟨Z1440,Z2824,Z4097,Z1440⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u37 (R Z1888 u5 5) 37),Z3321,(R (R Z352 u69 69) u79 79)⟩,⟨(R Z718 u80 80),Z2214,Z3875,(R Z718 u80 80)⟩,⟨(R u85 Z1111 85),(R Z2511 u50 50),Z3998,(R u85 Z1111 85)⟩,⟨(R u32 Z1515 32),(R u121 Z2938 121),Z4117,(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 (R u1 Z1672 1) 37),(R (R (R Z3104 u108 108) u116 116) u122 122),Z4151⟩,⟨Z488,(R u37 Z1969 37),Z3564,Z488⟩,⟨(R u114 Z927 114),Z2346,(R Z3916 u8 8),(R u114 Z927 114)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u56 (R u52 Z2653 52) 56),Z4027,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u65 Z118 65),(R u114 Z1757 114),Z3198,(R u65 Z118 65)⟩,⟨Z512,Z2055,Z3651,Z512⟩,⟨Z990,Z2375,(R Z3938 u12 12),Z990⟩,⟨(R Z1338 u122 122),Z2753,Z4049,(R Z1338 u122 122)⟩⟩,⟨⟨Z183,Z1811,Z3260,Z183⟩,⟨(R Z615 u108 108),(R (R Z2141 u44 44) u58 58),Z3787,(R Z615 u108 108)⟩,⟨(R u85 Z1065 85),Z2425,(R Z3960 u14 14),(R u85 Z1065 85)⟩,⟨(R u85 Z1475 85),(R Z2853 u120 120),Z4101,(R u85 Z1475 85)⟩⟩,⟨⟨(R Z404 u80 80),(R u101 Z1894 101),Z3328,(R Z404 u80 80)⟩,⟨(R Z723 u80 80),(R Z2219 u108 108),Z3881,(R Z723 u80 80)⟩,⟨(R u85 Z1158 85),(R (R (R u114 Z2589 114) u116 116) u122 122),Z4004,(R u85 Z1158 85)⟩,⟨Z1536,(R u121 Z2942 121),Z4123,Z1536⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
