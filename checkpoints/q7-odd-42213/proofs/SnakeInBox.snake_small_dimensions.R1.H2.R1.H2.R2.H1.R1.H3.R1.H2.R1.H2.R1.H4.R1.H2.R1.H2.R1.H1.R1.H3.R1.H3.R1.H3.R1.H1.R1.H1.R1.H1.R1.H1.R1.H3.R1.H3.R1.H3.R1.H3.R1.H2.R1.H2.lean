import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (lf 286727) (lf 11879686309) (lf 53331750395921) (lf 69827176546398)) (node (lf 13892706439) (lf 1098981675319574692) (lf 14832845004) (lf 3342667)) (node (lf 118209782145159) (lf 12953575611) (lf 9003074085041038983332) (lf 15033720928)) (node (lf 55528894275589) (lf 127008023109831) (lf 69826438291535) (lf 15033983072))) (node (node (lf 2483101701) (lf 11879702695) (lf 6107619411) (lf 141304358969569)) (node (lf 14161191059) (lf 104465887019158) (lf 140202833862875) (lf 3252619)) (node (lf 972861642219094152) (lf 1581121) (lf 1044962122311188646) (lf 12886278208)) (node (lf 1368103) (lf 745551) (lf 508967238281003056) (lf 139652339056726))) (node (node (lf 4764852231) (lf 11216124826914795126800) (lf 119311441748167) (lf 3350935)) (node (lf 172037) (lf 16845856923) (lf 6510329888) (lf 136349106503696)) (node (lf 999903581216882830) (lf 1153027620231151792) (lf 136904835915945) (lf 117659824472116)) (node (lf 8486322024707295297670) (lf 14027432133) (lf 2056371) (lf 15435956326))) (node (node (lf 1677795333) (lf 12550840499) (lf 136354476007638) (lf 3195179)) (node (lf 10256777027746147745798) (lf 106115557187765) (lf 6913040483) (lf 136349643374616)) (node (lf 15100813457) (lf 6778626117) (lf 62129722662989) (lf 15772074038)) (node (lf 10994736881380318609442) (lf 14027448519) (lf 2056315) (lf 10994736881380318609442)))) (node (node (node (lf 1204357) (lf 11611185293) (lf 62128917192721) (lf 141304358985967)) (node (lf 26940249612297) (lf 1098981675319459988) (lf 69825498701915) (lf 3342687)) (node (lf 18143619751945) (lf 140200686117047) (lf 495453140528414790) (lf 15436374118)) (node (lf 95119098552453) (lf 1035945575865442498) (lf 110621361578709332567638062) (lf 1597547))) (node (node (lf 4630814725) (lf 11745419407) (lf 981902380672499858) (lf 141304291852512)) (node (lf 14161240211) (lf 4228358203) (lf 140202833862863) (lf 9663963152)) (node (lf 119859250946194) (lf 35738289143856) (lf 62129454243941) (lf 15033761888)) (node (lf 10847144907794593103878) (lf 1794253) (lf 1007699) (lf 15772418144))) (node (node (lf 10134560903) (lf 106114751766697) (lf 119311441649815) (lf 3211543)) (node (lf 99516071190661) (lf 4362575931) (lf 141302345490649) (lf 11275534360)) (node (lf 6509830169) (lf 1153027620096835744) (lf 136355080093864) (lf 12080472116)) (node (lf 128104447402121) (lf 13758931085) (lf 1126034062429536434) (lf 1925232))) (node (node (lf 92919001325703) (lf 12550824083) (lf 1794139) (lf 3326251)) (node (lf 10268893319) (lf 1564735) (lf 1876069) (lf 12080021539)) (node (lf 123708011454617) (lf 5167947781) (lf 7315693645) (lf 13087801408)) (node (lf 1925293) (lf 16040714439) (lf 8523833435) (lf 1925293)))) (node (node (node (lf 1335431) (lf 1433647) (lf 123159329751244) (lf 141304358756543)) (node (lf 7674638247921714299016) (lf 34088551858214) (lf 69825364451415) (lf 3342691)) (node (lf 17593863929864) (lf 12819325111) (lf 131407277777095) (lf 917539)) (node (lf 125905424130181) (lf 4765294601) (lf 1076488969238724782) (lf 17047249022))) (node (node (lf 13221601413) (lf 8781505959783715618958) (lf 5503483924) (lf 3162371)) (node (lf 1677893651) (lf 4228341787) (lf 140202699579599) (lf 105562780467216)) (node (lf 32987496529940) (lf 35738154827808) (lf 7584161895) (lf 1925288)) (node (lf 100616656707719) (lf 1925327) (lf 679987) (lf 126459138850916))) (node (node (lf 13355835527) (lf 864788446912544912) (lf 999917878962176150) (lf 3227941)) (node (lf 30238247673875) (lf 4362575925) (lf 123709890896033) (lf 13087473688)) (node (lf 35736342700049) (lf 680003) (lf 876643) (lf 139650057355316)) (node (lf 128104984289417) (lf 6376005711) (lf 2039929) (lf 17047576702))) (node (node (lf 92919001391241) (lf 32988906012708) (lf 14967087323) (lf 3309875)) (node (lf 118207768879239) (lf 69823350956087) (lf 486445941139456036) (lf 12885426211)) (node (lf 319523) (lf 125357547602052) (lf 130307833233580) (lf 126456722931776)) (node (lf 1532067) (lf 1712209) (lf 1144052309766652090) (lf 1532067)))) (node (node (node (lf 873787397950718084) (lf 4228243495) (lf 1728595) (lf 1153061709118554302)) (node (lf 1204243) (lf 105015642841255) (lf 12913288357932669026390) (lf 3342701)) (node (lf 119307280490633) (lf 140200551833775) (lf 127008828350631) (lf 17046683683)) (node (lf 125906229436549) (lf 57179973926920) (lf 62129856716849) (lf 14362173526))) (node (node (lf 1105927) (lf 62126769446957) (lf 51682885648454) (lf 3252619)) (node (lf 3556974613) (lf 12819325107) (lf 9371954918371161194702) (lf 125353990062096)) (node (lf 999887088542466190) (lf 141300197744817) (lf 8121032805) (lf 100067638165556)) (node (lf 127005338427527) (lf 1679437) (lf 2007251) (lf 136354743648356))) (node (node (lf 7305658333200028598407) (lf 3959873587) (lf 136904298930391) (lf 3227943)) (node (lf 47832447000599) (lf 4094074925) (lf 8302034753247350751392) (lf 126454038577176)) (node (lf 10805780625) (lf 1728707) (lf 1925347) (lf 123157516910646)) (node (lf 1044928033423917192) (lf 5302181903) (lf 140754200461544) (lf 1044928033423917192))) (node (node (lf 112161729912964) (lf 32988905898004) (lf 14698569883) (lf 3162443)) (node (lf 118209782145171) (lf 11732417495893935570990) (lf 9003074085041039229092) (lf 1597603)) (node (lf 1368227) (lf 6912925767) (lf 62129856897103) (lf 136352327729216)) (node (lf 7315267629) (lf 53331750412305) (lf 884796) (lf 7315267629))))) (node (node (node (node (lf 286739) (lf 12685025453) (lf 7584096337) (lf 69827176546366)) (node (lf 13892968591) (lf 1098981675319574676) (lf 15034196172) (lf 3178833)) (node (lf 1253401) (lf 140200686117051) (lf 1892455) (lf 15301640227)) (node (lf 10773132750418740527108) (lf 118211393151111) (lf 69826438291503) (lf 15302418532))) (node (node (lf 4630585349) (lf 12819243183) (lf 5839151123) (lf 141304358969537)) (node (lf 10403111059) (lf 100617260679318) (lf 123710025162959) (lf 3187075)) (node (lf 972865490711134344) (lf 35738356260913) (lf 1071984270166769830) (lf 1376323)) (node (lf 56628540203047) (lf 12175328519692063703106) (lf 508967238012370992) (lf 125359358771296))) (node (node (lf 2617434119) (lf 106114751783081) (lf 119311441748119) (lf 3178761)) (node (lf 434197) (lf 9224227824150620029082) (lf 53332622835744) (lf 139647641436176)) (node (lf 1318945) (lf 1153027620231151776) (lf 136904835899561) (lf 123157382692916)) (node (lf 97318121824421) (lf 14832771277) (lf 1859795) (lf 136354877866086))) (node (node (lf 1677860873) (lf 12148170899) (lf 123159866687640) (lf 3244331)) (node (lf 10268893331) (lf 106115557138605) (lf 106993846205060452603936802) (lf 139648178307096)) (node (lf 15101075617) (lf 827461) (lf 62129722662957) (lf 12214730806)) (node (lf 1433773) (lf 14966989007) (lf 1040507) (lf 1433773)))) (node (node (node (lf 1335429) (lf 15906218149) (lf 101553901350691461298487312) (lf 141304358985919)) (node (lf 44533509398537) (lf 1499191) (lf 53332690001999) (lf 3195235)) (node (lf 17593863946260) (lf 12953575599) (lf 495453140528414758) (lf 1925155)) (node (lf 125905692598437) (lf 963883583311200390) (lf 140203773452495) (lf 1925315))) (node (node (lf 10000343173) (lf 16040452263) (lf 671812) (lf 141304291852480)) (node (lf 7748434236364146507923) (lf 4094124083) (lf 15101321423) (lf 10939924496)) (node (lf 4093911067) (lf 35738289143840) (lf 66527500755045) (lf 15302197348)) (node (lf 100617059377319) (lf 1925325) (lf 1007667) (lf 15033303136))) (node (node (lf 11208302727) (lf 97318390276241) (lf 122609976631495) (lf 3277079)) (node (lf 83572884127876) (lf 4094124085) (lf 123709890961617) (lf 98966247473176)) (node (lf 4362346513) (lf 1597507) (lf 1925227) (lf 15772057652)) (node (lf 97318121808009) (lf 15906480269) (lf 16712114405) (lf 16643981419))) (node (node (lf 84122371432581) (lf 6863008549520194945170) (lf 6376087635) (lf 3211569)) (node (lf 12282175639) (lf 35738356244535) (lf 59930162520133) (lf 12080930868)) (node (lf 123708011454609) (lf 6778560517) (lf 7315693613) (lf 117660629778496)) (node (lf 1433763) (lf 13893165199) (lf 8523833403) (lf 1433763)))) (node (node (node (lf 1597575) (lf 3288719399) (lf 114912791199888) (lf 140204578824415)) (node (lf 7674638256168252850316) (lf 34088551858198) (lf 69825364418639) (lf 3178861)) (node (lf 119307280507029) (lf 140200551866551) (lf 131407277777063) (lf 1335408)) (node (lf 99517413499013) (lf 57179973926980) (lf 1144045712696787118) (lf 123159664394326))) (node (node (lf 11074183301) (lf 1450033) (lf 557076) (lf 3187075)) (node (lf 172051) (lf 12819341499) (lf 14967038159) (lf 13087408144)) (node (lf 32987496480780) (lf 106115691421873) (lf 8121032807) (lf 1376368)) (node (lf 127005875314855) (lf 1794243) (lf 67076786634802) (lf 15301697636))) (node (node (lf 11208417415) (lf 1466419) (lf 972895731106496662) (lf 3309861)) (node (lf 47830433718291) (lf 4362575917) (lf 141302345474209) (lf 117657945423896)) (node (lf 53328528744465) (lf 811075) (lf 1007723) (lf 105565330604086)) (node (lf 792726454291169416) (lf 7449747535) (lf 141303956283609) (lf 16643981424))) (node (node (lf 684626317392527492) (lf 32988906012692) (lf 14832853203) (lf 3244351)) (node (lf 118209782161559) (lf 69823350956079) (lf 468429893160960036) (lf 12886237248)) (node (lf 417827) (lf 1630279) (lf 130307833036972) (lf 12885778496)) (node (lf 1925307) (lf 6510223439) (lf 999532) (lf 1925307)))) (node (node (node (lf 1089541) (lf 7449468967) (lf 712787) (lf 1153061709118423230)) (node (lf 1543675923) (lf 100617327796375) (lf 12913288357932669026382) (lf 3244399)) (node (lf 720660063086346376) (lf 17114325175) (lf 131407143297191) (lf 17046986878)) (node (lf 6641602578041397330052) (lf 57179973910536) (lf 62129722695761) (lf 15772336214))) (node (node (lf 1543577607) (lf 62125695672337) (lf 51682885648406) (lf 3260675)) (node (lf 204821) (lf 12819325083) (lf 1843297) (lf 126453501706256)) (node (lf 999903581619568790) (lf 141300197728433) (lf 8121098345) (lf 105565196386356)) (node (lf 127005875298439) (lf 5436448837) (lf 2007219) (lf 139653278580836))) (node (node (lf 1122313) (lf 3691405331) (lf 123709622509721) (lf 3309863)) (node (lf 47832446984211) (lf 4094074925) (lf 9445746397716005191840) (lf 10201423896)) (node (lf 12953329817) (lf 1859779) (lf 2056427) (lf 125356540198966)) (node (lf 1044931881915957384) (lf 7449862223) (lf 140754200461528) (lf 1044931881915957384))) (node (node (lf 9731956871) (lf 103915996881045) (lf 16846119067) (lf 3195211)) (node (lf 12282159239) (lf 11732696719620923932718) (lf 8707908163813707907236) (lf 14362001443)) (node (lf 1466531) (lf 5839052807) (lf 62129856897071) (lf 139650862661696)) (node (lf 4094009381) (lf 6510223437) (lf 2089087) (lf 4094009381))))) (node (node (node (node (lf 9518817198302440767492) (lf 15906250925) (lf 6510223377) (lf 69827176415294)) (node (lf 927837190414786694) (lf 1098977826827436180) (lf 1826911) (lf 3211615)) (node (lf 18143619768341) (lf 106115691372719) (lf 56631493189671) (lf 15302156388)) (node (lf 10773348923200854310916) (lf 127007486173319) (lf 110621361578709332567834702) (lf 15436636262))) (node (node (lf 2483200005) (lf 16040468655) (lf 14698602707) (lf 141304358772929)) (node (lf 14161207443) (lf 104465886920854) (lf 140202833862871) (lf 3219847)) (node (lf 972865490711117960) (lf 35738356260897) (lf 1071983720075411622) (lf 1597608)) (node (lf 56628540137479) (lf 1695949) (lf 508966138500743216) (lf 126458870415456))) (node (node (lf 4764917767) (lf 97318524493969) (lf 122610110881991) (lf 3211529)) (node (lf 3556941829) (lf 1548349) (lf 6510215200) (lf 10200834072)) (node (lf 2214797329) (lf 9445602264933595480224) (lf 136355080093924) (lf 125356405981236)) (node (lf 97318121824393) (lf 14027432077) (lf 1859763) (lf 139653412798566))) (node (node (lf 9739988966106397196292) (lf 12550856883) (lf 136354006220952) (lf 3260715)) (node (lf 100615582834835) (lf 105565801365676) (lf 15504023779) (lf 1376291)) (node (lf 106113677861009) (lf 565253) (lf 7584194637) (lf 136351656640566)) (node (lf 1417379) (lf 16040730831) (lf 1007707) (lf 1417379)))) (node (node (node (lf 1597573) (lf 15906349229) (lf 123709085573265) (lf 141304358887647)) (node (lf 6493974569610265067656) (lf 34638307680279) (lf 69825498701911) (lf 3228003)) (node (lf 13745371906056) (lf 140200686117039) (lf 468430992672604198) (lf 1335403)) (node (lf 99517145063557) (lf 1035941177349128326) (lf 140203773452463) (lf 1597552))) (node (node (lf 11074084997) (lf 16040583343) (lf 671764) (lf 141304291655872)) (node (lf 1220629) (lf 8254890043) (lf 17114603743) (lf 11275468816)) (node (lf 4093861909) (lf 292768064666468384) (lf 7047274597) (lf 15436415078)) (node (lf 96218610196615) (lf 1695939) (lf 811091) (lf 136354475212896))) (node (node (lf 13355786375) (lf 106114751766673) (lf 122609976533143) (lf 3326231)) (node (lf 98966046916740) (lf 499771) (lf 123709890961569) (lf 100065759117336)) (node (lf 6509830161) (lf 565315) (lf 893035) (lf 12080513076)) (node (lf 128104984289445) (lf 8707854109071898083468) (lf 16712114357) (lf 16644923512))) (node (node (lf 92918464454789) (lf 1482805) (lf 8255168603) (lf 3309873)) (node (lf 14429659287) (lf 69823350956091) (lf 59930162274341) (lf 12214255651)) (node (lf 1335331) (lf 125907840311429) (lf 110016382146554406048989228) (lf 123158187999296)) (node (lf 1532079) (lf 16040845519) (lf 17114816731) (lf 1532079)))) (node (node (node (lf 1335443) (lf 4228259887) (lf 123159329751184) (lf 140204578824383)) (node (lf 7674638256168252850312) (lf 30239925518358) (lf 105785658228184424664186958) (lf 3244397)) (node (lf 119307817394327) (lf 17114325179) (lf 128108608413863) (lf 16643981347)) (node (lf 125906229502117) (lf 43985163288584) (lf 62129856946257) (lf 125358687682646))) (node (node (lf 13221666949) (lf 62126769446959) (lf 1761367) (lf 3195139)) (node (lf 3556941843) (lf 12685107355) (lf 17114587351) (lf 117657408552976)) (node (lf 14966841505) (lf 141300197744829) (lf 66528037642341) (lf 16644374648)) (node (lf 127004935774343) (lf 1925339) (lf 2056437) (lf 15772450916))) (node (node (lf 13355901063) (lf 3691421747) (lf 999917878962077846) (lf 3326245)) (node (lf 30238247673863) (lf 4362575917) (lf 141302345441489) (lf 123155503644696)) (node (lf 53330676293657) (lf 1614019) (lf 1941739) (lf 13087719478)) (node (lf 1044931881915957412) (lf 6375989319) (lf 141303956185305) (lf 17046683760))) (node (node (lf 756683911430455428) (lf 29140413874196) (lf 16846135515) (lf 3277119)) (node (lf 12282159251) (lf 69823216705591) (lf 486445941139210276) (lf 1597475)) (node (lf 811043) (lf 5839118407) (lf 1957999) (lf 15772155968)) (node (lf 1053944579064430754) (lf 7583965263) (lf 8188166204) (lf 1053944579064430754)))) (node (node (node (lf 872488965) (lf 7449600047) (lf 745555) (lf 1153061708313116862)) (node (lf 3422724115) (lf 105015642742935) (lf 12913288357382577635406) (lf 3285391)) (node (lf 7969714099905612644488) (lf 17114325167) (lf 1071984270166999238) (lf 12080971828)) (node (lf 8412490009117514285188) (lf 647245) (lf 62129722695729) (lf 14362214486))) (node (node (lf 2617319431) (lf 62126769446929) (lf 47834259308566) (lf 3293443)) (node (lf 1677893637) (lf 16845889723) (lf 53332689952801) (lf 15771762704)) (node (lf 999903581619568782) (lf 141300197728417) (lf 136904835916005) (lf 12080144436)) (node (lf 6715398561535624495238) (lf 7315529805) (lf 2056419) (lf 15435915366))) (node (node (lf 1140924423) (lf 92484965266054652776169490) (lf 136903762043033) (lf 3326247)) (node (lf 47832446984199) (lf 499765) (lf 9445746397715736690848) (lf 15771828248)) (node (lf 15100813465) (lf 1613893) (lf 1941613) (lf 126456051843126)) (node (lf 1044931881915941000) (lf 7449731087) (lf 136905574121688) (lf 1044931881915941000))) (node (node (lf 11745239183) (lf 134702859460757) (lf 15034196186) (lf 3244363)) (node (lf 14429642887) (lf 11732696719070832541742) (lf 9003056068993060733092) (lf 14362632278)) (node (lf 1859747) (lf 6912794631) (lf 69826572574799) (lf 14362001475)) (node (lf 7315234853) (lf 7583965261) (lf 69827243532351) (lf 7315234853))))) (node (node (node (node (lf 1106053) (lf 12684992677) (lf 7583965201) (lf 69826371108926)) (node (lf 1187857) (lf 9002857884217955877012) (lf 53332690034775) (lf 3318163)) (node (lf 13745439023113) (lf 12953575607) (lf 61029808136231) (lf 15435874339)) (node (lf 99517413531813) (lf 127008023044231) (lf 110620845065368920025317422) (lf 1925187))) (node (node (lf 4630683653) (lf 12819226791) (lf 14430134419) (lf 141303956119745)) (node (lf 12013756563) (lf 855784546461073558) (lf 15101321431) (lf 83572547584016)) (node (lf 12550627475) (lf 35738221944865) (lf 1908841) (lf 14362673238)) (node (lf 10846928735012479320070) (lf 1679555) (lf 1007715) (lf 15033262176))) (node (node (lf 4765048839) (lf 106114751783057) (lf 122610110881943) (lf 3162391)) (node (lf 99516071190675) (lf 4362575931) (lf 123710025179345) (lf 10939990040)) (node (lf 4362346521) (lf 1153027620231053472) (lf 128108541542568) (lf 126455917625396)) (node (lf 128104984289447) (lf 15906480325) (lf 1728691) (lf 917611))) (node (node (lf 84122371432583) (lf 12282388627) (lf 136354476007576) (lf 3309867)) (node (lf 118207768879251) (lf 103916332548268) (lf 8634112179769926238370) (lf 1376419)) (node (lf 123705863905425) (lf 6778626117) (lf 7584194605) (lf 139650191573046)) (node (lf 1532077) (lf 14966972615) (lf 1007675) (lf 1532077)))) (node (node (node (lf 1204359) (lf 15906218125) (lf 123709085556881) (lf 141304358887615)) (node (lf 7674566190327676371080) (lf 34638307581975) (lf 69825498701903) (lf 3309923)) (node (lf 17593863946248) (lf 17114341567) (lf 495453140528185382) (lf 1925283)) (node (lf 125906229469349) (lf 5436399685) (lf 140203773255855) (lf 16644595832))) (node (node (lf 13221568645) (lf 16040452239) (lf 5503483924) (lf 141303889002688)) (node (lf 1677893651) (lf 4228341811) (lf 140202699612375) (lf 98965710602256)) (node (lf 4093911061) (lf 35738289045536) (lf 66528037642343) (lf 1376363)) (node (lf 127005338443943) (lf 1794255) (lf 811059) (lf 139653010145376))) (node (node (lf 11208351879) (lf 106114751733905) (lf 999917878962176198) (lf 3178789)) (node (lf 1237015) (lf 4362575925) (lf 141302345474257) (lf 105563317338136)) (node (lf 6510092321) (lf 581699) (lf 909419) (lf 136351522422836)) (node (lf 128104447385737) (lf 1695823) (lf 16443547829) (lf 17046683755))) (node (node (lf 92919001325701) (lf 33538661720085) (lf 549490837693284378) (lf 3227955)) (node (lf 100615582834823) (lf 35738356211759) (lf 486445941139456068) (lf 12215148598)) (node (lf 303139) (lf 112163408068740) (lf 130307497500845) (lf 125357211287616)) (node (lf 1925295) (lf 16040714383) (lf 17114816699) (lf 1925295)))) (node (node (node (lf 1597587) (lf 7449485359) (lf 123159329734800) (lf 1153061709118554334)) (node (lf 7674638256168252833928) (lf 34088551759894) (lf 12913153249393756520526) (lf 3309933)) (node (lf 119307817394325) (lf 12819292335) (lf 131407143526599) (lf 16644333688)) (node (lf 125905692565637) (lf 57179302821896) (lf 62129856946225) (lf 126458199326806))) (node (node (lf 13221798021) (lf 62125695688721) (lf 52232641372183) (lf 3227907)) (node (lf 1677893637) (lf 16845873339) (lf 17114587343) (lf 123154966773776)) (node (lf 855771900466610318) (lf 106115691323553) (lf 7584161893) (lf 17047027838)) (node (lf 127005875364007) (lf 1053962173398220994) (lf 2007267) (lf 15301738596))) (node (node (lf 13356032135) (lf 3959857203) (lf 999917328870719638) (lf 3211559)) (node (lf 47830433718279) (lf 532541) (lf 141302345441441) (lf 125354526933016)) (node (lf 53330676293649) (lf 1630403) (lf 1958123) (lf 117659958689846)) (node (lf 8560081976655523119240) (lf 7449731143) (lf 1153058410180968664) (lf 139654620758136))) (node (node (lf 94567664820356) (lf 270245118056103956) (lf 14967070875) (lf 3350935)) (node (lf 14429642899) (lf 69823216672815) (lf 9003074085041039229124) (lf 1335363)) (node (lf 1351843) (lf 6912860231) (lf 69826572574823) (lf 12885819456)) (node (lf 4094042157) (lf 62128917192783) (lf 999484) (lf 4094042157)))) (node (node (node (lf 1409359877) (lf 4058562945784431820814) (lf 679955) (lf 1148555359906676926)) (node (lf 10134659219) (lf 104465887019174) (lf 123710025195735) (lf 3342703)) (node (lf 972865490711134356) (lf 9371810785588751548590) (lf 1071984270166999206) (lf 12215189558)) (node (lf 8412526040113556504708) (lf 745549) (lf 508967238281003088) (lf 136353804124246))) (node (node (lf 4764803079) (lf 11215908654132681342992) (lf 51682885550102) (lf 3326211)) (node (lf 3556974613) (lf 12550824091) (lf 6510329936) (lf 9664593936)) (node (lf 999903581619536014) (lf 869299194305052832) (lf 128108608659625) (lf 13087703092)) (node (lf 8486285992611741450374) (lf 7315497029) (lf 2056403) (lf 15772467302))) (node (node (lf 1677795335) (lf 12282405043) (lf 136904298930329) (lf 3162411)) (node (lf 10256632912558071889926) (lf 499757) (lf 1859683) (lf 10201464856)) (node (lf 12953329809) (lf 630853) (lf 7584194661) (lf 12214689846)) (node (lf 483375) (lf 4058707078566841466894) (lf 140754200363224) (lf 483375))) (node (node (lf 11745222791) (lf 846776247694688404) (lf 123160135155916) (lf 3293515)) (node (lf 14429905047) (lf 106115691405495) (lf 9003074083391570215076) (lf 15033172003)) (node (lf 1351717) (lf 56630687883271) (lf 69826572574767) (lf 14362894422)) (node (lf 7315365933) (lf 62128917192781) (lf 69826438225983) (lf 7315365933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa223ecc3790871 0xa8213fc27f0b76 0x178c30247db84be 0x1f7e20d843a8fbb) (w 0x1f862f985a90855 0x157c1b1853709e9 0xc0c18681f48fc7 0x1f962d486048607)) (q (w 0x9543f3c0bf04e5 0x1fae258844e8fd3 0x13ee27d85b70a01 0x18c4319864f0309) (w 0x71419f4501800a 0x1fbe11780848fdb 0x42a3f8c5c50a3d 0x15dc30147f381b2))) (q (q (w 0x1fde2df86168feb 0x10ea3fcc5ab0525 0x95414947fb8b62 0x1ffe20d842c8ffb) (w 0x62400c0ed08a1 0x62401c0c70192 0x4a2402c0e301d2 0x48a403c26704ca)) (q (w 0xc2c0fa480982ba 0x56c09143018602 0x203627085089017 0x4da407c6a50cf5) (w 0x106c21c4811861e 0x205629785a29027 0x48c0ae880b0ed9 0x206618d82a4902f)))) (q (q (q (w 0xa8240dc5ad09e5 0x178c300481d8636 0x20862538450903f 0x10e4411c5a90c01) (w 0x20460ad8810904b 0x180a413c41b085d 0x1ed40fa48298bc6 0x20ae0bb8187031e)) (q (w 0x178c416c2f10c09 0x20c632480de905f 0x382419c18703e9 0x9240fa46498c92) (w 0x20de12a8274906b 0xe8c33386870cfd 0x6c4151483983c2 0x20f62e6871c9077))) (q (q (w 0xf661ec83dd1049 0xf760ad830f068d 0x19a60f086410cd1 0xc1c412c1b10549) (w 0x210613382a0907f 0x13ca421c1b100b1 0x12d440048458b5e 0x211e2bb86069003)) (q (w 0xa0a424c5bb0545 0x4d4228484b84be 0x1936320864c826b 0x1e3e38b878f0031) (w 0xa92426c1b30a45 0xc4c0fa484f8356 0x214e18382a090a3 0x21563a181690e75))))) (q (q (q (q (w 0x215e3c981690ed5 0x21660bb817903b1 0x4fa42dc2f1065d 0x129c22a485d895a) (w 0x21862e382a290bf 0x10ba431c15b0235 0x199c0f048658b62 0x9240c381dc8ccf)) (q (w 0x21a62da861a90cf 0x3b437e877f1009 0x5ec15186ee900b 0x39400c486b82f2) (w 0x21b63c8876701de 0x17e2437c2dd0bed 0x157c3ce48718abe 0x178c2fb48738bf2))) (q (q (w 0x21de178829090eb 0x12e243cc3c70ae5 0x4fc09b83e708ee 0x21ee16e827088ef) (w 0x21dc43ec5ab1059 0x2206350863690ff 0x15ca441c0050cc6 0x221627b84fd0416)) (q (w 0x15cc102820b03b9 0x22262f885c8910f 0xe8c00288810cf9 0x201e40381409103) (w 0x172415082bd0be1 0x182c150488b84ce 0x17d2305c2670b92 0x20cc142488d85a2)))) (q (q (q (w 0x223e0d082949067 0xe52448c25504e1 0xb142fa439580b6 0x225612f82849127) (w 0x10aa44bc48d0871 0x226e36b889986c6 0x118c2ee841b0b96 0x227628a84bb086a)) (q (w 0xe4a44fc2550521 0xaec18f48a18a6e 0x18fa451c13f0272 0x53c262463f8c82) (w 0x13f410288788c83 0x21e60c784f903ba 0x2ac452c0ad0865 0x112413485c90582))) (q (q (w 0x1774453c0190882 0xf1c0fa84fd0322 0x5e41ab88870ade 0x229c0fa48a980ae) (w 0x13e40c581910bba 0x15c0bc83571152 0x15742f948a78dba 0x1b5c29b86de9153)) (q (w 0xdcc1ca88a71157 0x229e2e588aa872b 0x22ae2e485e10be5 0x7d400c844104d2) (w 0x62c0c8855d0bba 0xd8c36b84fd09ee 0x229c1ca88ad86ba 0x1b7402b817906ae)))))) (q (q (q (q (q (w 0x5e41ab88ac872b 0xdcc1c986dd00ae 0x10ac2d684ee914f 0x22be1b18392915b) (w 0xe5445385cb0dae 0x100c36f439586e6 0x146428a81af072a 0x81c0fa43958da6)) (q (w 0x1f6c14282830622 0x9942e448a784be 0x22ce1ae84f69163 0xe5644e83950d91) (w 0x17ca44ec26503e9 0x30c21648b58bc6 0x22e62e685d8916f 0x130a45dc5150bb1))) (q (q (w 0xb442fb48bd8806 0x23061ab838a917f 0x230e02b84b507ce 0x23163ad855f0ec5) (w 0x554463c4030989 0x185c2da85d89193 0x230e28d85151186 0x177c2da84450c2d)) (q (w 0xf9c1c548cb8bb2 0x7d2467c617119b 0xb4419848d18bde 0x23562b385f491a7) (w 0x10ca46bc5970be9 0x157c3a648d986c6 0x23762f185f311b7 0x14542ec85cd0ea2)))) (q (q (q (w 0x23862e585d891bf 0x237e46f85150e8a 0x1fa2471c8a909f1 0x178c45f48e585a2) (w 0x23a646c875a91cf 0x18de31c86370009 0x1f5231cc5e310dd 0x16a421648eb8abe)) (q (w 0x23ac05f88ed8be6 0x22e446f86390f76 0x22ee45d85cb0a2a 0x10b246fc5cb09ed) (w 0x1312475c2750b62 0x230c45d415382a6 0xd8c3a248bb872a 0x23c6067810a91df))) (q (q (w 0x17ca479c3630eb5 0x8cc19748f5877e 0x6dc44e82a091ef 0xd8c39548f982f2) (w 0x222a47dc8f30366 0x641b783a90756 0x222e46f84f9006e 0x172247ec25f0501)) (q (w 0x23e413288ff857a 0x24060db817903ea 0x7d2481c2630031 0x236c3a24905835e) (w 0x1cac2af8732920f 0x172c44549098be6 0x240410588e29117 0x1774224888b0aaa))))) (q (q (q (q (w 0xd5c20c89090b96 0x146428a805702f2 0x24260d985e30bf6 0x177422484411115) (w 0x10aa445c3570b96 0xba430149099212 0x8cc2cb890b867e 0x11242208900921b)) (q (w 0x13f42ee85550416 0xd7447d85cb11be 0x146428a828b1212 0x24060a488c691f7) (w 0x22a446f49098e9a 0x2fc219490f8bc6 0x2426487835d1212 0x1812487c55f0be5))) (q (q (w 0x7841d182f7091e 0x23aa488c65f0cf2 0x2444319864f030a 0xd8c1af87030f66) (w 0x10b41a6841d06ca 0x17dc16582db0866 0x782488c0bf0bc6 0x244447448839106)) (q (w 0x241c2f948e9817e 0x23ec48488e9120f 0xe542f185190a2a 0x23ee0ca88fc91d3) (w 0x13f401783c706dd 0x17340c7887909f2 0x7b444581bc9213 0x98c1d485c90be2)))) (q (q (q (w 0xdc00c836f084e 0x5e41ab88df09f2 0x22a2445c5cb00ae 0xeac44549118bc6) (w 0x13e401b818f06de 0x17ec474891111be 0x172c28c851506ae 0x2446463873291d3)) (q (w 0x188c489c72102aa 0x63c1b783ab1116 0xd5c46f84f9006e 0x100c0a9488b8b96) (w 0x109c13188aa82a7 0x5e41ab81990032 0x22ae2ae85cb00ae 0x15ca48ac4050989))) (q (q (w 0xd444a81bd03c6 0x22ac27e83c706de 0xd5c44585551212 0x222e2e5805702f2) (w 0x2fc455c5ab04e5 0x1c7448bc8bf05a2 0x246639b86230e42 0x172c27e835d0865)) (q (w 0x17bc13485c89237 0x62c00c81f5084e 0xd5c316891b0322 0x172c02b81790976) (w 0x9a605f89170eea 0x55448ec8c70e99 0x9a648c82690e76 0x2fc48d817f11d5))))))) (q (q (q (q (q (q (w 0x6bc13486230ea2 0x1454474888b1232 0x9a645d83950a32 0xe4a445c8d90f75) (w 0x198c0f048e98806 0x24662d384ee8cc7 0x131233ec67d0745 0x24043db491b8292)) (q (w 0x7d2490c363123f 0x2484219492385c2 0xe5405d8269072a 0xa0c0c6890284d3) (w 0xadc41942898512 0x17da419c55b0b82 0x248621589038b52 0x6f42e082270c3d))) (q (q (w 0x22861b188a0924b 0x10ca493c0330505 0x8f419749298176 0x24b610382829257) (w 0x9aa497c0bf04e9 0x16ac30240a7814e 0x24ce03081109263 0x18c631986310009)) (q (w 0x1722319c0d90879 0xb1419f4935814a 0x24e61848618926f 0x204a49dc0bf0ffd) (w 0x24ec41e493d891a 0x20f60d987270366 0x1e7449fc5e3121d 0x1dac31187a11283)))) (q (q (q (w 0x17343a08795122e 0x18cc39c49438b96 0x20f44a1841b1276 0x182a41ec3730b9a) (w 0xcc00c80a1013e 0x182e12f88fd0506 0x234249dc2e90fb5 0x118c2ee48d18ab6)) (q (w 0x20f428a84bb1287 0x21dc3d0483d9176 0x9a441e48bb8ed6 0xd742154269872a) (w 0x1e542ae85a911be 0xe5643985f90bee 0x1cda41ec15f067d 0x2b408548738366))) (q (q (w 0x95414a4945819e 0x25260aa88bc928f 0x187a2ccc5990985 0x16ec150494b8636) (w 0x253e1f5838a929b 0x17da4a8c2e90655 0x9ca4a9c2730b56 0x255612a80b905ba)) (q (w 0x1cda4abc48d097d 0xc5430f49598bc6 0x25760a788c692b7 0x1ffa4afc0a90851) (w 0x11742ee49618186 0x2596061827292c7 0x25a612a896785ba 0x178c2e588c50be5))))) (q (q (q (q (w 0x10b24b5c9690ece 0x2564437496d815a 0x1c9a4acc96b0366 0x14540d985dd08ba) (w 0x17224b5c95904d2 0xaec05385f112be 0x257e1ab84770272 0xfac4af815b1175)) (q (w 0x1e6c1c58255075e 0x5e40d0845d0eae 0x9b425d805706ae 0xd5c4b188cd0bba) (w 0xdcc49e896b00ae 0x256413485190a2a 0x222613588889177 0xb0616082bf0b91))) (q (q (w 0xb0409e82b911fd 0x3ac07184291112 0x4541c583af07d6 0xd5c0bc85dd08ba) (w 0x9a428c851500ae 0x45645d895904da 0xae61ab844d1199 0x3b41c5444d80ae)) (q (w 0x22ec22681150762 0x456134805706ae 0x11362b382db0be9 0x46a444c9690ecd) (w 0x21cc44448bb80b6 0x203c3424115822a 0x222624e880f8746 0xe563b582d10729)))) (q (q (q (w 0x17bc0de83130c3d 0x256a189c17903da 0x1bc00c48cd8bde 0x2566067843c91ff) (w 0x45431189610729 0xcb21cac5150a32 0x245435f495b847a 0xd5c4a7495f918e)) (q (w 0x16e4400494f80ae 0x17724b5c45d0bba 0x25ac1ca496f8b96 0x4561348515022a) (w 0x241a1cac5cd0bb9 0x1d442f185dd0b96 0x25ae22e839512d6 0x25c608a82690a2a))) (q (q (w 0x25ce20481570989 0x25d608a81af0e39 0x4fc09e80e30251 0xebc1f383eb119a) (w 0x56402b83570716 0x25dc4b986ae92ef 0x1d041b9893d0ea2 0x25e620484c492ef)) (q (w 0x1c40ee82090119 0x25e435781590496 0xc6c0fa81bd129e 0x13042428977119a) (w 0x1d443a68975029e 0x15c1b98179127a 0x1454134874b0a36 0x82608a89710e82)))))) (q (q (q (q (q (w 0x1cec31188970ea1 0xdcc3a0841b0412 0x6f208ac971022a 0x89c18383350512) (w 0x82602b835702f2 0x38c21482c10251 0x56c104813d027e 0x5e440184bb0c5a)) (q (w 0xfac1f383af0b9a 0x4f602b83570716 0x4f2104c2e31245 0x25c413481150a32) (w 0x225e10382e4827b 0x6cc44a860b0626 0x146402b835702f2 0x182e31185cd0a36))) (q (q (w 0x23fa466c8cd05c9 0x6f414281dd04c6 0x23340f182070406 0xa0a103c1791006) (w 0x182c1038289124a 0x200c28d813d0c46 0xe2c1f385cd02f2 0xd5c1348515022a)) (q (w 0x17e208ac05712e2 0x22643dd413d8aba 0xa260a188c6840f 0x21d43a880c31115) (w 0x200e0a684c08c17 0x1d42445c403097d 0x182c16e8741127a 0x11741c583e70c2e)))) (q (q (q (w 0x17642ef85b50b96 0x15c1ab83731172 0x454134851b0a2a 0x1ebc22f85de822b) (w 0x232c2da88ce84d3 0x15c13483570bb2 0xe2e20d863284d3 0xdcc2ef84590f42)) (q (w 0x230c37187af0ece 0x145428d811504d2 0x13e2134c8c310e6 0x21ce27e860b878e) (w 0x2592461c41b0879 0x6cc3b388cb84aa 0x189c3bd82d10e6e 0x233613481150f5e))) (q (q (w 0x1d42467c45f0729 0x23fe28a88cd072a 0x1d9c05d81470fe5 0x11643d087370366) (w 0x1d4446786e311fe 0x189c3bd8515119a 0x233613481150f5e 0x23fe16b81470661)) (q (w 0x1d0c48488990f45 0x146428a841b12d2 0x1ca40d987590f52 0x9a446686210f26) (w 0x2362491c357022a 0x253e3d189258176 0x146428a83571212 0x233431087290f52))))) (q (q (q (q (w 0x1d0a28cc11504d2 0x188c3b6851911ca 0x188439481b30eb2 0x146608a8269119a) (w 0x248c28c89630da9 0x233431081150a2a 0x25a43ac451984d2 0x17343a187290366)) (q (w 0x9a446686210a32 0x3ac1504269822a 0x10f42d685088a33 0xd0c1238208919b) (w 0x2ec3ff4909868e 0xd2412683029247 0x11642ed49718686 0x25de203839892eb))) (q (q (w 0x14824bdc5770c01 0x7d24bec53d09ca 0x189c4ba497f8b1a 0x249c47e49818b9a) (w 0x127c227492784be 0x206c2174983884a 0x80413f498586c6 0x178c3eb49878692)) (q (w 0x186a4c4c6250bee 0xd7427f498b895a 0x263e270850a931b 0x264602a80570545) (w 0x164a4c9c17f04fd 0x160c41c499587d2 0x16b428649978b02 0x266e272851e9333)))) (q (q (q (w 0x21841508227037d 0x12c091499d8b8e 0x26862bb898e933f 0x14224d1c5770a15) (w 0x129c26e49a58b4e 0x21ae079886a934f 0x14924d4c55f0be9 0x1f724d5c57506e6)) (q (w 0x157c27a49ad85d2 0xa8a4d8c363135f 0x47a4d9c4530a2a 0x25ba4dac1230056) (w 0xacc44b49b78a7a 0xd1a44bc2850506 0x82418089b98442 0x93418049bb85c6))) (q (q (w 0x8c24dec3430692 0x26ec180824700fa 0x8c64de82e30412 0x10f24ddc1b7053d) (w 0xde421f49999332 0x2706184829e937f 0x270e015802d04fd 0x48a4e2c0ad1325)) (q (w 0xde421e49c788b6 0x272e02685209393 0x27362db85c50501 0xd741cd49cf89f2) (w 0x274e203839a93a3 0x27562db85c50509 0x124ebc3cb00f1 0x129422a463f8c7e)))))))) (q (q (q (q (q (q (q (w 0x276e2da893893b3 0x4fa4eec1bb0545 0xc6442849df80fa 0x173c0cc82848633) (w 0x2786115829e90a3 0x97c3ed82270545 0x101c2bb85a293c7 0x24b6496828493cb)) (q (w 0x264a4f3c4a508a1 0x15d430f4993858a 0xa94114813e93d3 0x101c2d249eb862e) (w 0x27be18c87da93db 0xde44f8c4e10a19 0x229e4f188a693e7 0x1f6a4fac2c510e9))) (q (q (w 0x13c04649f78612 0x2842e449f98096 0x58c180834693f7 0x27fe1bc88c293fb) (w 0x32e00780070195 0x1a9a500c053053d 0xa2c43546a7880e 0x280e11288d090d7)) (q (w 0x2072502c3070549 0x282612f8a0781d6 0x186a505c5bd09fd 0x283646881f5062a) (w 0x9aa3f7c3ef0fdd 0x156c2f8426b82f6 0x16462ab85908be3 0xe321c4c3570711)))) (q (q (q (w 0xd6c273438d86ae 0x10a61ac842889cf 0xdc21b7c35506dd 0x5e40de437186aa) (w 0x7060bc81c0837b 0x164a0dfc179037d 0x15542b945938aae 0x15c62aa85708ae7)) (q (w 0x66a0cec1770339 0x5dc0cf419b82ee 0x22562e68894833f 0x2652053c2bf014d) (w 0x15342b642bf8aae 0x69e0b881a68adb 0x9720d4c1710351 0x5bc0c1425d82e6))) (q (q (w 0x16262a785888307 0x161a2c2c54f0b09 0x154427145878a9e 0x6160b7818489c7) (w 0x21b241fc0fb107d 0x14b44f9486d8e36 0x20ce2da8832932b 0x26f2443c555110d)) (q (w 0x14a44d049bd82be 0xf6624983d89343 0x265a4c4c6271311 0x57c11849978a9e) (w 0x21e62e688788463 0x14024f2c53113c9 0x18f4002450182de 0x18d631a80048c7b))))) (q (q (q (q (w 0x782002c63b0009 0x19840f0463b8cbe 0x78633281e08cbf 0x972330c66f04b9) (w 0x19e41d1425d8ce2 0x19be33d83a28ccb 0xe8a338c67f0745 0x1a3427143a38d02)) (q (w 0x19ee34884e28cf3 0x138a33fc68b09c5 0x1a8c32344e38d1e 0x18ee351863a8c8f) (w 0x18d2332c6a30cc9 0x1a9432f46358d4a 0x19be352866e8cbf 0x194233fc6a50cfd))) (q (q (w 0x1a8432c46518d42 0x198635086608cb3 0x1233cc6a10cf1 0x1a740f040058d3a) (w 0x18f6343863c83c3 0x1952338c6870ce1 0x19dc32e46558cee 0x19de3c580188cbb)) (q (w 0x621d6c3ad0031 0xd5400c435986b2 0x1a0637a801886ab 0x62343c7890031) (w 0xd5c00c434b8696 0xd6e1ad801886af 0x621d3c3a70031 0x1c9400c43b38766)))) (q (q (q (w 0x1a363c180188d17 0x62347c7690031 0x1e3400c46918f22 0x1a863bf80188d3b) (w 0x62351c7550031 0x1b4400c46a58f0a 0x1bd63c080188da3 0x62392c73f0031)) (q (w 0x5c1db40198d66 0x1ace37c83b6802f 0xeda006c00d076d 0x1c3c35940138026) (w 0x19de3878676876f 0x29a273c17d09cd 0x5b434040a782f6 0x1a1e38686868d03))) (q (q (w 0xd6a1a5c6f70695 0x1734493435b82fa 0x19ee0ba867a8d67 0x19fa271c17509c5) (w 0x5d433c467f82ea 0x1a2e373868a8cf3 0x1a3a346c7050d19 0x1c6c348468f8de6)) (q (w 0x1a76389869c8d23 0x1a8a350c6fd0d41 0x1c2435246a38dde 0x1b4636386d08d4b) (w 0x1c92377c7010de9 0x1aac00c46f58dd6 0x1aae47c82a48033 0x1a3a37cc54310f1)))))) (q (q (q (q (q (w 0x13fa392c0ef01ca 0x67239fc5f90aba 0x1d56142892d005a 0x1da607780e506a9) (w 0x1dfe07780e50f1d 0xa7a3c0c1b30a41 0x8040cf4783912e 0xb94141419f83b2)) (q (w 0x1e162e085ef125a 0xa123c4c25504e5 0xa823c5c18f04c6 0x157c4f6478d8632) (w 0x1d1a43cc23d0f23 0x15dc3a3489786f2 0xd8c3dd48f98e9a 0x27ce29c87ba924f))) (q (q (w 0x1d123c2c5b50f09 0x39437a4a0f8a72 0x14ec4f64a1181de 0x284e0d9851e93db) (w 0x1874501c2031405 0xc3c1a383430c36 0xcc1404a15896a 0x13c42d385f2942f)) (q (w 0x107c20e88809433 0x286e201839a9103 0x16b413f817f09e5 0x2876219842b015a) (w 0x7d2432c86504e5 0x18da123c24d048e 0xba419f424d81a2 0xfdc1ff83a2943f)))) (q (q (q (w 0x15342a785a087ef 0x288620e842c87ff 0x344511c25b0525 0x289e07f8852944b) (w 0x2b42174a2984be 0x28b624484c09457 0x18f2517c3c900f1 0x15dc28440af815e)) (q (w 0x5c3474a3189c2 0xa42519c00d0026 0x15742cf4a358b56 0x5d42788702946f) (w 0xf6c2cf4a3982de 0x93606a824c9477 0x13ba51ec5770b3d 0x178c4d44a3f8abe))) (q (q (w 0xbec0f086749483 0x154c2f942fb8552 0x291612c85b29487 0xb34523c5e70bed) (w 0x85410b86029493 0xd441a6842a842f 0x84c51a82169497 0x19943414a35842a)) (q (w 0x85410982968d07 0x290e2a68a42949b 0x22b2527c1f70bf1 0x291a528c56906ce) (w 0x12d43bd4a478592 0x2956022850c94a7 0x10b421983671101 0xf6c2844a579496))))) (q (q (q (q (w 0x10c52a4a5987aa 0x296e27084ee94ab 0x297617685eb0c09 0x17d252fc4e114a9) (w 0xdc1aa4a619232 0x5c009868c94c7 0x7e45274a65801a 0x299e317861a949f)) (q (w 0xa9a531c17714c5 0x121422a4a6981fe 0x28ce3ba8a3294d7 0x187a535c37314d5) (w 0x15442774a6d8bc2 0x17ac3014a6f8a9a 0xeec1de87e094e3 0x19c434b856c94e7))) (q (q (w 0x161a53bc1ff14eb 0xb544414a798d3e 0x3400986a09107 0xbf253dc79b002e) (w 0x4b423742fd8cea 0x29f620e842a8ceb 0x187243ec87d0525 0xebc23f4a7f861e)) (q (w 0x2a0e1e884c09503 0x17da542c42708ad 0x12243384a8785ae 0x3fc40e4a89891e) (w 0x242411682089517 0x8c60af89bd0462 0x26f60bd81770501 0x115a546c5c10509)))) (q (q (q (w 0x2482547c0cf06e6 0x22b2548ca1d058a 0x8c435c4a938abe 0x17942f94a958f6a) (w 0x2a6616a8330952f 0x6f243ec2f110f9 0x2a6e290851d0456 0xa0a273c55909cd)) (q (w 0x8b42c84a17942e 0x2a7e2f187f4953b 0x24a550c42706b1 0xf54261409380fa) (w 0x502551c3f30726 0x15a427741418252 0x12d430f4aa586c2 0x15a41b387e0954f))) (q (q (w 0x2a0e54184c49553 0x2aae17781a30521 0xe4a556c1a50529 0xd8c5484aaf86e6) (w 0x2ace0d5829e9563 0x113a55ac5e50bed 0x7f40c14ab7895e 0xdac05e84329573)) (q (w 0x187c2ba850a86d7 0x2aee2fb85e10b4e 0x1474134c2690a3d 0xfa41c64abd8bf6) (w 0x15415c4abf8a22 0x2b0605284288573 0x11f2561c45d0bb5 0x130223ec4830752))))))) (q (q (q (q (q (q (w 0x33c1524483829e 0x2b1e2bb881e958b 0x1682564c6210bb5 0xb8c4c34acb8abe) (w 0x17224c3c6250606 0x16b42184acd8852 0x2b3e15a81288863 0xe32568c363072d)) (q (w 0x114422984a3009a 0x116c076882095a7 0x2b5e2ae84fa95ab 0x2b224e5c04b1395) (w 0x149256cc45f0b96 0x188c2ed4adb8096 0x2b7e168887095bb 0x1cca570c0f308a1))) (q (q (w 0x6fa571c72b0a6a 0x2b9602b822b0a36 0x114a573c06b0249 0xe32574c0f310c2) (w 0x109c229845107ce 0x2bb6035868a95d7 0x19c0ac80e90245 0x15e41bb850895df)) (q (w 0x13e4162813c95e3 0x6642e2827f027b 0x2bce06485cf10a2 0x2bd608f80490249) (w 0x67257bc9d509f9 0x1cca57cc285125a 0x2b445d4afb8a76 0x147408a851e95fb)))) (q (q (q (w 0x2c0629c8ab095ff 0x1f6249ec3791279 0x139446f4b038836 0x8b44f048df8a7a) (w 0x2c160dd897c93c3 0x280612f8a010fb5 0x6fa583c3ed0b21 0x100c2d24b0980a6)) (q (w 0x1682586c55f1617 0x14c3454b0f8466 0x2c46150829f013e 0x2c4e29e84e515fd) (w 0x180258ac53d0bb1 0xf641ef4b178afa 0x19f21ecc57d06ea 0x278446843df8ca2))) (q (q (w 0x2c6618c861d0c36 0x14b458dc36309e5 0x91c19f4b1d89c2 0x157c2cf424782be) (w 0x2c86311861a963f 0x10ba4e9c06313a5 0x14a42784b2386c6 0x293c1984b2589c2)) (q (w 0x11ac2164a4f85aa 0x5c40b98290964f 0x15d417488289653 0x172c27285c89657) (w 0x2cbe2f185b2965b 0x21d2598c62709b5 0x5a45984b3385ae 0x235e46b86029663))))) (q (q (q (q (w 0x2c4a59ac2550b65 0x117c5984b378aea 0x1874117813e9663 0x2cee0b084d89673) (w 0x291259ec18f04fd 0x70c28f42ad855a 0x12a6254861c948b 0x95406182cf04e5)) (q (w 0x2d062e7878a967f 0x18725a1c15b023d 0xbc41944b45895a 0x2d260318110968f) (w 0x47a5a5c15b0685 0x20825a6c45f02d2 0x1c408d482188b2 0xbc41954b4f82b2))) (q (q (w 0x2d4e2e6828296a3 0x2d5622f86270bbd 0x175a5abc6210bbd 0xbc43fa4b598a7a) (w 0x113c02a845096b7 0x2d7e07e845696bb 0x2d6a5b0c36f09f9 0x2a7430d4b5b8bc6)) (q (w 0xc0419f4a9d8c2e 0x2d962df8b5c96c7 0xb5c5b3c1470655 0x2dae074811a96d3) (w 0x2aa5b6c18f0509 0x39c0638263084e 0x2dbe0a583308157 0x23525b8c4e509f9)))) (q (q (q (w 0x101c2d148d585aa 0x8342b94b73847a 0x2dde2128b5c96eb 0x9c25bcc5410bb9) (w 0x5fc27d4b7b85a2 0x2dfe0a7832a96fb 0xa525c0c0ed0239 0x6cc0ec4b83819e)) (q (w 0x2e1e1748328970b 0x29025c4c3090549 0x6cc1514b8b85a2 0x2e3e0ae811e971b) (w 0x2ba6025804d15d1 0x2e4617482330651 0x97c5c9c5cf0509 0x63c0638284972b))) (q (q (w 0x129430b4b978b9e 0x49e09382c29733 0xa525cdc18f1729 0xe1c5504b9d8ff6) (w 0x164a550c45508a2 0x9841404b9f844a 0x90c41a4ba1831e 0xbd417b8838906b)) (q (w 0x2e9601b819a9747 0x2bc25d3c4e50f01 0x58c50a4af18a62 0x18fa5d5c6251753) (w 0x1b425d6c0b5018a 0x1b740068013002e 0x2ec615d8128975f 0x2ece299853b0f81)))))) (q (q (q (q (q (w 0x1fee06c87fb0525 0x2ada5dac0eb0549 0x2ec409c4ab7884a 0x2ede230811e9763) (w 0x75a5dcc38f097d 0x2eee03681890496 0x2ef6079845b08a9 0x2e9a5dfc56f09fd)) (q (w 0x7f42fc4ba78a7e 0x8bc1f785909783 0xb6c5e082709787 0xa54023843c9783) (w 0x21dc38c4bc581ba 0x1bec20d85b2978f 0x2f2e24687de9793 0x1a4037878b0d01))) (q (q (w 0x5cc0b882948f17 0x2f3e5cd86e4979b 0x1a045e8c0c910a1 0x2f4e12f80ef01ca) (w 0x27c5eac0fb0d01 0x1acc2e6825f0506 0x139c15e89fa97af 0x6c40d981f50d02)) (q (w 0x97c385816d030e 0x63c37249fb8b9a 0x25160a3894497b3 0x150c38187e30e21) (w 0x1c0a5eec16f17b7 0x1c442f18bcf1352 0xa0c16286210e32 0x1b925e7c5cd04be)))) (q (q (q (w 0xde42864bdf8a82 0x1bec5ef870717c3 0x2f3c45c89750a4e 0x25d62e6817502e2) (w 0xa7a5e7cbdd0dc9 0x2546162825f12a2 0x1a0441984e71269 0x254402981ab0366)) (q (w 0x5b43728b9b031a 0xa0c4ba86ff02aa 0x97c4a288950b9a 0x25161828ab29067) (w 0x1bc43728bd70412 0x97c385816d1066 0x188443a87189067 0x1bfc463871092a3))) (q (q (w 0xb145ee85d912a2 0x1c2c10486f1028e 0x20cc2e6816d13c6 0x63c4fd49518dca) (w 0x1acc14182810dca 0x1f6c4f182a312a2 0x20ce2e6825f1066 0x25460ba817117c1)) (q (w 0x25d64198a090d89 0x268a4fdc45f1591 0x1c1c559c17502e2 0x233c293871117be) (w 0x25d438c88330d8a 0x5d40b78b1a97af 0x1c425f0c70317bb 0x1c6438385271566))))) (q (q (q (q (w 0x24f437d4be392ea 0x1c1c5f185dd08ba 0x1c6441986c50b9a 0x24f65eb86ff12ea) (w 0x5cc2ee845d1791 0x20cc36285cd02ea 0x20ce4ba87190bc6 0x20ca4bac55f1471)) (q (w 0x1c1a419c93d17be 0x1b9429f87111346 0x24f6293817502e2 0x5bc49e8b1b0e05) (w 0x20ea49ec52702ea 0x6c4340483b8202 0x2e5c15180c91347 0x28e612f8bd31736))) (q (q (w 0x1c1c4a88a8b0df5 0x97c5ee87030a7e 0x1b9449e87190a4e 0x1c1c2958ab0927b) (w 0x97c07582a30366 0x20cc38a8a390e06 0x31c06486809473 0x2da418386f09517)) (q (w 0x1f6c51c86c505d2 0x63401581d89563 0x27c49e829d17aa 0x2f260a3810a927b) (w 0x173c29789b10e05 0x1bc41048a170e22 0x6cc34087071792 0x24f414f80530356)))) (q (q (q (w 0x5b455880cf013e 0x1c5412f816f0e16 0x2b451c86c51066 0x24f6182884e9067) (w 0x2ac651c89230d89 0x2ac655880ff0df5 0xba451c8b690d89 0x268a51ccab10fb6)) (q (w 0xb0c3ed829f0146 0x6340c381f505fe 0x824141827f0b6a 0x20cc12f870b02da) (w 0x1bc44a28a390de2 0x10ea051c25f1472 0x266a161c61f090a 0x28c3724833836e))) (q (q (w 0x208e411843a8147 0x21da4cdcae90245 0xa1243bc17302e2 0x341b749a38b8e) (w 0x2ac61748b289473 0x2ba62e4851708ad 0xe4a5b4c0d91799 0x17345614bcd877e)) (q (w 0x11745ed85dc97a7 0x157c2784bd582de 0x2f6e464871097af 0x17343728bd50d8a) (w 0x2f7e1e3836e97ab 0x16fc22b4be3805e 0x2f9e1b98be58c3e 0x1bfa5f4c4591591))))))))) (q (q (q (q (q (q (q (q (w 0x2f1c2e68be917aa 0x5c40b980a30dda 0x188c5e785d8978f 0x2f1e5e386f10b9a) (w 0x17cc162855d139d 0x1c0c372818f0bee 0x5bc5e787110fc6 0x2f1c38c85e30b9a)) (q (w 0x2f1e242897a939f 0x17625e7c6270bb1 0x25443834bd58c42 0x1bec29386e50a82) (w 0x5d45eb4beb939e 0x12344bd4bd782de 0xd7457b4bed8bc6 0x106c216842b015a))) (q (q (w 0x2fac4e786fb0b9a 0x2bde5eb8703031e 0x1bb44e78b690df5 0x188c45c49cf8146) (w 0x2bde57b86e497af 0x1be436281190f15 0x1c0c4e784e50bba 0x14c429b86e50e0e)) (q (w 0x2fac57b85cd0e16 0x2da436249cf8e22 0x2fae48a86a895ef 0x2b43ff4bef969e) (w 0x1aa40ab8bee97e3 0x1bb414a80cf169e 0x1b940b981710146 0x1bb45b486c517e2)))) (q (q (q (w 0x1a434046a98146 0x1c0a5f7c11b00de 0x2fbc1318b971132 0xa54067815d0dca) (w 0x1bb40b981710836 0x2fc435486ff0146 0x1aa605186ed15ee 0x142c286857517cd)) (q (w 0x5d40b887110a5e 0x2bde25a89cf0e2a 0x13f427c83c71471 0x2f74381853f031e) (w 0x115c1c08a398a76 0x16d42de85bf0bda 0x2f9e4e787150e16 0xf1c0fa8bbb06dd))) (q (q (w 0x63c27e82c109f2 0x14ec5ee87030b9e 0x146c09f813b0fde 0x135c28b83870a22) (w 0x1c2c0b6845108ae 0x28e228bc9cf0e2a 0x1c2c2dc85c3084a 0x28e62c589cf0e2a)) (q (w 0x163451c85170c35 0x1c4425a8be70c3e 0x1bec3728af70e0e 0x2f6c37f45178d52) (w 0x1b1459482e90a2e 0x5cc0b88295019e 0x28c37688770e32 0x129441787188a2f))))) (q (q (q (q (w 0x1bec05186ed090a 0x14cc38a4a398d52 0x2f9257bc707139e 0xba42ba8373096a) (w 0x142c2868719019e 0x2bdc43b82951652 0x5d40b981710e0e 0x1aa437d80a30dda)) (q (w 0x13141e8849c95ef 0x17dc20e83250982 0x1a2453385e10b66 0xba407084b50c9a) (w 0x21dc14a8b290e32 0x40b981710dfe 0x273c19081750006 0x145c08180a30dda))) (q (q (w 0x2a82000c6a90df6 0xe0ae80ed136a 0x1bec22d8af702da 0x451c85170d52) (w 0x7640d782088003 0x14fc59e818f0f16 0x5b458087030b9e 0x1bc44e787150e16)) (q (w 0x1b941c38a8b0002 0x12fc2018710893b 0x14fc5794517890a 0x39c3408bdd0e06) (w 0x1b9428b845701e2 0x127656a86ff093a 0x1c4228bca8b0f15 0x1c5424e864d8a76)))) (q (q (q (w 0x2f64142449d939e 0x2c04381842d015a 0x171c20c89cf0e2a 0x1c5224ec49d0b72) (w 0x1ca326c9cf0c9a 0xb8c4e5802f048e 0xf1c2b9888703ce 0x14fc0c784f909fa)) (q (w 0x1c2c0b685cf09ca 0x1bb43728b2905d2 0x4378849d0146 0x57c5f586fe893b) (w 0x1bc419f814302c6 0x12745f046818002 0x14d44ba449d8c9a 0x19364e787150e06))) (q (q (w 0x1aa60518b690dd9 0x13f43c583c7110d 0x14fc0c78bf109f2 0x139435486e50d8a) (w 0x1bec388864d0b9e 0x56c5b1449d893a 0x173c1708ba08c9b 0xb1425a8aba8f17)) (q (w 0x1bec55986810e32 0x1c5429781710d52 0x1a0624e8707139e 0x187c37f84851115) (w 0x2acc37d871915aa 0x273c38a852f12a2 0x17042e3849d0e0e 0x6b41158a8b050a)))))) (q (q (q (q (q (w 0x145a354c18f0b9e 0x1aa228bc5cf00d2 0x63c28b81d3044e 0x4378878b106a) (w 0x2ee2354c70b02da 0x10cc28686ff090a 0x1ffc37d8ad508ae 0x14c02b80ad0b8e)) (q (w 0x8240e08b3d0502 0x5c428b81d30d52 0x63c2e780a302ea 0x4378878b106a) (w 0x1c54297870b02da 0x5c624e8707139e 0x5c43628ab10d01 0x1e2c41a80a30dda))) (q (q (w 0x1c2c0b680010de2 0x16ca000c6e50e22 0x14ac5ee40a3883a 0x127438380010e06) (w 0x2302000c9cf0e2a 0x5c628f816d87d2 0x4374816f10f5 0x15d42cf400182e6)) (q (w 0x5ce0b8878082df 0xa7a0bac1b51181 0x17a42d9449d84ca 0x10fc4d588228a2f) (w 0xa9414f80cf0b8a 0x5541984681891a 0x1b1622c85de8d53 0x492372c1b30719)))) (q (q (q (w 0xdc1b746e980de 0x1bc602d839a8ddb 0x138a37dc4851179 0xd4c33c44e386a6) (w 0x19ee1a9867a8cf3 0x27c21a9c3530cfd 0x14ac52f467f8a56 0x1c0e2948a308dff)) (q (w 0x2baa383c53710f1 0x1c1454a470b801e 0x1c5629a8a3e8e23 0x2a6238cc3a51501) (w 0x124c1ec48778472 0x105c1d2841487b3 0x105e1318b96882b 0x2ba1ecc3f507b1))) (q (q (w 0x1d4a057c001016e 0x19ec2d940b781fe 0xde406d828d0c7e 0x10e421d87dd06f6) (w 0xd8c1b280011496 0xa3620d842b0836 0x1f7a43cc41b1131 0xde41c5495181b2)) (q (w 0xaa415582908717 0x26ae1bc850892eb 0x1ed453249cf89c2 0x28c62d6842c93e3) (w 0x28e603481b103b1 0x297e00780070199 0x299633786850935 0x16b41b0856109dd))))) (q (q (q (q (w 0x299e212845686c3 0x2a0606d825b0529 0x220a47ac8f50855 0x10b421585f7004e) (w 0xf441cc48838002 0x2b9a409c3751026 0x31c08f4a8b8192 0x5342624a9581ce)) (q (w 0x2ac63618a99880a 0x1eda559c22b03a5 0x1722573c53b0a72 0x101435f4aeb8c12) (w 0x163430f4af38806 0x27b62af89ec95ef 0x6b40e94b298f92 0x2da62af8a3c96c7))) (q (q (w 0x25fe292855712fd 0x4c00680170031 0xd944404b978d7a 0x42b2842d0866) (w 0x2ee625284569743 0x84e109821b0b45 0x270258bc5a9162d 0xb542fb4bbb8366)) (q (w 0xa4402180e097b3 0x15c22a40e18526 0x13422a4bdb80a6 0x158c41c4bdd8092) (w 0x427984f1077e 0x17a424886008ac7 0x1fe63fc860297c3 0x3212bc2570fcd)))) (q (q (q (w 0x265a3f3c40f081a 0x431849978002 0x1600080048c63 0x220231ac0010c69) (w 0x431f48818002 0x18de00086368c7f 0x199a31ec0010c79 0x433446678002)) (q (w 0x198e00086628cd3 0x197a31dc0010c75 0x40f0465f8002 0x295e0008a5683c3) (w 0xbea41cc0011071 0x412642fb8002 0x2e8e0008ba2849b 0x1ec2000c0011759))) (q (q (w 0x1f025d6c5410a86 0x199a5f3c57d0b02 0x1fc41514beb8c7a 0x6cc29f851e97df) (w 0x1c40e94bf389ca 0x2fde00083a297eb 0x2fe63318659034d 0x25ba5fdc4030b45)) (q (w 0x138458d4bfd8a86 0x3400986ee97ff 0xe8a600c7a9002e 0x3e42284c038c7e) (w 0x13fc36b4c05884e 0x17142dd855d0abe 0x76c01681d4980f 0x1a9e35386de805b))))))) (q (q (q (q (q (q (w 0x472482c1791209 0xa8208ec0f117ba 0x1152604c5c701e6 0x1402605caa1071a) (w 0x30361388273004a 0x167a0cbc19709f5 0x303e2be860107a2 0x1482418c6351061)) (q (w 0x2202608c1b5070e 0xd94262842d07e6 0x121c33e4c1386be 0x6ac44e4c158916) (w 0x254a3c6c2a50f1a 0xc6430f489d8186 0x30661af8c02982f 0x306e21580c10166))) (q (q (w 0xdec1ba841b0ffe 0x307e2a08730983b 0xa4a610c3391172 0x237c3da4c2381b2) (w 0x2fc217835d06c6 0xec41d5845f175e 0x309620d8555076a 0x15642ab8c1f15fd)) (q (w 0x1164612879a984f 0x30843a58c270f52 0x308460f85de9843 0x6cc2924c218672) (w 0x309e0de8524984b 0x13e2614c30f0fa1 0x15541d584f70dda 0xc243e846ed8ab2)))) (q (q (q (w 0x30b629d87c89857 0x1ed2617c04d1181 0x227c3b04c3189f6 0x14fc28f8bf30342) (w 0x155c2d2855f0f6a 0x30b411982e90ab2 0x2e5c2038c210f9a 0xeac1da83b1049e)) (q (w 0x2912619c7310f92 0x29162ac8557039a 0x30d628f80570a39 0x149261bc5590aae) (w 0x15642ab81bb1322 0x106c3198bae9873 0x13402a879b0246 0xec41d58373070e))) (q (q (w 0x71c3984c3b876a 0x155c61d8525187b 0x30e43b08c370ab2 0x11945f8811a9877) (w 0xe1c02680550f36 0x30dc61d8c3d0a4a 0x27c261dc5590aae 0xeac1da85cf1602)) (q (w 0x28433b4c3f8762 0x156c50b82830b92 0x30fc3a54c418ab2 0x30fe61087cd1866) (w 0x8cc1278b29172d 0x2ca61da83b10756 0xcdc61d8c3f1881 0x3084619874b0666))))) (q (q (q (q (w 0x7a4522819c9843 0x6745f8827e833b 0x23d433e867909d2 0x152c20d84910b66) (w 0xf6c00385030f0e 0x6763ee85e30c06 0x67453d838716bd 0xec41d587dd090a)) (q (w 0x94c61482e9076a 0xccc619874b0b8e 0x1124613419d9842 0x9fc08d8125148a) (w 0x15640f785570192 0x86c0d44b5f9386 0x196c3e88829184f 0x2894021863d061e))) (q (q (w 0xba43c382910526 0x19dc00d82530a06 0xed45d78263033a 0x97c3b083ab0762) (w 0x2d7c619874b1842 0x67433b833304be 0x30cc3a58c2104c6 0x23042924337866e)) (q (w 0x2914614c1bd16bf 0x308c36e80c904fe 0x67433b83370f36 0x94c131825f0ec2) (w 0x155c619874b1842 0xba42ac83b103de 0x3cc151419d8666 0x178c246828c8667)))) (q (q (q (w 0x30863fe8760866f 0x30ce091809f0249 0x30ee07280ef0ced 0x1efc1748a9f0f91) (w 0x67618787d1033a 0x1bb2565c5771595 0x159c41c4c3f8b96 0xa7c58482a09883)) (q (w 0x310e3128b449613 0x31162ad85570c31 0xeac1d884bf1801 0x121430f4c47876a) (w 0x10242ad8557188e 0x2e5c62286251802 0x93c1d583b50762 0x6760ce87310f92))) (q (q (w 0x93c5cb823313c9 0x1f441d583b50762 0x67639887c9033a 0x30fa4f2c3790725) (w 0x307c3df4c458a86 0x189c3624c47833a 0x30dc57f88c10f52 0xec42ab8c470a3a)) (q (w 0x1b160ce87bf0ab2 0x1cc4031824f0d79 0x1b143e68c2d0732 0x311e1b9851c986f) (w 0x18c5cb4c37986e 0xeac0a1816b021e 0x27c2624c3b50762 0x1f34398853f1652)))))) (q (q (q (q (q (w 0xec41da86c58d8a 0x2ca60ce87bf0756 0x2e5c3e48407186d 0x2ca42ac8557049e) (w 0xed45d7819d0f7e 0x2ca639883ab0762 0x30de14a85b10c65 0x312e5aa8aff1801)) (q (w 0x29162aa8a4509f5 0x2e9627c8ba509ed 0x31362ac855503d2 0x312c616cc2d0f99) (w 0x15640ce87bf1652 0x155c1d583b1076a 0x101c62383929653 0x15642ab8a4506ba))) (q (q (w 0x93c5cb819d0f7e 0x29161d583b50762 0x8cc1278791172d 0x1f245948a4513e2) (w 0x1e461d883ab076a 0x1cc2461c0cf1185 0x30ec42047918f22 0x1b143c848418cee)) (q (w 0x1efc1d883ab076a 0x32433b419d833a 0x1440a046c5818e 0x5023c8c00f00aa) (w 0x29160078053009e 0x6f2594c0c70251 0xd8c3da4b9780a6 0x267e029899e988f)))) (q (q (q (w 0x15541ae83631861 0x300a625c17f1863 0x53c3ba4c4f87a2 0x23dc3ba4c51833a) (w 0x156c30f82e9033a 0x314e3d48c510aae 0x14fc3da8b0d0f91 0x1ea439882330a4e)) (q (w 0x6cc42d876098ab 0x314c3e88c550a3e 0x8cc2ac855718a2 0x1ea4398819d0eea) (w 0x1ed441584f898a3 0x15642aa81f303de 0x15642ab8a1298a7 0x315649882909427))) (q (q (w 0xca262bc2d70651 0x187c3e84c59859e 0x155c2ad82e905e2 0x316c1198c5698b7) (w 0x230262bc19d0eea 0x21842284c5d88b2 0x315c07f876098bf 0xd8c167886498c3)) (q (w 0x116c3a586dd017e 0x31845c68c5f04be 0x6cc628819d0eea 0x1d842ab8bf30f6a) (w 0x1d2a628c73118ae 0xa9412f82e918b2 0x230402a8c3918bf 0x1d840d9852518a2))))) (q (q (q (q (w 0x15641d8855718ae 0x1cc40ce87750466 0x8cc62f8b8c9873 0x3146398819d0eea) (w 0x23e2088079011d 0x1f4436e84ad02b2 0x31443b0882d01b2 0x94421c843f0b52)) (q (w 0xec41d581ef03d2 0xdcc242819d0eea 0x15c0038c390572 0xe1c3cd8051009a) (w 0x195c0fd865e98a3 0x169c2f481a90ac6 0x20b4021857d0afe 0x21f45a38a5d0c0e))) (q (q (w 0x1e1c2a582f118aa 0x30e424285030466 0x1f2429f87b50a4e 0x315e398819d0eea) (w 0x30e462b84b50fa1 0x318e25a8c3898c3 0x1dd4631887f0fa1 0x68461c8485033a)) (q (w 0x31842ab85590a3e 0x284c62f89b290ff 0x112c43f87610366 0xae462888c1088a) (w 0x6743ba82330762 0x3092225cc390e62 0x1f4243fc5590aae 0x7a4291897f18ae)))) (q (q (q (w 0x15640f9870f0aae 0x26ce398887f0ec2 0x155c4d981c70a39 0x112e22587310ab2) (w 0x15dc3fa85a71355 0x67416b87749367 0x30e6167889c984b 0x1dd2628c19d0eea)) (q (w 0x1f4262bc19d059e 0x187a553c2f1154e 0x317e2ab855b094a 0xcc2630c4ad0c3d) (w 0x1dd41198c63829e 0x187c25687a9033a 0x8cc5c385570ab6 0x1dd25c3c19d0eea))) (q (q (w 0xa7a5c8c19d1722 0x2d1c3b08c6584be 0x8cc5c387d11722 0x31443a5819d0eea) (w 0x1ed42e78c52970f 0x60e01281829723 0x2a9a5c3cc25170d 0x2a9e2ab855b05d2)) (q (w 0x53c36e89c70f51 0x46a4e3c143028e 0x3b436e4c2581da 0x6743ba8147138e) (w 0x2a5433b49c7865e 0x156c5cc4c5180d2 0xba462c4b998aae 0x319e07f82a498a7)))))))) (q (q (q (q (q (q (q (w 0x2b2a3f2c7e50fb1 0x31a63e48acb8a52 0xa7a635c2e50501 0x18d43244c6d8b76) (w 0xdfc06e89988c93 0x155c2ad8c609333 0x230e461811a98df 0x262a637c2e918dd)) (q (w 0xba45a2498b8636 0x319c3b04c718aae 0x115a633c2e905e2 0x1152430c0ff10c2) (w 0x33c4ff4c7381da 0x2b161748ac498eb 0x48c4cf80f30381 0x12c0e281be98ef))) (q (q (w 0x2f6c14e81c0838b 0x71c0e184f898f3 0x31ee5c385590aaa 0x13ea63ec0570719) (w 0x1d2a63fc1c70386 0x18e60e38b910c72 0x320622585330f7d 0x234a31cc639170d)) (q (w 0x234e0ce87750466 0x320e22d83790f35 0x18e44c785770f91 0x1efc6408b870342) (w 0x187a31cc7310896 0xba463881250992 0xcc419480ad0286 0x156c20d82cf085e)))) (q (q (q (w 0x6743ba82330aae 0x18e43e881ef038a 0x1cc463f835d0896 0x317a167c555170e) (w 0xb443cd832905d2 0x71c5c8874b059e 0x6743ba82330e62 0x1ed431c87d1170e)) (q (w 0x2f6c5de81c0859f 0x320c1bc879b094a 0x7bc167867f06e6 0x112c3df8b870342) (w 0x271a167c6390fa2 0x8cc2328c5f05d2 0x17440f78b87038a 0xb3c31c87d10896))) (q (q (w 0x2e1a232c19d0eea 0x11943d449c7987a 0x317c63c89d888cb 0x31f41bc879b094a) (w 0x6841d881ef0cfe 0x1f4422587bf170e 0x119623287a90c72 0xb4413c8c4b10c9)) (q (w 0x1bb42e7874b017e 0x1dd43d482cf0dba 0x30f423287b5033a 0x5fc13842cf970e) (w 0x17dc49085ab1862 0x1bb42e7874b05a2 0x11960ce8775138e 0x20e231ccb910e61))))) (q (q (q (q (w 0x55403248658af6 0xcc41cd864502ae 0x107c62b83fb0c6a 0x13cc44c81811102) (w 0x1e1c2a5836306fa 0x263c1eb84e10466 0x1dd4167852b0cfe 0x1efc23287b5033a)) (q (w 0x6065c381a10896 0x9fc295c0ad11b1 0x6043a584650f6a 0x318a0c0cb870386) (w 0xb3c1198181058a 0x606398819d0eea 0x7bc0e0852b1129 0x6043e681c30896))) (q (q (w 0xb3e5c381c71722 0x8cc5ea8c690fa1 0x2e440c087cd0b9a 0x112c3df8b87038e) (w 0xeac08b808e88cb 0x112c5c381c50762 0x7a40f7819d04a2 0x1dd40a788f6811f)) (q (w 0x14ae23287a9033a 0x1e6c04787f30db9 0x53c2ee852b154e 0x17340ce8775015a) (w 0x6c43b0804f000e 0x71c23287a9059e 0x23e0c087cd170e 0x6743ba82330d51)))) (q (q (q (w 0x9fc16284650f52 0x23e5c381c3011e 0x1b7422e89950f35 0x17345c885dd011e) (w 0x1f3422581a10f7e 0x23e5c381c70302 0x267c2e9845d1599 0x3c13588d30286)) (q (w 0x7bc2ad828b0382 0x112c2ac83b503e6 0x1d2c5c381810f9a 0x26543da42cf811e) (w 0x1efc232c5d318f6 0x1f345c381a10896 0x2fc4092452b8302 0x112c0e2879b0a56))) (q (q (w 0x14ae0a18b8703de 0x50c295845d18ed 0x1f340f7844b038a 0x2532295cb870302) (w 0x177409185b9026a 0x112c0e280f308ba 0x1d845c381c703de 0x4d60c087cd059e)) (q (w 0x2534354c2e90659 0x1774168852b0466 0xb3c3b08b87038e 0x23c3a581810f9a) (w 0x1d84075819d0eea 0x4d43cd8465059e 0x1f340d0844b0f7e 0x10aa09acb870302)))))) (q (q (q (q (q (w 0x11743cd841b1862 0x6043e681350bbe 0x4d65c381c3038e 0x1dd409a89170db9) (w 0x1cc4047874b033a 0x4d62f185f4811f 0xde42bb80d91199 0x6764b4874a8303)) (q (w 0x243c3da41c79172 0x1f442f187c90b96 0x1d842ec855713b6 0xd8c41341c7838e) (w 0x1dd2225c0bf059f 0x22e43a581c715be 0x17643e485cb0f6a 0x14a4201859e838f))) (q (q (w 0x15dc61f87b50abe 0x15642ab8aff0f7e 0x1ea431187d10f92 0x1ed2232c1c70c4e) (w 0x1bb420183791142 0x1efc2e689630f36 0x1f242ac855715fe 0x1fce43887b48a57)) (q (w 0x172c3f946ed8dda 0x11943ba82d10dda 0x14ae29587c90e96 0x1f42376c9a90c71) (w 0x1d2c16886211482 0x11943ba845f072a 0x71c29587a90f92 0x71c4b787b4838f)))) (q (q (q (w 0x71e29587a908be 0x18e4295c8710f91 0x18e6232877505ae 0x14ac3da8c451899) (w 0x1dd431c874b05a2 0x245c3a5452b88ca 0x11943ba852b0b9a 0x307c0e3c1c70dba)) (q (w 0x1ed42a1873088cb 0x18e61bc87028a57 0x1f223f9c2e9153d 0x11943df84e1147e) (w 0x11960e3852706c6 0x157c469c36309dd 0x119429548f789c2 0x100c4ab41c7838e))) (q (q (w 0x14ae1b18a9288cb 0x24e24a6c0510719 0x93249cc5570ab6 0x344085495780c2) (w 0x13cc55c84ee92df 0x123c2c0860089df 0x271e0aa84c4933f 0x2faa4ecc36314f9)) (q (w 0x1a4a549c0250136 0x1a0c20546938c76 0x1a0e1bf867e8817 0x29c21fdc3fb0989) (w 0x15942f94ab985da 0x2b7e18d8c60959b 0x2e1e06980d70c7d 0x2e462f382cb0be9))))) (q (q (q (q (w 0x21fa5dec4ed04e1 0x25ec21c87bf06e6 0x1cc43e485e90842 0x14bc50987be97b7) (w 0x1f240e387cd0a4e 0x2fe42854a138e62 0x25ec41185a701ae 0xd8441c48238aee)) (q (w 0xdcc3da843907b2 0x208c3df887f17e6 0x152c2ab82ed17b6 0x1b7439887c90f0e) (w 0x20e2411ca130516 0x23544114a1383ee 0x20bc2f182f30ec2 0x31bc3e848238f92))) (q (q (w 0x18da411c7a91046 0x156c56f4bdb803e 0x1f443b08adf8aae 0x1ea441187dd0ff6) (w 0x15446048238dba 0xec40d9887f054a 0x1f443128938983f 0x1cc460f87bf158e)) (q (w 0x1dd421a87c90f52 0xd843da49399046 0x195c293853f0cde 0x2c5c3df81a90a46) (w 0x1e1c2a5855712f6 0x16a40d087310f92 0x25fc4df87be86c3 0xdcc21083610fa2)))) (q (q (q (w 0x10ec0d08219008e 0x1d8406c8b9d087e 0x1c3c0f482e91272 0xd8636e855903e6) (w 0x1dd449c87dd1855 0x1d8221dc3611046 0x1b741b0843b0ff6 0xcfc0678c4886c3)) (q (w 0xb146338775054a 0x6cc5f987b51352 0x23c2ab897b0f7e 0x178c3e487310dba) (w 0x1ea41748c5f0fa2 0x1f4221dc3610f36 0x10ec3d487dd15be 0x23c49b88748877))) (q (q (w 0x1dd421fc16305d2 0xd843cd87a9154e 0x317c3e8843b0ec2 0xd843cd87a905d2) (w 0x1ed429f86ec8877 0x1cc43f489a90e96 0x1bb616b86dd0f92 0x1ed438ac3630e29)) (q (w 0xa440d0851f0a7e 0x155c37685ab0b4e 0x71c3e687c90ab2 0x2d9c36e46ed8e62) (w 0x1c5627087148fd3 0x1ed441585cf09fd 0x1dd416b87e88ff7 0xca23f4cb990c4a))))))) (q (q (q (q (q (q (w 0x1f42411c2d50472 0x1ea43ee89378fd2 0xd8621d83610f36 0xd8436e81491179) (w 0x7e42cf43618f92 0xf461b443b8b46 0x1efa49cc0d9007e 0xd743fd487f90fe)) (q (w 0x2a5c53e855f0ff7 0x15642aa81f303de 0x1b724dfc7c90e62 0x1e6c20d842d0176) (w 0x2e7632f8656962f 0x1f6c3e887f30f7d 0x97c07f8adf171a 0x1bb23f9c7310f92))) (q (q (w 0x2a7c49b46ed954e 0x1d8455386ed0f7e 0x2c5c3d487c90fe6 0x1a14566866e8ddb) (w 0xba4301857d092e 0x152c4df89f5067e 0x1f241b0808f0f0e 0xf541c949378bc6)) (q (w 0x50c21a893695bf 0x307e58b86ed0eea 0x307c3e886251731 0x2c5c3d486ed0eea) (w 0xcbc2cb85f28ddb 0x1d8455386030f92 0x24da2cbc5e30fe6 0x2b7a3f9c7a902c6)))) (q (q (q (w 0x1fcc3ba493787a2 0x2c5c21a87a90b2e 0x26fc24c45978dda 0xb2411a86690d12) (w 0x1dd4195832f1046 0x2e6462f862505d2 0x152c37685970fa2 0x10d43d487c906c2)) (q (w 0x2e740d44361962e 0xd84437874a8933 0xba43f443618bc6 0x2c5c1b087d118be) (w 0x1f2436e89010f52 0xbcc176866686c3 0x1b764d287f48b2f 0x1bb61b080eb0fb5))) (q (q (w 0x3c02781290271 0xed40f981ef037e 0x1b145cd87b48fd3 0x1f340d081b10cfe) (w 0xa8c33fc361038e 0x1cc45c687bf06f2 0x1fce1b080eb04be 0x20244da8c510fd1)) (q (w 0xa8c0ae84a70006 0x1fcc3cd845b01e6 0x1fa61b0870f04be 0x2123f9c41b11e9) (w 0x7bc5a7811b00d2 0x4ec59483610762 0xc7c1b083b51146 0x74a18fc1ef03e6))))) (q (q (q (q (w 0x19dc0d0806f031a 0x33c07180e9052e 0x23c0ae8731063e 0x121417885fb06c2) (w 0x1dd43f48761105e 0x26a45e887b48fd3 0x1f6c1628c3b0f92 0x178c0478307067e)) (q (w 0x1fd612f836102d2 0xec40f785571851 0x13456d486f8ab2 0x15642ab8bf10236) (w 0x14724d2c36102d2 0x21bc46085250392 0x15641d88557134a 0x5a45f8811b086a))) (q (q (w 0xd9431f41c986c2 0x27241cb80dd01b6 0xe8c0e487bf06f2 0x46c02d841b0fe6) (w 0xd840b487870a96 0x26a20e4cbf10ec2 0x1e1c2a585631326 0x86c42887b50f92)) (q (w 0x19dc12985af04b2 0x38c0748293052e 0x12445f881c9019e 0x10fc3ee860307b6) (w 0x1fd43b083610bc6 0x2f7433b41c98fd2 0x10fe1b08123136a 0x116c54a84a701da)))) (q (q (q (w 0x1fa40b481c90f36 0x5741b041c986c2 0x1fa616e889c8ac7 0x7263d481c90e96) (w 0x47c09180690d89 0x3ac1b047f586c2 0xdcc641887e90df 0x684287487f86c2)) (q (w 0x2e3433f87be913b 0x97c151873110fe 0x1efc14e897e8cff 0x3bc4e482c31182) (w 0x156c0f4867f019e 0xec40f9870f0aae 0x106c21a87d10ab2 0x1c1c3e4429d86c2))) (q (q (w 0x1af433b84170f6a 0xd84034807100de 0x25fc0d082968587 0x1f7c3df848518b6) (w 0x230c06783731906 0x158c39882c30236 0x7a414e876117e2 0xd842ac81f30e1e)) (q (w 0x49214ec7750fa2 0x2fc42b187310586 0x7243d48361053a 0x18941ee429d8eea) (w 0x1ea41b0808f053a 0x1d2a14ec1c90fa2 0xa7620d829d116e 0x5744008427087d)))))) (q (q (q (q (q (w 0x12941b0845b01da 0x7243e8829d0f36 0x71c61641c98f52 0x1af20e4c1c9053b) (w 0x27d450f42c3880a 0x1f9221fc08f0fba 0x2e343df86ed05d2 0x1234398886f04be)) (q (w 0x13022b1c1c90fa2 0x33c18f867f8286 0xc842b1876110fa 0xed41d884bb0972) (w 0x7243e8848d086a 0x19fc21f431f8e62 0xc7c3ba81c9091a 0x169c285431f8fa2))) (q (q (w 0x1d2c47387d08973 0x56c21f431f863e 0xd840e487d1091a 0x72218fc31f0eea) (w 0xba430c443f829e 0xc7c2ab855b0656 0x18bc21f82d70eea 0x7240e387750976)) (q (w 0x10f42f28c1c8aaf 0x2edc16280cf0bee 0x152c187815b067e 0x106c21a808f0f0e) (w 0x71c0e483610976 0xc7e18f855717e2 0x48a2abc0dd0c6d 0x6944cc455b88c2)))) (q (q (q (w 0xba4317861c8ac7 0x86410e850a8ddb 0x10fe21f832a8e1f 0xd8407987db05d2) (w 0x46a3d4c31f0f36 0x19dc056806f0cfe 0x94c13381b104e6 0x1cc43dfc2a1054a)) (q (w 0x1e6c1b080f30392 0xba43d4874b063e 0x1ea63ba843f0eea 0x1f2607080050c95) (w 0x9c4021809b004a 0x9543c487fd113e 0x1e6c553843e804b 0x1dd43d48761063e))) (q (q (w 0x2c043fd8920887f 0x15642aa81f303de 0x71e39881c70f9a 0xba40e480f30f7d) (w 0xd84398831f0f36 0x1d823d4c1c70e96 0x71c3a587a91196 0x74c46c882a8f53)) (q (w 0x7cc0f780ad0232 0x7220f7c361011e 0x311c1cd47bf8cfe 0x1af433b8405082e) (w 0x16c037807100d2 0x1af233bc1c906c2 0x1e426089f9029a 0x46c06486c503de))))) (q (q (q (q (w 0xeac0f487f50cee 0xd840e487bf011e 0x1e6c1b0873101da 0x30ac150408f863e) (w 0x1ed20f4c2531262 0x210401a84ff11b2 0xa9415081b10b76 0xc1c1b085590aaa)) (q (w 0x1bc3df811a8757 0xd8415281b11082 0x9dc0bf83ab060e 0x1d820f4c1e90186) (w 0x40c3c381e9004a 0x71c3a587a9063e 0x9621f83610e62 0x9406780f31841))) (q (q (w 0x1ea418f879b06c2 0x74a012c1c70e96 0xb7401241c782fe 0x2872012c08f0e96) (w 0xd8c40d408f86c6 0x59416184c483d3 0x9de0e483610286 0x1b1421980391825)) (q (w 0xd843c3854b015a 0x2d3c35e42c38392 0xd8426282c3080a 0x7243ba814f0e62) (w 0x72461c874a8393 0x13c09c41c98eea 0x9424287f503de 0x31c09486c50e62)))) (q (q (q (w 0x56c1da81f306c2 0x46a0f7c1c906c2 0x7240f782770cee 0x115a0f7c73106c2) (w 0x10641838bb50dca 0xc7c3cd83b1116e 0xd840e48025090a 0x960f7874b0e62)) (q (w 0x920cec1ef0339 0x7240ce8761107e 0xc7c3cd80ed0e62 0x31431b402586c2) (w 0x9614e8024833b 0x7261ed83d10b45 0x2e1c31f837f0879 0x7ce1eb881e83df))) (q (q (w 0x9de31f89d90745 0x1f1a14ec25f0545 0x8cc1a242c38b3e 0xd861788602863f) (w 0x10bc21e83910219 0x8f42d243ab8836 0xe8c1bd863e8763 0x10fe1dd84c4876b)) (w 0x1f74154821d05f1 0x17cc875103e 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008535035191302),(1,69823768117495883099291801),(2,1805979735667294212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,657604719426961424),(18,235),(22,1044931881915957381),(71,103366240567397),(73,7674638264415596716172),(81,67076786708530),(83,100067639189659),(85,968373436022988947),(87,1823994134646661126),(91,968379483134885942),(101,10201768071),(112,84023517582450822507331602),(138,1121523314164293729),(142,67103352950413652806238343),(147,9224227824150620029075),(154,8523710524),(158,9003056068993060675748),(160,67103426624814250410000526),(169,62128916733969),(182,131406002446470),(183,1076422440597127248),(184,70126220951341722831732870),(185,574474002033391384641664237702),(186,8523359645637123842215),(192,38387564205356126589870105),(193,1315079681447600149),(194,1315106069726666756),(203,8707908163811694452869),(205,810742502202318980),(206,14647012061239258005510),(207,574473093641759578005508784260),(211,1324087980348203014),(212,1324114368627269638),(222,819750800968704134),(223,1035923583082487942),(224,1035927981531652230),(226,1035925232752582793),(227,792726454290939941),(228,508963938873499696),(240,1806001728584532012),(244,57181383319588),(247,1012666085185398941849200246788),(249,69825297244231),(259,139653278580818),(260,8633945525140149616802),(265,508963937866604583),(267,69827176046639),(280,9445786914167115235473),(291,70729281746455554384216209),(294,14647012062339038109700),(299,32989308690457),(302,14905230450026009223186),(308,75264413966151874183225470),(309,837769598330101906),(315,262473816583480273020737601540),(319,103366241058964),(324,10805452897),(326,572024229194293303),(334,100617462005910),(342,441397847553171511),(348,14966907031),(351,139654017376430),(352,1099002567986733211),(353,495455339820154960),(359,6778707988),(380,1432214506800939062),(381,38085074315869460290191404),(382,14757962747159199006766),(384,1053948428495978658),(385,9408893426020367302818),(393,77077802650513628523192454),(396,9408893424920318804130),(399,9445602264933595349041),(409,968374537145335961),(411,69825498636343),(421,80273342496835),(425,216060880781411),(426,887298196832829572),(427,896305396087570564),(428,950348591616016516),(429,124804368744580),(432,572024230267854903),(437,6778200069),(439,13691822212),(440,15302434948),(452,126458200178887),(453,56630687752217),(454,126457663250566),(458,136904768684213),(465,15053020595190753755202),(467,923326993851793540),(469,47830433710100),(470,932334193106534532),(472,4169450606598088564753),(473,986377388634980484),(474,2150158273491163044394182490865668),(475,119860593524899),(492,69826572378191),(494,1153061705292841113),(495,10810269458237556883522),(507,123314603042287727034376258),(509,6510190624),(511,62129588469808),(517,2271892347914856037619194541916176),(522,15034097808),(523,1031423831812808851),(532,119861130453138),(536,6644334612),(541,508967238012370989),(543,53331481894944),(549,55531176108057),(550,67077793030189),(562,69826572460119),(571,628941247698974383220416757902),(574,1835229),(577,6510329921),(588,32040297616812779986280454),(590,104466155495590),(596,9445881514501254799550),(604,554003234286264358),(625,222108194734179),(627,15436906723),(631,88255422209552704338296836),(637,1062977070777794724),(640,30225580658762184805892100),(651,572011034853392434),(652,104465887019161),(661,7584153701),(683,119989097627488584571437060),(685,74961665921310322167300232),(689,468430991934283783),(694,13429734148748914294828),(696,15906668716),(697,15906472108),(706,13503584177088541540430),(707,13503521126143398363182),(708,13503584177088541343790),(712,131407076245678),(713,139654017433774),(715,14905541226988472623148),(716,4169464113549619372064),(760,139654822838458),(773,73753035317191154129739940),(792,1751936540138848260),(793,391858252256043033),(794,1769950938648330244),(795,1787965337157812228),(796,572019281996062807),(797,1751958533056086060),(798,1823994134176776196),(799,1842008532686258180),(800,6510215233),(803,3186967),(804,25994340200031293565616132),(806,70729281737441757120184473),(808,3252517),(810,3350821),(812,3252519),(814,3350823),(815,1769972931565568044),(816,14646976032994075500562),(817,1783483730447679532),(818,14352044320389790793794),(819,1819512527466643500),(820,1842030525603495980),(823,14499618272979467206722),(824,14942340130748496445506),(826,4501428942383385911317),(828,218259904036963),(829,224307217989731),(830,14610298737421724516418),(831,10805321822),(832,69822476669742844266422359),(833,4464575992130506637319),(835,80273342496875),(837,92368775725188),(838,1026900988382969956),(839,864771401797632064),(840,1143994578694602878),(841,1643872141999194156),(846,80273342496880),(848,963850593599782998),(849,819735405523927094),(850,1035908187637710950),(851,83572548050968),(852,860223266982592544),(853,8634116662475879710870),(857,1121499673590669445),(872,684627416702812184),(878,38387564232378275183771710),(884,7969754636150751002757),(886,77078171657473041341349951),(887,1008886589873487968),(888,75323526479940),(890,810728206269186100),(892,75264266378685733825486984),(893,122603130593312),(895,544992186538844167),(897,572019281996062790),(899,62129185497105),(901,1035946675980648595),(903,468430992672546863),(904,9445759892569350504464),(906,66528037625957),(908,15034196175),(914,7084373967159050666048),(927,9003042556542897651772),(938,73752887527039391577047177),(948,7268841412844082880644),(959,9150409303414520447096),(960,8560329705973257527465),(961,73751559370474933682749588),(962,1148555906575147156),(964,32989040254996),(965,1031430430090764457),(966,631420149206578397316054794390),(967,1116972980930379896),(968,8191336262859966857351),(996,1744450652739608897723787269685252),(1004,56631157776466),(1005,104465887043734),(1006,8523595838),(1007,6308945942),(1008,884804),(1009,7584129060),(1011,8634089656273022886021),(1012,53),(1013,9408812373322977894598),(1014,58337681405923517195878537),(1015,131401304367238),(1016,1071984270166614182),(1017,8187994189),(1019,1153061708313116883),(1020,572017629976780822),(1022,34088551882774),(1023,712724),(1024,1148536666665402521),(1025,6510329873),(1026,84122774044758),(1027,67103426624812603088748686),(1028,1013428673683046536),(1029,972883632652992648),(1030,495453140528439366),(1031,12950091770787864870978),(1032,9408708756992618053774),(1033,57180443762696),(1034,4464621033075656753200),(1035,7969682573058013659200),(1036,140200014823574),(1038,140200014921878),(1039,8523726942),(1040,1121520016703504534),(1041,62126769553453),(1042,855784545856962695),(1043,5839028244),(1044,8523726910),(1046,572024229194113079),(1047,69825297129527),(1048,19949268380100378662846468),(1049,8781695141208258961583),(1050,8633945523490613698722),(1051,30240126828564),(1052,262470492037476332793191841836),(1053,968374537145360519),(1054,869299194305052817),(1055,106115154387079),(1057,59848580340445931772117127),(1058,468429891147554852),(1059,572019281996005438),(1060,134702456684694),(1061,1098981675453816980),(1062,8781695141206178586793),(1063,855784546259771542),(1064,1031423832416747653),(1065,106115154460822),(1066,6641553030194527731764),(1067,7895931627206777421888),(1068,127554691555464),(1069,571992890495336480),(1070,9408852891972372971662),(1071,1013428677844189334),(1072,999917328065290406),(1073,869278850789572744),(1074,18777597050402363529304283675741339692),(1075,8560158544446727987336),(1076,1153061708782878910),(1077,118209782243481),(1078,9371635123209427206198),(1080,7584129084),(1081,9003056068993060806820),(1082,1040444),(1083,62126769414176),(1084,827479),(1085,3557179428),(1088,32039596730626465721270276),(1089,2474716439719246857423335716962310),(1090,73753109117679898526843076),(1091,1067480668727222408),(1092,311992929939422362203222278210),(1093,7584096350),(1094,67077457584181),(1095,91812912316438),(1096,32989040255012),(1097,12684574828),(1098,1121496924677243028),(1099,1035926876180766772),(1100,827474),(1101,125354526785560),(1102,752161617890566214),(1103,34088551882790),(1104,62129185620038),(1105,628940642424331266672850813070),(1106,1220676),(1107,73753108896977124211212436),(1108,1941626),(1109,67623992074260),(1110,59380608049220),(1111,57181383295046),(1112,9224471039422762541239),(1113,9003074085041039228997),(1114,1040492),(1115,671797),(1116,140754200363189),(1117,720660063086346249),(1118,62128917299232),(1119,8187813941),(1120,117661570228358),(1122,125356540272694),(1123,7584096288),(1124,62128917061657),(1125,4026982453),(1126,4058752127208035762198),(1127,1121523865665052825),(1128,1148555905367113890),(1129,59380608049250),(1130,67077793128493),(1131,4686022496003333521457),(1132,827412),(1133,98963362193460),(1134,98964570153012),(1135,1121526065091354820),(1136,140754200363237),(1137,9003056068993060470906),(1138,35737819324441),(1139,8523358261),(1140,508963939007643716),(1141,3557064724),(1142,884756),(1143,125356405727284),(1144,83015275585556),(1145,125356539945014),(1146,8187953229),(1147,62129387135077),(1148,1035926878865449012),(1149,9003042535651304448173),(1150,1098981675453816996),(1151,4362469401),(1152,7584096281),(1153,679996),(1154,8634116660276118233255),(1155,125356406161460),(1156,633896029395861152452834492561),(1157,58337607564899076342235246),(1158,477901680581208801499799199793),(1159,8188207205),(1160,11275083808),(1161,105564391350297),(1162,6509821969),(1163,4362510361),(1164,554002134774620228),(1165,6510215193),(1166,98962556485664),(1167,125351037247513),(1168,557116),(1169,712729),(1170,827417),(1171,139653278580805),(1172,557081),(1173,508942496181780497),(1174,1098977826827509908),(1175,29140413874201),(1177,17593863929861),(1178,9224471039420614762643),(1179,57180980633668),(1180,391843405828792327),(1181,100617461874751),(1182,869295345141883030),(1183,8523751525),(1184,117656267825238),(1185,9187577554574818066584),(1186,869295345343258793),(1187,30240126844950),(1188,508960090515578905),(1189,1148555359906676919),(1190,126457663250575),(1191,125359358738457),(1192,51682885427225),(1193,4026966036),(1194,3691421721),(1195,14647012062339038109705),(1196,83018967040070),(1197,4169256928723025002513),(1198,7584096321),(1199,9664471072),(1200,712757),(1201,1121530463204860057),(1202,4026966066),(1203,434226),(1204,450613),(1205,1121523864993734708),(1206,1220690),(1207,247715573369307155),(1208,633902377769060657947357741201),(1209,62128917061649),(1210,33539064520742),(1211,508963937195270152),(1212,62128916791313),(1213,572024230469492830),(1214,1121523316177813670),(1215,631419243840446821342454792354),(1216,1121520016703365301),(1217,1013430327178879174),(1218,57181382934548),(1219,5172593872878760172897590335242388),(1220,1157548812245336124),(1221,1153061709118447799),(1222,9003074083391569952837),(1223,495453140528439334),(1224,109413689344135),(1225,99515734925349),(1226,56631627538470),(1227,314470321470415540720478142508),(1229,65289927183388373549236359),(1230,69521019978091384634785926),(1231,572024229798355023),(1232,572019281996062758),(1233,1098994319703179412),(1235,9445746394417134698656),(1236,67077793423420),(1237,495453140528414807),(1238,12818833502),(1239,508963939276062756),(1240,62129387118628),(1241,4685981958661636546622),(1242,972865490711134341),(1243,136904701681880),(1244,9445602264932722991264),(1245,1040435979809603759),(1246,134153036538019),(1248,1148524020133937318),(1249,103366240837765),(1250,103366240018453),(1251,53331683188761),(1252,56630687973398),(1253,1044962122310688903),(1254,124807187701924),(1255,495453140528439383),(1256,108308875313160),(1257,508963937061117969),(1258,124806717800596),(1259,130303671771268),(1260,827483),(1261,9445881518350417797303),(1262,1040432131183132807),(1263,8191210148874247389329),(1264,131403921899695),(1265,100617462079638),(1266,468430991934488644),(1267,9408852906269715611798),(1268,1148555358832672879),(1269,999899734335553686),(1270,544997684097187857),(1271,77077654900917355112841366),(1272,1026940575633997924),(1273,1144039658134380649),(1274,1548415),(1275,1148524020133961878),(1277,1148554810553540761),(1278,77379886544978794094362786),(1279,6912925718),(1280,104465887043719),(1281,9408970012502665863330),(1282,106115154362518),(1283,140200014921881),(1284,140200014946457),(1285,9261364533069014925476),(1286,77380661348778229326250146),(1287,1026919679208005684),(1288,6752319063033396625460),(1289,2150158270771006118243477641109550),(1290,9445881501854723227808),(1291,1098981675319574661),(1292,59380608049188),(1293,508963939007627272),(1296,745492),(1297,34088551628819),(1298,34088551653395),(1299,118210453495986),(1300,118210453495989),(1301,9999892548),(1302,69825498669088),(1303,108313439215748),(1304,811028),(1305,981897982156210240),(1306,69822679752751),(1307,1067415241476603984),(1308,8560113501852780404871),(1309,4169450606599095320655),(1310,4685981960860727042128),(1311,508963939276308548),(1312,69826572492860),(1313,107),(1314,8191336257911895941255),(1315,532539),(1316,59),(1317,67),(1318,30239858483222),(1319,4362444832),(1320,6980149325),(1321,1004420927289540672),(1322,468430992672219143),(1323,3911164650071085072388),(1324,468430992672809039),(1325,486445941273698372),(1326,69825297129531),(1327,12080816263),(1328,486445941139210300),(1329,108312969494662),(1330,311992929976338370547801489474),(1331,999919528229519510),(1332,968378385771675814),(1333,972895727079120967),(1334,1148548761762906235),(1335,58830852235332),(1336,69826370846779),(1337,663629),(1338,2271899778577775274351287710793772),(1339,2271899778577775274351287710793789),(1340,15053047628335000698926),(1341,981902380337037398),(1342,745540),(1343,1153061708313116865),(1344,47832447107091),(1345,6510207008),(1346,999917328065020051),(1347,999489),(1348,122408425186410819356295234),(1349,7969808679346279424133),(1350,1130537659036631188),(1351,999917328869679127),(1352,99512782463044),(1353,2150098843603384418180325745795078),(1354,7969961813278951940243),(1355,884827),(1356,794641),(1357,70126220951332925597876358),(1358,9445881521098660233422),(1359,69826572509246),(1360,69823657410009289765077124),(1361,468427692862636064),(1362,57181383442509),(1364,827469),(1365,463906499438460975),(1366,463901001544548359),(1367,109408386940996),(1368,139647641436257),(1369,8818336396986193051784),(1370,745532),(1371,1148538315999994054),(1372,69826370871355),(1373,77077212210542447646179366),(1374,9408961004756541432034),(1375,131407277514886),(1376,119861130453143),(1377,1153058410180829337),(1378,100616454529047),(1379,69826572509278),(1380,1148554810553540824),(1381,572019281996062768),(1382,8188207181),(1383,119859452272786),(1384,57181383213064),(1385,69521536635570077949935753),(1386,123709488251033),(1387,1044961020786016365),(1388,1148554809546907801),(1390,1148554810553467073),(1392,8191327264458147291289),(1393,125355600846953),(1394,131404995559591),(1395,15301812329),(1396,5071206587893929989214439466221718),(1397,77682892848727232232439986),(1398,6198795139783477764230),(1399,118757524643975),(1400,62129319985231),(1401,9664471121),(1402,972865490711117959),(1403,9408965504507206680751),(1404,73752887527039391577047172),(1405,11275280489),(1406,720660063085305865),(1407,9187550532977523703905),(1408,12147695717),(1409,6912983127),(1410,9187519006128649724039),(1411,131407076384942),(1412,8486358058452854882472),(1413,508966138500882480),(1414,508963939276300336),(1415,797199263834407016),(1416,7010587004609248796804),(1417,1121527164602982497),(1418,1153058410180960485),(1420,633902377769191259588846256290),(1421,57181383442468),(1422,6913040420),(1423,508967238012543056),(1424,9408965514402811355326),(1425,6778667028),(1426,508966138433806372),(1427,6376087572),(1429,16040583295),(1430,9224493560170953719986),(1431,69825565704242),(1432,9187491980684071280793),(1433,1040449),(1434,549493036112338997),(1435,1121523316177100897),(1436,77380661294717441678770326),(1437,8302034753247350751377),(1438,1031427680908943508),(1439,4362526773),(1440,1031423831812767891),(1441,972883632652992660),(1442,1153061708313141438),(1443,571992890830938160),(1444,17593863929873),(1445,1153027620231151769),(1446,9187491964736656031892),(1447,761192459732680849),(1448,571992890830938144),(1449,1121499673456427156),(1450,1121523865665151129),(1451,1148554809748234456),(1452,9445854496202428293336),(1453,572019281995767863),(1454,999917878962176135),(1455,71939609680763667063554182),(1456,73753035317191154062360708),(1457,6494042136800291520647),(1458,1130525566757953671),(1459,35738289143833),(1460,4685981958661636661328),(1461,720660062952030343),(1462,9003042531802678108308),(1463,35738154827793),(1464,9003056070092773687460),(1465,508967238012248081),(1466,15906472125),(1467,999919528296767623),(1468,1121530463137759401),(1469,35737685082148),(1470,1062977070777794597),(1471,53330676531260),(1472,7969961801733610045576),(1473,83016819294246),(1474,8560329682331811217544),(1475,15089828501747556081668),(1476,1148524020133838998),(1477,572019281861550133),(1478,1040432131183288470),(1479,1013428673683046548),(1480,7248240693),(1481,1031423832416878740),(1482,1031424932129833108),(1483,819750800968704151),(1485,1031424932129874068),(1487,139654017433777),(1488,34156176271745788751806470),(1489,2576128490155799620174094440783916),(1490,604186074354943536044875022504),(1491,1040457421293019305),(1492,9445881507353758015650),(1493,1148541614467588258),(1494,1121524411662123108),(1495,981897982155882520),(1496,67103426629303556386209934),(1497,15436030057),(1498,104465886920857),(1499,74961665921310322167300244),(1500,9408852905719624155286),(1501,9408879915220948369577),(1502,4021845109568224796722),(1503,73752924623204367514050724),(1504,3557179437),(1505,16040902799),(1506,391858251249369095),(1507,1004372544080191591),(1508,35735805804564),(1509,69825498636310),(1510,490949539357368390),(1511,1121530463204942017),(1512,1031423832416788613),(1513,1153058408234393753),(1514,1148554810553598177),(1515,1148554809747972277),(1516,8187813933),(1517,14647012043646870560774),(1518,999917878961578119),(1519,15906414724),(1520,69826371084375),(1521,15906414729),(1522,77077802650529023699435670),(1523,126452360929359),(1524,1148554810553540823),(1525,262463237744553761983627837444),(1526,572019281996030039),(1527,8781695141205171814550),(1528,1220695),(1529,1071983720276615337),(1530,6494015113553259995281),(1531,262470492037476332792856092678),(1532,32038674285319895036256262),(1533,508967238012510256),(1534,136904567357609),(1535,57181517684772),(1536,1008926177124515936),(1537,262470492037476332790507159556),(1538,999917878961954963),(1539,59243969834169126936748056),(1540,968389931113570457),(1541,549710667369995814319500083332),(1542,247607957346947703477347958790),(1543,4686022496006420889679),(1544,8560329705974398263431),(1546,119687567288493311217205314),(1547,631424986680973997978596769954),(1548,262470492037444807593115566084),(1549,32039855003058995676225542),(1550,477431044363575362),(1553,391847256133091353),(1554,968361891083747464),(1555,1324119320187691014),(1559,117661570228361),(1561,972865490711109768),(1562,1071984270166999175),(1568,2292182188181057955849465059819566),(1569,1148548761964257470),(1575,2150170653798360943369593620054020),(1577,105007722962992),(1578,572008833883758630),(1580,35738289086512),(1582,9187491977934352736390),(1586,104465887043750),(1589,73751559383985732564910244),(1590,134702926586022),(1593,999917878962077849),(1594,10134282327),(1598,126457663250599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8a12ec63d04b9 0x124c2f1854b8fe6 0xdd460145558922 0xc24150455986ca) (w 0x1af60dd85208cef 0xbfc182817903e9 0x1b1601282a10546 0x102e1ba840b0735)) (q (w 0x162372c54d1169 0xaa4302473180f6 0x19c427145eb8bd6 0x19d21bac37506f2) (w 0x19d620d8ab50bca 0x15623a5c03b0731 0xa7a2acc35f06f6 0x10f23b0c17b02f2))) (q (q (w 0xc2430d477581b6 0xf5406f843c8f0f 0x400283a30c96 0x2d40628a4b0836) (w 0x37e06d8a22800b 0xd0a325c01f0735 0x1e6e0128169130e 0x7d2181c0250605)) (q (w 0x9418041f5804a 0x1aae01286aa8603 0x1be23d4c025114d 0x9444246f9804a) (w 0x82601282088f6b 0x27f218cc0250631 0x9450647bf804a 0x1f4601289ee8f9b)))) (q (q (q (w 0x323f2c0251211 0x944b8400d804a 0x4e01280128feb 0x261a00bc025002d) (w 0x9411847fb804a 0x206e0128b188463 0x20d2123c025048d 0x943f3482b804a)) (q (w 0x1936012864c8fcf 0x241241ac025182d 0x943c64841804a 0x53c21f83a2804b) (w 0x10fe0138a4b0c7e 0x8223c6c20904fd 0x5a43cd8347044a 0x58c36a479b8c4a))) (q (q (w 0x1e6c30e486f82b6 0xcfa43ec7fb0f37 0x3437a487f8466 0x97c0758852910b) (w 0x230e07d82a4914f 0x291c5ec87f31071 0x24261778666920b 0x24c650c89930bf1)) (q (w 0x1b224b8cba314c9 0x6343c649879246 0x196c0ef81a68f1b 0x142c1bf863d04ba) (w 0x9720d3c4e1101a 0x16240ef821b0d06 0x2740f7869f034e 0x106c2d9836b085a))))) (q (q (q (q (w 0xb8441541a789c2 0xc3c31283470686 0x1b8c36a886f03bf 0x18da2c4c6c70d9e) (w 0x10f406080b306fe 0x106c528842d0cfa 0xd9c5e28bf686ff 0x1b2c21587ff04aa)) (q (w 0x1e6a32dca4b0836 0x1b9c39487fb0c4a 0x1e6e2af89308d07 0x28ea3fdc2551789) (w 0x1fec000493187a2 0x5a44b686828003 0xc0a341c41b0e52 0xd1c1a4899385c6))) (q (q (w 0x82418183429333 0x26664cc82430492 0x1b7a4acc37312b1 0x15641cc49a58176) (w 0x26fe1a680b10212 0xb141428c070bf1 0x1b5c59e818f0b9e 0x261c46384bd137e)) (q (w 0x10ac1ae80ad090e 0x106c21689a50836 0x2ec2c449bf90f2 0x2ec3714589930e) (w 0x16264df858893df 0x1ffa4dfc1ab0411 0x30c36545898b12 0x27e24fec0bb13f3)))) (q (q (q (w 0x4c44245898b12 0x9241814885802e 0x16224fcc3430692 0x10f22c4c7ff0176) (w 0x118408f80cf183a 0x1a0c25d848702b6 0x292c24285d1086a 0x1a0e20d842d015a)) (q (w 0x1c7202ec05d0731 0x1cdc21686830186 0x1a72341c5890836 0x2edc0e980e900de) (w 0x187c312833d0456 0x8242e083030c36 0x2cf4415828505c6 0x105c3c5818f0b9e))) (q (q (w 0x121421a87b70e26 0x5dc5c98704941b 0x292c60e4a1d82f6 0x2edc20d80cf087a) (w 0x12ec24388c70286 0x287e05685d1086a 0x21f6312816910f9 0xb14215835d0e7d)) (q (w 0x63c2e78b3d13aa 0x21f420d8a1f0f46 0x283424280ad143a 0x1d3243ec0ad0ba2) (w 0x2f046064a0d8186 0x288e0618854943f 0x1624341887d1419 0x1bc37a4a0d90f2)))))) (q (q (q (q (q (w 0x47c0928af501c6 0x30c0a180ad08c2 0x174421a84bb118e 0x21e42c4868310fa) (w 0x8cc0e44a3b941a 0x18945258a6507ba 0x17dc1af846d0e86 0x18944fc82c51242)) (q (w 0x288c06186eb0e86 0x21e443e8a0d1476 0xd0a2c4c5890d06 0x30c3a8487d861e) (w 0x20ac1858346941b 0x288e3c58b3d0412 0x2cf44ea82c50e7d 0x10f239fc18f0b9e))) (q (q (w 0x28323a5c3d10e96 0x1eec215835d0e7e 0x21e420d80ad0b12 0x922c4c7ff0d06) (w 0x186a012c0eb0636 0x3ac18d881d0b82 0x1cfc061873a8d07 0x2b420d842b06ba)) (q (w 0x21e42c487210ede 0xe741cf849a8b13 0x126e2c487fe873b 0x162600680170d15) (w 0x772506c82b068d 0xc740fa4a3b8316 0x2045d8813e94a3 0x2fc366408181d2)))) (q (q (q (w 0x2c40f74aa78e72 0x7be20d86cb0e8e 0x18da000c41b0001 0x2c4126810f1272) (w 0x655380010d96 0xcbc31b80dd1499 0x199a126c2ef01be 0x41d14939949e)) (q (w 0x122c1dd84bd182a 0x287a000c027090e 0xb443fd80b504aa 0x44e3865b0d96) (w 0x1ffc243848b154e 0x6525841b0856 0x12ec2e883210c5d 0x24e652389388cb7))) (q (q (w 0x287e38f824d849a 0x126a553c5d10c5d 0x13b40c2465b8cb6 0x30541388bc10ca2) (w 0x17e42fb83bf0b56 0xcaa328c71d05a2 0x24e649c8331042a 0x93439c8adb85a2)) (q (w 0x106c21580271496 0x2aec3a34adf8ffe 0x206416b81a10366 0x2b6c58bc0eb0636) (w 0x12f460a867115be 0x121c24584850776 0x292c3ff80270ca2 0x17e256fc41b0856))))) (q (q (q (q (w 0x2ca639c8b1985a2 0x3054338814f143d 0x287e01384870916 0x1a0c50f83bb0c81) (w 0x10ac5258485130e 0x196c24d87ff0836 0x18fc01f843c943f 0x5540588b87021e)) (q (w 0x53c1264b938836 0xe8c3388b930d9a 0x292c243848b182a 0x2e6620d842b004e) (w 0xeec4e3873f0dad 0x24b25cec35d06ce 0x1b1c40d831b10d2 0xe8c5cc8b9304be))) (q (q (w 0x121c2458485173a 0x10ac0138a4b015a 0x196c24d87ff0836 0x231c3b1481b943e) (w 0x292c1264869829e 0x1ffc20d842b004e 0x30543388869029e 0x126c52584870916)) (q (w 0x1cfe39f875a849b 0x106c215835f0499 0x206e40d8a09049b 0x190250fc5ab04e1) (w 0x126c40d800115be 0x152c45f81ee8003 0x17042f0829f0366 0x9c525831b0c36)))) (q (q (q (w 0x1a0c3ff841b0856 0x121440d86510002 0x9c52584870916 0x126c3ff841b0856) (w 0x22fc36540018cb6 0x2e4c1dd83a28a97 0x10ac0138a4b138e 0x10fa32dc7ff0836)) (q (w 0x1f14059837f0dfe 0x2e6c07587bb171a 0x97c00087370dc6 0x106c21587ff015a) (w 0x122c243865b1496 0x1b0a1bfc24d0936 0x3ac56d8b4f02ae 0x2b400086e30ea2))) (q (q (w 0x93424584870cb6 0x1ffc013837f0ca2 0x126c20d842b1496 0x19c41df8b18849b) (w 0xdfc000824d0ea2 0x122c243842b1496 0x2992000c49b0836 0xd8c39f424d9496)) (q (w 0xd743ff80ad06ff 0x10fe4c3841b0856 0x24e40a580651025 0xb5c318863d0c86) (w 0x10fc319848781ba 0xf5421e809b1496 0x42158027049a 0x9363ff841b0936))))))) (q (q (q (q (q (q (w 0x106c21e83910855 0x11b4543849a887f 0xdfc38f424d849a 0x10ac1ae87ff015a) (w 0x26c243437f8836 0x190e1ea843d090f 0x1ffc20d842b004e 0xb5c55a46518206)) (q (w 0xdfc328865b94ca 0x93452580010936 0xdfe16b85f8849b 0x194620d842b077e) (w 0x106c361c35f0855 0x41c1cc424d849a 0x1bfe1ea83d1087a 0xf5421e8633090d))) (q (q (w 0x106c21580270936 0xe3c2d144878ffe 0x1a5410d82770ada 0xa5c02386371106) (w 0x10fc0878325064e 0x11b454b8ab517b2 0x14fc5b8427794ca 0x142429f875c887f)) (q (w 0x1d6c1ea83db09f6 0x9c40bf84ed14ca 0x17dc55a85ab0b4e 0x1ce459482d10aba) (w 0xd7452580010e3e 0x106c24d824d0856 0x9c42768c0c8d2b 0x95458c82d11782)))) (q (q (q (w 0x10ac21680b50ff6 0x36413b44ed8836 0x1b2c24380b10c66 0x106c216842b004e) (w 0x190a13bc49b148e 0x9dc32d81030836 0x292c000869509da 0x106c216842b004e)) (q (w 0x126c328849b049a 0x9de5cd889a849b 0x4243c6ff14c9 0x13b63ff841b1496) (w 0x20d42ba859f0f6d 0x1784162827f030e 0x1fcc50e87bb0bf2 0x13b41b383bb077e))) (q (q (w 0x12144c38b9b04ee 0x106c21587ff015a 0x282439b44ed849a 0x28243dd4643849a) (w 0x2b43218b9b10f2 0x13b6276824d0ffe 0x43c1928327043d 0x1614023803f0082)) (q (w 0x35c34d8663087a 0x13ac2d9825d0cc2 0x292c056879b034e 0x106c2158027148e) (w 0x2c45ec85f704da 0x3d4346403f8ffe 0xfc3dd881d01f6 0x106c4c38277031a))))) (q (q (q (q (w 0xa0c2e7827f0516 0x1ffc05685f7058a 0x2824493403f84be 0xb1414185cf007e) (w 0xe842368a970bee 0x2b4126825f09da 0x106c24d842b0ffe 0x1b5405f8742807f)) (q (w 0x2c641688bbc8083 0x69e2a586cb0b56 0xf441ed8b1f0e99 0xd9c0d380bf14ca) (w 0x1ffc2158a4b0002 0x69e20d803f0936 0x142427d853f0db1 0x9c41ea83db02fe))) (q (q (w 0x2c641688a650aba 0x1b2c36b85ab0b4e 0xd7452580010a96 0xfc20d849b0856) (w 0x424381a7130e 0x87e3ff841b1496 0x7bc13bc6890739 0x9da0f7c373174e)) (q (w 0x1d140f7843d170e 0x87c1df8b190d96 0x292c1268001034e 0x1ffc20d842b004e) (w 0x69e4c3803f0936 0x106c21584e911dd 0x69c236854b017e 0x7be01f849b0ffe)))) (q (q (q (w 0x2e9c10fc9c90e8d 0x1d1420d8373086e 0xcbc10c850e84ef 0x16cc11a859509c6) (w 0x974441856d0732 0x41c06b86990c7a 0x9dc21e8b87020a 0x2f6405880bf03de)) (q (w 0xe7c2368a970a96 0x9341458987034e 0x10ac0138a471496 0xfc24d87ff0836) (w 0x35e50f85f6804f 0x1453283d50e95 0x2c6416883bf156a 0x292c145871d000b))) (q (q (w 0x10ac01f80270206 0x412687ff0836 0x2c5c3a841a78936 0x69c24d803f090a) (w 0x40c002824d004e 0x1ffc2158a4b004e 0xa2c000849b0836 0xdec21e4001849a)) (q (w 0x1384279400581ba 0xfe18e8b38804f 0x2bda0d3c9c90f61 0xfc3e641ef863a) (w 0x9364fe87fe807f 0x10fa13bc0710249 0x225a1b3c5cf031e 0x20921cec373174e)))))) (q (q (q (q (q (w 0x3641d543a181de 0x16441d781408757 0x173c0c788fc887f 0xc5c18881f4890f) (w 0x126e0a18bb68623 0x10d43ff80ad0982 0x1f7c06784bb0ba2 0x1d0c5cd87a289d7)) (q (w 0x13ce2f2846e89db 0x10e421686751839 0x60008a4b0836 0x1bc35c84170031) (w 0x2e322a5c06900e2 0x4c2c4458584ce 0xbfe17f81f48b13 0xcba321c25f1719))) (q (q (w 0x47a328c2ef046a 0x11843ef80cf0cfe 0x174421a84bb091a 0x8640d4465b930e) (w 0x19fe54080df0ceb 0x272433f80c10c7d 0x261c453871f000a 0x42aa865d0836)) (q (w 0xd941cb46898e46 0x26c08d863f00b6 0x155434480cf086e 0x1c7c00280ad0e46) (w 0x261c0b48001114e 0xa3438f46898836 0x1f7c17480cf0fb6 0x1ca42f186890c0a)))) (q (q (q (w 0x10b400080ad0cb6 0xa3620d87210e3a 0x2e6c36b890f0dbd 0xa7a302c0ad0d9a) (w 0xd3c1da465b8366 0x2c43f984930922 0xa342f18605017a 0x2e1c2aa43b58002)) (q (w 0x2f41da843d1496 0x178c146841b0c0a 0x243c36b43b58002 0x1b7c4fa80ad167a) (w 0x1431f46058bc6 0x106c30280b1017a 0xed45258555051a 0x1b2a1dac7ff0002))) (q (q (w 0x1d621dac3b51246 0x6c4461468982c6 0x18dc33982f88d2b 0xd3c04d8605017a) (w 0x421c87df008a 0x254430242f98836 0xa341da800105f2 0x1b1217cc24d0ffe)) (q (w 0x97c13f818701d6 0x1a744f68018876b 0x218c07180e90d1a 0x1934119824f0396) (w 0x9fc0c68187167a 0x9fa302c00113ea 0x4302817713ea 0xbe414687ff015a))))) (q (q (q (q (w 0x2cf444c876e8c0b 0x1a6e0348b6a8ce7 0x420d89f50ce5 0x1816146860517e2) (w 0x46c0d581b30389 0xc1c0758bb5067e 0x16cc44c8374838b 0x1bd400d863f04b6)) (q (w 0x292c06780e3087a 0x71439c80050d36 0x30421743758836 0x1bd404c863706ca) (w 0x141ba811b00de 0x292c20d81c50e72 0x1fcc33e89f50d36 0x124452585e30aaa))) (q (q (w 0x2154146873b0926 0x1814000848d05f2 0xd241248300800b 0x20ac3df43759696) (w 0x165f880048ce7 0x74a17fc30505fd 0x215237fc1ad00d2 0x74429144eb89d6)) (q (w 0xba42ba833f0fda 0x20e8c7dd103e 0x225c0e882c510ea 0x33c08d843906e6) (w 0x13ac39d841b0fbe 0x414682f9000a 0x18fa002cbf10c0a 0x1c7c345867f0036)))) (q (q (q (w 0x1c8c07480eb01c6 0x26bc20541d18cba 0x1cac03a8363010e 0x1ea415185cf0376) (w 0x1fcc24886e704be 0x1cb413f817f0bc6 0x74408d89c300b6 0x106c4e4843d06f6)) (q (w 0x1ca40ae87230aaa 0x7464c38001091a 0xbc43fc8c27052d 0x27241bd81d10e3e) (w 0x155432e841b087a 0x18da0e8c0010e46 0x94c38f8bc501b6 0x1cac2e782830f52))) (q (q (w 0x16c1cb836306ca 0x74406784370236 0x1ca40ae86e70836 0x1fcc33e8987091a) (w 0x424884930bc6 0x2fc400089f50e46 0x6a432e855483a3 0xa5c283821b008e)) (q (w 0xa3620d843d0ff2 0x1217cc3651831 0x24ec3ee41d183a2 0xff4325437b8e3e) (w 0x1a7c1b48587085e 0x195c32e866f0c6a 0xf5c283821b0352 0x36c3038c550bd2)))))))) (q (q (q (q (q (q (q (w 0x10e402282f1105a 0xda600087df0836 0x7443ef80cf06f6 0x74600080050e46) (w 0x2c605880bd0c7d 0xa321a6c34d05f1 0xa3600082f11496 0x15b41bdc57f0c05)) (q (w 0x241445a83630b2e 0x1fcc338869717b2 0x124420d842b0bc6 0x40028a4b0926) (w 0x6d429f81d887af 0xbe460d842e8817 0x417880df0836 0x37e14680dd000a))) (q (q (w 0x178c3ee82f31105 0x10e4022834f14ba 0x26c00087df0836 0x26e00283d70fbe) (w 0x1bc3518b9b0d19 0x1d62146c11b0d36 0x574146443789da 0x40c06788310132)) (q (w 0x266022834f086e 0x26425d849b0985 0x10bc1b28363071e 0x10e42e884350136) (w 0xf5c3ef80cf0836 0x10aa04ccbf103a2 0x190c36c409b8836 0x19ec28b428d8d9a)))) (q (q (q (w 0xd8c2ac8b8704ba 0xa3404d80d306ca 0x33c52e81d106f2 0x106c21c8045069e) (w 0x400283d70fbe 0x63c5b840458132 0xd3c1b480448133 0x1420d83d70872)) (q (w 0x2e9c15f8bf2808b 0x26c1ce88ee81a7 0x106c39c83d70872 0x37a0e8c0450e3a) (w 0x7441b484910926 0x400280450e7a 0x106c4fe842e8003 0x11645d839a800b))) (q (q (w 0x1ef2000c9610001 0x153c0d081b30a16 0x234c3d940df8aa2 0x26ac3de8ba703a3) (w 0x1cbc2a8854f0a9a 0xd9c3d9425d8002 0x153c4d587bd06c6 0xd74000872f0aa2)) (q (w 0x1ecc0568b6c851b 0x1eca1a7ca6f085e 0xa34537834f0b9e 0x15442a985b304a6) (w 0x43a4841b0e5e 0x9744ac82a2851b 0x9543af80df04a6 0x154420d85530b66))))) (q (q (q (q (w 0x6000872f051a 0x1e0a06fc0eb171d 0x225438b425d84be 0x1482146c1770dd6) (w 0x1b820b8c54102e2 0x2ec36a434f8176 0xf5e4c8852086d3 0x10de2a185cb17a9)) (q (w 0x187c21483af0b21 0x28241a744398b92 0x21b44f7449b8fae 0x13ae056828b0f52) (w 0x6cc27389350871 0xc6441a825d13c2 0x63427587850fa2 0x126c2e68895125a))) (q (q (w 0x421a825f1736 0x9762428321015a 0x99c30f87ef087d 0x79c5a781b30b82) (w 0x3ac5da82a1109e 0x27f418d80250d2a 0x1214599825d0ea2 0x9600080ad051a)) (q (w 0xd6212ec5410e8d 0x6cc27385c9014a 0x1f4418c8a01053e 0x24b40c684eb0f0a) (w 0x2e6c24d85cd112a 0xc84056800104be 0x1d1446d85f88873 0x10fe3a7843705ae)))) (q (q (q (w 0x1d4421f84830e85 0xa340128b330872 0xed2012c001015a 0xc1c1a78bb5137e) (w 0x1a3a1dac0ad0ef2 0xc4407a829f137e 0x6343d4825f01f6 0x173444a8283125a)) (q (w 0xa3412f80ad076a 0x3ac5a643b5815a 0x284221cc48d0e86 0x2d3422f81690dd2) (w 0x2d3c40186ae887f 0x10fc3a180eb015a 0x1d3c39d89fd0872 0x1e321dac0ad076a))) (q (q (w 0x27dc4e0877f0356 0x2b43eb8779069e 0x1c94367443984be 0x126e3bd87d10176) (w 0x126c275c9450411 0x2254141892d031a 0x2b412f84390b9a 0x126e07586768873)) (q (w 0x20ac3a68289068d 0x10fc3a1849b04ca 0x1cec184862313fa 0xed421c874f0ea2) (w 0x4056828d004a 0x12144f440258ffe 0xa3612f84ea8513 0x1fc43c0822d057d)))))) (q (q (q (q (q (w 0xa8c2e282a50a82 0x10e62a085d8876b 0x1f0a21fcb370e8d 0x3a43c7449b9392) (w 0x28ac13f44eb81c6 0xb3e05682ce89db 0x10b228bc1571229 0x155620d8523869e)) (q (w 0xcfc04a807d0411 0xfc420486c1049e 0x2d8c3c745878e2e 0x46c06380c904f6) (w 0x1816034878e8b2f 0x2edc2cb80c70192 0x8ac11281d28b2f 0xc743c7861f00de))) (q (q (w 0xd74490431d8d36 0x984172820d09fe 0x63c2e7828513aa 0x1bc3c7464b858a) (w 0x105c4b6869b0236 0x63c325827e8cbb 0x1ee420d832112da 0x2622325c00110f2)) (q (w 0x2fc459e8a23058a 0x12fa34ac71702d2 0x13ac242806f0b0e 0x56c5db831d0fa6) (w 0x170418687ad086a 0x165c27580c910a2 0x56c187833f0412 0x1a543d68bcb0fae)))) (q (q (q (w 0x20ac0c78435082e 0x106c29187170f16 0x192c3bc88790f72 0x56c32e431d8002) (w 0xc7406780d90dc2 0x1d9420d864b0ef2 0x443c87b9004a 0x13ae0a5895a863b)) (q (w 0x2022291c0e30d45 0x2af22c3c06901d2 0x1a322cbc5410b1a 0x275409e464b81c6) (w 0x63c2a185cd167a 0x106c3ad896d027b 0x27ec43a87ba8cbb 0x188c38846958b9a))) (q (q (w 0x13140a7814d0ede 0xcdc3dd87b70806 0xb1434a86978f46 0x205a34ac27f027a) (w 0x1eec0348b3301d2 0x2f7c27c469f8d1a 0x19745f886948e23 0x1a56012831d10f2)) (q (w 0x192e34d864b023d 0x57432580c70d3d 0x173425d845f13f6 0x1a540c7818d0d2e) (w 0x21e418e80250cba 0x197652087c08c97 0x94c32e84e1165d 0xb3c13f8285058a))))) (q (q (q (q (w 0x197618e85cd0836 0x1ec436b83790c65 0x9420d865d0eb6 0x2ccc3a9465d8c96) (w 0x17342a085d90c4e 0x1b7c1788c228d2b 0x94c52086978eee 0x173413f8285058a)) (q (w 0x192c0128695059e 0x17342a085d90c4e 0x1dba167c31d0cba 0x176431382cf1666) (w 0xc742e6865d0a82 0x231452d875c859f 0x23cc3b38bd50a82 0xb1443887c08cbb))) (q (q (w 0x106c31986de8d2b 0x1a542708379147e 0x106c515836304fe 0x19762e6865d06c6) (w 0x157c27682c50bf1 0x15045ea89270faa 0x13b62e6841b0cba 0x36432ec9c91759)) (q (w 0x1eec36b8bd50d2b 0x106c16784ed0eb6 0x192c18e85cd004a 0x1d6c34a86d6859f) (w 0xb3c23185dd10f2 0x1734012841b086a 0x1d8a167c64b063a 0x2ffc36c44ed8fc6)))) (q (q (q (w 0x27fc4d787c08d2b 0x1a561b1869501b2 0x26bc1b188450d2d 0x15042ec862706c6) (w 0x192c18e85cd0d2a 0x2f544d887d48d2f 0x173434b86950a82 0x94276864b063a)) (q (w 0x18ca167c2cf02fe 0x1244512842f0ab2 0x189c3b782f1105e 0x272420d8bad0bb2) (w 0x3642e6841b0176 0x1eec32e8bd489db 0x1d6c36b80d909da 0x94525841b059e))) (q (q (w 0xb3e325831d0b9a 0x2b743db88c90edd 0x1e8c36b83370f76 0xb3c23188790eb6) (w 0xc742e68025086a 0x2ec41342cf8c96 0x1be45f184f889db 0x150c2e684e50132)) (q (w 0xd45ef4099831e 0x26aa2acc4fd09f2 0x1b6436f865d8aee 0x21d43e246958dc6) (w 0x1d9c32e87628d2f 0x1a5434b83790c66 0x137c4e682c50836 0x173421b813d0ab2))))))) (q (q (q (q (q (q (w 0x118c04c818f0a86 0x10d416785430bba 0x192c18e85cd004a 0x1dc431187c4827b) (w 0x15ec0d1850a859f 0x142e2b28c40863b 0x1d122bdc0e30de9 0x1d32325c13d10f2)) (q (w 0x1d4439d874716b6 0x117c56c8b55136e 0x305425f465d8a86 0x27fc06d80dd0c6e) (w 0x15d451b40dd8e8e 0xd9406e8b1311be 0x100c04d835d06be 0x1b2c32e87430e9a))) (q (q (w 0x192c01287391496 0x376000813d0e9e 0x6be0d785930a39 0xbe232ec1711182) (w 0xe9432e80390cfe 0xe2c3a384e50f6a 0xd741af867d0cb2 0x20bc249849109da)) (q (w 0x172c2a18a4b086a 0x1d44012873901ba 0x192c000874f086e 0x10e410f42f9827a) (w 0x106c17c873b0c4e 0x43a7864b0b96 0x4f439c80dd01b2 0x3740818943004a)))) (q (q (q (w 0x10d432585430b96 0x9609e80010e9e 0x2c8206ec19f03b5 0x18842eb413d861e) (w 0x87e1b787b4833f 0x7d20bac1750a3d 0x27342ac42f984c2 0x124c4174437967a)) (q (w 0xd8c48c89a889db 0x22ac446464b8abe 0x197602f810c8cb3 0x2b5a33fc2d11351) (w 0x2584012469586ba 0x4fc5e1861e8d2f 0x148e07485228d3f 0x1be616883631241))) (q (q (w 0x1fc2392c9ff0f49 0x6cc5c682a50c1e 0x1d2e4c883568e7f 0x7023bfc5410e7d) (w 0x7740ec87838442 0x1e3629f8b848f0b 0x1272349c6930ad9 0xa9a24ec82b0672)) (q (w 0xc5e0d980d3062e 0x1efe0d980fb02e1 0x177a3e6c54311c1 0x112c01247d18a82) (w 0x1f8e2e584388897 0x12218c431147d 0x6ac583400586c6 0x16d44e0878713b6))))) (q (q (q (q (w 0x17642dd8bbb0b76 0x1e8c5aa86d68f0f 0x1fbe0d28bea8fdb 0x7d20abc1571255) (w 0xe4a3f9c24b048a 0xbac48447fb87e2 0x1ffe1808a0c85d7 0x200e07180e90d1d)) (q (w 0x2a6a404c45f09b9 0x27c151416d82da 0x206e4fe842c9027 0x20963dc85370fa5) (w 0x76a413c0530a41 0x147a416c8591056 0x14cc00048318b1a 0xeae05f83aa906b))) (q (q (w 0x20c221bc18f086d 0x2418c1f51082 0xc5452848458a72 0x21660758122862b) (w 0x1462431c00702d9 0x21b618881f504ca 0x10a2432c57910c9 0x2d7a054c0a908f2)) (q (w 0x1fe041807f045e 0x299a041c031145d 0x97c5e84479895e 0x148e07585229107) (w 0x220244ac5cb16b1 0x188c3c3435186a2 0xe25380028f0f 0xdd2040c00f0101)))) (q (q (q (w 0x1534285437582b6 0x10de2e784368a17 0x1fa432c54f10c9 0xbd4538407f8452) (w 0x225e29689ce9103 0x202001c45b0005 0x56c0e24081875e 0x1e6e29a879a838b)) (q (w 0x1a5a44dc54d1741 0x14c436f48ab8a6e 0x22fe2e082a69177 0x1b22461c1470dc1) (w 0x1d5409048d38176 0x236e29680248eab 0x742470c5370049 0xdba0e8c54d0aa2))) (q (q (w 0xbc438f45518782 0x24164f9800091e7 0x20c2484c5330e8d 0xc6414f85c504ca) (w 0x8b406948318366 0x246629d8762922b 0x15ea495c53b0e99 0x3d437a457b81d2)) (q (w 0x5ec0bc82a2926b 0x24ee0db81f49273 0xed60d9877f0769 0x7d20f0c1e105f9) (w 0x6cc0b942fd8446 0xd5c3c041739396 0x6245c2494386b6 0x3ec07a89430622)))))) (q (q (q (q (q (w 0x245648a8bf2928b 0xb1e16382d30ccd 0x124421085e908dd 0x108629d859e85a7) (w 0x1762237c0f51285 0x1b9a1dac541076a 0x101c02e45e982e2 0x254611e86ac80bb)) (q (w 0x1622c2c0e50b09 0xe161c2852507de 0x29e2302c06f0c09 0x15744c649598cd2) (w 0x26260c3828092b7 0x1ab24c6c7cd0e39 0x52436c40918122 0x4de15a81369357))) (q (q (w 0x1f624d8c40313a1 0xa7a4dfc97b0b52 0x26f437549c38376 0xcac11c82ea937b) (w 0x19c08d49cb8662 0x5e45fa8018939f 0x54005801102ee 0x36e06d855693a3)) (q (w 0xb0e2a6854f0585 0x1dd22abc2c71395 0x19432286350846 0x158c1c983990046) (w 0x1c82032ca4b06f2 0x59c26c442382c6 0x2334147850e8ac7 0x1dd6127883c8c8b)))) (q (q (q (w 0x20f605789330c79 0x1cda499c1b318c9 0x23cc39b49bf937e 0x146c1f4859091e7) (w 0x16fc45f84570456 0x14aa45fc61b0c3a 0x100c161452b8a6e 0x21242ec42c38f8e)) (q (w 0x1dfe0d985410efe 0x16ec152860f0bb1 0x22343b948498fe2 0x113c5ae8abe911b) (w 0x177c2da85b90c2e 0x116425286211592 0x2236446874893b7 0x27a61d783eb0281))) (q (q (w 0x113a500c0ff08a9 0x70c1a04a0d8b72 0x287e2e685da9423 0x15b2511c4850981) (w 0x15c0de43bf877e 0x26e2515c51f0a3a 0x14b452d49b9844e 0x15c1534a2f86c6)) (q (w 0x29461b18a5a946f 0x24ea52ec0ff08ad 0x24ee272852502f2 0x1492532c86b0df9) (w 0x113a533c44f0b86 0x4c1c64a6f8b86 0x103c2c44a7987c2 0x279629889e49503))))) (q (q (q (q (w 0x2b262b3855f1819 0x7e087801f0215 0x42c088803b14ad 0xbc0eb436b86d6) (w 0x147252bc19109fa 0x20e256bc4e50a7a 0x8c1a84adb83f6 0x444219842d0076)) (q (w 0x2934197403b8216 0x96401e8bea949b 0xa4c14b801f021e 0x113a00fca25149a) (w 0xd64227403d8b8e 0x2afc2274a4d86ae 0x18742da85bf0bae 0x188419482e90c36))) (q (q (w 0x11645208691094a 0x2b7e000876a95bb 0x2fba57bc53d09f9 0x78c0db86ab045a) (w 0x179c2f2850a8d57 0x2c5e310898a960f 0xd02552caa51071 0xbc44343418402)) (q (w 0x28e40378942910f 0x16162c281b303b2 0x764415878b0a89 0x150438e4a3983a6) (w 0x7942e68c6a963f 0x2ca60f8817702f6 0x7543c2807104a1 0x5e40bb801103ca)))) (q (q (q (w 0x14dc5b9478583d6 0x2cbc58789d0965f 0x1c12587c5370abe 0x1a2c22e8b0f17fa) (w 0x1a7400a80110016 0x2c3e00a80110016 0x5456e8b0b0e01 0x14c416880110016)) (q (w 0x8f44e84add8abe 0x150c3824b0b8466 0x140c56e8785166f 0x21ac38986e71616) (w 0x543478b290dea 0x147a435c0110016 0x1b9c43587090a82 0x5f40bc8b0f0aea))) (q (q (w 0x54008800b0d1e 0x2b762a0868a90d7 0x54587c5430d15 0x24e259cc0110016) (w 0x2c00a86a30a46 0x443478b5b0022 0x24e638980150016 0x2c3438086211689)) (q (w 0x1c4c17488970aea 0x149c2a1868d18b2 0xa2c3738b0b0f0a 0x1bd443586fd0d1e) (w 0x1a4428187131652 0x4400a86c71272 0x1a8a3c2c7170016 0x24e43488785140e))))))))) (q (q (q (q (q (q (q (q (w 0x54005801102f6 0x440b847858d8e 0x1c24345817d02f2 0x1b1c38b886b0f0a) (w 0x1e16008800b002a 0x4400580150d15 0x1b9c1b3870490d7 0x2484375889906ba)) (q (w 0x225e16b87e91206 0x167c1c986950e09 0x1a560bb84030a56 0x2c34788970e11) (w 0x1a2a44bc0150022 0x203c24b49398a7e 0x1362503c9d9101f 0xbc43fc4b0b881e))) (q (q (w 0x136c1e183b6961b 0x20d444b4b2989ba 0xb944de48978f0a 0x1a32172c1f103ca) (w 0x1bac17285cf1602 0x1e1400a80110016 0x2d406287c88f0b 0x2cfc35147c984aa)) (q (w 0x1a3c44b878514ca 0x1b1c008800b002a 0xfac1f78be48f0b 0xedc1c68478912f) (w 0x225c09f44798022 0x67605a819c912f 0x11620280450d8d 0x29960d2837d0a1d)))) (q (q (q (w 0xebc25981290275 0x1b1c0ad81f1002a 0x20e20f8c2e90f0a 0x1e2421982d906be) (w 0x1c6c17a82f70186 0x7c41db847908d2 0x7c6281870d0dee 0x16b420e870f1071)) (q (w 0x7ec216870d0dee 0x9543c482750552 0x7c41dc85330186 0x2c35086c7100a) (w 0x47a0f8c011002a 0x7c438b845d019a 0x1a843c2815b04da 0x2c4028011002a))) (q (q (w 0x14cc1cc41f18d8e 0xede1b1868c85b3 0x9b400580150199 0x193c156863a8773) (w 0xd7c1b1818506a2 0x9d402281fb06ca 0x101416c85050f12 0x16c3c787010a66)) (q (w 0x2d0c08d845d08b6 0x95438680190772 0x56c35081a3034a 0x2c36388050f0a) (w 0x2742022c0150022 0x1f240228087049e 0x7c444f86e7034a 0x1163c286c70dee))))) (q (q (q (q (w 0x2d543808bed0e25 0x1c12043c7850d8e 0x1a4431188790f9a 0x440058785010e) (w 0x23dc3894087802a 0x149c2a181f18d1a 0x440058015010e 0x20d438b804510d6)) (q (w 0xf841c64045808a 0x7ee0568124810f 0x15dc54f8ac51199 0xc1c29182a484eb) (w 0x2c00a80450d46 0x1e1436381790022 0x10b41628902808b 0xee605689bd055b))) (q (q (w 0x2c043828a1d0b9e 0x240c21644058dd6 0x5ec1dc828488f3 0x10120bdc6eb02ee) (w 0x9434543b9808a 0x2f5c5e985270dfa 0x544fa86910c46 0x26f438680110016)) (q (w 0x1e141dc87170b9a 0x11602286eb0d8e 0x1f34346852d115d 0x2c00a86230dce) (w 0x1141bb83f30022 0x15e440a43b98f0a 0x5dc0e982330e26 0xb6402d868b02f2)))) (q (q (q (w 0x2c00a83b90f1e 0x1141bb83f30022 0x169c4bd871285b3 0x14c434e43b98a12) (w 0xee4008800b002a 0xb6438d8581091e 0x1b9a16cc04506ee 0xee6293880d166e)) (q (w 0x124c350880508a9 0x440058015090a 0x1e141dc8b54880b 0xb64380858106ee) (w 0x7c21dcc6c7008a 0x541dc869115b2 0x2d5429380110016 0x1e1416c87010d8e))) (q (q (w 0x129455b8b2883e3 0x20d437e43b988b6 0x1c040b486250772 0x1e3c363878505b2) (w 0xe3400a800b03e2 0x140c0088045079e 0xee6249881e83e3 0x1a8422d8405103d)) (q (w 0x7c438d85810772 0x5416c8701071a 0x140c36380110016 0x21ca022c045079e) (w 0x15cc0f8c17d02ee 0x23243c242d989f2 0x255c08843b98642 0xc1c3b044058216)))))) (q (q (q (q (q (w 0x4400580150d46 0x1492249c3b90de6 0x79416c416f82de 0xb660be81e582ee) (w 0x12ce32f866b047d 0x2d82282cb0f05b1 0x5dc005852703e2 0x1a320f8c5cb02fa)) (q (w 0x4400580150a56 0x15d449c851e8a47 0x2e8c54f86030e12 0x22d42f185670aca) (w 0x5e4008800b002a 0x160638686f702fa 0x1d861af85650fc1 0x1c3437b85811111))) (q (q (w 0x160629d87610002 0x1f8622b880508cd 0x16e430f8abf089e 0x157418784ff0b6a) (w 0x167c34a871b06ba 0xf6c1ea848f126e 0x100c25d817d02ee 0x222c24283b90de6)) (q (w 0x14ec00086a10a46 0x4400a800b0f1e 0x187c55f84568d2b 0x1b1c2da85b9100a) (w 0x42418784ff09f6 0x2c9c38d855d06ba 0x16042448a9714fa 0x426286a10d2a)))) (q (q (q (w 0x2c00a878f0a76 0x100c0be81770022 0x121424983b90de6 0xb62084c5231116) (w 0x141216cc5cb1672 0x5408483b98b96 0x42629180110016 0x1e3c249c53b0001)) (q (w 0x2c00a82d90a0b 0x222216cc5230022 0x1c3437b88b5152e 0x16e43f08a0c8b03) (w 0x5dc2c0855d09fe 0x148c24284bb02fa 0xd7c1ae82d90d42 0xe641ea83730736))) (q (q (w 0x2c3c7853b0212 0x222c2018011002a 0x7c408489b085b3 0x13f2084c52305b2) (w 0x5f40bb8109161e 0x2c29182d90b96 0x112a084c011002a 0x294435241f18e1a)) (q (w 0x1a8422c85df0a82 0x189c2af853703e2 0x4400581090e02 0x150438441f1802a) (w 0x7c4363804516aa 0x1a3408487010dce 0xee4008800b002a 0x11600a80110016))))) (q (q (q (q (w 0x67c2e689170de9 0x5e428f8521057e 0x5434781eb02fa 0x1143c280110016) (w 0x67e084870108b2 0x67a0f5c3c309b5 0x44005801515ba 0x440bc817d0bd2)) (q (w 0x9b402282e482f3 0x2e2c347417d8b9a 0x440058015008a 0x2fa434b86fc833f) (w 0x14a408487010e1a 0x5437381790d4a 0x67c38d80110016 0x23944c586a282f3))) (q (q (w 0x1c6c31081790b6a 0x1c040be86f5033e 0x11434787850212 0x116008800b002a) (w 0xdbc1e483c1012d 0x1141dc87048213 0x116008800b002a 0x1e3a0bcc26d02f5)) (q (w 0x5400580450f36 0x173c13e868d0022 0x4400a800b02f2 0x173c1db8432808b) (w 0x5dc13f89bd015a 0x54005804504da 0x235c5a340458022 0x1bd20bcc5e305e2)))) (q (q (q (w 0x2c00880450fd2 0x11642274045802a 0x68429286a482f7 0x1fe414b85750aee) (w 0x115c06780ff0d46 0x1141ac835706b6 0x116c076885e82fb 0x116c0a386d0833f)) (q (w 0x1141ac8357089e 0x53c60041f1894e 0xe9c1d683b303e2 0x12d422b41f1808a) (w 0xb6658385f684fb 0x116c36880bb0215 0x12945dc8a4d019e 0x7c4022835906ae))) (q (q (w 0xede402845685cb 0xd641ab86fb08ad 0x2c3c3da43b9808a 0xb944648c008897) (w 0x1b441d983a7075a 0xd5c25a845701da 0x3002172c04506b2 0x16646004523917a)) (q (w 0x115c24284a70c0e 0xcbc11c801f019e 0xecc1a5868705e2 0xd641d383ad06ae) (w 0xb9434881f1008a 0x16062428a5c85cb 0x115c25383b91801 0xeb41ab83b301fe))))))) (q (q (q (q (q (q (w 0x7c40228359074e 0x148a172c2e50d46 0xb945d781f108b6 0x1141d983ad074e) (w 0xd5c076845283e3 0xe9c1728baf06b2 0x7c402283b3075a 0xd5c1db41f1890a)) (q (w 0x7c41dbc43506b2 0xeb41d382e5175e 0x20e20f8c0450766 0x222c60042e595e2) (w 0xe9c1d983ad08b6 0x20121dcc485008a 0xd5c2294523886a 0xee4291804506b2))) (q (q (w 0xd641ab852308ae 0x18c11f43b9808a 0x4341c8850888a7 0xe4605d84331462) (w 0x197c3358153047d 0x100c5fd859f03f2 0x33c1c845238aee 0x148c60084a708ae)) (q (w 0xd641ab86870aee 0xe9c1d983ad03e2 0xbd41dc86d1008a 0x6bc290439185ee) (w 0x303c56d84f4835f 0x192c4ec83631552 0x178c29f868d0abe 0xd2c343835b035e)))) (q (q (q (w 0x17ec02283ad06ae 0x6be17b82f50d16 0x148428e822b0b25 0x149c0d786a28a47) (w 0xd5c1d685fb0a46 0x1a2a0d7c35b008a 0x213a2ccc1af0366 0x164c174868b01fe)) (q (w 0xd6c1ab85990a4a 0x6bc02283ad0bf6 0x13fc5ba833e835f 0x27c43c5818f1056) (w 0x121452684d70e2a 0xba41aa835b103e 0x1e3c0d786a50aee 0x7c4519868b1302))) (q (q (w 0x1141d383b3075a 0x173c38a868c8b33 0x26043c785990bd3 0xecc1d681f11466) (w 0x6bc3528045074e 0x26042f4878e8b33 0xecc1d681f11466 0x6bc3528045074e)) (q (w 0xa7c50888fc8bd3 0x1a8a303c25f051a 0x16642f486070722 0x1a2c4c0878f0a5e) (w 0xecc1d681f11466 0x1a941748045074e 0x54c00c4599835e 0x1b440f88a330462))))) (q (q (q (q (w 0xeb42cc8c010772 0x6602283b3074e 0xd641ab8bc7089d 0x178c0d786a5008a) (w 0x100c2988b6882a7 0x54c2ea87b50d1a 0x6bc352835506b6 0xe9c1d685991802)) (q (w 0x18a400c80450766 0x662cc85fb0032 0x642e7893f0d19 0x2e8c07f86a28033) (w 0x267c242848908ae 0x178c226881f159a 0xd641ab834b0d0e 0x6437a8577008a))) (q (q (w 0x5ea00cc1af0d4a 0x30041ac8357094e 0xecc1d383ad0032 0x160440f4019808a) (w 0x1e3c29783910d46 0x1141ac83570032 0x660d786a50aee 0x643ee848502f9)) (q (w 0x14ac22589f08033 0xe9c1d983ad06aa 0x4f20a9c35b008a 0x1a440a985b5096a) (w 0xeb40f88a330032 0x54e02283a70766 0x5f600c84b50d21 0x5f4227815308cd)))) (q (q (q (w 0x12ec022835906ae 0x20145d741538206 0xecc1d6843502a6 0xd5c0be8457074e) (w 0x30020a9c04506b2 0x7c451981531756 0x1141d983ad074e 0xd0a00cc0190d22)) (q (w 0x18741a381539406 0x6be187877482fb 0x1a944f883670d15 0xd541d985310a6e) (w 0xd2e02283a7075a 0x6453d86870049 0x1141d983a7075a 0x27c21a5c34b04da))) (q (q (w 0xe462ae855f11be 0x1a321a5c34b0d15 0x172c22543b991ee 0x1141d3835506b6) (w 0x29821dcc5310772 0xd8c59184f504de 0x106c1a586f50a6e 0x29ec1dc86a50722)) (q (w 0xd541d683a70032 0x1ed21c8c0450766 0xe444f885cb0a7a 0xd541ad83b90d4a) (w 0x1141d983a7075a 0xb7405c895286ab 0x29ec1aa85048173 0xecc1d683a70032)))))) (q (q (q (q (q (w 0x5740404355808a 0x127c5ae435b8956 0xe9e0d881d28723 0xeb60e4857d103d) (w 0xece06380c90d41 0xee607280ef0d41 0x112e034806f0d41 0x155a0f4c1e90855)) (q (w 0x142a227c0d1107a 0x9940fa431d863a 0x209c54d449f8d8a 0x17c06a810e8957) (w 0x20b4132865a8a0b 0x159c2fc45578366 0x9545bd458185be 0x17a616b8b6e8b33))) (q (q (w 0x181e2e584e515ed 0x2b5a1cac45d0729 0x302a134c4e504d2 0xf2c27d4687894e) (w 0x221203cc0790106 0x20e23883e30786 0x2b2c11988930691 0x1c721e5c5e30abe)) (q (w 0x243c3a24471804a 0x1c72348c5e30d1b 0x103444246958a86 0x1a542ee440f881e) (w 0x238234ac5cb08be 0xc3a046a38e92 0x1d1438e86eb0d46 0x2d5a351c74d0d2a)))) (q (q (q (w 0x5fc59246a588be 0x68438e806f03b2 0x23e42af8529131e 0x1d1435287510e9a) (w 0x1a8e35187470d2a 0x2942362ca0d0e81 0x1a543a2855f0a4e 0x1c7435185410e8e)) (q (w 0x1d2401246a38e9a 0x1d4435285270e3a 0x1a963a884a50e82 0x1a942f18695120d) (w 0x1b1e16b89a88d4b 0x2d5431383cb04b9 0x17a212ec6950e8a 0x59c35785e9847a))) (q (q (w 0x2cc426d873b0de7 0x1bde3a686a508be 0x1bce25d86f310a9 0x1d343a2855f0761) (w 0x104a1d8c3f10a4e 0x27ec2da861707ca 0x1d4412e871c8df7 0x1abc1d8873b0df6)) (q (w 0xf0c22f85df0d2a 0x1a943a686f31012 0x1444362425d8dee 0x27ec54e861710f2) (w 0x117c2ef86950e8a 0x9742078475081a 0x1d3437b86f31012 0x2c7c3a3425d8d4a))))) (q (q (q (q (w 0xfc412e8751147a 0x177c29386f31012 0x1d142af86a508be 0x1bd212ec74d0d2a) (w 0x1d1a1d8c0f101ce 0x115455083730e06 0x11c223ac6eb0762 0x1d043a484718a6e)) (q (w 0x1d34310875108ea 0x1d1435186a504ba 0x2de212ec45f0d2a 0xafc5f7447588ba) (w 0x293230bc4490d56 0x1a5655080fd01ee 0x1884351c7d10e39 0x1b16313898c8d4b))) (q (q (w 0x5ac35784071479 0x149c3a6855f0796 0x1b143a286270e8e 0x189c22c85df0d8b) (w 0x1d143a488da8de7 0x1d043a3871d0b96 0x1b163628bcf0de6 0x9d628781a104e9)) (q (w 0x14c43a287e30e8d 0x3b422b46f38a6e 0x13f41e388868def 0x1d1237dc19109f2) (w 0x296a382c5cb0a56 0x2b0a384c55f0a52 0x23bc49486cb0e0a 0x1d3c311874d0f9a)))) (q (q (q (w 0x1bcc3a647058e3a 0x188c38e8749004a 0x1bce38287410e9e 0x178c54f843f0c05) (w 0x1cf428588b4887f 0x1d4417a82f70e9a 0x122444547058de6 0x15f4247881e8e1b)) (q (w 0x1c6c38687048e37 0x1c1637987510e9a 0x1c142f1843f0d19 0x1d3c37987510e9a) (w 0xebc1f58806887f 0xa9422b811518fa 0x289c18380ff0b8e 0x1ce43a6888b090a))) (q (q (w 0x148a21fc74f087e 0x11943a6468d874a 0x1bcc3a8843f0e82 0x1c162e58b14887f) (w 0x1b1431384590d45 0x1bcc3a8843f0e86 0x11c43a246a38e9e 0x1b1431387490e0a)) (q (w 0x1bcc3a8843f0e86 0x10fe35187410e9e 0xb042e4847b0be1 0x10fe21f874c8583) (w 0x11c655b8b770719 0x18da351ca990d5d 0x1d02362c06100be 0x1c3622d86f38002)))))))) (q (q (q (q (q (q (q (w 0x104238dc14f0e75 0x1dd61e187198e32 0xa5414986570ce9 0x17c2d8841f0c6a) (w 0x1ce44fe810d085a 0x1cf422880cf01fe 0x1a5400d86cb0a06 0x54439d401b8dd6)) (q (w 0x3fc5cb89b9021e 0x18c3a2853f019e 0x2264533851d08aa 0x103c1f283e10d5e) (w 0x10642e18425110a 0x133c26584d10036 0x1b2c1e180830eea 0x1d0200dc92b0de6))) (q (q (w 0x2214239800115aa 0x6e00d892b0786 0x179c11b823b1549 0x243c2d285a70bca) (w 0x14fc28e41518abe 0x54411bc74509ca 0xf3c1f887490e7a 0x103435783e107ca)) (q (w 0x1d34495801b0e3a 0x47200dc3c30e32 0x27f4518415194be 0xdcc043850902a2) (w 0xba41a2873a82a3 0x21d454f82c505ae 0x8cc0a88ab70ea2 0x29242c088650b46)))) (q (q (q (w 0xfc439e84690ec2 0x1d1c3a6892b0106 0x54626884cf0036 0x1cea11dc7f70fd5) (w 0x2dcc2d182e9063e 0x21d447c8a9f058a 0xf94357823b0ea2 0x544442840f14f2)) (q (w 0x20c1f884cf09a2 0x1d1c3a6892b0786 0x6e1e187190036 0xf0c00d84cb0e31) (w 0x1cea00dc92b0de6 0x6c0a8c43f1666 0x93612e824c863f 0xd1600d874f0e86))) (q (q (w 0x8ee1f283e10475 0x2ddc55b86a5010d 0xd143a0823b110a 0x133c265831f0ea2) (w 0x1d3c1e180830e86 0xf0c208401b8036 0x11fc1d7801b0976 0x6e1e1801b0976)) (q (w 0x27f2041c5770db9 0x1d0416b8479033e 0x27f423c40878002 0xd163758002863f) (w 0x43a082d7063e 0xf0e4328508863f 0x291c2fb85a70bca 0xdcc18f87470b02))))) (q (q (q (q (w 0x10ac1af873d010e 0x1d0a043c2d71206 0x2ab2043c08712ba 0x297439c431f94aa) (w 0xd862d4841906c2 0x115a1f2c4851401 0x2fe2207c5c70536 0x297c08d4047808e)) (q (w 0x11ce0ad805300d2 0x11fe272853f1821 0x1a8a265c92b087d 0x11cc03481db049e) (w 0x93c0e38a18899f 0x1d1454c86af0abe 0x1a43a684cf0a7e 0x15120e3c4cb08e6))) (q (q (w 0x1ce2267c43f0ba2 0x1d4403283030742 0x62c3a684650806 0x93c0ed81d3099e) (w 0x40c3758a990d5e 0x1d1c265847300d2 0x48a032c741038e 0x33408d41c78af6)) (q (w 0x336003800f01e2 0x6e26e801b09b5 0x1943a1870d038d 0x1c21f84cb019a) (w 0x10aa032c15b00d2 0x206a05ec0bd06a2 0x33608184510832 0x71e13380f90545)))) (q (q (q (w 0xd4625286250035 0x99413389e90719 0xc1c41f88530366 0x5243a14465940a) (w 0x132e2f68a9c88e7 0x18a200fc1f7003d 0x187a0d7c375035e 0x14dc2cf4445888a)) (q (w 0x8b42c944cf8abe 0xc41e4836e89a3 0xf261b184308063 0xbf2218c0ed1015) (w 0x37217ec2b30406 0x16dc0b8800700d2 0x150422e85d91172 0xdcc44e8a6881bb))) (q (q (w 0x3fc22884550b8e 0x136e11682a682e3 0xa0a2a2c1b71066 0x1f6a159c25f0566) (w 0x173c05082b3014a 0x212c04f87da8143 0x2842e482b7057a 0x2862e7825f09ca)) (q (w 0x13e41068559050d 0x13940db81f5032a 0x28400a85cf04be 0x29412f8812814b) (w 0x13e41068286814b 0x1512159c5cf032a 0x29415981f501ea 0x97c27280150142)))))) (q (q (q (q (q (w 0x6642ac8850802b 0x6ec1eb40a18b9e 0x1a2a052c25f09ca 0x28400a80a51286) (w 0x1a7200ac25f09ca 0xe1c35e40a186aa 0x13940f28014814b 0x11438940158b9e)) (q (w 0x5429f8732808b 0x660e3801883cb 0xace00a851518c9 0xacc022856f0621) (w 0x6641b684fe8567 0xacc00c82b78b9e 0xe1c00a851509ca 0x2dd427f401983ca))) (q (q (w 0x6644288a17006a 0x97c27281c70e96 0x5428a80450b9e 0x439340198032) (w 0x14fc29e8734806b 0x5429f8527006a 0x3d41ab40198032 0x24ec0db84da83cb)) (q (w 0x64022825f03ea 0xaf64f0893a8567 0x212c49682e10412 0x6402285cf04be) (w 0xd5e2f7897e86ab 0xf5e00a853f0e41 0x136e2f883af0b25 0x14562e78195177d)))) (q (q (q (w 0x173c17f820911f5 0x15ee07789dc85ff 0x97c4e189e105fd 0x13940dd8525008a) (w 0x278c17f46358032 0xaf233ac0450fb6 0x285c170820905c6 0x18d433a809f0142)) (q (w 0x1142e7825f06aa 0x15ec050409f8032 0x1ea215ec25f1106 0xd5602285cf01f2) (w 0xc4c30c84a50c5d 0x17bc15385130376 0x14f412f82b30632 0x27c00a80450a7e))) (q (q (w 0xc4e46984788567 0x15ee00a853f058a 0x1cdc2928b2b054d 0x65405082b30376) (w 0x13942bd82870332 0xaf400c85cf04be 0x429f872706aa 0x1c9c07f80150a4e)) (q (w 0x5429f85270002 0xace16b84788033 0x6600c82bd815a 0x1cd400c809f07ad) (w 0x5600a853f0a7a 0x662e48615054d 0x1d0204fc0670e61 0x25843ce42a792ce))))) (q (q (q (q (w 0x14f4424899086ab 0x1cd21ebc0550376 0x1c343a7457b95f6 0x19d6379874e8c6b) (w 0x1a7615f81ed0be1 0x20e2279c41d09e5 0xcac2fc8215077a 0x8565278a470662)) (q (w 0x9a2352c15b067d 0x3a44e742698a7a 0xdcc1c7816e8d7b 0x13c42d684df087a) (w 0x107c591416f89ea 0x193c3298631015e 0x10aa278c05f00c2 0x1d1427884ef0b5a))) (q (q (w 0x18438e8bf311de 0x2f421944f58e7a 0x1d241fe838f017b 0xdde1bb837d0d96) (w 0xe3e56984270de9 0xb5419481f90be9 0x22d41de8bcc8beb 0x57422f88588c63)) (q (w 0xee607983b88dbb 0x2622379c26d0049 0x56c34d470d85c6 0xe4621283908d37) (w 0xbfa11dc4b10475 0x97431a42ff860a 0x18d629c8ad08963 0x266a25bc4b7112d)))) (q (q (q (w 0x16f41ab40ef81de 0x153e2a7895886af 0x26ca01fc045007d 0xd8c0f445bd8a62) (w 0xede24283b683d3 0x852389ca4b0f91 0x2d1c3b542159486 0x2df238cc7a10eae)) (q (w 0xd7458c80d70aba 0x1534446477585a2 0x24ac29d83548a9b 0x15ec5738bb306ce) (w 0x1ea621a80010ba2 0x1ea63d4835d0135 0x1c42006c00d0141 0x13942e78367031e))) (q (q (w 0x4d40fe889086cf 0x354058471185b6 0x25ba087c111021e 0x18402f863f0162) (w 0x1ea43b5405f821e 0x324374463f8ef2 0x16541e9854e8f93 0x207c25f8997043a)) (q (w 0x40c437454f8fba 0xaac15482928fc3 0x1f8e064827e8557 0xa023f5c4a516b9) (w 0x17041ab82090682 0x187430d85110b1a 0x48c02686868683 0x67c22d815d136a))))))) (w 0x4d81da 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8121024599),(1,1040455223410442393),(2,98966247874647),(6,981897982155833478),(9,119860593524871),(10,127008962437301),(11,119860593524883),(12,5172618635912003819832648765063318),(13,77379554490087313092378676),(15,17613609744134922034277388468646780950),(18,761166618121920564),(19,468430992873914404),(22,1044931881915957381),(24,1613965),(26,117659019452520),(29,3911061066180949385236),(30,999917878962077875),(31,9445881505701604622486),(32,1008905282778824725),(34,163),(35,32039153918684608174850087),(38,1013428127484100761),(46,508963937195270151),(47,1842008535169499161),(50,7121253953303814922292),(60,8560320669084906791044),(63,1040455773099253903),(64,999912927468396679),(65,4685981958661636407358),(67,6641372864219737235508),(71,103366240567397),(72,62870636630557474967060496),(73,7674638264415596716172),(76,1121523316177674409),(77,712772),(79,7305658334849832984711),(80,9798992004),(81,67076786708530),(82,8560329705974398378119),(83,100067639189659),(84,14363025563),(85,968373436022988947),(87,1823994134646661126),(88,1842008533156143110),(91,968379483134885942),(92,434201),(94,3911061066183365304326),(101,10201768071),(102,8191327264456133754905),(105,9371986446864738533545),(107,4026966052),(109,14647106643980540108804),(110,633900564269808413491684753561),(111,1013428675696337044),(112,84023517582450822507331602),(119,7969961814378463568007),(132,7268809886546642665604),(135,15089733920108537126920),(138,1121523314164293729),(142,67103352950413652806238343),(147,9224227824150620029075),(154,8523710524),(155,7010614031154278482062),(158,1148555360644874433),(160,67103426624814250410000526),(168,98964570308660),(169,5192928283823776766255102327799968),(171,508960088569397265),(182,591805464999363113123472277638),(183,4685647648692717983446169427410966),(184,549710667369923768267649646695),(185,70126220951341721758015625),(186,589329584920792352575284895913),(188,572019279445590071),(189,9187491980683735875782),(190,633902378396380563593334374560),(192,38387564205356126589870105),(193,1315079681447600149),(194,1315106069726666756),(203,8707908163811694452869),(205,810742502202318980),(206,1787965339506745350),(207,123709488152729),(211,8486529149602854748182),(212,1324114368627269638),(215,614085966452737017685187174545),(222,819750800968704134),(223,1035923583082487942),(224,1035927981531652230),(226,7121289989798489170068),(227,118209782268051),(228,508963938873499696),(232,15301697640),(239,77077322904560024413290656),(240,38085074311363111413989420),(242,7342628389138786730116),(244,6980149284),(245,77379554490087315038904480),(247,1148555359436914863),(248,7932757550916841644097),(249,69825297244231),(250,102266259734690),(253,972865490711019541),(259,139653278580818),(260,869298644079460514),(265,508963937866604583),(266,27203819665186156559433760),(267,69827176046639),(271,9003056068993060798596),(280,1153027619626958993),(283,71939609554644183315939380),(285,9445881502405955821775),(291,7121298999747663904913),(294,1121520014353686580),(299,32989308690457),(302,1121520014354227252),(308,1121527164602982526),(309,837769598330101906),(314,453124441942681558888263376966),(315,7969754636150751002769),(318,1148536116573946006),(319,103366241058964),(324,1148555356684542047),(326,7121294493398921978018),(334,100617462005910),(339,117659824472114),(341,33539064520726),(342,1548308),(345,532500),(347,8707894651364148945029),(348,14966907031),(350,1220673),(351,139654017376430),(352,9372044992012438880411),(353,7181500513),(355,1819512527936528430),(359,9482747976646218530880),(361,69825095983130),(364,4169455095903125209134),(370,18777495630925193877956351306271932460),(373,14905446628856175190060),(380,815249950523097250),(381,38085074315869460290191404),(382,105016045478050),(383,8449478085502700003490),(384,106115691282594),(385,1148524020670759074),(392,105015642783906),(393,11275534396),(394,140200551743650),(395,76775312972715938335236246),(396,1148522920622260386),(398,18777556480631396364023864156035170359),(399,3837386691972967055367),(409,968374537145335961),(411,69825498636343),(416,348491517818891523952916283924165105598626),(418,8523409190179552043060),(421,815231805896556657),(422,3911115110478472429574),(423,136349643374613),(424,631417430082859082966994518068),(425,216060880781411),(426,14362214453),(428,950348591616016516),(429,123708950913159),(432,4503227306076033018442807381598260),(435,8560329707621384003716),(436,123155503644693),(437,3911164650071890534420),(439,13691822212),(440,15302434948),(442,9445602263832808669337),(443,54407270201820108743565364),(445,572024230469156911),(447,884801),(450,69823804943402543954854023),(452,126458200178887),(453,56630687752217),(454,126457663250566),(455,38219868955832236347421887994245709876),(456,1013430327178879111),(458,1121523864993964185),(462,69217755492009345446109236),(464,855784545856987271),(465,15053020595190753755202),(467,6752301057431852613767),(469,47832447229977),(470,572019282062991408),(472,7932910683750807928884),(473,7896021699202881994838),(474,9187577554022310420630),(475,64985740238497216365363295),(476,824242854582845526),(479,13429734148748914237484),(481,18777455066105986574615505611329585196),(484,62129387118612),(485,77378373619194486019907685),(491,77078208519438738604351623),(492,69826572378191),(494,1153061705292841113),(495,10810269458237556883522),(498,972895730301067359),(507,123314603042287727034376258),(509,6510190624),(511,62129588469808),(514,14647012062339507888148),(517,8523427179288220205191),(519,8191322751510859112615),(522,15034097808),(523,1031423831812808851),(528,544997684701659216),(529,123706333732928),(532,119861130453138),(536,972895729965277320),(539,1044961020249284777),(540,1153058410180960425),(541,508967238012370989),(543,106114952658996),(546,77078245444445487419154622),(549,7895967656007152246870),(550,67077793030189),(551,18777495539307656041419178430643232774),(553,91880723694654925561864201),(562,8191250691168042033302),(567,574474000446768720773330813060),(568,77077507502626044578029774),(569,1008905276067422233),(570,9187577554024457904281),(571,628941247698974383220416757902),(572,491540),(574,1835229),(575,1040457422433755271),(577,6510329921),(579,1031427681043259561),(585,8121098327),(588,32040297616812779986280454),(589,9150620954450769625110),(590,77680605177708426292412578),(591,7121267466852751392918),(596,9445881514501254799550),(597,70126220951332925597876375),(600,8302012213254752632884),(601,32038895664264827462058000),(603,9408807865323961450646),(604,554003234286264358),(613,9445881510103007060174),(615,62129789771856),(616,139654017433791),(621,1144052310101934254),(625,222108194734179),(627,15436906723),(629,508942496182009873),(630,572004986733994039),(631,88255422209552704338296836),(632,1319610220586147849),(633,6308978714),(634,589329280918242791775539503113),(637,1062977070777794724),(640,30225580658762184805892100),(642,30238717452295),(645,34156176199688194714189870),(650,8449626711987857039533),(651,6510092305),(652,104465887019161),(657,9371990951566763475142),(661,925797),(674,70126220964835477874401430),(677,6678482547141717557264),(678,105565196861547),(679,2576135919912245875647596139593772),(680,14027366532),(682,136349643374679),(683,70126220802709739915255944),(684,9003056068993060470933),(685,74961665921310322167300232),(689,68010268698602297355346065),(694,13429734148748914294828),(696,15906668716),(697,15906472108),(701,16644374633),(704,925741),(706,70126220757662197494333593),(707,1013428674756812935),(708,119860593524904),(712,131407076245678),(713,139654017433774),(715,9408961000907847622825),(716,35737819324452),(734,572019281995948094),(756,7583834129),(757,69825297096763),(760,139654822838458),(762,67074571878445),(770,9150346253019401756792),(771,1121523316177797284),(773,73753035317191154129739940),(779,628943666177883989524696457382),(792,69825968316486),(793,391858252256043033),(794,66527232049160),(795,1787965337157812228),(796,572019281996062807),(797,1751958533056086060),(798,1823994134176776196),(799,136353804714048),(800,6510215233),(801,1040432131384615062),(802,33249297426088228964261943),(803,3186967),(804,25994340200031293565616132),(805,62129387118652),(806,7121289985950399873177),(808,508942495712141344),(810,3350821),(812,486424497910882324),(813,1040435979809603753),(814,13745371906055),(815,1769972931565568044),(816,14646976032994075500562),(817,1783483730447679532),(818,14352044320389790793794),(819,1819512527466643500),(820,1842030525603495980),(823,14499618272979467206722),(824,14942340130748496445506),(825,77379554359466430687420578),(826,1117010367412502580),(827,1148524020133937302),(828,218259904036963),(829,224307217989731),(830,14610298737421724516418),(831,549501283724697653),(832,69822476669742844266422359),(833,1153061707239055513),(836,869294794445946934),(837,92368775725188),(838,9371990951566763466950),(839,864771401797632064),(840,1026919679610724404),(841,277331515939669825596911108140),(842,8523395679932774629508),(843,92915846938711),(845,869287647083921543),(846,1144052310102196423),(847,77078245408419437501218966),(848,963850593599782998),(849,98965710970932),(850,869299194305052825),(851,83572548050968),(852,860223266982592544),(853,1044962119425319062),(857,1121499673590669445),(862,720660062952104071),(865,671821),(866,1787965337627672585),(867,67077793423425),(872,684627416702812184),(878,1121520014555553928),(882,1040491),(884,7969754636150751002757),(886,77078171657473041341349951),(887,1008886589873487968),(888,75323526479940),(889,815244448400998487),(890,810728206269186100),(891,999917328870719641),(892,6778527797),(893,9003056068993060511877),(895,6494042136800291659911),(897,572019281996062790),(898,140754200355045),(899,62129185497105),(900,62129320009796),(901,1035946675980648595),(902,9002880402216092803241),(903,468430992672546863),(904,69822679785517),(905,25994192765706785414881286),(906,66528037625957),(908,76774685616783690067050544),(909,864790091011620897),(914,1035951066040688662),(920,7305658333200229924999),(927,77682892794679635771465878),(933,7342628397935618048132),(938,4949472509237594499126244523819156),(944,925773),(948,7268841412844082880644),(954,1044961012262379573),(959,9408961000904961892502),(960,8560329705973257527465),(961,1035927981732978822),(962,12886237208),(963,9408961001455388909737),(964,32989040254996),(965,1031430430090764457),(966,8523427186985137373320),(967,1116972980930379896),(968,8191336262859966857351),(973,815232904535613541),(980,991319),(986,9003056068993060798660),(991,75264155684703895750516887),(996,7969808684294551576709),(998,140754200338601),(1000,1153058409308422313),(1004,56631157776466),(1005,104465887043734),(1006,8523595838),(1007,6308945942),(1008,106113677860960),(1009,846776246755074181),(1010,77378373754332164943773841),(1011,1013429776952729733),(1012,53),(1013,9408852906269715611783),(1014,75264192587187691981635608),(1015,17614360195764928077432756408097587204),(1016,1071984270166614182),(1017,837766848812695697),(1018,77380661164111952100982929),(1019,1153061708313116883),(1021,114905944997956),(1022,34088551882774),(1023,77378373736312819101745312),(1024,1148536666665402521),(1025,864775251229179968),(1026,84122774044758),(1028,77380439947316950446899353),(1031,262472306053458114634320543810),(1032,9408708756992618053774),(1035,7969682573058013659200),(1036,140200014823574),(1038,140200014921878),(1039,8523726942),(1040,1121520016703504534),(1041,62126769553453),(1042,136354743648361),(1044,8523726910),(1045,869296994543542434),(1046,8560158547195238596744),(1047,69825297129527),(1048,77077581330114941900103842),(1049,8781695141208258961583),(1050,8121016407),(1051,30240126828564),(1052,262470492037476332793191841836),(1053,968374537145360519),(1054,14942159954874007175174),(1056,1040433780048076967),(1057,59848580340445931772117127),(1058,8121000023),(1059,572019281996005438),(1062,8781695141206178586793),(1064,1031423832416747653),(1065,106115154460822),(1066,6641553030194527731764),(1067,7895931627206777421888),(1069,571992890495336480),(1070,9408852891972372971662),(1072,999917328065290406),(1073,591805464999363113123472277637),(1075,8560158544446727987336),(1076,100062068219958),(1078,824254400864469145),(1079,106113677393944),(1080,7584129084),(1082,1040444),(1083,62126769414176),(1084,827479),(1085,3557179428),(1086,1153061705292939424),(1087,869299194304921649),(1088,69826370822199),(1089,1031424932129742981),(1092,311992929939422362203222278210),(1093,7584096350),(1095,91812912316438),(1098,1153058409308528856),(1100,827474),(1101,4169455095903124881414),(1103,34088551882790),(1104,62129185620038),(1105,628940642424331266672850813070),(1106,1220676),(1107,106115154485401),(1108,1941626),(1109,761170466546950231),(1110,59380608049220),(1112,9224471039422762541239),(1113,9003074085041039228997),(1114,1040492),(1115,671797),(1116,140754200363189),(1117,83569930985496),(1119,77380661294731186580938902),(1120,117661570228358),(1121,1116976278525190177),(1122,125356540272694),(1123,7584096288),(1124,62128917061657),(1125,4026982453),(1127,1121523865665052825),(1128,1148555905367113890),(1129,11275534357),(1130,67077793128493),(1132,827412),(1134,98964570153012),(1135,1121526065091354820),(1137,9003056068993060470906),(1139,8523358261),(1140,508963939007643716),(1141,3557064724),(1142,884756),(1143,125356405727284),(1144,83015275585556),(1145,1144014372185055295),(1146,8187953229),(1147,62129387135077),(1148,1035926878865449012),(1151,4362469401),(1152,7584096281),(1153,679996),(1154,1144039658134380631),(1156,1035926878462746676),(1157,58337607564899076342235246),(1158,477901680581208801499799199793),(1159,8188207205),(1160,11275083808),(1161,105564391350297),(1162,9371986446865275478185),(1163,4362510361),(1164,100063679160374),(1165,6510215193),(1166,98962556485664),(1167,125351037247513),(1168,557116),(1169,712729),(1170,827417),(1171,139653278580805),(1172,557081),(1173,98964167532596),(1174,1098977826827509908),(1175,29140413874201),(1176,508966138500866127),(1177,1040435979809628329),(1178,6752319061932744146996),(1179,57180980633668),(1182,869295345141883030),(1183,8523751525),(1184,117656267825238),(1186,574474000741979680196495859848),(1187,30240126844950),(1188,508960090515578905),(1189,1148555359906676919),(1190,126457663250575),(1191,125359358738457),(1192,756683909819277361),(1193,4026966036),(1194,3691421721),(1197,9003042556540749717573),(1198,7584096321),(1199,9664471072),(1200,712757),(1201,1121530463204860057),(1202,4026966066),(1204,450613),(1205,1121523864993734708),(1206,1220690),(1207,247715573369307155),(1208,17614218290707897049534109230584750124),(1209,62128917061649),(1210,33539064520742),(1211,508963937195270152),(1212,62128916791313),(1213,572024230469492830),(1214,1121523316177813670),(1215,631419243840446821342454792354),(1216,1121520016703365301),(1217,1013430327178879174),(1218,57181382934548),(1219,11275534423),(1225,9408708777335999340706),(1226,56631627538470),(1227,314470321470415540720478142508),(1228,77380661164108104280064160),(1230,69521019978091384634785926),(1232,572019281996062758),(1233,1098994319703179412),(1234,10201464853),(1235,9445746394417134698656),(1237,1035911484024823841),(1238,12818833502),(1239,508963939276062756),(1242,972865490711134341),(1243,136904701681880),(1244,1153027619224346784),(1245,1040435979809603759),(1247,9371702656311170416727),(1248,1148524020133937318),(1250,103366240018453),(1251,53331683188761),(1252,56630687973398),(1253,122105677222655503660146720),(1254,124807187701924),(1257,508963937061117969),(1258,124806717800596),(1259,130303671771268),(1261,140204444491991),(1262,1040432131183132807),(1263,8191210148874247389329),(1264,131403921899695),(1265,100617462079638),(1266,508963388580823108),(1267,9408852906269715611798),(1269,999899734335553686),(1270,544997684097187857),(1271,139648178307093),(1273,1144039658134380649),(1274,1548415),(1275,1148524020133961878),(1276,77380661164111952570761376),(1277,1148554810553540761),(1278,12080840725),(1279,6912925718),(1282,106115154362518),(1283,262473817247648639066344882242),(1284,140200014946457),(1285,9261364533069014925476),(1287,1026919679208005684),(1289,2150158270771006118243477641109550),(1290,9445881501854723227808),(1291,1098981675319574661),(1293,508963939007627272),(1295,140754200232117),(1296,745492),(1297,14966071328),(1298,34088551653395),(1299,118210453495986),(1300,118210453495989),(1301,71939646596776408078729384),(1302,69825498669088),(1303,7248601189),(1304,811028),(1306,69822679752751),(1307,7342659925882862485639),(1308,5030607092461034819025519951233160),(1309,8560320671284534255752),(1310,4685981960860727042128),(1311,508963939276308548),(1312,69826572492860),(1313,107),(1314,8191336257911895941255),(1316,59),(1317,67),(1319,4362444832),(1321,1004420927289540672),(1322,468430992672219143),(1323,604184865318429918686031954053),(1324,468430992672809039),(1326,999917328870719671),(1329,108312969494662),(1330,495453140528062471),(1333,972895727079120967),(1334,1148548761762906235),(1335,1022439175701061830),(1336,69826370846779),(1337,663629),(1338,2271899778577775274351287710793772),(1339,2271899778577775274351287710793789),(1342,745540),(1343,1153061708313116865),(1344,8302016732800855900305),(1345,6510207008),(1346,999917328065020051),(1347,999489),(1348,122408425186410819356295234),(1349,7969808679346279424133),(1350,1130537659036631188),(1351,999917328869679127),(1352,99512782463044),(1353,2150098843603384418180325745795078),(1354,7969961813278951940243),(1355,884827),(1356,794641),(1357,70126220951332925597876358),(1358,9445881521098660233422),(1359,69826572509246),(1360,69823657410009289765077124),(1361,468427692862636064),(1363,141302278127737),(1365,463906499438460975),(1367,109408386940996),(1368,139647641436257),(1369,8818336396986193051784),(1370,745532),(1372,69826370871355),(1373,77077212210542447646179366),(1374,9408961004756541432034),(1376,119861130453143),(1379,69826572509278),(1380,279807394542320903619929587718),(1381,572019281996062768),(1382,8188207181),(1383,119859452272786),(1386,123709488251033),(1391,963875881494577216),(1392,8191327264458147291289),(1393,125355600846953),(1394,131404995559591),(1395,15301812329),(1396,5071206587893929989214439466221718),(1397,77682892848727232232439986),(1398,6198795139783477764230),(1399,118757524643975),(1400,62129319985231),(1401,9664471121),(1402,972865490711117959),(1404,73752887527039391577047172),(1405,11275280489),(1406,720660063085305865),(1407,9187550532977523703905),(1408,12147695717),(1409,6912983127),(1410,9187519006128649724039),(1411,4538408008819061309486),(1412,8486358058452854882472),(1413,68010268698602297154076817),(1414,572017630178107414),(1416,7010587004609248796804),(1417,1121527164602982497),(1419,1148555360644898999),(1420,7248289845),(1421,57181383442468),(1422,6913040420),(1424,9408965514402811355326),(1425,6778667028),(1427,6376087572),(1430,9224493560170953719986),(1431,508967237810921489),(1433,1040449),(1434,549493036112338997),(1437,8302034753247350751377),(1438,1031427680908943508),(1439,4362526773),(1440,1031423831812767891),(1441,972883632652992660),(1442,1153061708313141438),(1444,17593863929873),(1447,761192459732680849),(1448,571992890830938144),(1449,1121499673456427156),(1450,1121523865665151129),(1453,572019281995767863),(1458,1130525566757953671),(1459,35738289143833),(1460,4685981958661636661328),(1463,35738154827793),(1465,508967238012248081),(1466,15906472125),(1468,1121530463137759401),(1471,53330676531260),(1472,7969961801733610045576),(1473,83016819294246),(1476,1148524020133838998),(1478,1040432131183288470),(1480,7248240693),(1482,1031424932129833108),(1485,1031424932129874068),(1487,139654017433777),(1489,2576128490155799620174094440783916),(1490,604186074354943536044875022504),(1491,1040457421293019305),(1492,9445881507353758015650),(1496,67103426629303556386209934),(1497,15436030057),(1499,74961665921310322167300244),(1501,9408879915220948369577),(1504,3557179437),(1505,16040902799),(1508,35735805804564),(1513,1153058408234393753),(1514,1148554810553598177),(1515,1148554809747972277),(1517,14647012043646870560774),(1518,999917878961578119),(1520,69826371084375),(1523,126452360929359),(1524,1148554810553540823),(1525,262463237744553761983627837444),(1526,572019281996030039),(1527,8781695141205171814550),(1528,1220695),(1529,1071983720276615337),(1533,508967238012510256),(1534,136904567357609),(1538,999917878961954963),(1540,968389931113570457),(1543,4686022496006420889679),(1544,8560329705974398263431),(1546,119687567288493311217205314),(1554,968361891083747464),(1559,117661570228361),(1561,972865490711109768),(1562,1071984270166999175),(1569,1148548761964257470),(1575,2150170653798360943369593620054020),(1577,105007722962992),(1582,9187491977934352736390),(1590,134702926586022),(1593,999917878962077849),(1594,10134282327)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13621abcb27101d 0x5ea251c40d0946 0x7ca0bdcb65071a 0xf4440f41f387aa) (w 0x8ec26e43d387a6 0x5ee2df817a8477 0x148a13bc16704ed 0x33c42944dd9182)) (q (w 0x1e2c41581d48d0f 0x99c28c47f9831e 0xfa430b8c2e8a33 0x1fc42ee8781105a) (w 0x1e1c2dd85c504ca 0x24542ab47878366 0x230402a84768aaf 0xafc1f4807f045a))) (q (q (w 0xe94003821e80ff 0x11de27285231536 0xd9a403c10308c5 0xcc2405c4e50df6) (w 0x56435e480d8286 0x204e2da8a8c8d7b 0xd3240ac5b91345 0x10cc216841d083e)) (q (w 0x39c21389e6869b 0x2bc4b7481b88b6 0x52405d803a904f 0x11165728444905b) (w 0xb4c260812b10e9 0xcc27f412b891a 0x12fc14485a28067 0xb4e4f08b088513)))) (q (q (q (w 0x1b2c2e589250e89 0x2b2c3a8425d84ba 0x150c5f487470e8a 0x8f412e85d70a82) (w 0x129c00d81610d5e 0x11642e8843f0e76 0x1c743a6824d0e82 0x93605786668037)) (q (w 0x18843a885d102a1 0xb5c438401b8036 0x10fc320873a82a3 0x100c00d87430ba2) (w 0x6e00d87430e9a 0x29e05480a70b91 0x2a63bf8449174d 0x1a641d1856d152d))) (q (q (w 0x14fc0b9855684bb 0x1d4421a869109ca 0x10fe2f186c682e7 0x18c45f08ab91071) (w 0x34c1ce85750422 0x235421f874517e6 0x1cf43a481730e76 0x1d341ec853b0bc6)) (q (w 0x1c7400d874f0ea2 0x99c52b86f4873b 0x11fc18b82250b76 0x13945f980d30a7e) (w 0x252069c0ff0366 0x100c02d874302c2 0x18d45cf822f07e2 0xdcc1c082bf1142))))) (q (q (q (q (w 0xc5e3a6801b0e9e 0x1d0c23383e51291 0x2c8a1ecc01b0206 0xf6425383610176) (w 0x274c3578575062e 0x1d443a6839d0e82 0xc5e00d874f1256 0xd8629285c314b9)) (q (w 0xd841b984f50c69 0x24ac3a281b3094e 0x2aba1b0c01b0e9e 0xd843a183d90806) (w 0x34c3a288ef062e 0x24ac07f8a050e76 0x1d3c1ce87410e9a 0x34e38e81b30036))) (q (q (w 0xc5e24689ad0d01 0x15d45f986910e99 0x3cc15282e90c06 0x1b2c2f183170e82) (w 0x1d4438e81b301a6 0xc5c1a28742862f 0x1cea18bc0d30d96 0x24540b98745087e)) (q (w 0x1c740d982a50e9a 0x3ac3a883170e82 0x1612069c0d30d96 0x34a0b9c53f0316) (w 0x65a18bc1b31032 0x92c1028073005e 0x62c0b981d50f1a 0x2e9c29f80551062)))) (q (q (q (w 0x23bc1cd40738366 0x101c00d874f141e 0x1bac18b80730e9a 0x16c03686af01a6) (w 0x92c4f686ae82e7 0x6cc0e9874d0466 0x34c18b80730e8a 0xd1600d874f0dd6)) (q (w 0xd1402481731269 0x157c0b74173862e 0x4040f8416f8e82 0x71e067816f038e) (w 0x99c37a810102dd 0x1d340e3873b1776 0x6cc0b9817f0312 0x1cc5078745019e))) (q (q (w 0x1d3c37580d3062e 0xae430f416f8036 0x9940fa897f0b1a 0xc6432d85c10b8a) (w 0x6cc06986eb02de 0x16b427740d3862e 0x444591806109e2 0x7d446888b080c3)) (q (w 0x115c28d861e82df 0x34e069871c82e7 0x21a0c4c3f30985 0x1d3c069874d1212) (w 0x85426241c78036 0xef42f941f185ae 0x17042224215897e 0x19dc5c4845715c2)))))) (q (q (q (q (q (w 0xae618480f31812 0x71c39d815f0d45 0x13c23281be82bf 0x302415289eb08ae) (w 0xc5e07f8307027e 0xc5c36584670199 0x1cec25d80d30036 0x1d32066c0ff038e)) (q (w 0x121418bc4bf0806 0x1d1a066c15f019a 0x3343a080d3106a 0xe3a066c01b0e9e) (w 0x3cc0778123136a 0x1d0c0e384b110aa 0x34c4848675019a 0x1aba077c01b0e9e))) (q (q (w 0x50c0b589fd1692 0x71c39d80cd0e86 0xf0a0afc0ef0d96 0x28c42c08a49083a) (w 0x1d8439e89fd085a 0x1d441848c4282d7 0x71c39d857511f2 0xc6606980cd0e86)) (q (w 0x1d1c484816b0e99 0x3bc00d874f01a6 0xb1443a875082d7 0x57c1a3833f0c4a) (w 0x5ac1bb85a30466 0x71c39d80cd0e86 0x1d3418c874701de 0x6c3a780d31212)))) (q (q (q (w 0xc244148750819b 0x71c39d80cd05d2 0x2a3c28640cd8632 0x16c420c85ad052a) (w 0x3be0a781f081a7 0x1d3c21a892b0ce9 0xc5c3a1415f8036 0x71e23986ca82d7)) (q (w 0xfec26283d11059 0x1d0c3a486cb038e 0x83c4eb41c782d6 0x6c495874e83e3) (w 0xc5e48e8742841f 0xc6618b871b0e85 0xd16076830f096d 0xb140a681af0d5d))) (q (q (w 0x3b408d80ad08f2 0x1d0c0af87410036 0x71c18b81430632 0x2a120d7c6eb0e3a) (w 0xe641d886f506e6 0x1940d7805b00de 0x121438e820f0632 0x12f40af8741038e)) (q (w 0x1963a1816b062e 0x116c0afc7a90e81 0x5ae032801b0e9e 0x1972030c14700c1) (w 0x71e1a681af81aa 0x57e00d815f0e9d 0x132a18bc0030d95 0x24ac0434319875e))))) (q (q (q (q (w 0xd44043873a86c3 0x57c3a6801b0e9e 0x21f21a8c0650ea2 0x11e439d82c50c4a) (w 0x1d3400d874f010e 0xd4422d875113fa 0x1d3c495815f00ca 0x58c39d40878036)) (q (w 0x1d3c043836100ca 0x12ca043c74d0036 0xd462cf85a303f2 0x1d3438e893f046d) (w 0x21a11bc0870aea 0x2ec593436191ba 0x148c1e7880f06ef 0x1d14272871d0a7e))) (q (q (w 0x19d40cf86cb06c2 0x12ec39e87490f52 0x1942f18acd0bf6 0x21c3a6820f103e) (w 0x8de00d874f046e 0x8fc08680890215 0x197c333866b015e 0x143c2b3828f034a)) (q (w 0x203c0f98c0f0392 0x19d40cf86cb06ee 0xbd417b881f0f52 0x23e44848829159a) (w 0x1cf43a482370e8e 0x19425d80cd0e72 0x178c00d874f0e9a 0x2260438b33010e)))) (q (q (q (w 0x198a11bc16b1701 0x289436281070556 0x5ac0ae8b80820f 0xe6402d81070d96) (w 0x2ad42b38595015a 0x1d244078a97164e 0x15fc03284bb0e7a 0x1d3406687390afa)) (q (w 0x21c31884350fba 0x41e0af808906e6 0x13cc43a812d0859 0x15fc39e850b083a) (w 0x22d43a680870afa 0x41c2ff82f5010e 0x24ac04380cd0e72 0xc5a083c01b0e9e))) (q (q (w 0x207c03286eb06ee 0x6c043820f0cea 0x16e4019412d820e 0x5ac56a82370d2a) (w 0xbc439d81630dd6 0xd74607855d090a 0xdcc1e9839900b6 0x203c49b88ef09ca)) (q (w 0x19425d87a9025a 0x19d440f873d0e92 0x1ce42f18acd1052 0x1d343a78087019a) (w 0x22400d820f020e 0xcc22986ca8067 0xe642b3865f0cd6 0x203c1e98c0f0392))))))) (q (q (q (q (q (q (w 0xbdc40f87a9025a 0x20a456682f105ea 0x1cf43a485e3020e 0x19425d80cd0e72) (w 0x1d3400d874f010e 0xce107808906e6 0x7fc06080b317d5 0x1d2443a88b51462)) (q (w 0x68c0d288810e7a 0x2241b985090a1e 0xcc484874711f2 0x33439c801b0e9e) (w 0xfac4a6401b810e 0x2edc06386a08067 0x11845458aef100a 0x5240a686d30d6a))) (q (q (w 0x1e4c2e884c10286 0x10441f1808080cb 0x19c04a808d078a 0x31c5a9408180f6) (w 0x15f41a6408784c6 0xd32044c0390f32 0x1e6404486010392 0x3243508039015a)) (q (w 0x1e7411985e3018e 0x224162890a819b 0x3342f181690bee 0x31c06486a1015a) (w 0x1e540da87f88113 0x14bc29a87270f2e 0x1a8404486fd0a4e 0x2263ce80c70192)))) (q (q (q (w 0x6a066c2090035 0x2ec23c41078f16 0x57e2f6861a825b 0xf6c41c837b14e9) (w 0x24520b5c7dd0c06 0x6cc14f8b8d00e6 0x38e07180a080e7 0x1fba107c4af0631)) (q (w 0x9543fe82950432 0xeec06a8c4e8433 0x44420f841d0046 0x24a4260810b098a) (w 0x8e0a480bb085a 0x28211bca8306d5 0x13ba07cc10101f2 0x2fc47541018ca6))) (q (q (w 0xaae3d487a0851f 0x6a18bc7a90f2d 0x2e4441c43619452 0x4d40fe827886d7) (w 0x8542a7427985b6 0xb7c166812b116a 0x1f8a095c5e310ea 0x43c941938326)) (q (w 0xb6e3118592842b 0xdbc27c81991749 0x23041d287b50ae6 0x147c28e81e30372) (w 0x6a0dcc4e51456 0x1bec1b383778fd2 0x1c7c29e84e50b96 0xd9e29e8366871f))))) (q (q (q (q (w 0x2c141eb862d0e09 0x18b21cec3210976 0x39438282a10c1e 0x14f42728aff0976) (w 0xe74050846304ce 0x3964db83210976 0x2e921cec7bf0769 0x45422b43b18ae6)) (q (w 0xe942c980190c26 0x109c2a285c9043e 0x29407c80a104ce 0x139457f85cb01ca) (w 0x245c36440198a7a 0x181c0c889b708ba 0x5400d801906da 0x148c214816e814b))) (q (q (w 0xdb446f856f0b96 0xe944608521036e 0x114272853d000e 0x6400480a50752) (w 0x13e42ae8b18814b 0x172c05287b514c6 0x14f427280150036 0x6600c80070012)) (q (w 0x2e9c1ce80a90c2d 0x13942e581b317fa 0x2b9430b40a58a7a 0x6600c838e8153) (w 0x641c780a50e41 0x14f43c380728033 0x2b044294073808a 0x79c26d85c9144e)))) (q (q (q (w 0xb6c1d283af0762 0x1cc311801513c2 0x14f438284e515fe 0x1c26e40e58b96) (w 0x1ed4105819b074a 0x13942e588df0c0e 0xa640a040f98a7a 0xfb41f785210536)) (q (w 0x78c16d82bf075e 0x542e5836d0762 0x188c29e84e515fe 0x99413380730e0a) (w 0xe943558592822b 0x3e408a821f0ed2 0x11425d801508c6 0x2bfc0398623136e))) (q (q (w 0x172c29e870509ca 0xfb4207411581ca 0x45405485210a46 0x1c14311807301ca) (w 0x139457f8019136e 0x1ca200cc38f0a7a 0x1ce00c89b708b2 0xa6438284d7027d)) (q (w 0x17c42e480a98536 0xec400481e70852 0xebc1f583e706de 0x172c62e80f9074a) (w 0x147c0dd851d002a 0x26dc39484e50a7a 0x4561f48c5c81cb 0x136c21480a91659)))))) (q (q (q (q (q (w 0xec410f81e70012 0xe941d783ed07de 0x172c2908523036e 0x2600a853d09ca) (w 0x78c5d283c70761 0x172c07c8009057e 0x1ca400a853d09ca 0x57a004c9b701ca)) (q (w 0x2f5439440a98942 0x1cc29e85cb0012 0xe3c052838f0032 0x112430785de8013) (w 0x2e341f487bf09a2 0x16ec63687810a3e 0x660d985410b6e 0x17143c084490739))) (q (q (w 0x1cfc307829f00e7 0x15042ec85dd0366 0xa7c03982a4814b 0x1ce2a085dd0366) (w 0x13441f681b310c1 0x294039822d057e 0x22ac3b740e58032 0x3e63b987770ed6)) (q (w 0xbf414082010621 0xafc3c085c5008a 0x6403980a5045a 0x314c03941418a82) (w 0x57e00d80190466 0x11424e814101f2 0x2400c85d90366 0x11ba072c0e50a82)))) (q (q (q (w 0x39401681db0092 0x17145c681b3008a 0x1cc11682bf0f02 0x1262a08019014a) (w 0x1dbc358853712ed 0x1b4496815f0eee 0xc443a5805b0056 0x11424e80f5128a)) (q (w 0x1cc1b985d90366 0x79200cc5410032 0x6cc0228019005a 0x2fbc3f880550a82) (w 0x240d98049109a 0x188c21c40198a82 0x24295875a805b 0x6600c80498ec6))) (q (q (w 0x1b601685b50279 0x1b22039c2d50cd1 0x249439540a588be 0x50618289ba81cb) (w 0x1214246813d0fa9 0x5be00c873282bf 0x1b5a0dbc52b0e55 0x50410441bb8a56)) (q (w 0x21c20a0c25f0d66 0x24395816f05ba 0x54439541db8032 0x2be41838b1083cb) (w 0x1140f287210282 0x76c00d825f0b9a 0x5bc02480190012 0x14dc40587ba8013))))) (q (q (q (q (w 0x1f3c2e686f30faa 0x1b8a00cc7a10a82 0x81a024c45f0756 0x249a0a0c41b0e0a) (w 0x5be16889210eea 0x56c1d2807f0a45 0x139413486fb043e 0x1dec3ea852b0f76)) (q (w 0x118c0a085d302de 0x2400c801b0092 0x2de200cc5410f42 0x1f5429b87bb0b96) (w 0x643d087cf0d2e 0x25a400440198e6e 0x5062e68b788093 0x173400c84750e6d))) (q (q (w 0x1cda00cc0490036 0x5be024801b0132 0x1b8c0b789250f75 0x121403640198032) (w 0x2042036c403097e 0x93c4158085056a 0x1f7c067837507ba 0x1b7c0af80dd036a)) (q (w 0x2bfc2cb858b00da 0x16d42db85cb0fa2 0x1504022802d0c46 0x21644c87b680db) (w 0x57e38280dd8836 0x6a0b7c0e3023d 0xd9a0edc14106aa 0x174c2a084e50df6)))) (q (q (q (w 0xd5400d808503cb 0x10d420d815f03b6 0x57e25a8694810b 0x76e2018575099d) (w 0x1bec03f868d043d 0x15042e584e51626 0x8b6226836a8403 0x1b4132c3370031)) (q (w 0xa6600486d304d3 0x1e52134c2690011 0x56c100829b8a56 0x76c3ca42018976) (w 0xb42db85cb157a 0xa642a082690402 0xb4036879c805b 0x6419b879c80db))) (q (q (w 0xb6004802d00da 0x1b63698b550f25 0x76e2a08b550f55 0x1b7a002c0050fd9) (w 0x22e400241db83b6 0x150436a86270f9a 0x76c49f87ec800b 0x5d20edc5410032)) (q (w 0x1f841d2852300fe 0x172c27286fb043e 0x1b40028b5503b6 0x6a002c541005a) (w 0x145eb807f916e 0x1504016806d0836 0x150446786de800b 0x1eac3ce841b00fe)))))))) (q (q (q (q (q (q (q (w 0x1c1445587a2805b 0x1e9c45541758f4e 0x8064b4801a83b7 0x76c3d189b703ca) (w 0xb43c981750012 0x1e24061801a82eb 0x30e00d82d10012 0x1b6c36988ab0dad)) (q (w 0x50445c88cf03ca 0x5d401685410186 0x117c4db80f8805b 0x140ba802d0d9e) (w 0x504024801a805b 0xbbc0a7832c8093 0x166c25f848b160e 0x17dc2fc86970b3a))) (q (q (w 0x2452580851486 0x1312061c2d7005a 0x200c09d80f98286 0x183430481e5014e) (w 0x2c4c38286fb0c1e 0x14ac3b785cb09ca 0xcdc00c80850806 0x1504004828b0186)) (q (w 0xb60168049000a 0x2400d8255054d 0x7940a88794810b 0x2142a088b90f3a) (w 0x124002802d0ed6 0x12629b808e805b 0x1b3a042c0430e25 0xb436980050186)))) (q (q (q (w 0xb60dd86de800b 0x142a083950132 0xa42002c0090402 0x21612a8293010a) (w 0x23e3b7852b0eed 0x1ca2053c0f10141 0x1b2402280050006 0x1439440c3800a)) (q (w 0x6c4b0872682eb 0x30c31385db0b9a 0x5d4052800502ea 0x1436440a5800a) (w 0x6417887208187 0x7ac40441db8012 0x162c25441eb88be 0x5740f585888403))) (q (q (w 0x18840548201095a 0x29144be40a985d2 0x2a439442018f22 0x30c052800503b6) (w 0x2a8406487548153 0x1439941db8b8e 0x29e0538aa084d3 0x178c134890f0e55)) (q (w 0x5d422f89b7000a 0x10c54942998186 0xa4c1388273046a 0x292c1948823113e) (w 0x19fc2f382d104aa 0x6c44a872f0e56 0x2422f8621143e 0x2a413482990032))))) (q (q (q (q (w 0x1c840618175000a 0x2a82052c005014a 0x1c82053c0a701ce 0x6dc39940a9800a) (w 0x1422e89b70187 0x5d4002872682eb 0x1fd44c987e482eb 0xd040a68a22836f)) (q (w 0x173410489b9061a 0x188c0db86b917ae 0x56c31180a510fa 0x2419b80190a56) (w 0x9a40228175014a 0x14ac13441b78152 0x6de0db837684e3 0x6dc382862304c9))) (q (q (w 0x2a4052800902ea 0x87a054c0050d92 0x5d629e84e50b96 0x18b42c682f915d5) (w 0x140cd87050852 0x2a419087850976 0x29458984e50b96 0x184c100419b8752)) (q (w 0x10a459685f10c2a 0x66c0f3819504d6 0x29458980090516 0x181a0cdc3a9001e) (w 0x5d40cd81b78c16 0x14004828b02da 0x2c4c29e84e50b96 0x14f45898863014a)))) (q (q (q (w 0x14004828b09ca 0x5b6002872b014a 0x5645778a8b02dd 0x5b6138816c82df) (w 0x57c242882f0031 0x241908785014e 0x57e0b6845d0152 0x5d6052814f0151)) (q (w 0x18b440084b503b5 0x142e68bd3136e 0xc843c280a50976 0x5b4076845d0152) (w 0x187c4a886a8814b 0x17744da851102b2 0x6c05482d1000a 0x115440085b90b7e))) (q (q (w 0x5b4076845d096a 0x5b45a8801882db 0x6c13482d102be 0x5d40548009014a) (w 0x1c82002c0050d92 0x4c00640a585ae 0x4e0a080c2801b 0x1152006c0170019)) (q (w 0x7b451540178956 0xea4596869d0be2 0x1394050821f04c6 0x2414585cd08ee) (w 0x6c4db80128153 0x5e53780168027 0x30e29e84e5036d 0xfa402884d1027d)))))) (q (q (q (q (q (w 0x11dc0dc811500aa 0x2f5426b84c903ca 0x2414584630e0a 0x6c2e680050206) (w 0x1ca2028c53d0026 0x6c02884590132 0x11644a740518026 0x2660288013000a)) (q (w 0x26400988070009 0x26bc16289c4822b 0x14dc1b1864b0792 0x6c43c879d0283) (w 0x9641bd866882bf 0x19c41d184e30b66 0x13b424888f511aa 0x642f182f1105e))) (q (q (w 0x140c2a08bd50f6e 0x1ecc00d85cd1496 0x1e54395841b0012 0x14408a815f0ede) (w 0x2dd413f40198132 0x6642ac80c309f2 0x11dc22083870152 0x1c9c491800480a3)) (q (w 0x45431389810872 0x6600d85cd0032 0x24145805108c5 0x4c2e680050206) (w 0x2f5c27280190976 0x14072801b0a7a 0xd8c494800480a3 0x6421c81e5123e)))) (q (q (q (w 0x1400d85cd0026 0x64489805180a2 0x269446c4099800a 0x22e40f280128153) (w 0x1eda009c5410036 0x4c08188c90152 0x6600c8099000a 0x4c00c89250edd)) (q (w 0x4e02880050132 0x8da00cc57d0a15 0x255400440518292 0x1ca2002c0050026) (w 0x172c2a340098292 0x4e00285df0bb6 0x4a04cca1f0035 0x287c03f40a988be))) (q (q (w 0xb4a03fc41b08be 0x12b458b861d0b82 0x30e00286210636 0x26fa072c205032d) (w 0x4563998485095a 0x189c054c0a9130d 0x189c22c801282bf 0x168a009c15f0e4e)) (q (w 0x2404394415f842e 0x117436487330026 0x4c3948bed0e4e 0x5b639980050e5a) (w 0x54a0bac48514fd 0xc3c31183dd02b6 0x5d4242813d130e 0x1b9c0b687370c46))))) (q (q (q (q (w 0x14396841b0fb2 0x6541718280827b 0x89407c834682a7 0x2c842e0815311a2) (w 0xc3c2e686230c3a 0x188c45c8547096a 0x1cdc09e87270806 0x1ccc373800502da)) (q (w 0x4f61bb80130e52 0xd2a004c0130011 0x5bc5778a8b018e 0x1ca4399814d0d5a) (w 0xddc0a1813d0026 0x1ca2004c0090d92 0x2600480131222 0x2439a857b0001))) (q (q (w 0x4f60768b428027 0x2f741a280a70719 0x10c40ad89b508aa 0x1b2437380ed096a) (w 0x1c9c39787230046 0x1182009c7370026 0x54e00484bb096a 0x5b625d800908c1)) (q (w 0x91c11985ef0511 0x1ab403e82090d4a 0x4fc39984031532 0x1b240ad80ed15f6) (w 0xc3c3f480230036 0x1cd4373872f0e46 0x4c0b681530012 0x234c08540138e6e)))) (q (q (q (w 0x6c3ed80cf0d92 0x288c15c86c90172 0x12d415c407d8612 0x1c7c03e81490d92) (w 0x2e6453837680fb 0x1b220a9ca170035 0x1c9c491871f0172 0x4e39b801300fa)) (q (w 0x1f60d181a50499 0x189419084231429 0x1cd43d487270dce 0x1cdc00987290012) (w 0x17dc53b88b48027 0x1cb400287348173 0x5be052887482db 0x2bb20bac621143d))) (q (q (w 0x47c0928af501ce 0x2574390419782ca 0x68e399819b8012 0x5ba0dbc2d112a5) (w 0x1f6c00d41b98012 0xebc257847083b7 0x806131801a83cb 0x282a104c8750e6d)) (q (w 0x15fc0af42258b6a 0x8de29f843682bf 0x354068801d0c79 0x272c08581110266) (w 0xac40f0401d828e 0x7447f832b046a 0xb5c0a3813110ee 0x3460c3801a803b))))))) (q (q (q (q (q (q (w 0x6a098c26d04d5 0xa1400d41338502 0x786141801a830f 0x6a123c2e10035) (w 0xa1c00d424d85c6 0x98e13f801a84b3 0x6a063c0c70035 0x173400d40c98192)) (q (w 0x9a62e7801a84cb 0x6a0c6c18d0035 0x9b4173425f84be 0x986130801a84d7) (w 0x6a0c7c18f0035 0x66400d4195832a 0x9c613d801a8333 0x6a139c8670035))) (q (q (w 0x233c00d427b9172 0xa064fb801a84ff 0x6a141ca090035 0x214400d428593c6) (w 0xa664e6801a850f 0x6a153c9d50035 0x8c400d42b19682 0xad659e801a8463)) (q (w 0x6a055c0ab0035 0x2e6c00d42b997a6 0xb6e5ca801a857f 0x6a16ec4170035) (w 0x2a2c00d42e1952a 0xb9e580801a85c7 0x6a17cc8830035 0x1e6c00d429d853a)))) (q (q (q (w 0x1061368040860b 0x6a146c28d0035 0x121c00d43098c86 0x77e0ef801a861b) (w 0x6a196c9990035 0x1c3400d43378a96 0xd2e499801a8683 0x6a1aaca390035)) (q (w 0xbfc00d43679302 0x9b6136854c85ff 0x6a15bc2b70035 0x5400d436b8a2a) (w 0xdb63e4801a802b 0x6a1bbc7f90035 0x205400d438f9026 0xe763f1801a872b))) (q (q (w 0x6a044c0890035 0xecc00d406580ca 0x64e0c9801a8753 0x6a043c0870035) (w 0x2a4400d40498092 0x5060a0801a8757 0x6a0bac1750035 0xb1c5b3401b846e)) (q (w 0x51c178885b146a 0x10bc2d8892e846f 0x9a40bf887a8763 0xaaa1d9c4f709f6) (w 0x2ec0e343b590ea 0xef64fa830c838f 0xef41e1c93f0f29 0xb141da43bd8f3a))))) (q (q (q (q (w 0x2240a08795056a 0x1bf40ef82ab0f3a 0x2263ab896902c6 0x9a40c7829909fd) (w 0xb143ca855d06ba 0x4b449f88b50866 0xed61ed880e856b 0xf162f186030fba)) (q (w 0xaac05d82b50f39 0x22436987e903be 0xe62044c1630dfa 0x1c9a15ac3d303e6) (w 0x303c11640898112 0xaaa116c5e3152e 0x58c37e81df077a 0x2263f480890e4e))) (q (q (w 0x2a5c15482171425 0x20a409a8c0f0b42 0x17220efc5e3159a 0x1ca10bc5ef04c2) (w 0x12d463940738592 0x2de14580b68557 0x2dc39087e90611 0xef60b382e2816f)) (q (w 0x125211dc4a50475 0x269a1e4c66f0d0a 0xee414043cf87c2 0xf5e51f879c8503) (w 0xf6613b87070d69 0x19621eec53111ed 0xb442af83d9015a 0x1e54393879d08be)))) (q (q (q (w 0x2cbc35a43d98f3e 0x1e5c2bb845f04ee 0x27ec3d0879d000a 0x161c1d4427784ca) (w 0x1c9c3ca845f04ee 0xf5a13bc79f07b2 0x143cb84e106c6 0x40c25d806d0a4e)) (q (w 0x1e7c3ca82770ed6 0x1b45fe872680db 0xa6a036c79f08be 0x25743ce42778f9a) (w 0x1b41ebc7930ed6 0x112a0e2c1c507b3 0xcd408d82a104ce 0xf643ce8277067a))) (q (q (w 0x71607581c50f3e 0x127c3ca82491475 0x44c2ea893f127a 0x9dc31187a10232) (w 0x1e7c3ce86fd038a 0x2da43ca411387b2 0x188c3d0811317fa 0x1e74201853104ee)) (q (w 0x1b43c980050f2e 0x2a7a089c3d90f3e 0x1594244848f1746 0x14c451e8ac70ace) (w 0x188c3ce87a10806 0x1e4c3be87990f9a 0x44c3ab83d900da 0x1b63cf80050f2e)))))) (q (q (q (q (q (w 0x1b43ca852b0f39 0xbe41dc406d8e4e 0xb443ba89208227 0xb1446580cc8233) (w 0x87444f41c58dfa 0x2a6435a421b8436 0xcfc312824f0f26 0x1e8418781c50686)) (q (w 0x11e419b81fa838b 0x9ac2308a9905ce 0xcfc31282c50f26 0x78c0f68243068e) (w 0xc3c03685d1038a 0x7820e2c7270f42 0x8f43ce41ed8402 0x1ec42e871883f7))) (q (q (w 0xba435a87930742 0xca40a1814b029e 0x228a10ec3210662 0x10340f88225153a) (w 0x20408484d5098e 0x5645778095011a 0x74c1d386b5009e 0x87411981fb0dfe)) (q (w 0x3241d488050816 0x112c0c782d70642 0x2e0c5a7408d85ba 0x7ec0e986b50342) (w 0x1d5c16e844b0466 0x2340c3825305b6 0x74a04ac18f04d2 0x1ad20f8c7f3111e)))) (q (q (q (w 0x1bf406781f116de 0x1d5c16e844b05ae 0x61c130825305b6 0x2540c78269011a) (w 0x7c4406811a83e3 0x112c16b808d012a 0x156a046c72705ba 0x17445db83a900ce)) (q (w 0x1dac0b2806d0112 0x11841714095811a 0x1b404485d1100a 0x2343b5809502ca) (w 0x10042f180b8812b 0x123c24484c50812 0x1df43cc8065029a 0x224274879300da))) (q (q (w 0x71404a86b500da 0xa82032c08d0ed6 0x1bf412f82ff0226 0x19204ac08d0ed6) (w 0x1dac04a875702b6 0x15451b4065811a 0x2365ba826280ab 0x2cea04ac48d0255)) (q (w 0x120a05cc6ad07e2 0x179426280ef07a2 0x16fc56a41138bee 0x7c656387328257) (w 0x7c400984830e41 0x876052831283f7 0x59c0f284a30b11 0x116c0b38b0b08b6))))) (q (q (q (q (w 0x1c842f486ad043a 0x2ad441c4225894a 0x8961128732847b 0x7c439b80130a06) (w 0x1cd20f8c1fb0e52 0x1c9a03fc7a900fe 0x8720f8c1f11606 0x8762fd81fb8026)) (q (w 0x6212bc2570479 0x8b412b85eb1442 0x1d8413c857f0afa 0x44200cc0bf103e) (w 0x6400a42578d8a 0x1cb436487230e5e 0x207c2be81c68033 0xb6409a41c78e5e))) (q (q (w 0x640e3871e84d7 0x15ec364821d0e6e 0x7c439680050e66 0xd437380028033) (w 0x15ec00c80050e6a 0x14399888b0e52 0x20a200cc1f10e5a 0x248201ac73711e6)) (q (w 0x167c193855d1166 0x15ec2018bfb098a 0x139408c82690e66 0x520e3c575000a) (w 0x1cda0f8c7210232 0x9de45a85f314da 0xd74399857b11d1 0x9a413b855d09ee)))) (q (q (q (w 0x7c451582270232 0x71c28e851f06e6 0x139400c84850e42 0x2e0c09f41c7800a) (w 0xfec36181430b62 0x8a438f89751072 0x1cbc10888330616 0x178c2fb81ff0e46)) (q (w 0x7c60d08013116a 0x28aa113c7e90029 0x89c272851f03e2 0xd7c097843283e3) (w 0x15d44148ba307f6 0x7fc113871f03e2 0x122424788b50bee 0x1cbc0e380130bc6))) (q (q (w 0x4be00c84850e46 0xed20e3c4030841 0x1cbc31881df152e 0x157421a80190e46) (w 0x7c600287330af6 0x1cdc10e812b03dd 0x1ca400c848503e2 0x15fc116412b837a)) (q (w 0x167a0f7c63103be 0x24c41e441f187ea 0x5454b876103de 0x1cbc399857b0256) (w 0x1421a80190e46 0xdcc28f8c35025e 0x4ae2ae84e50a3a 0xe5c203805b0121))))))))) (q (q (q (q (q (q (q (q (w 0x8a4399857b0726 0x30d400281bd0442 0x24628e83730a3e 0x116c36480bf0761) (w 0x15440488015180a 0xc40bf803714c6 0x4ac27b84f906ba 0x4bc3948019090a)) (q (w 0x9a201bc4e5186a 0xde01b80918fd2 0x298a095c38108ed 0x4fc27b84f901ee) (w 0x77c1c3822f0aba 0x1ccc2bd84770b26 0xba427287230e5e 0x4ac00285751052))) (q (q (w 0x17ec01a84230bf6 0x4bc3948019090a 0x5404880370aea 0xd743fd412b8fd2) (w 0x6640b384fd09b2 0x5c05386ad06e6 0x1ccc2bd845b16e6 0x1cdc009821d0e42)) (q (w 0x2443f480150256 0x4bc39480370aea 0x139400c84850dce 0x1f9c26c4017800a) (w 0x116c0b380a71306 0x6424286e7043a 0x19c0788730806f 0x109c4e3868b0d92)))) (q (q (q (w 0xadc1b581f5042e 0x1cdc37384110782 0x1ca420180130e42 0x1a2a033c55d0e66) (w 0x85c2138443013e 0x157427f819503ea 0xdc39484030b3e 0x1c842ba8b730d5a)) (q (w 0x1cdc2c687330026 0x139429385110a26 0x6424286e7014e 0x1bc4084409f802e) (w 0x8cc201809f06ba 0x1ab401b872917f6 0x1444009872116e6 0x5c29387330e6e))) (q (q (w 0xc404b409f8aea 0x27c0cc806b09fe 0x2fec033855d0466 0xdc39484030b3e) (w 0x1c842ba8b730d5a 0x16342c587330026 0x149c28885130e6e 0x23c2018c4e5002e)) (q (w 0x119c0aa845511a6 0x19e39487210d92 0x100c03380f90061 0x2dcc35680370e52) (w 0x6424285750a22 0x1400b85270e66 0xc600987210e6e 0x4c390814f1221))))) (q (q (q (q (w 0x3240358b80806f 0xdc394845b014e 0x6424286e702b2 0x12ec3768156806f) (w 0xadc2094067800a 0x57405384d90702 0x19c394845b033e 0x254420385a50aba)) (q (w 0xc40fd80370d5a 0x139400c84850dce 0x1cdc00b85270e66 0x1c8459f80130e42) (w 0x9a2018c71f0026 0x1c8438f8031167e 0x10ca018c2270026 0x234c2f9803792b6))) (q (q (w 0x1262033c2690332 0x1c4417b82f5035e 0x19c3fe8947017e 0x3f4364868b0bc6) (w 0x140c39780ed01ee 0x89c38f803109ca 0x20f411b4097819e 0x94c0f0409f828e)) (q (w 0x107459385b3015a 0xb2403988390cf6 0x9a41bd83db058a 0x178c01a817911aa) (w 0x1c8447988e70ec2 0x6427487230e5e 0xc42fd87330a06 0x78201ac2270e3e)))) (q (q (q (w 0x9ac162842d015a 0xdec39182530b62 0x20a41ed87330bc6 0x29e13480190062) (w 0x195c1a980a30cdd 0xa4414980430352 0x10c12a80a68087 0x178c414837b07b6)) (q (w 0x13a4391872f0ec2 0xc439985030032 0x212021c2270e3e 0xd9449b4085817e) (w 0x67441b889b0a02 0x2fc0d740a38e22 0x107c56a80a30d92 0x198c33c8b350832))) (q (q (w 0x1c8c39781df0e22 0x17411f40a38e3e 0x115c2858373075a 0x1762b38419083a) (w 0x2b3c0cc839d00cd 0xb04213842506b2 0xe402e85b304a6 0x4ec2fd84e50dce)) (q (w 0x28c1348097090a 0xba42fe83210846 0x19e432f866b006a 0x1c8c0ef85670cc6) (w 0x1ccc00c85ff0a4e 0xbd417b872f002e 0xc4113871f0086 0x2e8a01ac50309d2)))))) (q (q (q (q (q (w 0x16ca02ec93714fa 0xd9431b841f04b6 0x198c33c803500ba 0x1cbc3b081df0ace) (w 0x1ccc28184e90e46 0x17f42ff80170a4e 0x10c17a82f70032 0x5e01882270e3e)) (q (w 0x123c01ac50b038d 0xbd400b87290912 0x1c7c02185ff05ee 0x1cd43998031044e) (w 0x5e00c8723000a 0x15dc39180350e69 0x1224247819b0e5a 0x167c0fc865e8063))) (q (q (w 0x125c1fe86850b46 0x116c2b14035901e 0x1c8c39780348087 0xd62bb8531086a) (w 0x101c356804311a5 0x64593848507e2 0x1c84211833e8087 0x7e411e82c50646)) (q (w 0x10c2d1859f0466 0xe7c236860305d2 0x14c4391872f006a 0x6401887290aee) (w 0xeca01ac0170e5a 0x16bc26f859f0aba 0x24dc52c83f506ba 0x14c400c8549006a)))) (q (q (q (w 0xd600b872d0aee 0x11644c183910719 0xba40b888f280bb 0xf542bb85fb0106) (w 0x11643968531090a 0x2a02033c0090e42 0x58423484d90946 0x1ca421a8485092e)) (q (w 0x1ab40fc865f0d0a 0x1cbc5b985a30b3e 0x24390872908b2 0x1c840338b730172) (w 0x1ca401a800908b2 0x14c400c84850062 0xc600b872d0aee 0xaa4157896506c1))) (q (q (w 0x220453887210e3e 0xd639685771572 0x19e0af82130971 0x1cb42bb85310806) (w 0x19e2bb8066812f 0xf441fe8043101d 0x10d4391872f00ce 0x25c394872d0a62)) (q (w 0x6400b80350062 0xe6c1be8bda8063 0x10ac5398631083e 0x22d41df856d0866) (w 0xf6c55c40358a66 0x1cca021ca750d26 0x29455a40318062 0x4c391872f1112))))) (q (q (q (q (w 0x25c1cf80ee812f 0x1c8421a80190e46 0x28c204bc0310026 0x14241cc80ed15fa) (w 0x13140a181550d92 0xfcc0d187350a66 0x6404b83db07aa 0x4c39080170e5a)) (q (w 0x89439440198062 0xc439b80130032 0x1ea43934017802e 0x18cc38f4019802e) (w 0xde403f86c90186 0x1cb4393841b0c42 0x1cd40d18729000a 0x1cda00bc0170032))) (q (q (w 0x1cd4004801702de 0x8ec39340178032 0x7ac18c807f0b12 0x117c0dc87370c42) (w 0xebc02e4019800a 0x2ccc00e4031800a 0x1c84391872f0e66 0x6436488d30012)) (q (w 0x1cb408a87268033 0x5ea02ec4a7000a 0x2a74104407f800a 0xb5c24083a500fe) (w 0xc400280090e42 0x1c9a004c4cd09a6 0x6426980090152 0xb92004c01700ba)))) (q (q (q (w 0x1b1436440198e1e 0xf4c331839915aa 0x1c7c5d182f703e6 0x15ec00c872d002a) (w 0x10741af816b0e66 0x10cc20c85ad083e 0x17dc16f82cd085a 0xacc39080130bc6)) (q (w 0x13a4391872f11da 0x1cd43f487a90e4e 0x66403a40138012 0x5a40cb812515ea) (w 0x1fa416280a504c6 0x4c469845b015a 0x2439a87a90e4e 0x13fc0cc83588033))) (q (q (w 0xd742e1811d0aba 0x2484400815d0bf2 0x21d439b84a51036 0x2b4469845b0032) (w 0x1b9c3f482690026 0x2439a87a90e4e 0x4e019813e8013 0x61420e835f07bd)) (q (w 0xa3c21684330052 0x8d40e44019817e 0x1a641f9856d097e 0x193c32a863b0cca) (w 0x1b0c58c8527030a 0x17942f3811901ae 0xb4427485f70b52 0x2f02014c1b7018a))))))) (q (q (q (q (q (q (w 0xb442fb80290b56 0x2423e80168053 0xcbc51a82c68013 0x10cc1dd803a802f) (w 0xee45282588063 0x1cac571852902d9 0x9a02ec7330012 0x17447b402782fe)) (q (w 0x1cb4004872b0e66 0x1fa4173405d800a 0x18605d806080eb 0x1cd400480750e55) (w 0x176121800980ba 0x27a03fc18d04c5 0xbc40a38505144a 0x27e17885bc812f))) (q (q (w 0x22051c1590101 0xd2c00440a5969e 0x2a615f8008814f 0x281a05cc18b0011) (w 0x20a445a83db0ad2 0x30e36d8a4b0f52 0xb4407f83090011 0x30c24685f70da6)) (q (w 0x1b3c17487dd0bc6 0x27421640c3860e 0x265c23585b30cc2 0x15ac16882c90cc6) (w 0x22d443a85830ad2 0x1b6427087dd1052 0xba436d8a4b0186 0x178c18386cf0516)))) (q (q (q (w 0x30e4738014813b 0x1cc33186990069 0x180c2c188750592 0x178c36d8a4b0bea) (w 0x27436b80c30db2 0xd618386cf05d2 0x1b6400a893f0dad 0xd4414857711ce)) (q (w 0x5618386cf05d2 0x1b8a01ac30d0011 0x2200ac0150636 0x2344144409d8366) (w 0x41c42083768187 0x14fc13980d78a7e 0x3de3d4875681df 0x3e622d81690dd1))) (q (q (w 0x1ad207ec0710011 0x50c42b816512f2 0xc12084c76b0f3a 0x7143ab82810192) (w 0x1e5403685fb0f3a 0x1e5208ac76b00ca 0x47603281199282 0x4743d081090229)) (q (w 0x32409e41098642 0x47631182b8822b 0x46a095c1dd0011 0x186430f833d088e) (w 0x90c0e9838f0456 0xc0c004818d00de 0x324005824d019a 0x4be03f80088017))))) (q (q (q (q (w 0x1e8a005c0c90016 0x98c0cc813b85ce 0x2c3d789f50192 0x42408a845d0f5a) (w 0x2c07c80088017 0x282005c1090192 0x3e622d816905c2 0xc1400482b10f45)) (q (w 0x3e437780c70f56 0x2208ac1090016 0xcf4170413d81a2 0x1eb422e82b9010e) (w 0x2c07c86ef022a 0x1a4004400b8212 0x3c407cc123010f 0x55e2a18008822b))) (q (q (w 0x56c08a415f8f46 0x6c3d1411588ba 0x14cc29c87a50012 0x59e0c7800882c3) (w 0x9a409d416b8f46 0x29242c086668277 0x304059c0b30c7a 0x33410887ab08f2)) (q (w 0x5b63d38a4b058a 0x1eac08380490f45 0x5b419f80091056 0xdd201cc0390022) (w 0xd8c01340498672 0x41c13087a30266 0x18443ee87ae804f 0x171c02b8457090a)))) (q (q (q (w 0x7d4068834106aa 0x1241a4813b004e 0xba4078801100d2 0x2428181150f5a) (w 0xce44fc8b9e804f 0xa640e98525070a 0x2612024c1b50022 0x1e8c056804902fe)) (q (w 0x24034801b0236 0x3c401387a5070e 0x4543d681610072 0x2b44c2816a8037) (w 0x9e0bf80870236 0x88c01386ff0011 0x58401c80f10036 0x2c0ad81150f5a))) (q (q (w 0x21d43d7401b8212 0x6c162824d0606 0x2c008815b0072 0x5a422d80f88023) (w 0x42400580f10022 0x31c10081868017 0x6e12681928023 0x1ec0408339027d)) (q (w 0xe60ad8c24804f 0xe72013c165004d 0x2acc30f40498332 0xe3c22380cd0676) (w 0x1bc374807f0606 0x3c4050801b031a 0x6e022832d01ce 0x115c2c6858f0719)))))) (q (q (q (q (q (w 0xd1400640818c3e 0xf3425a808108f6 0x33419a80770ae2 0x12ec20a8045049a) (w 0x3605080ab084e 0x3440e58303067d 0xac41b8800d04c6 0x1a403780710142)) (q (w 0xcb423e801b0236 0x139a006c4bb008a 0x17bc130821715d2 0x30445e180588037) (w 0x187c00d85c30882 0x4cc0e181cd0bde 0xe1c2c8401b84c2 0x6c2dc84570706))) (q (q (w 0x41c2f784b50c3e 0x11419f882b0486 0x9c419d86fe8037 0x48c187801b019a) (w 0x31c05080f100d2 0x114196800d0192 0x5940a1895e801b 0x24005800d0037)) (q (w 0x240c103400d8212 0x91c1ba405990ea 0x174431480451056 0x6c1a440718976) (w 0x21d41188ab08037 0x174425d8629008a 0x18a4038801b058a 0x2400685d10976)))) (q (q (q (w 0x1a41db400d8016 0x3b421882e1136a 0x14ac3d88ac702b6 0x6e22e8005008a) (w 0x6e00d852b0f75 0x6c3eb893f0f71 0x28200dc109001a 0xb84034c9b500d2)) (q (w 0x11740ad80ed0862 0x34084801b0fa6 0x1c622e8bfc8037 0x56c1ba89b90199) (w 0x18a430280ef06aa 0x6c16e818f00e2 0x2c00680450976 0x9c118401b8212))) (q (q (w 0x1c606381ec804f 0xe40358a990d81 0x1ae07982848073 0x1e3a03bc5c70265) (w 0x22040c0e701e2 0x74c004401b8036 0x474064803881cf 0x5344ef86c08073)) (q (w 0xe404084c50286 0xc0c06687d30806 0x12d408e8717049a 0x34084801b0016) (w 0x3be29587b88073 0x9c36040f98fa6 0x222c2628485029a 0x1f4c20187170976))))) (q (q (q (q (w 0x12413480710f1e 0x47407c80490102 0x2c006801b0212 0x324097400b8072) (w 0xfec44484c0801b 0x16d42e081e08037 0xe65fe8008804f 0x2844158201024d)) (q (w 0x1fc34d83010c9a 0x98c0bb802701a2 0x35c3e140278012 0x1f4c01288250a62) (w 0x189c02287a90f96 0x24013824d0016 0x93438b86728093 0x1fe00587a9048e))) (q (q (w 0x9a040c45f0131 0x24024808100fe 0x2402287fe8093 0x56c0138247049a) (w 0x2064fa802680ff 0xcf45a1836d01c5 0x9e34d802700fe 0x1f3c3ea85310049)) (q (w 0xc840028623059e 0x118401340998016 0x264024800b086a 0x9e040800900fe) (w 0x9d2024c28d0011 0x9a03fc57706f2 0x2584005c00b17e2 0x188c0be8b20804f)))) (q (q (q (w 0x10c438580688103 0x1174002815b01da 0x1744013806d0012 0x1a60ec8008804f) (w 0x1f0a04cc8450f45 0x11e2068c5310a76 0x1a5c16940d7815a 0x18845ea8b450a4e)) (q (w 0x97c3d486e104ca 0x3fc369831b0db6 0xc6c0ed814f0daa 0x29a083c1470506) (w 0x1b52053c1070636 0x1b02083c14f028e 0xa8a084c6b50f52 0x456075825f0096))) (q (q (w 0x42403d88430011 0xe2408a86dd0296 0x97c1ad89dd009a 0x3ac19081030f0a) (w 0x32406380a0822b 0x52c0528108823b 0x47406f845f08b6 0x22052c0eb022a)) (q (w 0x2ccc3d740df9076 0x2960a780a5014e 0x1b4a06fc25f01bd 0x6c400440eb8f52) (w 0x3ec12f82a3022b 0x3fc00a81da81f7 0x3ae052814701d6 0x68436b89a10dbd)))))))) (q (q (q (q (q (q (w 0x116414e899d17fa 0xc843c280ff1042 0x9208ec0050db2 0xa8c14281bf1176) (w 0x1436c86db04be 0x9944fa8152804b 0x9407a86d104be 0x29c371811d0da6)) (q (w 0x3ac46180fb020e 0x1f12012c147014a 0x2963ea87bb0e12 0xd343628a550219) (w 0x2bc420f835f0cfa 0x28c42168433164e 0x75c00440a78a76 0x3d6076827c81d7))) (q (q (w 0x5d207dc55304d9 0x292c324410d88be 0x49e1248008823b 0x22097c24b0011) (w 0x14fc004413b849e 0x52e1228008828f 0x22037c06f0011 0x6b400441538356)) (q (w 0x5960c8800882c3 0x220b4c1cf0011 0x2ec028400983aa 0xcbc00f832a80a3) (w 0x9a40b384fc803f 0x5b62e5896282d7 0x7a4490826f11b1 0x9c3b8416f86c6)))) (q (q (q (w 0x1bda0b8c0050db2 0x1a7c09f85bf0066 0x2744e04175896a 0x5e62bc81f082ef) (w 0x282049c14b0125 0x3a4071414b810e 0x3a604e833281c7 0x11520b6c15702d9)) (q (w 0x29ac04140138026 0x3241434083908e 0x9940ab85dc8193 0x1e8c0a087aa82f7) (w 0x106c45b817b02fb 0x4ac3c1806882f7 0x1463a87a4830b 0x99c08a80a08317))) (q (q (w 0x87a0c6c81d1032 0x55c27c816b078e 0x1714098852b0f46 0x1eac00781e70b76) (w 0x80c59f8132801f 0x4c60ab85cb0256 0x3c09889950f45 0x1e940d081c1010e)) (q (w 0x78c013876d000a 0x25dc35b400f8eb2 0x14c41bc805b01fa 0x1ada098c0050f4a) (w 0x55c09787a30e0e 0x1eac098806901ce 0x9c3b6818d001e 0x16f43d5400f8316))))) (q (q (q (q (w 0x143d2875905e2 0x3c3d780270eda 0x1764381815e8263 0xa8c2dd87ab0c5a) (w 0x57e3d780050f4a 0x14641748a9f0f55 0x4c40af81150dde 0xde4013800f0f5e)) (q (w 0x3e0c580050f4a 0x9c08acb330ed9 0x54e0a9886c8263 0x61c0998117026d) (w 0x58402781f504c2 0x45c00886ee822f 0x1ebc18a8b3f04ca 0x1c040a987590262))) (q (q (w 0x62c0bd80270eda 0x5043d1400f801e 0x1a40ab817c822f 0x99400880a1010e) (w 0x1e8a007c961001e 0x2e605c8131963a 0x1c043ac82a50622 0x57e0bf80050f4a)) (q (w 0x5ae01385990ed9 0x1e940b581670261 0x5ae007817f000a 0x1d640af80b902a5) (w 0x1c04007817f02d6 0x3e0c580050f4a 0x1e940bf81650261 0x279205cc00f000a)))) (q (q (q (w 0x39435b835d080e 0x1eac0ab812b025e 0x1a2072c0050f4a 0x1e8c0ab80e502a6) (w 0x1e9438087ab07ba 0x2e4007806f000a 0x1eac1ee87a281cb 0x2e4072818502ae)) (q (w 0x1e94007800700de 0x5e433e400f800a 0x3c24987ac8173 0x4405040e58f56) (w 0x4c6043806f02d2 0x1adc07386bd0381 0x13e42f481470262 0x9a40f18203041a))) (q (q (w 0x59c13182a705b6 0xe34233845482a7 0x7d409e812a82bf 0x1a3a025c1610096) (w 0x22038c00d00e2 0x21a43a940098096 0x82c095404b8eb2 0x24043664161840a)) (q (w 0x57a0b2c7590ec6 0x11542e383e900aa 0x12d418d84511296 0x14ac014875a80ab) (w 0x1a0a0afc7530ec6 0x2a9c0af8169896a 0x1d620afca431496 0x57e553815f02d2)))))) (q (q (q (q (w 0x437c80290f29 0x2b7c07d8bb31496 0x3943c940299766 0x57e0af802901f7) (w 0x12e0af82830095 0x1e720afc0010ead 0x22fa0b4c001118e 0x2a9c25a831b01fe)) (q (w 0x8520b5c04b02ca 0xa65d9816b0052 0x9410a8bb302d1 0x594014816b15be) (w 0x25a4014cbb30096 0x56415e811a8097 0x257435f80ed01fa 0x8408041698a2e))) (q (q (w 0x2bc453e8a1b0ce2 0x28bc1b18b1b0ac2 0x1e74032879509c2 0xb0c52581690f2e) (w 0x860258bb30002 0x2f0c01987f701e9 0x440f381290272 0x50c1348167007e)) (q (w 0x83c17384c50ede 0x100c52980ed0c5e 0x1744010877715be 0x860258bb30bf6) (w 0x12d430d85e1150d 0x54a01fc0e50f26 0x1e8c01f8315057a 0x1db43d5862f0282)))) (q (q (q (w 0x1142e8804b0042 0x100c08384c48043 0x2f41b1825c807f 0x271c1fd8a4f07a2) (w 0x55402f85050982 0xb0c525803f0dbe 0xfe5d980290042 0xfc3b980230d9d)) (q (w 0xfe01080291496 0x292c1b4844f1791 0x141432886d50f4e 0x41c3b686d50f56) (w 0xa4010803f0eda 0xa62d3831e8043 0x201201fca3115e1 0x2b4092811f00de))) (q (q (w 0x116c3d4847902ba 0x35a025c02105ae 0x17e01a80a9058a 0x169c555831f0165) (w 0x2a1c05ec0c10b56 0x1b3436d8a4b08f2 0x1b6438a86d700be 0x4b416b8bb30dbe)) (w 0xbf 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8121024599),(1,1040455223410442393),(2,2040039),(4,70124560519167617329586228),(5,12953264180),(6,103364361756724),(7,1121519462786007127),(8,1098968479300739124),(9,69521425955105634350530710),(10,860288144343244824),(11,1000293939048362538285947871264),(12,32040223919919473415782425),(13,311992930013209338498060402720),(14,38085332759439326109179924),(15,262463238002880242657853120534),(16,1148544363850629241),(17,477434891244855321),(18,100609676443681),(19,16711688345),(20,4538367473122336456711),(22,15302066200),(24,3911074578079343124500),(25,15436669071),(26,125906699345972),(27,9003042556540749717524),(28,16711983320),(29,9002857882567748124724),(30,999917878962077875),(31,62129319829524),(32,1008889885857587221),(33,1416249784719956775523338713564755543114235948),(34,163),(35,32039153918684608174850087),(36,869298644213579828),(37,77077507471085999550832705),(38,1013428127484100761),(40,58280895062041),(42,42374213582132887351705535137942012054),(44,17047519292),(46,12953460911),(47,8486186887574570106932),(48,31435797858564310779199513),(50,1031441972680376372),(51,4685981958661636489263),(52,127554490237064),(53,968374536943902772),(54,117658012811350),(55,10268778629),(56,73751559392977535703187508),(57,1842030526073380910),(58,991333),(59,1098994320172941364),(60,8560320669084906791044),(62,2150190453584585946951140925186069),(63,6752080350259759079511),(64,77078208478886550144565408),(65,534855082268683806469490794558),(66,387343656505745429),(67,10268778631),(68,1013427576855535702),(70,1067465272879906868),(71,15302393920),(72,2007269),(73,936844940499099788),(74,69825498636354),(75,4685950412570973626393),(76,1026943868463743063),(77,712772),(78,15503646887),(79,4685981958110806810679),(80,9798992004),(81,1008903083823079559),(82,1144040764491153476),(83,299615645572639806419049324564),(84,125906363514932),(85,968358592548855860),(87,1823994134646661126),(88,1842008533156143110),(89,34156065411119766193618948),(91,1040449724308971584),(92,8032114010139848291594844989128770),(94,2495016187738405564549693692108821),(97,42372996454324010724999208564490371120),(99,84122639949876),(100,1031422181471461428),(101,10201768071),(102,869298643609600052),(104,136354877808745),(105,67103315556994605969236006),(109,14647106643980540108804),(110,15301738583),(111,118209782014004),(112,84023517582450822507331602),(113,10268893316),(115,96768164659336),(116,1040449723704950937),(117,1044931881714614408),(119,136354743648369),(123,117659958976566),(124,16644866168),(125,123159664861280),(126,10268844169),(132,136353804320784),(134,1148554809277882420),(135,15089733920108537126920),(137,436885452101222432),(138,123158188253280),(139,1026943867926872116),(140,125358687903830),(142,3172948079714691497988),(147,12953460909),(149,127555161325704),(150,491545),(151,11879686289),(152,1099006412451815476),(153,1098981675118133300),(154,8523710524),(155,7010614031154278482062),(157,12953460881),(158,11611185204),(160,7584129076),(163,15638257893),(165,84122438541444),(168,7584129089),(171,16712016101),(175,963870383936438326),(176,130307698565256),(178,123157517369398),(179,15369281588),(182,136904567349401),(183,6980149301),(184,136896043286552),(185,5172633488774476053746941877870742),(186,77077507471084900509229206),(187,1148544911525994674),(192,38387564205356126589870105),(193,1315079681447600149),(194,8560325178182092259462),(196,53332622827552),(206,1787965339506745350),(207,123709488152729),(211,8486529149602854748182),(215,30238247649287),(221,125354527039512),(232,15301697640),(237,104465886789684),(239,38387564232380474408632386),(242,1148544363515281623),(244,6980149284),(249,8523472967),(250,102266259734690),(268,17614360195764928077464281604348329988),(269,61026586763311),(291,106115557187636),(294,106115557072948),(299,14647012049694654365714),(300,9002857882567748780084),(302,1010192925890979660409793429548),(303,12282388532),(304,12550823988),(305,103365100077108),(306,16712114228),(308,16443547700),(309,4685981944365502136366),(317,140754200363060),(319,1121523865664823348),(332,124807187562548),(333,125358687789142),(339,124805576818740),(341,1148536666665304217),(342,1548308),(345,532500),(346,69825968332808),(350,1220673),(353,7181500513),(368,7969961801733610037300),(371,8120999988),(373,14905446628856175190060),(381,38085074315869460290191404),(382,105016045478050),(392,105015642783906),(394,140200551743650),(395,126458199482470),(398,18777556480631396364023864156035170359),(422,58279350927366),(423,136349643374613),(424,2292184664061653044444680373518352),(427,262472306053440095837630251028),(432,118210453495860),(435,1121520016703365172),(436,123155503644693),(439,13691822212),(447,884801),(453,56630687752217),(458,116009483796532),(465,15053020595190753755202),(469,57181383196724),(470,572019282062991408),(478,8302007694811181654068),(481,1026938371308396630),(482,314468810054886610900305330238),(485,77378373619194486019907685),(487,77379554463065167384600736),(489,8523489359),(491,123159665180758),(494,7584145509),(507,123314603042287727034376258),(509,6510190624),(511,62129588469808),(514,14647012062339507888148),(541,508967238012370989),(572,491540),(577,6510329921),(585,8121098327),(589,9150620954450769625110),(629,508942496182009873),(637,1062977070777794724),(642,30238717452295),(651,6510092305),(661,925797),(682,136349643374679),(684,9003056068993060470933),(697,15906472108),(756,7583834129),(762,67074571878445),(792,69825968316486),(796,572019281996062807),(799,136353804714048),(802,33249297426088228964261943),(803,3186967),(808,508942495712141344),(815,1769972931565568044),(817,1783483730447679532),(819,1819512527466643500),(824,14942340130748496445506),(835,106115154460695),(836,869294794445946934),(851,83572548050968),(882,1040491),(897,572019281996062790),(906,66528037625957),(914,1035951066040688662),(944,925773),(964,32989040254996),(980,991319),(1004,56631157776466),(1006,8523595838),(1012,53),(1013,9408852906269715611783),(1025,864775251229179968),(1031,262472306053458114634320543810),(1035,7969682573058013659200),(1037,1148541614467260563),(1039,8523726942),(1043,122406174453914506969112582),(1044,8523726910),(1054,14942159954874007175174),(1059,572019281996005438),(1069,571992890495336480),(1076,100062068219958),(1079,106113677393944),(1082,1040444),(1087,869299194304921649),(1088,69826370822199),(1093,7584096350),(1100,827474),(1101,4169455095903124881414),(1106,1220676),(1108,1941626),(1110,59380608049220),(1114,1040492),(1122,125356540272694),(1123,7584096288),(1124,62128917061657),(1137,9003056068993060470906),(1142,884756),(1146,8187953229),(1152,7584096281),(1154,1144039658134380631),(1158,477901680581208801499799199793),(1159,8188207205),(1164,100063679160374),(1165,6510215193),(1168,557116),(1169,712729),(1170,827417),(1171,139653278580805),(1183,8523751525),(1197,9003042556540749717573),(1198,7584096321),(1205,1121523864993734708),(1206,1220690),(1208,17614218290707897049534109230584750124),(1209,62128917061649),(1213,572024230469492830),(1232,572019281996062758),(1234,10201464853),(1237,1035911484024823841),(1242,972865490711134341),(1252,56630687973398),(1261,140204444491991),(1271,139648178307093),(1273,1144039658134380649),(1274,1548415),(1277,1148554810553540761),(1279,6912925718),(1298,34088551653395),(1299,118210453495986),(1302,69825498669088),(1304,811028),(1306,69822679752751),(1312,69826572492860),(1313,107),(1317,67),(1324,468430992672809039),(1330,495453140528062471),(1342,745540),(1347,999489),(1348,122408425186410819356295234),(1355,884827),(1359,69826572509246),(1361,468427692862636064),(1370,745532),(1373,77077212210542447646179366),(1379,69826572509278),(1380,279807394542320903619929587718),(1381,572019281996062768),(1382,8188207181),(1395,15301812329),(1399,118757524643975),(1400,62129319985231),(1401,9664471121),(1414,572017630178107414),(1427,6376087572),(1433,1040449),(1453,572019281995767863),(1471,53330676531260),(1489,2576128490155799620174094440783916),(1492,9445881507353758015650),(1496,67103426629303556386209934),(1497,15436030057),(1504,3557179437),(1514,1148554810553598177),(1523,126452360929359),(1524,1148554810553540823),(1546,119687567288493311217205314),(1561,972865490711109768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xbac33180af0809 0xc94191850507fe 0x95a06bca4b05de 0x14143338663015e) (w 0xd32072ca4b0ca2 0xa5a07ac1af007e 0x292c07a810500fa 0xb2406b8a2501ca)) (q (w 0xb5c02f407d85aa 0x1b4a025c7e90096 0x1c543ca8065025a 0x3da02fc7a90f3a) (w 0x17c162807d006a 0x1c543ca80650da6 0x12c3ce83170f32 0x12e3f487a91766))) (q (q (w 0xd742ae82a709fd 0x11e449085f9015a 0x5043b7816704d2 0x9a403b405f8eee) (w 0x2843b787eb02ce 0x206c22d800d0282 0x17c16287770d9e 0x1f605d80f480ef)) (q (w 0x1c543b780350ea6 0x1ddc02f82c500ee 0x12c3b9863f0ee2 0x863f480210ba2) (w 0x2d40ce8ac90171 0x12e12a8ab50f12 0x95402580290bed 0x49c02e80c28053)))) (q (q (q (w 0x5d2025c33f0466 0x840ad830f01da 0x3fc2e0805480bf 0x119c0108165144e) (w 0xc7202ac5d100be 0x23b45188b27007e 0x86c532403f9496 0x21410c811d05f6)) (q (w 0xb2c01f80b5018a 0x1b7c44587610052 0x9545e082c31496 0xfcc52c84be8053) (w 0xa405f80191462 0x292c161816f1782 0x10407a401984aa 0x643d387ab0daa))) (q (q (w 0x3040d280b28033 0x33423c8abb0422 0x13140a1804b058a 0x1b7c201830f096a) (w 0xb0c0118a4b008a 0x1f436a40299496 0x6401487a70f56 0x6621a83210bf6)) (q (w 0x1e943e089ab118d 0x2ecc02f80550032 0x1145d440198042 0x8400c80298c4a) (w 0xfe3d480888033 0x12401a81410f29 0x8c0af40418002 0x1e643be86d30082))))) (q (q (q (q (w 0x2ecc00087930f3a 0x1fa40058019008a 0x8400c803f0042 0x6616b812c8003) (w 0x2a1c16b80bd08f1 0xd742e2803a8043 0x9a401dc4fb09f2 0x612024c55d0083)) (q (w 0x122025c06900ae 0x3ec36a4049858a 0x1e4c24987aa80ab 0x17e29d86de80af) (w 0x23203bc25f01d1 0x13e427e8559078e 0x13940a3816704d2 0x2164ae87b680fb))) (q (q (w 0x43c175808b065d 0x292c1fc83a30ce2 0x212045c40102aa 0x1fa4000807d05ce) (w 0x14ac03e876e810b 0x1fa400080850eee 0x1fa403e8000810b 0x1eac3f48117011b)) (q (w 0x97c0bb4085810a 0xb40e880228167 0x2c0b2807d15ce 0x1fa404280b31496) (w 0x1f408b40858002 0x43f480850f56 0x2ce3f4807c810b 0x2d63a988c506fd)))) (q (q (q (w 0xa7c00a8019016d 0x2d412f809d00ee 0x5600087e9011a 0xa5417480cf02e5) (w 0x17042e381a10522 0xbc12c80eb04a6 0x15cc102820d06de 0x13e427e8559078e)) (q (w 0x13940a3816704d2 0x50436b402f8002 0x1dba00cc0190dbe 0xc00c87770282) (w 0x1142528015005e 0x604287e90002 0x43ce808d0535 0xa401f40018f52))) (q (q (w 0x23b2000c0850002 0x256c54b4003806e 0xa642ac401594fa 0x1d4c00586cc8033) (w 0xde07981da805f 0xfe3b7800b0dad 0x1de0a782d70225 0x216119805b01cd)) (q (w 0x1b3a046c8271079 0x168a03bca4b00ee 0x27617485ff10fe 0x2d62e581570bb1) (w 0xd4205bcc330141 0xe2031c39900c6 0x1140fa40b988b2 0x2fe02280cc817b)))))) (q (q (q (q (q (w 0xc52060c0450621 0x11417e40c3808a 0x136022804c818b 0x22040c0450101) (w 0x6840424009808a 0x21631180b4808b 0x2d629885370f61 0x3b4253815d0025)) (q (w 0x4fc09780c28027 0x1ee0ac807b0146 0xf2a051c5310301 0x1b436940c38d12) (w 0x15dc3228a9e80db 0x9c36f40cd86f2 0x200c40b40278eee 0x3964ff87c081af))) (q (q (w 0x1d9a073c0010f89 0x2243b540e98002 0x3ae000877a8113 0x1f3a080c0010f5d) (w 0x62433841058002 0x41e1fd8a2d1512 0x4371410f829e 0x1de19080768227)) (q (w 0x41a08bc0010fa9 0x33c0414107829a 0x20e2bb82f1161a 0x10ec333810706a1) (w 0x100c2bb80671102 0x1fa403286d280cf 0x49c13080bc80cb 0xb1419f813300ba)))) (q (q (q (w 0x8fc1d68971156a 0x2343358143028a 0x77c2b386670cbe 0xbdc17a82e91496) (w 0x1fa429d85e3159a 0xcec123800880bb 0x1ddc04287d48013 0x263f48008811b)) (q (w 0x612024c0491169 0x21d2037c0a100de 0x1f52024c7e90092 0x39e07480e70042) (w 0x292c5d98a430092 0x4764ae87d2820f 0x1fa403e8167020e 0xb0c59980e6820f))) (q (q (w 0x2d6c3e140e79496 0x39c3b287d70fa6 0x1fa403e81070a4e 0x39c000811c81cf) (w 0x3ac00586e281cf 0x19c3b840eb8fd2 0x1ddc29d877300fa 0x2c0178a4b0fd2)) (q (w 0x39c00080eb0fd2 0x1f403386d8820f 0x3ac0178a4b00be 0x39c36f86db0002) (w 0x1de2017c7e9020e 0x39c01786e10016 0x58401d402f8fd2 0x59c09582690406))))) (q (q (q (q (w 0x19b4120403b8fd2 0x22c05880af07ee 0x1304262848f0062 0xcac51a81f701aa) (w 0x290c42d8a2d003e 0xa00fc15505e2 0x59c1318299015a 0x8a001c7e904d2)) (q (w 0xb14001405f8f9e 0x402f85e30bee 0x592001ca4b005e 0xc25d802f0206) (w 0x1fa445480408007 0x59c43a82c50083 0x98a02fc7e90bc6 0xc3e940198032))) (q (q (w 0x100c48d802e8007 0x121424140038006 0x1a4110825100f6 0x18b4071812b0076) (w 0x1bc2ec8007010e 0x9a40b381570022 0x1b7c01383210976 0x1e3f48003000a)) (q (w 0x12c22b80cb0729 0x444067805b030a 0x118c25a89a50216 0x55c02f85dd0faa) (w 0x40c25d826902ce 0xc0038155000a 0x1e4049402f8fd2 0x61401583f115e6)))) (q (q (q (w 0x2419e82a7098a 0x104471824d017e 0x55c046827b0bc6 0x1ddc002826902ce) (w 0x5243f48003005e 0x9a400c4007800e 0x231c00340098fd2 0x59c0ab80088033)) (q (w 0x4dc05e40098fd2 0x314110804f00a6 0x21c095803b00d2 0x55c004801100de) (w 0x50c002826902ce 0xae00c87e90006 0x1b8a00cc14f0031 0x1b3c042800913ea))) (q (q (w 0xe00180190056 0x1a00cc9f50011 0x76a001c0031202 0x1fa413140078fd2) (w 0xbe3f480c68057 0x97a01dc7e904c9 0x1fa413f40418fd2 0x13e3f482988097)) (q (w 0xb82029c7e90155 0x1fa44b5405b8fd2 0x19e3f4836680bf 0xd82034c7e90755) (w 0x1fa4086406f8fd2 0x1ee3f483bc80f3 0x2a03ec7e902cd 0x1fa4012400b8fd2))))))) (q (q (q (q (q (q (w 0x22e3f4813c804b 0x1aa030c7e900c1 0x1fa4008406b8fd2 0x2363f481308023) (w 0x2a201ac7e90069 0x1fa400640938fd2 0x1c63f48070801b 0x37a054c7e90305)) (q (w 0x1fa406440ab8fd2 0xfe3f4803e8163 0x10a01bc7e9006d 0x9740398135156a) (w 0x23d428380d28087 0x2f9c2fa80430c62 0x1f7441484850b06 0x2ecc08b85e305e2))) (q (q (w 0x292c274816d0fa6 0x2c3bb87c70a06 0x12e0ab804a8087 0x1f4c3d4804300c9) (w 0x1b7c00187ab0096 0x10c05987c08087 0x1ce00187aa8087 0x1f1c05fca4b012d)) (q (w 0x2f9c28440c58086 0x6bc1a68a3103e6 0x2cc3e08bb3134a 0x19c3e987c70206) (w 0x1cc02180c50eee 0x45c05c87d2818b 0x1f02039c073018a 0x1ea43e980050716)))) (q (q (q (w 0x1d8c02180730f3a 0x2a7c05987a48087 0x1b54005876d05e2 0x1e92039c0030086) (w 0x1f40248083028e 0x119c02180030a76 0x12603981030ba2 0x2a7c4bd8a6500b9)) (q (w 0x1db405987a50aee 0x1e9c048853b0092 0x1f402185e300e6 0x643d640498006) (w 0x15c024c0030092 0x118c01c40578006 0xc07d80570f5a 0x2c405040398092))) (q (q (w 0xdcc22a803d01e2 0x180c24285a70a12 0x13201ec577108e 0x18ac0cf815d079e) (w 0xe42fd800b08b6 0x4ec35340498ba2 0x21d4162833f013a 0x1b3c54f82e910de)) (q (w 0x1b642bb8b5b103e 0x10c0018bb30092 0xbc4068803c8093 0x5b400887790f86) (w 0x1f4048800b08b6 0x2e402180490dc2 0x29a008c0b30072 0xf63338a65015e))))) (q (q (q (q (w 0xf2024c90d0759 0x207c44081df0ace 0x290c54f82f70aee 0x440218bb31496) (w 0x1ef405f8010807b 0xb14027404d807a 0x560488ab5002a 0x9aa027c7bd0789)) (q (w 0xbdc2be8ba305be 0x7cc1e9806280af 0xbdc02b881f101e 0x1d8400a804f05ea) (w 0x2ecc01e87bd009a 0x10d402180031496 0xd5a01ec01100fa 0x10cc2d6835f15e2))) (q (q (w 0x292c563834f085a 0x10c3e584350006 0x2e400887c30206 0x46059803d0072) (w 0xf600887a900c9 0x2cc3bc809f0f85 0x19401e86e10016 0x22201ec0110086)) (q (w 0xe45258799012e 0xe63d4803d0022 0x36420d80b30935 0x4401e80390f3e) (w 0x4043d640118032 0x2cc01087c48033 0x4140218a4b01d6 0x3d2010c0110002)))) (q (q (q (w 0x40c05987c513de 0x429d81050042 0x2ec2010c0110086 0x4c076815d0066) (w 0x116c25281e50556 0x6437080b31036 0x843eb879f0006 0x292c00e40138022)) (q (w 0x441a787cb0086 0xa43bc40338206 0x1e7c3eb80130066 0x4400180190042) (w 0x33c4b6811a8027 0x17a408480fd087a 0x18fc3e1837902ba 0x10d4021800b0166))) (q (q (w 0x4c3d487ad0836 0x4c3d485550006 0x2e40b686d48027 0x2f5402586e28043) (w 0xc048802100aa 0xda400e402182ae 0x1e9c08180431496 0x1ebc01080850eda)) (q (w 0x7600180130022 0x2f543d0838b0f89 0x55c010801d0172 0x440488013000a) (w 0xc3c0b180808023 0x1142874013895a 0x203c0f982b5075a 0x2b1c3b080150aee)))))) (q (q (q (q (q (w 0x3a448c80b30eba 0x292c03e80b90eca 0x443ac875f0086 0x1d9a00ac4350006) (w 0x245ea82c510ea 0x1d943ac809102ae 0x44001801501ee 0x2b415680348007)) (q (w 0x2dfa001c0030126 0xbc40a7810f002e 0x264348a431496 0x2a407086470c9d) (w 0x7a42d8841f03fa 0xd8c2158433115a 0xc17887a30a72 0x1d6a004c0090eb2))) (q (q (w 0x290c525801f00a2 0x25c3ac40118006 0x245218a4b0022 0x2408e87ac8013) (w 0x564452811a8013 0x1d43b7401181fa 0x243bc80158006 0xaec04580bc8013)) (q (w 0x28401780530056 0xb1402c4017801a 0x1dc01b806b002e 0x5e00185fb0156) (w 0x1304262848f0061 0x22c162802b015a 0xa8417480c10656 0x290c020801701fe)))) (q (q (q (w 0x1e8a00bc009004a 0x5c001801d80ea 0x443604015802a 0x1ee43bc83630a2e) (w 0x4600186e101e6 0x44081834f0565 0x2400a87790f5a 0x1d401f400987ae)) (q (w 0x4600180090642 0x4452586e50045 0x1bc03a875a8023 0x7400480110006) (w 0xc08c40118006 0x249437040118022 0x4400187b90016 0xd8c03440098012))) (q (q (w 0x23243db40118a5a 0x24fc3bb40158006 0x5e0018b330ede 0x1edc008c0110f81) (w 0xb200ec003000a 0x7448080030016 0x1e8a00fc009002e 0x7400f80218a56)) (q (w 0x252004c0030012 0x1a1a00fc0091496 0x26400440238082 0x1c92014c003003e) (w 0x36401487ad000a 0x2400f843500aa 0xb600f81148057 0x1e94016802313fd))))) (q (q (q (q (w 0x1d6401487ad000a 0x2600f80090056 0x52a00fc0030f6d 0x3b402d8123136a) (w 0x7a011c45b02ba 0x2ccc3bb402980ea 0x1f4c3ce800900ce 0x1ea43e940298052)) (q (w 0xc1c003402b8052 0x27fc06780d90ec6 0x1f045998777004e 0x1e014802b000a) (w 0x1c3ad8b5b0f61 0xd8c03040278006 0xae1ee80068053 0x6bc16280491135))) (q (q (w 0x58c05d812d116a 0x2c36b8009000e 0x1d6c29d80030bc6 0xc00b8a4b000e) (w 0xb62958006802f 0x19c3b74017802e 0x5c29580030f72 0x5e00380091666)) (q (w 0x5c599806f0edd 0x1c1e1802d0006 0x3bc3d480178006 0x2da016c003000e) (w 0x57407e807b15de 0x13ac35d86d908be 0x24178802b05ae 0x11a015c005000e)))) (q (q (q (w 0x268417982ed0472 0x1d743818a9f1596 0x14013802b0ebe 0x1ec2013c007005a) (w 0x5c00280070146 0x178c003890f0006 0x1d6c31c875c8057 0x9c00b80070056)) (q (w 0x9e001802d000a 0xae313886f0795 0x1a017ca41000d 0x35a018c017019a) (w 0x1c422f800d010e 0xec00484bb0d9e 0xc01f802f058a 0x12ec01f81710056))) (q (q (w 0x3600180070012 0xc00380b50061 0xac49287b08057 0x360018005001a) (w 0x1d6c3ae86270185 0xb4002800d0ea6 0x9c00380090976 0x2d403f40098006)) (q (w 0x1c0168009000a 0x1ec2004c003002e 0x1c00280090a56 0x44c003c003005a) (w 0x53c551801a8013 0x1f3c011801914fa 0x249c00380090f42 0xc0038a4b13e6)))))))) (q (q (q (q (w 0x244f980288013 0xc00387bb1496 0xc00389048013 0xc07c80010012) (w 0x1eec0a887d48013 0x482006c003000e 0x1744036845d057a 0x36c4e440178012)) (q (w 0x26c1b2835f182a 0x1ecc3ad87b10fb2 0x2264001841b1496 0x1400b800f0836) (w 0x24006803b13f6 0x69a00bc0ed001f 0x1b420d80e50a56 0x1400780cf002e))) (q (q (w 0x3e00180090ba2 0x1ae200bc00301b9 0x15400b852b12e6 0x3f4046805f00da) (w 0x342e889fb001e 0x3e00180090076 0x1b6436b83dd0dbd 0xc0048005001e)) (q (w 0x542958010801f 0x460078009000a 0x1e7200ac0070fa9 0x1f043d58be90716) (w 0x1d8c01d8005002a 0x1449380a4802b 0x660018007002f 0x2fa400dc9230f29)))) (q (q (q (w 0x14ac001803b0f46 0x3c00880150032 0x74004400f8012 0x3c01288c70023) (w 0x560018020801f 0x6a00cc0030375 0x276c00c852b0006 0x34008801500f2)) (q (w 0x1eea004c009001e 0xc00387d700ea 0x3400080f8801b 0x2404740018006) (w 0x2694219400d8006 0x7c00683630016 0x24295803e8017 0x2a004c0030016))) (q (w 0x1e92004c0091202 0x2c00487a307ba 0x160018001000a 0x1c00180170001) (w 0x400680050026 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h14 h20 h28 h36 h42 h44 h58 h59 h62 h64 h78 h79 h92 h100 h106 h120 h123 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u62 (R u42 (R u14 Z2348 14) 42) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R u85 Z1103 85),Z2026,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z344 79),(R Z1336 u92 92),(R (R (R Z2380 u78 78) u106 106) u126 126),Z3670⟩,⟨Z558,(R u79 Z1582 79),Z2593,Z4000⟩,⟨Z903,Z1808,Z2823,Z4086⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1156 85),(R u57 Z2076 57),Z3296⟩,⟨(R u65 Z441 65),(R (R Z1390 u92 92) u123 123),Z2411,Z3854⟩,⟨(R Z615 u92 92),Z1606,(R Z2644 u123 123),(R Z4019 u20 20)⟩,⟨Z936,(R u37 Z1879 37),(R (R Z2881 u64 64) u184 184),Z4132⟩⟩,⟨⟨(R u1 Z101 1),(R Z1205 u20 20),Z2198,Z3328⟩,⟨(R u42 (R u14 Z477 14) 42),(R u85 Z1493 85),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3915⟩,⟨(R u79 Z776 79),(R Z1654 u92 92),Z2682,Z4040⟩,⟨Z988,(R u101 Z1932 101),(R u121 Z2941 121),(R Z4150 u120 120)⟩⟩,⟨⟨(R u36 Z156 36),(R u121 Z1268 121),(R (R Z2270 u100 100) u106 106),Z3519⟩,⟨(R Z534 u15 15),Z1527,(R u57 Z2490 57),Z3937⟩,⟨(R u79 Z812 79),(R u36 Z1724 36),Z2765,Z4060⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),Z3105,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1108 85),Z2031,Z3239⟩,⟨Z370,(R Z1340 u92 92),Z2385,Z3757⟩,⟨Z576,Z1586,(R (R Z2615 u59 59) u179 179),Z4004⟩,⟨Z921,(R Z1812 u100 100),Z2830,Z4093⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1167 85),(R Z2112 u106 106),(R (R Z3311 u120 120) u126 126)⟩,⟨(R u65 Z450 65),(R u21 Z1449 21),Z2416,Z3898⟩,⟨(R (R Z669 u69 69) u78 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2648,(R Z4025 u20 20)⟩,⟨(R Z959 u20 20),(R u101 Z1891 101),(R u57 Z2924 57),Z4136⟩⟩,⟨⟨(R u65 Z116 65),Z1219,Z2205,Z3424⟩,⟨Z499,(R u62 Z1504 62),Z2467,(R Z3922 u20 20)⟩,⟨(R u14 Z790 14),(R Z1658 u92 92),(R (R Z2698 u100 100) u120 120),Z4044⟩,⟨Z1025,(R u101 Z1938 101),(R (R u121 Z2945 121) u123 123),(R Z4155 u120 120)⟩⟩,⟨⟨Z175,(R u121 Z1280 121),Z2276,Z3525⟩,⟨(R u79 Z543 79),Z1553,Z2541,Z3983⟩,⟨Z822,(R u42 Z1730 42),(R u62 Z2770 62),Z4066⟩,⟨(R u85 Z1064 85),(R u101 Z1996 101),(R u57 Z3117 57),(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1129,(R (R Z2058 u100 100) u120 120),Z3247⟩,⟨Z402,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2394,Z3774⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u79 Z1591 79),Z2626,(R Z4009 u120 120)⟩,⟨Z925,(R u36 Z1822 36),(R Z2855 u120 120),Z4102⟩⟩,⟨⟨(R u65 Z68 65),Z1180,(R (R (R (R u42 Z2142 42) u46 46) u58 58) u170 170),Z3317⟩,⟨(R u42 Z463 42),(R u21 Z1461 21),Z2425,Z3903⟩,⟨(R (R (R u14 Z694 14) u46 46) u142 142),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u36 Z2653 36),(R Z4029 u20 20)⟩,⟨Z970,(R u101 Z1896 101),(R u57 Z2928 57),Z4141⟩⟩,⟨⟨(R u65 Z127 65),(R Z1232 u120 120),(R Z2219 u123 123),Z3491⟩,⟨Z515,(R u62 Z1513 62),Z2476,Z3927⟩,⟨Z794,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2719 21) 37),Z4049⟩,⟨Z1034,(R u37 Z1960 37),Z3052,Z4161⟩⟩,⟨⟨Z184,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3560⟩,⟨Z547,Z1560,(R (R Z2563 u58 58) u178 178),Z3987⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1762 u100 100) u106 106),(R (R Z2801 u120 120) u126 126),Z4072⟩,⟨(R u85 Z1069 85),Z2011,(R Z3155 u126 126),(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1140 21),Z2064,(R Z3259 u123 123)⟩,⟨Z406,Z1378,(R Z2405 u15 15),Z3817⟩,⟨Z606,Z1597,Z2636,Z4015⟩,⟨Z929,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2869,Z4127⟩⟩,⟨⟨Z88,Z1197,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3322⟩,⟨(R u14 Z471 14),(R u85 Z1484 85),Z2429,Z3910⟩,⟨(R u79 Z772 79),Z1641,(R u36 Z2661 36),Z4034⟩,⟨Z981,Z1905,(R u121 Z2933 121),Z4145⟩⟩,⟨⟨Z139,(R u57 Z1248 57),Z2255,Z3501⟩,⟨Z522,(R u14 Z1517 14),Z2483,Z3933⟩,⟨(R u79 Z808 79),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2745 85) 101),Z4056⟩,⟨(R Z1039 u92 92),(R u37 Z1971 37),(R (R Z3100 u92 92) u123 123),(R Z1039 u92 92)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3661⟩,⟨Z554,(R Z1574 u15 15),Z2589,Z3992⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1773 36),Z2812,Z4076⟩,⟨(R u21 Z1080 21),Z2020,(R (R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64) u190 190),(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u85 Z1104 85),(R u36 Z2028 36),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z346 79),(R Z1337 u92 92),(R (R (R Z2381 u78 78) u106 106) u126 126),Z3689⟩,⟨Z565,Z1583,Z2594,Z4001⟩,⟨(R Z904 u20 20),Z1809,Z2824,Z4088⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1157 85),(R u57 Z2080 57),Z3297⟩,⟨(R u65 Z443 65),(R (R Z1391 u92 92) u123 123),Z2413,Z3866⟩,⟨(R Z616 u92 92),Z1608,(R Z2645 u123 123),(R Z4020 u20 20)⟩,⟨Z954,(R u37 (R Z1888 u5 5) 37),(R (R Z2884 u64 64) u184 184),Z4133⟩⟩,⟨⟨(R u1 Z102 1),Z1213,Z2200,Z3351⟩,⟨(R u42 (R u14 Z478 14) 42),Z1496,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3917⟩,⟨Z777,(R Z1655 u92 92),Z2688,Z4041⟩,⟨Z1016,(R u101 Z1933 101),(R u121 Z2942 121),Z4151⟩⟩,⟨⟨(R u36 Z159 36),(R u121 Z1271 121),(R (R Z2271 u100 100) u106 106),Z3521⟩,⟨(R u79 Z539 79),Z1537,Z2511,Z3939⟩,⟨(R u79 Z813 79),(R u42 (R u36 Z1726 36) 42),Z2766,(R Z4061 u120 120)⟩,⟨(R u85 Z1060 85),(R u101 Z1986 101),(R u62 (R u57 Z3106 57) 62),(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1109 85),Z2035,Z3241⟩,⟨Z372,Z1341,Z2387,Z3767⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u79 Z1587 79),(R (R Z2616 u59 59) u179 179),Z4006⟩,⟨Z922,(R Z1813 u100 100),Z2849,Z4094⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1168 85),(R (R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58) u170 170),(R (R Z3312 u120 120) u126 126)⟩,⟨Z455,(R u21 Z1452 21),(R u79 Z2417 79),Z3899⟩,⟨(R u14 Z674 14),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2649,(R Z4026 u20 20)⟩,⟨Z967,(R u101 Z1892 101),(R u57 Z2925 57),(R Z4137 u120 120)⟩⟩,⟨⟨(R u65 Z117 65),Z1220,Z2207,Z3427⟩,⟨(R (R Z507 u78 78) u106 106),(R u62 Z1507 62),Z2472,Z3923⟩,⟨(R u14 Z791 14),Z1659,Z2700,Z4045⟩,⟨Z1027,(R u101 Z1941 101),(R u121 Z2974 121),Z4156⟩⟩,⟨⟨Z178,Z1282,(R u37 Z2287 37),Z3546⟩,⟨(R u79 Z544 79),Z1554,Z2547,Z3984⟩,⟨Z823,(R u42 Z1732 42),(R u62 Z2771 62),Z4069⟩,⟨(R u85 Z1065 85),(R u101 Z1997 101),(R u57 Z3118 57),(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1130 21),(R (R Z2060 u100 100) u120 120),Z3251⟩,⟨Z403,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2399,Z3810⟩,⟨Z595,Z1592,Z2627,(R Z4010 u120 120)⟩,⟨Z926,(R (R (R u36 Z1839 36) u44 44) u164 164),(R Z2856 u120 120),Z4124⟩⟩,⟨⟨(R u65 Z69 65),Z1182,(R (R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58) u170 170),Z3318⟩,⟨(R u42 (R u14 Z466 14) 42),(R u85 Z1475 85),(R u79 Z2426 79),Z3905⟩,⟨(R (R (R u14 Z697 14) u46 46) u142 142),Z1634,(R u36 Z2655 36),(R (R Z4030 u20 20) u120 120)⟩,⟨Z971,(R u101 Z1898 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4142⟩⟩,⟨⟨(R u65 Z128 65),Z1235,(R Z2220 u123 123),Z3495⟩,⟨Z516,(R u14 Z1514 14),Z2477,Z3930⟩,⟨Z795,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2720 21) 37),Z4050⟩,⟨(R Z1036 u92 92),(R u37 Z1961 37),Z3090,(R Z4162 u120 120)⟩⟩,⟨⟨(R Z189 u100 100),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2307 101),Z3609⟩,⟨Z548,Z1562,(R (R Z2565 u58 58) u178 178),Z3988⟩,⟨(R u21 (R u1 Z847 1) 21),Z1765,(R (R Z2803 u120 120) u126 126),Z4073⟩,⟨(R u85 Z1073 85),(R u36 Z2016 36),(R (R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64) u190 190),(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1142 21),(R u57 (R u42 Z2067 42) 57),(R Z3260 u123 123)⟩,⟨(R u1 Z408 1),Z1381,(R Z2406 u15 15),Z3821⟩,⟨(R Z612 u92 92),(R u79 Z1598 79),Z2639,Z4016⟩,⟨Z930,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2871,Z4128⟩⟩,⟨⟨(R u1 Z90 1),Z1198,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3323⟩,⟨(R u42 (R u14 Z472 14) 42),(R u85 Z1487 85),Z2435,Z3911⟩,⟨(R u79 Z773 79),Z1647,(R u36 Z2664 36),Z4035⟩,⟨Z982,(R u37 Z1906 37),(R u121 Z2934 121),Z4147⟩⟩,⟨⟨Z141,(R u57 Z1251 57),Z2256,Z3505⟩,⟨Z528,(R u62 Z1518 62),Z2484,Z3934⟩,⟨(R u79 Z809 79),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2746 85) 101),Z4057⟩,⟨(R Z1040 u92 92),(R u37 Z1972 37),(R (R Z3101 u92 92) u123 123),(R Z1040 u92 92)⟩⟩,⟨⟨(R u79 Z331 79),Z1331,(R u101 Z2322 101),Z3663⟩,⟨(R u79 Z555 79),(R Z1577 u15 15),Z2590,Z3997⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1774 36),Z2813,Z4078⟩,⟨(R u21 Z1081 21),(R u36 Z2022 36),Z3211,(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1106 85),(R u36 Z2029 36),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z349 u69 69),(R Z1338 u92 92),Z2382,Z3752⟩,⟨Z566,Z1584,Z2610,Z4002⟩,⟨(R Z906 u20 20),Z1810,Z2827,Z4090⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1159 85),(R u121 Z2102 121),Z3300⟩,⟨(R u65 Z447 65),(R (R Z1392 u92 92) u123 123),Z2414,Z3868⟩,⟨(R Z617 u92 92),Z1609,(R Z2646 u123 123),(R Z4021 u20 20)⟩,⟨Z956,(R u101 Z1889 101),(R (R Z2885 u64 64) u184 184),Z4134⟩⟩,⟨⟨(R u1 Z103 1),Z1214,Z2201,Z3352⟩,⟨(R u42 Z479 42),Z1500,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3920⟩,⟨(R u14 Z788 14),Z1656,(R (R Z2694 u100 100) u120 120),Z4042⟩,⟨Z1021,(R u101 Z1935 101),(R u121 Z2943 121),Z4153⟩⟩,⟨⟨(R Z162 u20 20),(R u121 Z1274 121),(R (R Z2273 u100 100) u106 106),Z3522⟩,⟨Z541,(R (R Z1550 u78 78) u126 126),(R u121 Z2516 121),(R Z3981 u20 20)⟩,⟨Z820,(R u42 (R u36 Z1727 36) 42),(R u62 Z2767 62),Z4062⟩,⟨(R u85 Z1061 85),(R u101 Z1987 101),(R u62 (R u57 Z3111 57) 62),(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1111 85),Z2046,Z3245⟩,⟨Z400,Z1353,Z2388,Z3769⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1588,(R (R Z2618 u59 59) u179 179),Z4007⟩,⟨Z923,(R Z1814 u100 100),Z2850,(R Z4096 u120 120)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1170 85),(R (R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58) u170 170),(R (R Z3314 u120 120) u126 126)⟩,⟨Z459,(R u21 Z1456 21),(R u79 Z2418 79),(R Z3900 u20 20)⟩,⟨(R u14 Z677 14),(R (R Z1630 u64 64) u160 160),(R u36 Z2650 36),(R Z4027 u20 20)⟩,⟨Z968,(R u101 Z1894 101),(R u57 Z2926 57),Z4138⟩⟩,⟨⟨(R u65 Z118 65),Z1222,Z2214,Z3430⟩,⟨(R (R Z510 u78 78) u106 106),(R u62 (R u14 Z1510 14) 62),Z2474,Z3924⟩,⟨(R u14 Z792 14),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2710 21) 37),(R Z4046 u120 120)⟩,⟨Z1028,Z1957,(R u121 Z2976 121),Z4157⟩⟩,⟨⟨Z179,Z1288,(R u37 Z2290 37),Z3550⟩,⟨(R u79 Z545 79),Z1557,Z2560,Z3985⟩,⟨Z830,Z1757,Z2776,Z4070⟩,⟨(R u85 Z1066 85),(R u101 Z1998 101),(R u121 Z3143 121),(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1131 21),(R (R Z2062 u100 100) u120 120),Z3252⟩,⟨Z404,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2403,Z3813⟩,⟨Z598,(R u79 Z1595 79),Z2630,Z4011⟩,⟨Z927,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2862,Z4125⟩⟩,⟨⟨(R u65 Z70 65),Z1191,Z2170,Z3319⟩,⟨(R u42 Z469 42),(R u85 Z1481 85),(R u79 Z2427 79),Z3908⟩,⟨(R u79 Z760 79),Z1636,Z2658,(R Z4031 u20 20)⟩,⟨Z972,(R u101 Z1901 101),(R u121 Z2931 121),Z4143⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1239 57),(R Z2221 u123 123),Z3496⟩,⟨Z520,(R u62 Z1515 62),Z2478,Z3931⟩,⟨Z796,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101),Z4052⟩,⟨(R Z1037 u92 92),(R u37 Z1969 37),Z3095,(R Z4164 u120 120)⟩⟩,⟨⟨(R Z190 u100 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3610⟩,⟨(R u79 Z550 79),Z1566,(R (R Z2567 u58 58) u178 178),Z3990⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1770 36),Z2806,Z4074⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u36 Z2017 36),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u21 Z1144 21),(R u57 (R u42 Z2070 42) 57),(R Z3262 u123 123)⟩,⟨(R u1 Z414 1),Z1384,(R Z2408 u15 15),Z3823⟩,⟨Z613,(R u79 Z1599 79),(R Z2641 u123 123),(R Z4017 u20 20)⟩,⟨Z932,(R u37 Z1873 37),Z2872,(R Z4129 u120 120)⟩⟩,⟨⟨(R u1 Z91 1),Z1202,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3325⟩,⟨(R u42 Z474 42),(R u85 Z1488 85),Z2444,Z3913⟩,⟨(R u79 Z774 79),Z1648,Z2675,Z4036⟩,⟨Z983,(R u37 Z1908 37),(R u121 Z2939 121),Z4148⟩⟩,⟨⟨(R u36 Z148 36),Z1256,Z2259,Z3506⟩,⟨Z532,(R u62 (R u14 Z1519 14) 62),Z2486,Z3935⟩,⟨(R u79 Z810 79),Z1712,Z2753,Z4058⟩,⟨(R Z1041 u92 92),(R u37 Z1974 37),(R (R Z3102 u92 92) u123 123),(R Z1041 u92 92)⟩⟩,⟨⟨(R u79 Z334 79),Z1333,(R (R (R Z2378 u78 78) u106 106) u126 126),Z3665⟩,⟨(R u79 Z556 79),(R Z1579 u15 15),Z2591,Z3998⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1775 36),Z2814,Z4083⟩,⟨(R u21 Z1083 21),(R u36 Z2023 36),Z3227,(R u21 Z1083 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1107 85),(R u36 Z2030 36),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z353,Z1339,Z2383,Z3756⟩,⟨Z567,(R u79 Z1585 79),Z2613,Z4003⟩,⟨Z920,Z1811,Z2829,Z4092⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1166 85),(R u121 Z2106 121),Z3309⟩,⟨(R u65 Z449 65),(R Z1393 u123 123),(R u79 Z2415 79),Z3895⟩,⟨(R u79 Z656 79),Z1620,Z2647,(R Z4024 u20 20)⟩,⟨(R Z957 u20 20),(R u101 Z1890 101),(R u57 Z2923 57),Z4135⟩⟩,⟨⟨(R u1 Z104 1),Z1216,Z2203,Z3422⟩,⟨Z488,(R u14 Z1503 14),Z2466,Z3921⟩,⟨(R u14 Z789 14),(R Z1657 u92 92),(R (R Z2696 u100 100) u120 120),Z4043⟩,⟨Z1022,(R u101 Z1937 101),(R u121 Z2944 121),(R Z4154 u120 120)⟩⟩,⟨⟨Z172,(R u121 Z1277 121),(R (R Z2275 u100 100) u106 106),Z3524⟩,⟨Z542,(R (R Z1551 u78 78) u126 126),Z2537,(R Z3982 u20 20)⟩,⟨Z821,(R u42 Z1729 42),(R u62 Z2768 62),Z4064⟩,⟨(R u85 Z1062 85),(R u101 Z1995 101),(R u62 (R u57 Z3112 57) 62),(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1112 85),Z2052,Z3246⟩,⟨Z401,Z1358,Z2390,Z3773⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u79 Z1589 79),(R (R Z2619 u59 59) u179 179),Z4008⟩,⟨Z924,(R u36 Z1819 36),Z2852,Z4098⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1171 85),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R (R Z3316 u120 120) u126 126)⟩,⟨(R u14 Z460 14),(R u21 Z1458 21),Z2420,Z3901⟩,⟨(R u14 Z683 14),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2652,(R Z4028 u20 20)⟩,⟨Z969,(R u101 Z1895 101),(R u57 Z2927 57),Z4140⟩⟩,⟨⟨(R u65 Z126 65),Z1225,(R Z2217 u123 123),Z3488⟩,⟨Z512,(R u14 Z1512 14),Z2475,Z3925⟩,⟨(R u14 Z793 14),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2716 21) 37),Z4047⟩,⟨Z1031,Z1958,(R u121 Z2981 121),Z4160⟩⟩,⟨⟨Z181,Z1305,(R (R Z2299 u46 46) u173 173),Z3557⟩,⟨Z546,Z1558,(R (R Z2562 u58 58) u178 178),Z3986⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1760 u100 100) u106 106),Z2798,Z4071⟩,⟨(R u85 Z1068 85),(R u101 Z2000 101),(R u121 Z3144 121),(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1133 21),(R (R Z2063 u100 100) u120 120),(R Z3258 u123 123)⟩,⟨Z405,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2404 u15 15),Z3816⟩,⟨Z604,(R u79 Z1596 79),Z2632,Z4012⟩,⟨Z928,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2863,Z4126⟩⟩,⟨⟨(R u65 Z71 65),Z1192,Z2188,Z3321⟩,⟨(R u14 Z470 14),(R u85 Z1482 85),(R u79 Z2428 79),Z3909⟩,⟨(R u79 Z771 79),Z1640,(R u36 Z2659 36),(R Z4033 u20 20)⟩,⟨Z980,(R u101 (R Z1904 u69 69) 101),(R u121 Z2932 121),(R Z4144 u120 120)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1242 57),(R Z2222 u123 123),Z3500⟩,⟨Z521,(R u62 (R u14 Z1516 14) 62),Z2480,Z3932⟩,⟨Z797,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101),Z4055⟩,⟨Z1038,(R u37 Z1970 37),(R Z3099 u123 123),Z4166⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R (R Z1313 u58 58) u154 154),(R u101 Z2317 101),Z3613⟩,⟨(R u79 Z551 79),Z1571,Z2588,Z3991⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1771 36),Z2811,(R Z4075 u120 120)⟩,⟨(R u21 Z1078 21),Z2019,(R (R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64) u190 190),(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1154 u151 151),(R u57 (R u42 Z2074 42) 57),(R Z3263 u123 123)⟩,⟨(R u65 Z434 65),(R (R Z1389 u92 92) u123 123),Z2409,Z3825⟩,⟨(R Z614 u92 92),Z1601,(R Z2642 u123 123),(R Z4018 u20 20)⟩,⟨Z934,(R u37 Z1875 37),(R (R Z2880 u64 64) u184 184),Z4130⟩⟩,⟨⟨(R u1 Z92 1),(R Z1203 u20 20),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3327⟩,⟨(R u42 Z475 42),(R u85 Z1490 85),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),(R Z3914 u120 120)⟩,⟨(R u79 Z775 79),(R Z1653 u92 92),Z2677,Z4037⟩,⟨Z985,(R u37 Z1911 37),(R u121 Z2940 121),Z4149⟩⟩,⟨⟨(R u36 Z150 36),(R u121 Z1265 121),Z2268,Z3517⟩,⟨(R Z533 u15 15),(R u62 (R u14 Z1520 14) 62),Z2488,(R Z3936 u120 120)⟩,⟨(R u79 Z811 79),(R u42 (R u36 Z1723 36) 42),(R u62 Z2764 62),Z4059⟩,⟨(R u21 Z1050 21),(R Z1983 u167 167),(R (R Z3103 u92 92) u123 123),(R u21 Z1050 21)⟩⟩,⟨⟨(R u79 Z343 79),(R Z1335 u92 92),(R (R Z2379 u78 78) u126 126),Z3668⟩,⟨(R u79 Z557 79),Z1580,Z2592,Z3999⟩,⟨Z883,Z1785,Z2815,Z4084⟩,⟨(R u21 Z1085 21),Z2025,Z3231,(R u21 Z1085 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
