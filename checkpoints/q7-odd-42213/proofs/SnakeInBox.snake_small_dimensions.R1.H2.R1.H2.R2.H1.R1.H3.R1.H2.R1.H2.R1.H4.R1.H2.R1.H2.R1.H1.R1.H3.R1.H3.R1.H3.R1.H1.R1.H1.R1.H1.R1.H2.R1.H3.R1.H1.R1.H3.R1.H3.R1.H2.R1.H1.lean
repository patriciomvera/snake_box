import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2722917 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772221512) (lf 57349) (lf 57349)) (lf 15906218125) (lf 188022327492678) (lf 17249067233)) (node (lf 918828891648401540) (lf 68723570745373) (lf 9298167940976811278492) (lf 3490121)) (node (lf 1761427) (lf 55531042021381) (lf 1044961022799544484) (lf 3539325)) (node (lf 15100813457) (lf 14027432077) (lf 1007715) (lf 139648580960286))) (node (node (node (lf 9463472261) (lf 136353804124246) (lf 9463472261) (lf 9463472261)) (lf 8781505959783715618958) (lf 119311307448473) (lf 3178761)) (node (lf 1204243) (lf 9298010295745849426076) (lf 140202833862871) (lf 3408215)) (node (lf 17044376608787) (lf 1630279) (lf 7047258185) (lf 15771762704)) (node (lf 125905424130181) (lf 14966989007) (lf 17181909224) (lf 1376323))) (node (node (node (lf 1368199) (lf 16912449643) (lf 1368199) (lf 1368199)) (lf 12148170899) (lf 104576584825608357357961242) (lf 3178789)) (node (lf 46731190509573) (lf 17114325151) (lf 123710025179297) (lf 3539301)) (node (lf 8117414157133615939724) (lf 12101532530700077023300) (lf 1925347) (lf 136349643374616)) (node (lf 128104984289447) (lf 1008921229322191048) (lf 2072701) (lf 117659824472116))) (node (node (lf 110511187370117) (lf 103366241058964) (lf 139103322218715) (lf 3391797)) (node (lf 117108525670533) (lf 1597507) (lf 9445746397715736690848) (lf 3375481)) (node (lf 18144022437905) (lf 1695939) (lf 1957999) (lf 136349911810076)) (node (lf 1532077) (lf 51132995510293) (lf 2089087) (lf 15301640259)))) (node (node (node (node (lf 1204357) (lf 117661971955796) (lf 1204357) (lf 1204357)) (lf 4228259887) (lf 999917878962176198) (lf 17249018081)) (node (lf 87420906365063) (lf 16980091067) (lf 52232909938719) (lf 3260747)) (node (lf 1761415) (lf 117111747322053) (lf 1612349146718289990) (lf 3441023)) (node (lf 417827) (lf 14832738445) (lf 811059) (lf 1597475))) (node (node (node (lf 10000375941) (lf 1835115) (lf 10000375941) (lf 10000375941)) (lf 11879702697) (lf 136904298930329) (lf 3358995)) (node (lf 10403094675) (lf 1432179320012783646) (lf 140202833862815) (lf 3539287)) (node (lf 102815008792731) (lf 47833655336967) (lf 128108474212521) (lf 10200834072)) (node (lf 1026915284316102788) (lf 16040714439) (lf 2056315) (lf 14362673238))) (node (node (node (lf 40133852209159) (lf 138555109113976) (lf 40133852209159) (lf 40133852209159)) (lf 4094074931) (lf 9224371956933029675162) (lf 3227943)) (node (lf 99516071190675) (lf 17248542897) (lf 123709890961617) (lf 3457383)) (node (lf 52231030448159) (lf 128107668971721) (lf 7315693645) (lf 10469269532)) (node (lf 792726454291169416) (lf 5839167571) (lf 1711436586065690684) (lf 15772057652))) (node (node (lf 110512261243017) (lf 8120606745) (lf 123709890928845) (lf 3309885)) (node (lf 7822122132367603810436) (lf 811075) (lf 128658163130562) (lf 3473785)) (node (lf 10805829785) (lf 1925339) (lf 8523735119) (lf 11275583518)) (node (lf 1417261) (lf 12544200348022960848916) (lf 1720444884026638398) (lf 1597547)))) (node (node (node (node (lf 1597587) (lf 15772319828) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 136904298930391) (lf 3227907)) (node (lf 927837190414786694) (lf 12685058205) (lf 69825364418591) (lf 3457359)) (node (lf 2214797321) (lf 125907571875973) (lf 1908841) (lf 83572547584016)) (node (lf 55528894275589) (lf 6376005711) (lf 2056403) (lf 1835043))) (node (node (node (lf 13221666949) (lf 17047486590) (lf 13221666949) (lf 13221666949)) (lf 11879653521) (lf 9150562459341049888920) (lf 3408153)) (node (lf 46730922074131) (lf 1564847) (lf 140202699514015) (lf 3211615)) (node (lf 981886983818403986) (lf 98530627489893313900199942) (lf 136355079848104) (lf 13087473688)) (node (lf 1324083581831888902) (lf 1712209) (lf 8523833435) (lf 1925288))) (node (node (lf 9740205138888510980100) (lf 4094074901) (lf 68725718605853) (lf 3195179)) (node (lf 117110136283283) (lf 17248526497) (lf 123709890896033) (lf 3375473)) (node (lf 10551960982613844549646) (lf 8560262142083443769480) (lf 68726792429645) (lf 13087506460)) (node (lf 1044931881915941000) (lf 5839151123) (lf 141304224768221) (lf 13422362691))) (node (node (lf 42333143965709) (lf 12685107355) (lf 123709890863261) (lf 3178821)) (node (lf 1253523) (lf 1859779) (lf 13134568226422340206628) (lf 3187075)) (node (lf 15100813471) (lf 6241787981) (lf 140203773255855) (lf 116558836432926)) (node (lf 4094009381) (lf 990910679573217428) (lf 1153061709118423230) (lf 16913031292)))) (node (node (node (node (lf 2483101701) (lf 15034138710) (lf 2483101701) (lf 2483101701)) (lf 12819226791) (lf 123709622493385) (lf 3350935)) (node (lf 6493974569610265067656) (lf 16980091037) (lf 123710025195735) (lf 3473749)) (node (lf 14563877013) (lf 8412670172896167502018) (lf 991337) (lf 116557896908816)) (node (lf 95119098552453) (lf 7449862223) (lf 1728691) (lf 16643981347))) (node (node (node (lf 4764803079) (lf 138553766936676) (lf 4764803079) (lf 4764803079)) (lf 3557187603) (lf 6376104027) (lf 3391773)) (node (lf 29139004497941) (lf 17114325167) (lf 123710025212113) (lf 3391845)) (node (lf 85837127663781805736230924) (lf 963883583311200390) (lf 876643) (lf 15033630744)) (node (lf 11745419399) (lf 123709085573321) (lf 16980599003) (lf 12080144436))) (node (node (lf 110512261111943) (lf 103915996881045) (lf 68725718491165) (lf 3178801)) (node (lf 99516071190661) (lf 140750240579744) (lf 9445746397716005191888) (lf 3482023)) (node (lf 8191210140627843104910) (lf 1695949) (lf 130307497500845) (lf 15033663516)) (node (lf 483363) (lf 14698602707) (lf 1153060609606910140) (lf 14362001475))) (node (node (lf 112710479126669) (lf 68723570860085) (lf 139103053717661) (lf 3375433)) (node (lf 14429659271) (lf 55531042054213) (lf 130307766132901) (lf 3416479)) (node (lf 123705863938193) (lf 7315628109) (lf 1657385143260479568) (lf 10604077086)) (node (lf 12685025453) (lf 1761367) (lf 141304359002337) (lf 117661166649416))))) (node (node (node (node (node (lf 155655) (lf 136352864600136) (lf 155655) (lf 155655)) (lf 8707709976289488437388) (lf 188022797295686) (lf 141304224751841)) (node (lf 918828892453732493) (lf 11658617006051033448476) (lf 9298154428528259072156) (lf 3162443)) (node (lf 1302663) (lf 97926090784102505085681668) (lf 1062975421309026468) (lf 3359103)) (node (lf 8264866511433774596240) (lf 14832738501) (lf 1007699) (lf 1376291))) (node (node (node (lf 10000343173) (lf 138552827412566) (lf 10000343173) (lf 10000343173)) (lf 1450033) (lf 136903762026649) (lf 3227913)) (node (lf 3422724115) (lf 1564735) (lf 123710025162911) (lf 3424599)) (node (lf 32437673631771) (lf 47834058006599) (lf 8121032777) (lf 136349106503696)) (node (lf 125906229502117) (lf 16040730831) (lf 17181909208) (lf 1597608))) (node (node (node (lf 1630343) (lf 16913358972) (lf 1630343) (lf 1630343)) (lf 1532083) (lf 14967087323) (lf 3227941)) (node (lf 46732801187861) (lf 12819341489) (lf 141302345490641) (lf 3359079)) (node (lf 8117414157133615890572) (lf 12101532526851584983048) (lf 2056427) (lf 138548666662936)) (node (lf 128104447402121) (lf 941365585509941392) (lf 68727732019293) (lf 15033860148))) (node (node (lf 110512261111941) (lf 1564851) (lf 123709890977949) (lf 3424565)) (node (lf 117110136348821) (lf 565315) (lf 9445746396616225063072) (lf 3408249)) (node (lf 18143888220177) (lf 1794255) (lf 1040495) (lf 138548935098396)) (node (lf 1532079) (lf 1531274456545771588) (lf 1720444884832075870) (lf 15302418532)))) (node (node (node (node (lf 1597573) (lf 15034122324) (lf 1597573) (lf 1597573)) (lf 7449485359) (lf 123709622509781) (lf 1157564759124410592)) (node (lf 113809185431687) (lf 103916399665309) (lf 69825364451359) (lf 3293515)) (node (lf 963857191877623942) (lf 125907840344261) (lf 1612349146718289958) (lf 3473791)) (node (lf 811043) (lf 15906480269) (lf 679987) (lf 13422362659))) (node (node (node (lf 11074117765) (lf 1925344) (lf 11074117765) (lf 11074117765)) (lf 11879702673) (lf 136903761928345) (lf 3391763)) (node (lf 14161191059) (lf 1564859) (lf 140202699612375) (lf 3391835)) (node (lf 120407194837147) (lf 4899528711) (lf 136904835670185) (lf 11275534360)) (node (lf 1026919682631049348) (lf 13893165199) (lf 8523849851) (lf 1835176))) (node (node (node (lf 13745036271621) (lf 139654620758136) (lf 13745036271621) (lf 13745036271621)) (lf 3557187621) (lf 1810525) (lf 3260711)) (node (lf 117108257235091) (lf 17248542881) (lf 141302345474265) (lf 3506535)) (node (lf 52228882915343) (lf 8560262142083443769540) (lf 7315693613) (lf 11275567132)) (node (lf 1044931881915957412) (lf 6107603027) (lf 1711436586065559612) (lf 136351522422836))) (node (node (lf 7379382255801213173892) (lf 4228358203) (lf 139103322218709) (lf 3211583)) (node (lf 7822230220957885309074) (lf 1614019) (lf 1876069) (lf 3506553)) (node (lf 123705863954585) (lf 1053962173398220994) (lf 8523735087) (lf 98966650126366)) (node (lf 3288703013) (lf 1531274456545656852) (lf 14093884496544365527102) (lf 1925315)))) (node (node (node (node (lf 106662426886276) (lf 136353669906516) (lf 106662426886276) (lf 106662426886276)) (lf 11879702695) (lf 123709622509721) (lf 3252619)) (node (lf 26939175854089) (lf 16980091061) (lf 69825364353055) (lf 3375445)) (node (lf 1261025489527668744) (lf 125908377247941) (lf 860261) (lf 11275468816)) (node (lf 10773132750418740527108) (lf 6375989319) (lf 2056371) (lf 15301640227))) (node (node (node (lf 13221798021) (lf 15301697636) (lf 13221798021) (lf 13221798021)) (lf 797232803100295312) (lf 9150593986187843141784) (lf 3473689)) (node (lf 29139004465171) (lf 1564831) (lf 8265145767599913156766) (lf 3318163)) (node (lf 1286173) (lf 118211393167559) (lf 1925227) (lf 109961363914776)) (node (lf 11745435815) (lf 5436465225) (lf 8523833403) (lf 16644374648))) (node (node (lf 9740205143286557491204) (lf 3557072917) (lf 68725718556749) (lf 3244331)) (node (lf 86321931657349) (lf 17248428193) (lf 141302345474209) (lf 3408241)) (node (lf 10805829787) (lf 8560262142083443753096) (lf 68726792429613) (lf 109961632350236)) (node (lf 385069) (lf 14430150867) (lf 139105067180253) (lf 13423370312))) (node (node (lf 9887797121271134789636) (lf 16845873339) (lf 139103322218653) (lf 3227973)) (node (lf 10671562887) (lf 1613893) (lf 13134550210374361710628) (lf 3219847)) (node (lf 10805813401) (lf 7315529805) (lf 139654017663182) (lf 117658348077086)) (node (lf 7315234853) (lf 972894631594852500) (lf 1153061708313116862) (lf 17046683715)))) (node (node (node (node (lf 4630585349) (lf 125358687682646) (lf 4630585349) (lf 4630585349)) (lf 16040452263) (lf 136904298930389) (lf 3416479)) (node (lf 7674638256168252850316) (lf 103915996946589) (lf 140202833862875) (lf 3490133)) (node (lf 119307817394325) (lf 7822338331541218279556) (lf 860233) (lf 117657408552976)) (node (lf 125905692598437) (lf 7449731087) (lf 137454121795762) (lf 16912449571))) (node (node (node (lf 4765048839) (lf 139653278580836) (lf 4765048839) (lf 4765048839)) (lf 11289668610479358230546) (lf 6241869907) (lf 3440925)) (node (lf 46731190542357) (lf 17114325151) (lf 141302345490653) (lf 3424613)) (node (lf 103914654638235) (lf 1646665) (lf 1007723) (lf 125354526933016)) (node (lf 95668787273862) (lf 123709085573265) (lf 16980598971) (lf 13087703092))) (node (node (lf 92918464454789) (lf 103366241173668) (lf 12839352759550854397980) (lf 3277107)) (node (lf 117108257235077) (lf 1153025970829394080) (lf 8302034753247350751392) (lf 3359091)) (node (lf 1318945) (lf 1679555) (lf 139104127393965) (lf 125354795368476)) (node (lf 876603) (lf 1744981) (lf 1153060609606779068) (lf 14362894422))) (node (node (lf 112711552868493) (lf 68723570860061) (lf 139103053652125) (lf 3408201)) (node (lf 1761433) (lf 46734143692805) (lf 130307497435301) (lf 3441021)) (node (lf 15100813469) (lf 14027432133) (lf 1657385143260479536) (lf 15771877406)) (node (lf 15906250925) (lf 52232641470535) (lf 17249067261) (lf 15034024008))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138551887888456) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433647) (lf 1540282755446358086) (lf 17249050873)) (node (lf 918828892453707908) (lf 12685107381) (lf 1826911) (lf 3195211)) (node (lf 14429708423) (lf 97926681079912863791333380) (lf 1062977070777794724) (lf 3383707)) (node (lf 303139) (lf 15906480325) (lf 1007667) (lf 12080021539))) (node (node (node (lf 11074084997) (lf 139652339056726) (lf 11074084997) (lf 11074084997)) (lf 3288719377) (lf 136904298930377) (lf 3326221)) (node (lf 10109185075051814354963) (lf 69823216705567) (lf 140202833862863) (lf 3473751)) (node (lf 50029859676187) (lf 5302198343) (lf 136904835899593) (lf 85772107743256)) (node (lf 125905692565637) (lf 14027448463) (lf 16712007896) (lf 13423149128))) (node (node (node (lf 1122313) (lf 17046683755) (lf 1122313) (lf 1122313)) (lf 1466515) (lf 14832853147) (lf 3309861)) (node (lf 46732801122309) (lf 12819341473) (lf 123710025113761) (lf 3408231)) (node (lf 1302559) (lf 12101532530700077023240) (lf 1941613) (lf 139648178307096)) (node (lf 128104984289445) (lf 1008921229322190992) (lf 68726792364093) (lf 125356405981236))) (node (node (lf 92919001391241) (lf 1564839) (lf 139103053766869) (lf 3522869)) (node (lf 117110136283269) (lf 581699) (lf 1859683) (lf 3424633)) (node (lf 88521357631641) (lf 1925327) (lf 909391) (lf 139648446742556)) (node (lf 1925295) (lf 1531274456545771540) (lf 1720444884832075838) (lf 876611)))) (node (node (node (node (lf 1204359) (lf 125358553464916) (lf 1204359) (lf 1204359)) (lf 4228243495) (lf 136903762043093) (lf 3162371)) (node (lf 96217938927759) (lf 139100906021045) (lf 69825364418639) (lf 3342667)) (node (lf 1253401) (lf 125908377215173) (lf 1612345847780524070) (lf 3506559)) (node (lf 1351717) (lf 8707854109071898083468) (lf 1666398938913718322) (lf 14227767331))) (node (node (node (lf 13221601413) (lf 16644833400) (lf 13221601413) (lf 13221601413)) (lf 11879686313) (lf 9150593986187843240136) (lf 3522835)) (node (lf 1269907) (lf 12819325087) (lf 140202699579599) (lf 3178845)) (node (lf 837756402579759250) (lf 5839118407) (lf 136355080077512) (lf 98966247473176)) (node (lf 1368103) (lf 16040845519) (lf 8389615707) (lf 15302197348))) (node (node (node (lf 40133852209157) (lf 139654889193596) (lf 40133852209157) (lf 40133852209157)) (lf 29140480991253) (lf 68725718605909) (lf 3309863)) (node (lf 99516339626131) (lf 12685025441) (lf 123709890961569) (lf 3539303)) (node (lf 52231030431771) (lf 7969930299079227113608) (lf 8389501005) (lf 98966515908636)) (node (lf 1044928033423917192) (lf 5704933395) (lf 14020088513050138345532) (lf 138550545711156))) (node (node (lf 7379454317793297612932) (lf 12819341499) (lf 123709890928797) (lf 3350935)) (node (lf 7822230220957885309060) (lf 1630403) (lf 59930162520133) (lf 3539321)) (node (lf 10805829777) (lf 1679437) (lf 8523735119) (lf 13087522846)) (node (lf 4094042157) (lf 121510330671253) (lf 1153061709118554334) (lf 16643981379)))) (node (node (node (node (lf 1089541) (lf 138552693194836) (lf 1089541) (lf 1089541)) (lf 12819243183) (lf 136903762043081) (lf 3293443)) (node (lf 82208726765350394861289480) (lf 12684992669) (lf 12913148743045081579550) (lf 3391829)) (node (lf 10805780629) (lf 117111747289221) (lf 8121032805) (lf 98965710602256)) (node (lf 10773348923200854310916) (lf 7449731143) (lf 1859795) (lf 876579))) (node (node (node (lf 7231862348606289805445) (lf 15772450916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1466419) (lf 9150593986187708924056) (lf 3490073)) (node (lf 46731190509587) (lf 2089151) (lf 9371954918371161129118) (lf 3514795)) (node (lf 51131384569883) (lf 927851487757353094) (lf 893035) (lf 116558433779736)) (node (lf 96218610196615) (lf 5436448841) (lf 114248139091603012690067514) (lf 16912810108))) (node (node (lf 92918464454791) (lf 33538661720085) (lf 51132995575837) (lf 3309867)) (node (lf 99516339658901) (lf 104466222547104) (lf 141302345441489) (lf 3441009)) (node (lf 14966595743) (lf 745539) (lf 139104127590605) (lf 116558702215196)) (node (lf 483375) (lf 14698586323) (lf 141304224522429) (lf 14227767363))) (node (node (lf 86321394720901) (lf 9224227824150620029082) (lf 139103053717709) (lf 3342661)) (node (lf 1302681) (lf 46734412161093) (lf 13134568226422339960868) (lf 3375485)) (node (lf 123705863938201) (lf 6241755205) (lf 131407344681134) (lf 15033679902)) (node (lf 7315365933) (lf 990909030104334484) (lf 1148555359906676926) (lf 17047249022)))) (node (node (node (node (lf 4630683653) (lf 14362173526) (lf 4630683653) (lf 4630683653)) (lf 16040583343) (lf 123709622493337) (lf 3547567)) (node (lf 7674638256168252850312) (lf 139100905971885) (lf 123710025195679) (lf 3539285)) (node (lf 119307817394313) (lf 8412634141899923931268) (lf 8121032777) (lf 15033565200)) (node (lf 99517145063557) (lf 100949364644900102929432590) (lf 2039929) (lf 17046683683))) (node (node (node (lf 9597689991) (lf 16643981419) (lf 9597689991) (lf 9597689991)) (lf 1482931) (lf 8255152219) (lf 3522845)) (node (lf 46730922074117) (lf 12819226783) (lf 123710025212065) (lf 3457381)) (node (lf 6936696433977169445004) (lf 44535120453701) (lf 1941739) (lf 10201423896)) (node (lf 97318121824421) (lf 123709085556937) (lf 17114816731) (lf 109963242962996))) (node (node (lf 110510650499205) (lf 103366241173652) (lf 12839492372788972978204) (lf 3309875)) (node (lf 117110136316053) (lf 140750240481440) (lf 9445746397716005191840) (lf 3391859)) (node (lf 18144022470681) (lf 1794253) (lf 1067481769849749676) (lf 10469859356)) (node (lf 10994736881380318609442) (lf 51132995625029) (lf 1139548160517701820) (lf 1835075))) (node (node (lf 112711552966797) (lf 68723570810925) (lf 9298167940976811344076) (lf 3424585)) (node (lf 1302675) (lf 55530236715013) (lf 1062977070778040516) (lf 3473789)) (node (lf 10805780625) (lf 14832771277) (lf 1657385142991847472) (lf 136350046027806)) (node (lf 15906218149) (lf 1540282755446358086) (lf 141304358969569) (lf 125357748158536))))) (node (node (node (node (node (lf 1106053) (lf 139651399532616) (lf 1106053) (lf 1106053)) (lf 3288719399) (lf 14967054551) (lf 17249050849)) (node (lf 43432789811215) (lf 12685107357) (lf 69825364451415) (lf 3244363)) (node (lf 1761439) (lf 97926681115943859833552900) (lf 6644359207) (lf 3408255)) (node (lf 319523) (lf 13758931085) (lf 811091) (lf 548899))) (node (node (node (lf 13221568645) (lf 15302656100) (lf 13221568645) (lf 13221568645)) (lf 1369121227842879504) (lf 123709622395033) (lf 3522833)) (node (lf 1220755) (lf 69823216607263) (lf 123710025097375) (lf 3490135)) (node (lf 32437673615379) (lf 5839069255) (lf 136904835899561) (lf 86871619387416)) (node (lf 125906229436549) (lf 14966972615) (lf 140754200363224) (lf 14228455508))) (node (node (node (lf 13745036271623) (lf 17047576702) (lf 13745036271623) (lf 13745036271623)) (lf 1482805) (lf 14698569883) (lf 3326245)) (node (lf 86321931657363) (lf 12819243169) (lf 141302345490593) (lf 3424615)) (node (lf 52229017165851) (lf 12101532530700077006856) (lf 8389501029) (lf 86871887822876)) (node (lf 128104447385737) (lf 1728595) (lf 1711436586065690716) (lf 12080472116))) (node (node (lf 110512261177481) (lf 12752142502) (lf 121510733455517) (lf 3178813)) (node (lf 6641530511650192507012) (lf 680003) (lf 827491) (lf 3449251)) (node (lf 10805829789) (lf 1794243) (lf 909359) (lf 10603487262)) (node (lf 128655344124076) (lf 1531270608053633044) (lf 1720444884831944766) (lf 1925187)))) (node (node (node (node (lf 1597575) (lf 14227955796) (lf 1597575) (lf 1597575)) (lf 7449468967) (lf 123709622509769) (lf 3187075)) (node (lf 927828394321764486) (lf 12685058221) (lf 52232641437727) (lf 3359055)) (node (lf 1677893641) (lf 117111478853765) (lf 1612349146718060582) (lf 3539327)) (node (lf 55528894341157) (lf 1695823) (lf 2056419) (lf 14362001443))) (node (node (node (lf 11074183301) (lf 16913268860) (lf 11074183301) (lf 11074183301)) (lf 11879686289) (lf 8265118743802991411352) (lf 3375385)) (node (lf 1220629) (lf 17114325179) (lf 140202699579551) (lf 3277149)) (node (lf 981871590655615122) (lf 5839052807) (lf 128108407095464) (lf 10201096216)) (node (lf 3154436103) (lf 16040714383) (lf 8389615675) (lf 1376363))) (node (node (lf 40133852274697) (lf 4094074917) (lf 51133398294557) (lf 3162411)) (node (lf 117108525670547) (lf 17248526513) (lf 141302345474257) (lf 3285391)) (node (lf 10551960966121102983182) (lf 8560262138234951729288) (lf 8389500973) (lf 10469531676)) (node (lf 1044931881915957384) (lf 6107619411) (lf 1711436585126035516) (lf 139650057355316))) (node (node (lf 24740957921293) (lf 12685107379) (lf 139103322218701) (lf 3547567)) (node (lf 10671562899) (lf 1728707) (lf 13134568226422340206660) (lf 3162491)) (node (lf 123705863954577) (lf 5436448837) (lf 8523735087) (lf 109961766567966)) (node (lf 7315267629) (lf 990910679573217476) (lf 1153061709118554302) (lf 16644595832)))) (node (node (node (node (lf 872488965) (lf 139652204838996) (lf 872488965) (lf 872488965)) (lf 16040468655) (lf 136903762043033) (lf 3326211)) (node (lf 114910844559497) (lf 16980091053) (lf 12913288357382577569822) (lf 3424597)) (node (lf 10268876937) (lf 125908377182341) (lf 7047258185) (lf 13087408144)) (node (lf 99517413531813) (lf 5302181903) (lf 1859763) (lf 1925155))) (node (node (node (lf 1105927) (lf 136354743648356) (lf 1105927) (lf 1105927)) (lf 3959857203) (lf 1794139) (lf 3522841)) (node (lf 46732801122323) (lf 12819226783) (lf 9371950412022486253726) (lf 3375461)) (node (lf 85837127663781805736280084) (lf 963880284776317062) (lf 909419) (lf 117657945423896)) (node (lf 11342766215) (lf 5436416017) (lf 17114833147) (lf 17047027838))) (node (node (lf 92919001325703) (lf 11363464594523139899412) (lf 68725718556701) (lf 3326251)) (node (lf 117108525703317) (lf 140750240579760) (lf 141302345441441) (lf 3457393)) (node (lf 12819095707) (lf 12175328519692063703106) (lf 139104127590573) (lf 117658213859356)) (node (lf 876591) (lf 14295916691) (lf 1153060609606910172) (lf 14228676692))) (node (node (lf 95118293082253) (lf 1548349) (lf 121510330736797) (lf 3227975)) (node (lf 1253511) (lf 55530505183301) (lf 130307766132933) (lf 3391869)) (node (lf 10805813393) (lf 7315497029) (lf 7449976913) (lf 125354929586206)) (node (lf 11879686309) (lf 990910679573102740) (lf 141304359002361) (lf 116561655005256)))) (node (node (node (node (lf 4630814725) (lf 15772336214) (lf 4630814725) (lf 4630814725)) (lf 16040452239) (lf 136903762026697) (lf 3383707)) (node (lf 7674638256168252833928) (lf 139100905971869) (lf 123710025162959) (lf 3359063)) (node (lf 972865490711117960) (lf 8412670172895966150788) (lf 8121032805) (lf 125353990062096)) (node (lf 125906229469349) (lf 14027448519) (lf 25233924200) (lf 12080971828))) (node (node (node (lf 1122439) (lf 16644923512) (lf 1122439) (lf 1122439)) (lf 12550840499) (lf 8255168603) (lf 3522847)) (node (lf 46732801155093) (lf 17114325167) (lf 123710025179345) (lf 3506533)) (node (lf 8117414157133615939732) (lf 40136939708425) (lf 1958123) (lf 15771828248)) (node (lf 128104447402149) (lf 123709085556881) (lf 17114816699) (lf 116560312827956))) (node (node (lf 92919001325701) (lf 99517749035156) (lf 123709890978005) (lf 3375413)) (node (lf 99516339626117) (lf 140750106263712) (lf 9445746397716005126304) (lf 3252619)) (node (lf 18144022470673) (lf 1925325) (lf 1135037413930401964) (lf 15771861020)) (node (lf 1433773) (lf 51132995624981) (lf 1153060608667254972) (lf 1835203))) (node (node (lf 774704907479523460) (lf 68723570810909) (lf 8265136760400524181660) (lf 3457353)) (node (lf 14429708435) (lf 55531042086981) (lf 1062977070778040484) (lf 3506557)) (node (lf 15100813465) (lf 15906513101) (lf 1657384043480219696) (lf 138549069316126)) (node (lf 15906349229) (lf 188022797295698) (lf 17249067257) (lf 13422649416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff22dac53b0b69 0x674130484f864e 0x16ac2f3485181be 0x21561e483fe90a7) (w 0x215e2e3858307c5 0xabe15782b903cd 0x1ae242cc60109c5 0x2176369885b8df2)) (q (w 0x1a7a42fc4ad0811 0x1be437b48618e0a 0x24610f80908def 0x17b2431c5630bc9) (w 0x16441f848658b22 0x16dc2eb48678bae 0x21ae1e483e490d3 0x1bd4436c7050e05))) (q (q (w 0x12442e585e710df 0x1bdc36948718b56 0x21d62bc85c710e7 0x20ba325c6cf0c95) (w 0x1dfa43bc6050c12 0x79a43cc82f02e2 0x1422156c2ad056e 0x10a43fd42b789ce)) (q (w 0x109c401487b8856 0x1ce243ec87b105a 0x21f43a08733084a 0x18e637c863890fb) (w 0x21fe38187050dc1 0x22062db85fb0bb5 0x220e34f87050d25 0x221641681710ef9)))) (q (q (q (w 0x198e33186e70c75 0x1b6e30f86db0b19 0x1dd2443c6f30d09 0x1eaa444c17f02d2) (w 0x176a445c7a7083a 0xa4c440488d8b6e 0x224630084dc911f 0x1a92449c5190af9)) (q (w 0x169a44ac6c90db2 0x1be434a48978a56 0x4e433182569133 0x226e30f865e8cc7) (w 0x1a5a44ec5ab0bc5 0xfa431d86978dce 0x160c2f1463b8272 0xfba450c3fd113f))) (q (q (w 0x109c41848a38612 0x109c3ba48a5900e 0x16ac2f248a78ede 0x22ae2db85d89153) (w 0x9d2446c5f91119 0x145441348ad8b76 0x22c638286f4915f 0xfda459c22d03cd)) (q (w 0x1c1436848b58612 0x169245cc6c3116f 0x1acc34548bb8a56 0x22f60ee83570caa) (w 0x97245fc5a31005 0x2282460c0d10482 0x176a1cbc3970736 0x186432b439b8526))))) (q (q (q (q (w 0xf4c1f8465783ba 0x230e2dd81e69143 0x972462c47907e1 0xdec1a848c7847a) (w 0x7dc0f348c9869e 0x198637c86609197 0x1a623f7c7ef0025 0xf9c466c6bd0db2)) (q (w 0x147c39d48cf89e6 0x234e14f825c91a3 0x151c2b1851310e9 0x1ad434d48d58b56) (w 0x235e2fb85a08d37 0x206246cc17f0f85 0x131c2ed48db82fe 0x5d40b28774898f))) (q (q (w 0x237637386e482cb 0x1b0a46fc8990dc5 0x238e35b88e18e0a 0x772472c5b90891) (w 0x22dc38146558caa 0x167a473c5e5116f 0x1db400948e991be 0x234e11e88d28edb)) (q (w 0x1fd407b80f10025 0x5cc14c82de91d7 0x23be37386fa91db 0x205a478c44b0b95) (w 0x34c08f48f38bfe 0x23de186850091eb 0x1a8a47cc41f0b49 0xff4351c7090dce)))) (q (q (q (w 0x23f6373867c91f7 0x184247fc5b70bd9 0x1432989018dbe 0x14040fe855e9207) (w 0x7f40e8490589fa 0x79a483c55f03f6 0x1a1a146c28d053a 0x24061ab80051202)) (q (w 0x97a484c6df0d0d 0x1be433d490b847a 0x155427e490d8d2a 0x185e30c8616921f) (w 0xf8c30cc58709dd 0x186e30d86950d72 0x1a9a35cc8610de9 0x33446946a78d6a))) (q (q (w 0x234e06f88d29223 0xf9a489c5ab0b8d 0x2fc43549158b0e 0x24662df81e6922f) (w 0x18da48dc6b50d01 0xa5415646378c3a 0x24760b382df05ba 0x1d3248fc2f907c5)) (q (w 0x1a5c37d49218176 0x172c2c183e49247 0x184c3088004924b 0x86410982d68c23) (w 0x249e2a387fc8c27 0x24a63de82f90f89 0x96a495c3770b8d 0x4a40a0492d847a)))))) (q (q (q (q (q (w 0x187630e8664925f 0x1ff2332c231013d 0x772498c30105f6 0x194c0ee49039206) (w 0x24ce49183e48ca7 0x160c2e349358b8e 0x24de34986f507ca 0xd5a49cc58109dd)) (q (w 0xa140f346878d0e 0x24f614888c69277 0xa2e14d828b03cd 0xd0214dc6d90dad) (w 0x19ea36bc2f90a42 0xbc12e493f90b6 0x1b6012806c9283 0x19fa4a1c6050b41))) (q (q (w 0x2516319867f8db2 0x13fa490c0bf1241 0x226431849478aae 0x183c30680049293) (w 0x183e15982d48c1b 0x252e111827705a9 0x24624a6c2b50bdd 0x25241f249198a86)) (q (w 0x253e0b682d49293 0x187e30f869f0801 0x254e1f289518d26 0x17ba4aac24304e9) (w 0x11404e49578b6e 0x256e18b83f692b3 0x25761eb82450b35 0x171a4afc40d0b49)))) (q (q (q (w 0x9f42e449618a8e 0x221c35849638a9e 0x1a408f488786ae 0x24ea4b3c42b12cb) (w 0x22dc2bd493b851e 0x10a42d249698bc6 0x25b638286b692d7 0x115c43589230b95)) (q (w 0x15ea4b7c27f0186 0x16042f548e791ce 0x124420145eb8a12 0x161c2844971864e) (w 0x24ea4bac40112e7 0x25de16e82d90456 0x25e605d845710d5 0x168a4bdc0a701d1))) (q (q (w 0x7dc12d497d8822 0x25fe0fd85d90b26 0x178a4c0c3b70689 0x115c1f249838ac6) (w 0x48c09288bc930b 0x178c45b857c930f 0x262e37387089313 0x18244c6c41b0b45)) (q (w 0x24003810a931f 0x85c0fc82329323 0x25f24c9c2dd05b2 0x23bc35d49958c12) (w 0x24b24ccc5c9132f 0x266e11e89419282 0x26761ec84990811 0x9824cfc1010fdd))))) (q (q (q (q (w 0x17c24d0c2df03ee 0xf924d1c2b50942 0x24ea4d2c8551106 0x79a4d3c2931086) (w 0x17c24d4c287052a 0x18dc08949ab8952 0x25264a48112935b 0x142c2e488b10d85)) (q (w 0x1692361c4e70a8e 0x172a458c4250a4a 0x24ce2d584571266 0x143c4d7c8950801) (w 0x26ce05d89329363 0x78411f81a904b5 0x26d60bd82de83c3 0x25161a289450225))) (q (q (w 0x9824dbc6f90d89 0xbc3f749b9831a 0x8f412e892d014e 0x26f649f83429377) (w 0x15b62b6856f1179 0x15ec4dfc6e70da9 0x6b428549c18d8e 0x27064e0850a9387)) (q (w 0x27162d585630d85 0x254e1e4832712a5 0x139c2b185471381 0x47c012825e938f) (w 0xac44d449c981b2 0x14224e5c2dd05be 0xef427149cd8b02 0x17324e8c46f139f)))) (q (q (q (w 0x1b9c35d49d39246 0x275646684ee8d77 0x1c0a4ebc125026d 0x262c36347039136) (w 0x26262d589889137 0x254a364c6d90d91 0x26dc34a498b88ae 0x5360a681368d2b)) (q (w 0x26de24c846309b9 0x99c10980f70375 0x276e03088f493b3 0x21c613f845710e1) (w 0x1af24eec5470b91 0x26fc33e46bd8db2 0x277e10982dc8cfb 0xabc49d822f05bd))) (q (q (w 0x25de0c089770572 0x27862ed859304b9 0x172c477c8ef0dc9 0x27962d589e38b3e) (w 0x17cc4f3c4c105b9 0x1804133821b0426 0x218437042138562 0xc9c2cf840313d3)) (q (w 0x27b622b89e493d7 0xffa43fc87f0b3d 0xf244f7c59f13d2 0x27ce15581e693e3) (w 0x21524fac12904e9 0xad413349f78d46 0x27ee43f885293f3 0x27f6011802504c1))))))) (q (q (q (q (q (q (w 0x268a4ffc0af1371 0x237c1f249a38c02 0x25b434f48df8b3e 0xc9c17c840109e6) (w 0x854465469f89ce 0x974130823f1197 0x1a041a2496d85be 0x27a42cf46818d6a)) (q (w 0x280606e83f293d3 0x13d2501c4570ec1 0x12444f84a059372 0x28262cb825a940f) (w 0xedc1a34a0b89fe 0x283e2cb825e941b 0xabc16e82170bdd 0x185e30b80049423))) (q (q (w 0x4dc09c806f130d 0x23bc2cf406f82be 0x9dc15182d891df 0xac44ef8266930f) (w 0x1dec503881e93bf 0x143a509c0f501f6 0x115c2e54a15864e 0x69e0d3825e942f)) (q (w 0x17bc50cc21b04cd 0xd1250dc5b7057e 0xedc2b1857d0cfa 0x2876273850a8cfb) (w 0xf2450fc8e91309 0x1b964df86e49443 0x15ea4dfc6e30b3d 0x9dc4dc4a238ac6)))) (q (q (q (w 0x289615182669373 0x289e19384e70a19 0x26c2514c6a307fd 0x6a2515c563064e) (w 0x18242d14a2d861a 0x28c61e489b2945f 0x28ce0b882ad05b9 0x42c51ac04104cd)) (q (w 0x17a644d85e8946f 0x1b1a51bc0a7146d 0xedc38846c78dce 0x28e623583f08dcf) (w 0x79a51dc2171231 0x1daa51ec2970512 0x30c4c24a3f8922 0x77c0f182a09483))) (q (q (w 0x28f410b895683c7 0x29162c985ee9487 0x2692523c9df042e 0x19bc31f49a58792) (w 0x292627b85d68c7f 0x24261ab89090ce5 0x151c2a68a4b860a 0x293e2c78502949b)) (q (w 0x25b42c9853d0bb1 0x25b614982d904ba 0x294640282f91071 0x242429c49110a5) (w 0x14fc2b94091875e 0xce617683388ae7 0xcd22bac53f0ae9 0xbc4274433585da))))) (q (q (q (q (w 0xc66175831889d3 0xc6a18fc2eb063d 0xbac18e431b85d6 0xcde1768336863b) (w 0x157a2aec53d0ab9 0x61c0d8455f8a7a 0x8ee0c4823a8363 0xc12183c2e3060d)) (q (w 0xb94198430585c6 0x64e0c281928663 0x652181c2e30605 0x145c5134195830a) (w 0x25fe14e897e944f 0x25da483c53d120d 0x144c4e349778c02 0x271628989c4938f))) (q (q (w 0x290a1cbc48d072d 0x14d45264a43859e 0x28ae28d8a2a949b 0x1b0a2b6c5370ad9) (w 0x146c33e46c38a26 0x1630a80048cfb 0x29230ac6290149 0x18b405246298c56)) (q (w 0x18ae32781dc814b 0x8ea0eec65103b9 0x197411d462d8cb6 0x193e34183568477) (w 0xd5a328c68506ad 0x1a2c1ab465b8d12 0xd5e34683568cbb 0xe72341c68f0739)))) (q (q (q (w 0x1aac220439d8d22 0x163636e858c8883 0x18522dac6ef0b69 0x1c1434146158e0a) (w 0x18a637c86288d07 0x1632220c6f90881 0x1b641ce458d8df2 0x18d635a8634873b)) (q (w 0x189a31ec66f0c79 0x19bc05246278cde 0x18ae378862a814b 0x16d2327c6f10c9d) (w 0x1bcc0ee45b58de2 0x1946379865083bb 0x190a311c6df0c45 0x1b7c32446438dbe))) (q (q (w 0x19be36f86728c93 0x196a339c6df0ced 0x1acc002465b8d9e 0x1976359865c800b) (w 0x1892323c66d0c8d 0x1fac00946258cda 0xd861b080128cdb 0x4a177c2ef0025)) (q (w 0x1e2400942eb85d6 0x1a163f480128cef 0x4a170c2e10025 0xbc400942ed85da) (w 0xd6e1ad801285e3 0x4a1b3c3670025 0x1f8c00946898f46 0x1a363e980128d17)))))) (q (q (q (q (q (w 0x4a347c7d70025 0x1fd400946918fe2 0x1ace3ed80128d57 0x4a35ac7310025) (w 0x1eec00946cf8fbe 0x1b7638b80128db3 0xdaa009c7510025 0x2c1b540118022)) (q (w 0x3e007836a8017 0x290a1b5c51d13d5 0xb8c52646df8586 0x1a7e28b869e8ddf) (w 0x1bc62e785450a05 0x2c00780110fdd 0x3c417546f3907e 0x30c4a946f981ee))) (q (q (w 0x1294007470588ae 0x7fc2ed47178936 0x16443a8c55d0e63 0x219c1f883f7070a) (w 0xc9c3de478988d6 0xf4419486108f47 0x19723ddc3ff0806 0x201a3e9c48f0912)) (q (w 0x97a3ebc83b05f2 0x147c40647db833a 0x1d463a885d68fbf 0x185611c81210c29) (w 0x1f8e07b80f10d11 0x1fa607b80f10db1 0xedc2cf86e50afd 0x7e451d46e58a46)))) (q (q (q (w 0xb642f885f30fd7 0x12be25782bb05ba 0x28f436f82b905b9 0x8ac11789f28dbf) (w 0xb723f8c2df05b2 0x28f411587f58562 0x1b7c16c48678fe2 0x27ae1d8809e8dbf)) (q (w 0x78411f802f04b5 0xb644bf821503ce 0xc0a0f0c96d05be 0x16042e343038ce2) (w 0x27ce42d86f709e2 0x24061e683cb1201 0x230a51dc0bb07d5 0x230e2ef85db03f6))) (q (q (w 0x17c2521c40d0b45 0xa4c0f04a4d8b6e 0xbc0fe81a883c3 0x176c2c9825b04ba) (w 0x8ac0f341a98bbe 0x12142f64a53845e 0x14dc2bd4a558ac2 0x41c3be4a578a6a)) (q (w 0xacc15a878094b3 0x13b627686da94b7 0x176a52ec21703cd 0x11d44514a5f8b76) (w 0x139c2b1850894c3 0x1aaa532c32114c7 0x299e423800b001e 0x17603a805d013d))))) (q (q (q (q (w 0x179a534c5fb1499 0x13c43c945e7854a 0x24b2535c1850316 0x158c2bc4a6d831a) (w 0x29c62d589dc94df 0x17d2333c6670505 0xb418e4a73856a 0x16bc2e5402d870e)) (q (w 0x267a53ac27b070f 0x82c2f2499f8212 0xb8c1f142098412 0x7b42e74a7785ce) (w 0x82c1038a1c94f3 0xa4c148876294f7 0x29fe14988c694fb 0x24b2540c4e709dd))) (q (q (w 0xf4c1fa4a838526 0x2a1e2a285d6950b 0x2a262a981ed0b91 0x1a2a545c9390b91) (w 0x2a360058011001e 0x1a420f7c1ef14f1 0x9ac1414a7981ca 0x2a462d985e4951f)) (q (w 0x2a4e1f983830901 0x215a54ac6c90dd1 0x1aca1b9c36f06e6 0x207c008800b001e) (w 0x13c42c085cc952f 0xbf617e83429533 0x2a6e14880e3118d 0x13ba54ec8650811)))) (q (q (q (w 0x15441b785c7132e 0xfcc1c1831c932f 0x445334a9f87e2 0x10341f84a67908e) (w 0x17dc4554aa187a6 0x2a961cf83c09547 0x13ba553c29104c1 0x23241e24aa990b6)) (q (w 0x150427448c986a2 0x2aae10e857489d3 0x13ba556ca4d11fe 0xcc2557c2f70aa2) (w 0xbfc42b43318076 0x2ac637b88990aa2 0x2ace04e80210135 0x102255ac1b304cd))) (q (q (w 0x7cc0c94ab78956 0xc0405e83ea83e7 0x17d42b0850a9573 0x2aee2e585a90b02) (w 0x168a4f1c58313c5 0xee42704417882e 0x21d255fc4a7157b 0x25a243ac5630b56)) (q (w 0x17ba4b4c5630b56 0x168a560c4a50aea 0x1bdc4ee4ac38c06 0x109c2d14ac58e0e) (w 0x276c3f14ac78c12 0x2b2e2fe85a29593 0x239a566c0610fc5 0x237a473c5470b56)))))))) (q (q (q (q (q (q (q (w 0x3ec3d44acf8792 0x1e9c0618acf15a3 0x112c239846b0e96 0xb7c0fd851f0bbe) (w 0xac41558a3d03ce 0x1eb43d881e10f3e 0x1f8a0f0cac70f66 0x27263cf823d1392)) (q (w 0x163c28183110fc5 0xb7c2ab81f70bb2 0xac41558a3d03ce 0x7863d8860703c2) (w 0x47c43880db0f4d 0x1f8c07d80610f52 0xad43db8ac90e96 0x36408f41f78546))) (q (q (w 0xa3c4d0406180c2 0x1f8a438c601055e 0x7dc4d0c79f00c2 0x1da421381e10f6a) (w 0x7de303896c83c3 0x25b62138acd023d 0x26924d0c4271341 0x1ea43d3849108ae)) (q (w 0x2bc3f180fb01b6 0x79c13789d8959b 0xb6416e81e303f2 0x9be56485c10f62) (w 0x9bc3008acd0f6d 0x26841238ac90e96 0x25b40f08769084e 0x281c4ab87b684df)))) (q (q (q (w 0x36c3d487a70a32 0x28f410b87e301f6 0x1ed430382d905ba 0x1da40f0896d04de) (w 0x3d456387b30f62 0x9be25e84c683c3 0x167a0f0c17f03c1 0x36453f44c78a3a)) (q (w 0x10a4561496d8fc6 0x12dc1ae83c29343 0x138c26e83a113b3 0x1da424889a50896) (w 0x1e7c06187a90f6e 0xac40fd8232958f 0xa6423982d90bbe 0x5fc303886711da))) (q (q (w 0xad436f48ed8f62 0x1d2c07d8ac68dbf 0xe8407d89d8958f 0x1e9c23584e309ba) (w 0x148c50349d9958e 0x1ea43d886df0f6e 0x1b7c4ec84131116 0x219c47680f50ed2)) (q (w 0x26843d9817f0c0e 0x7843d287b112da 0x17ae15185ea91db 0x10024b6c86d10c5) (w 0x1b8443089d9864e 0x2b261e48ac78b3e 0x1bf41f485830b99 0x13bc35f86bd0d36))))) (q (q (q (q (w 0x1afe2148a2e87d3 0x1f8a4dfc85b137d 0x1e9c445811f01b6 0x28843a54acd82fe) (w 0x1f8c07d80d30f52 0x2b4e05788ed0f6a 0x17cc0fc85bf14b9 0xad416c82dd0be2)) (q (w 0x1da450387b70c02 0x27c424287b101ea 0x2b4c08f84130f52 0x5fc56686bf0f66) (w 0x148c4b587b2940f 0x1e945038a5d8a22 0x29743d24a0783c2 0xad416e4acd83c2))) (q (q (w 0x19f6193867c95a7 0x167c3708861109d 0x168a56ac4910792 0x1afc3d94ad78852) (w 0x1e9407a876915aa 0x1e9452e8ad103c2 0xca44814a5d83c2 0xd142a780b50182)) (q (w 0x1b94510845714ea 0x1c4c102874b076e 0x1ec44bb893b0522 0x1bdc3d787a10f06) (w 0x167c375891b0dc6 0x1d2c52389a8816b 0xb0c05a879f1482 0x2b4c11183c90f62)))) (q (q (q (w 0x167c37188990c02 0x2d415a82d8816b 0x2b2a05ac7a50c02 0x2d43d940c18852) (w 0x23b43da81e10182 0x2b34503804502fe 0x2a7205aca5d0f6e 0xf0c372c39f0746)) (q (w 0x13741be8ad3012e 0x1ea420984a109c2 0x29743db8601016a 0x25e503817f03c2) (w 0x2d61d883270689 0x2d2481c60109c2 0x2c34440b5808a 0x216423487170022))) (q (q (w 0x240c24d84a5016a 0x1bac48d80450f62 0x2b3407d87a90b3e 0x281c0bf81e10f4a) (w 0x2d604b888b0f4e 0x194a481c88b1391 0xa9c15289e504fa 0x1244429844b0f76)) (q (w 0x54013876907ee 0x1e0c08b87e301ea 0x21b443087af0f42 0x240c28e859f0dc2) (w 0x1ed40f087a50f52 0x1e9c503817f11da 0x2d43db80971116 0x1e9c4c780fb0f66)))))) (q (q (q (q (q (w 0x17fc2d14097812e 0x25e04b87aa816b 0x100a08bc86107fd 0x17ec36f41e1864e) (w 0x1eee2fd89568dbf 0x21523f1c6050b45 0x28444d4488b90c2 0xc942844295852a)) (q (w 0xfc08f48ed8aca 0x27261878a2c9207 0xc12503c38b0abd 0x167a508c60d0ce2) (w 0x291e3708a2d8a32 0x13ca52ec27713c9 0x226442d83e704a6 0x286610e8a1884a7))) (q (q (w 0x2a7605380e50d11 0x28d24e4c9c907ed 0x160c08b4acd847a 0x2b461d68574822f) (w 0x168251dc2f91475 0x13c0894ad38bfe 0xa6423c888095ab 0x29c020868895b3)) (q (w 0x2fc1f24adb84ce 0x2b7e3028a4295bb 0x1a0a570c5690bc5 0x21842b48323072e) (w 0x2254284439790da 0x11fa571c4030d07 0x22dc2bc4ae586b2 0x2b9e20a85a4916f)))) (q (q (q (w 0x85c4d44ae98a4a 0x59c15d82d90be6 0x286448c4aeb923a 0x2bb615785f30be2) (w 0x17c2467c2f9119d 0x2b6c4634aef8bfe 0x2692578c23d1282 0xfc43d384570176)) (q (w 0x1ea40858591014e 0x121425e84a10bde 0x2bb450c81b902e2 0x180410989f913be) (w 0xa443a5828f0f56 0xac411e82930f6a 0x1ec449d80970e56 0x2bce28c89e48427))) (q (q (w 0x1edc14987b504ee 0xc341f74af58426 0x13c33e4af78832 0x272620c89c895f3) (w 0x25c43d4840b1141 0x97c43089c90f4a 0x167c54e87690dc2 0x277c28c81b902e2)) (q (w 0x112c22b87a704ce 0x1d2c14787ab15ea 0x24ec158823d0522 0x1edc14987b50f62) (w 0xf5c34448a18426 0x2bd654e81a707e2 0x28320dcc1b904cd 0x27c3898afb809e))))) (q (q (q (q (w 0xfd41798313010a 0x1354036868907ae 0x2a7457a825f034e 0x246c4ee87ad0372) (w 0x1b8c37587a70dee 0x27942cf844b08ae 0x1d2c3d587a50a46 0x16ac04b872b047a)) (q (w 0x2164e4825e80db 0x8f404280e515b5 0x112c57940858f56 0x2bca042c7b5010a) (w 0x1b404287a708ae 0x9dc45082cf05a2 0x1ed4148874b051e 0x1ec449d82b10526))) (q (q (w 0x25d2036c2130f6e 0x1eca042c86111c2 0x69e3d5806d131e 0x1ea404b8a310e55) (w 0x6e63d5860912fa 0x1c4c3d2816315a9 0x1edc5658977084a 0xf9434e86370372)) (q (w 0x1e9c22b80bb0792 0x18244be87a9034e 0x1d2c3da806d0f66 0x1ec413b82910526) (w 0x1b63d580970e56 0x69e089888b0c5d 0x6e603682b515e1 0x1d2c02780bb0225)))) (q (q (q (w 0x56c0c0817b0e26 0x84e3d580970e56 0x1da431784911115 0x84e3d581710426) (w 0x232a168c17b12f5 0xaac578488b8556 0x1b457848a180da 0x334084868892eb)) (q (w 0x27cc3d484570e96 0x167c4fd86e30922 0x68c3d6851f0a8e 0xac415981e70ed2) (w 0x63445089750546 0x8f449688c71282 0x181c30487b50f66 0x1edc03687ab0f62))) (q (q (w 0xb7a450c7a70372 0x1ec415588cb05a2 0x8f44a0892d1142 0x1eac04b806d118e) (w 0x24b2168c06d15e2 0xb6416f888b9116 0xd12450c06d0f62 0x25d604288cb8cf2)) (q (w 0x10224bbc46b0bbd 0x102c1e989c98086 0x1eac24284910f52 0x1ed428a89fb15ab) (w 0x1eb44c787b312ee 0x2a740f381a303fa 0x24b446382b10556 0x1edc03687b10546))))))) (q (q (q (q (q (q (w 0x5c43b482d10372 0x1b457887ab1142 0x1eb428f89fa9143 0x1da40f38ad50346) (w 0xa8c15882b30556 0x24b44638a9d15e2 0x181c30487b50f66 0x6e43db82d11142)) (q (w 0x1b63d587b100da 0x84c22588c305bd 0x10443d287a9134a 0x1ec45618a3d084a) (w 0x18244c687a7017e 0xac413487b30f56 0x1b43cf82b50f6e 0x260a0dcc0970e56))) (q (q (w 0x84e1e483ff0d46 0x1e9c2d5897d0f52 0x1ecc3d58609131a 0x1e7c15a87b704d2) (w 0xb4604b872b00da 0x6e616881b90f69 0x1da424889950f51 0x1ecc15a87b70566)) (q (w 0x1cac036879f04d2 0x6e60dc87ab012e 0xbe4168c9d507cd 0x1ecc51787aa8d47) (w 0x1cac036879f04d2 0x121442a4769812e 0xf244a883e68f5b 0x1c4c02789809143)))) (q (q (q (w 0xb6416e828714a6 0x1a4c520874b02f6 0x1444193861f0cf2 0x1e943d483c90b42) (w 0x1ec43b484250822 0x1eac304898d0f4e 0x1b43cf82690f66 0x6e60dc80970e56)) (q (w 0x232a143c18110cd 0x13c1db83270c3e 0x14441e482870e26 0x10442d087a50f52) (w 0x6e43da8ac3084a 0x1ecc304898d0f4e 0x1ec4036879f04d2 0x1b63d580970e56))) (q (q (w 0x1bd204bc27714d9 0xf9a0dcc5ab12da 0x144c278461f8c32 0xc41f8471389ce) (w 0x17c47a472b87de 0x38418783f68ed3 0x23d60cf826090cf 0x254624f83b909b5)) (q (w 0x4ba4b6c4a50be5 0x177a4fdc17302d2 0x2b44fd4a2f8532 0x176a4fdc069023e) (w 0xc341f94a6d8532 0x2b5625485f2953b 0x17622eec4790bb9 0x2b6e2ab85b7052e))))) (q (q (q (q (w 0x1b02578c17105b1 0x2a4c1f84af38c3a 0x1e8629387a09527 0x2bd61e9840d1391) (w 0x2176277885d0af1 0xb8c17380bf07cd 0x17b455585f095fb 0x2aae29588f88bdb)) (q (w 0x167a57fc42b1175 0x2312580c91b0dd6 0x11141f84b0381ae 0x111621089fb088e) (w 0x111e303817f09b9 0x23d24fdc3bd09b5 0x12a426f4b058522 0x2c2618683f6960f))) (q (q (w 0xb72585c5150b3d 0x157a10cc1cb0432 0xf5c54e4b0d8402 0x239624c88e4961f) (w 0x17ca588c6070735 0xbb2589c3a10746 0x16442eb4b159392 0xdec1bf83ef162f)) (q (w 0x2c660b584b686f7 0x272258dc1ff0abd 0x10542d14b1d87b2 0x2aa655486a0882b) (w 0xf8a58fc3350811 0x16dc4d14b2191d2 0x10044308a469647 0x3ec3ec82e705ca)))) (q (q (q (w 0x2c942d287ec964b 0x10023d0c7a1164f 0xb9407d87d913d2 0x2c9c28889e985ce) (w 0x1f723d0c7a10fda 0x1e8459287ed0852 0x2c962fb85a28f43 0x2a1a593c4230b45)) (q (w 0x1632543c4ef0896 0x2a542cf4b29849a 0x2cb635f87dc9657 0x1fb43d0851f0fc1) (w 0x27a43f647a1965a 0xfba3d0c7a1165a 0x17e443449e988d6 0xd7425a4b2d88d6))) (q (q (w 0x2cbe0cf890a896b 0x1a3a3a7c2910e9d 0x2044007800b0022 0x31c069868e9663) (w 0x67c11f825a9667 0x22ce11488b2966b 0xc7e01883ed063d 0xfb61bc843906ad)) (q (w 0x1424286820f0361 0x151c4df84ee841f 0x23b628d88ec937f 0x12be3008171095d) (w 0x2cde05b80c50c2d 0x2c00780110d69 0xf644724b398e7e 0x9b40f348e588c2)))))) (q (q (q (q (q (w 0x7fe2ed85d703fe 0x8601580210391 0xae01780230391 0x172a55bc3d9156d) (w 0x108408f4b3b84fa 0x11a44514b3d80d2 0x87c1d785749147 0xebe2c989de843f)) (q (w 0x180416c89a9052a 0xf2434f4295856a 0x289c44a84028d3f 0x14ac3c14b3f864e) (w 0x1e4c59f878a9683 0x1e3c293852b0922 0x61c01f8109039e 0x65c0e282af0f3a))) (q (q (w 0x1d9c0208acd0f2e 0x25f43c84b438206 0x2d0c44581ce968b 0x19dc566803f0082) (w 0x266c12e825b014e 0x2ad25a1c23d0f2e 0x2d0c49d8b478562 0x2d0e11e87970f06)) (q (w 0x62c0c383270a19 0x1e3a5a5c8e11693 0x158c2854b4d81f6 0x2d460c58187169f) (w 0x2d4e37088e10a22 0x29ae3c9854714d5 0x1e642888b530b3d 0x3943ed4b439686)))) (q (q (q (w 0x2d4e17c84f28fb7 0x96a5aac18b030a 0x1e5c0d981bf1276 0x8f45a1879d13f2) (w 0x3c433b4b438f06 0x8c0e64b5781ee 0x9644454b59833a 0x19dc01f81cd039e)) (q (w 0x2d0c3cb826516b2 0x24ec4a0488b814e 0x99c02081b30cee 0x8f43cb80a71116) (w 0x6dc056810a8cef 0x1e5c49d825c9117 0x8f45a38677047a 0x17d424289ee8cef))) (q (q (w 0x19de33b878293df 0x2d2244fc89f07fd 0x15742ec4b439656 0x5a416c4b5988de) (w 0x67c2948a0a96b7 0x17a62f4850a9417 0x2d762b084850be5 0x2b2a5afc3850635)) (q (w 0x12144c14b618822 0x2d962fe85a096c7 0x1d225b3c2851669 0x2bc06b825704fe) (w 0x19dc3c281850312 0x5cc59e878296d3 0x19dc3c2827f0e92 0x1e2c3c6866116d2))))) (q (q (q (q (w 0xfdc1878b5696d7 0x2da437b88f10842 0x1e343c58b6b0cc2 0x1bdc47883f096d7) (w 0x1e42478c66116d2 0xf1c3c688f1083a 0x23c60c4818b0b1a 0x2d5a5a1c51d1685)) (q (w 0x108c1f9811f004e 0x1d240b98b430f32 0x19845b488f104fe 0x16341e38b6b0f1a) (w 0x6240c586770f0a 0x14442938a6a804f 0x169420d879091e3 0x216c3c188f116d7))) (q (q (w 0x2dbe134879896db 0x19dc3c2878d16da 0x1e42013c0270e52 0x1ca459e8b6d82fe) (w 0x2dc633b878504d2 0x2da45b9c2690e51 0x2dc633b878516e2 0x14445b888f90f31)) (q (w 0x14445694b718f06 0x2dc43c5851d0f32 0x1e0a5b8c5ab0f3a 0x1e742ff85a111e2) (w 0x29aa5bac85b0b56 0x2d5c02f81d10342 0x1414503803496ef 0x8b453583170342)))) (q (q (q (w 0x2da45ab805f16ee 0x1e1413487830e52 0x216c5b885c10cee 0x1e340138b750f32) (w 0x14a45354a078cc2 0x2dc43c18b430f16 0x9c5ba879910b6 0x9e50386610f1a)) (q (w 0x28b2330c37f09f9 0x28b60138a078dc6 0x1e345168b6b0f31 0x2d245a0878a94d7) (w 0x1e6401386c514d6 0x146c3c54027945a 0x28b43cc878d11f2 0x2d52013c0270a22))) (q (q (w 0x16fc45948e391c6 0x1e4430082dd0be2 0x1e5c3508855090a 0x23e615a8783004e) (w 0x29043a482950f21 0xf243cb88f91132 0x1e5e33b8785004e 0x3d442a84910ecd)) (q (w 0x1e742d5858d0d42 0xf240c581890f2e 0x1e2a013cb6d004e 0x23c429586b71696) (w 0x18242d047678a22 0x1e0c3c887670f2f 0x182421285a68ecf 0x1ca43b38b6e91e3))))))))) (q (q (q (q (q (q (q (q (w 0x9e33b8785004e 0x1d9e33b82690f09 0x11cc1f280c30e91 0x1d2633b87850896) (w 0x18742ed827704ad 0x624291859f0dda 0x61633b8785030a 0x1e2c21387ad09b9)) (q (w 0x16a4394817f030a 0x1e1406180270f36 0x1b6c43086070cee 0x1d243b3818b0312) (w 0x616013879b0792 0x193c2b4848d113d 0xdd422e86ad0b6a 0x7641f283e7087a))) (q (q (w 0x21b443087950f0e 0xf240c581890db6 0x15720c2c185004e 0x25920c4c38b0402) (w 0x2d0c3c541d9884e 0x614057878303b2 0x1e443b3872902fe 0x6163cc8a470f32)) (q (w 0x281a21ec27705ad 0x6163cc81851132 0x1e4c3c588e31691 0x168428885270a56) (w 0x61430281850f06 0x176a0c2c0270f36 0x108c3f145b588e6 0x18144c687908e93)))) (q (q (q (w 0x6143c680270f36 0x1e1e1d084e28ecf 0xd4c1cf80f70671 0x1a41868529069e) (w 0xfe45a1878b0842 0x1ca43c181850f1a 0x1e143b3879904d2 0xad43dd41858cee)) (q (w 0x2d442b0879d0e53 0x23840c581870a16 0x1e4c28f859f0dc2 0x1e64013879b030a) (w 0x17fc52140278ece 0x2d143048790830b 0x47a0c3c0270f1e 0x9c5a6418b80be))) (q (q (w 0xce019831a804f 0x61c3cc802716e5 0x260a013c6770f0a 0x1e8439741879136) (w 0x19de1c58b0c8637 0xc6a18fc383063d 0x17ec56d472f95fa 0x1e0e28a8a1c8ecf)) (q (w 0xdea3c2c2690635 0x103c4a8437b86fa 0xfb629a83ec8f17 0x298a30ac0b30c29) (w 0x114c558478d8a26 0x1e461b889968f1f 0xa1a10cc2290431 0x5cc14a42878c0e))))) (q (q (q (q (w 0x1e4e28f89be852b 0x3b21cbc48d072d 0xdca075c0eb0012 0xecc1cb40ed88a6) (w 0x1ecc02c87ee86e7 0x1e560cb8a82872f 0x50a3cccb2907cd 0x1e762ef879b8312)) (q (w 0x23fa3d0c0271421 0x13a42cd47ad8bf2 0x226e1c285de8f77 0x238e19383d10801) (w 0x139c47cc3270a11 0x259641a8a8c92a3 0x125a46fc58711bd 0x13ba24bc6510d62))) (q (q (w 0x161c17b85498a92 0x114c49583e28ca3 0x47a358c6f71132 0x1f6a495c41d02fe) (w 0x3c43674997847a 0x265c503c0f7137f 0x2c00886dc9423 0x137236ec721001e)) (q (w 0xbec48047218f0e 0x17142a683e507d6 0x160c5704787804e 0x291e20589e8945b) (w 0x178a4d5c2bb1355 0x227a2d8c5b1090e 0x12241ff489f8922 0x121c24688bc94c7)))) (q (q (q (w 0xeec0054a6b804e 0x16541fa4a8d877e 0x1be013806e9563 0x18322b6c0270ad9) (w 0x9c480460d804e 0x185e01386169203 0x12308c0270c21 0x9c32a4005804e)) (q (w 0x195e01386568cab 0x18aa329c0270ca5 0x9c0ee462b804e 0x22f601388bc83bb) (w 0x12ca013c027166d 0x149c2d24adb8886 0x22f417b84ee8b4b 0x2b8607d882085ef))) (q (q (w 0x139c2b185130bd1 0x14430686208bd3 0x183632481b080a3 0x104456146218ca6) (w 0xbe412986c495fb 0x233a129c4e712a2 0x3c36748cf89ce 0x2c3641580110016)) (q (w 0x26d259bc61706ad 0xe0c44d49b59352 0x151c281873a8707 0x72a44dc5970a8a) (w 0x175a012c1cf004a 0x1b9c3994b418b26 0x26f64de84ee8dcf 0x2d0e32786ad08b5)))))) (q (q (q (q (q (w 0x15e20d2c1a50a09 0x21b42b485e30722 0x2d16374829b0dc2 0xca40d7856f0a1d) (w 0x6be45e8357004e 0x20a2b7c2af0be9 0xbd459b42018402 0x36c21083f69693)) (q (w 0x8c1a64b4b861e 0x19b25a6c30f07ee 0xad44234b518086 0x14f42a185d896ab) (w 0x13f401984fe96af 0xce2a0853d06be 0x9742cd80ab0cd9 0x2ae2a085431282))) (q (q (w 0x19b233ec67d103d 0x47a5b4c0f701e2 0x151c1f44b6b814e 0x1dea1f4c27f08ae) (w 0x16ac4314b6d8566 0xad442382a310c7 0x9a43e4487f90fe 0xb0c1648b5696df)) (q (w 0x2dc443f884296e3 0x14f418684fc90ff 0x158c4734b718a82 0x21fe28c887e91cf) (w 0xa8c11188e716a9 0xb241618b571086 0x149c2d04b558a26 0x2d5441a82c916e7)))) (q (q (q (w 0x21fe3d8887f107e 0x211a019c95f0065 0x112c2e585ab0bde 0xb6413b853f0a86) (w 0x153c45e495f9086 0x2dd62ff85ee96ab 0x2d5a5bbc60516ad 0x2de60f28843134e)) (q (w 0x2c325bdc0db1255 0xda41b285ef0c02 0x150c29f887f06be 0x17644d38b6e96fb) (w 0x210c29e81e50a86 0x2e063038b0c96ff 0xd7c1b4836516fe 0x6b41334b839086))) (q (q (w 0x204406d811e970b 0x2da65b48a1300be 0x11ac509ca131021 0x14f42a185d71056) (w 0x2df442385191086 0xd945c08b830e7e 0x2e06421835f06d2 0xd941af846b1619)) (q (w 0x150c29e85d706d2 0x14ac4a988009707 0x204423f80c312d6 0x175c225836906be) (w 0x2de43e485430a7a 0x207c5bb82990ebe 0x2e0441f8605082e 0x18145c187b11086))))) (q (q (q (q (w 0x2e0e4218b81107e 0x20042128b7108fd 0x144c28d85a7106a 0x2e1e1b4835f0a22) (w 0xd7c212841f08fd 0x24341a24b8986d2 0x25f440f832710d6 0xda41af881108fe)) (q (w 0x290c33e447f8896 0x20041db804f08fe 0x2e1c3af80b91712 0x1f245c18b390fc6) (w 0x2ddc2eb8b790532 0x210c5c0883f0c0a 0x1b7429e85430446 0xd7c1b483650462))) (q (q (w 0x11fe3d88b7d108e 0xd5c0f8826b0cad 0x2abc27889dd11da 0x216c37b88e10872) (w 0x1b4c3688875041a 0x139c4e388e70a8e 0xedc4b289890afa 0x169c40085110a4e)) (q (w 0xda41b2835f112e 0x16ac2b187e70a66 0x9ac21c88bc8cfb 0x8342e384f103e2) (w 0x151c55789dd11da 0x1f9c29984e7138e 0xd02486c51b0b56 0xbcc40f8a43864e)))) (q (q (q (w 0x14f429384fd0066 0x2592019c33b0a82 0x23f42f28033121a 0x216c37b88e110da) (w 0x15f436986d10daa 0xd7c28d83b71312 0x16ac2b1836906ca 0x24362128b0c8067)) (q (w 0xd7c33e80331002 0x137a019c36906ca 0x227c3bd817112be 0xec4415840f103e) (w 0xa6c4c18893090a 0x1ba437b886110da 0x158c2cf86e30dc2 0xcc41f85ab0b82))) (q (q (w 0x13840bd84828cfb 0x20ac2948b7109b2 0x12142a383b1106a 0xa6c4c18a231126) (w 0xd7c37086e910da 0x16ac2e0856306d2 0x150c1e9859a92bf 0x167a2cdc23d0a82)) (q (w 0x20fc28c867d12be 0x1b745be88470066 0xd7c1b483650462 0x11fc111887f0f62) (w 0x1b5446e84c68cfb 0x19f440083b71126 0x1b741118033107e 0xd7c1b483650462))))))) (q (q (q (q (q (q (w 0x211c3d8847f0ac6 0x1824586403396fa 0xd7c1b483650cfb 0x10c018866c8dab) (w 0x109c1a88b6b06a6 0x2004294806903b2 0x151c1d883b7106a 0x1ba414d8a231126)) (q (w 0x1b5441f860b0b3e 0xd7c1b483650dba 0xd4642385c10ac6 0xc45b58b511191) (w 0x182403489670856 0x20d441f880109fa 0x144428985190a36 0x14f41b2822306a2))) (q (q (w 0x2df43d882310a82 0xb4e01982d308fe 0xd7c28c867d107d 0x2dba1a8c36906ca) (w 0xedc41a88011416 0xa6c51188930a8e 0x1b5441f859f0dd2 0x211c2b1853d06a2)) (q (w 0xcc16782d31672 0x8c436e8b7d08fe 0xd941af82230f62 0x16ac50b403386d2) (w 0x291a169c277134e 0xf4c395435187a6 0x8f4133435f88d6 0x7c40fa84f086cb)))) (q (q (q (w 0x504014813e86d3 0x150628988e688ff 0x182e0c986430ca5 0x194e2d6844d0b8d) (w 0x172233ec5671179 0xc9c45046dd8b56 0x1c4a449c2f910ff 0x23260c688a18a8e)) (q (w 0x23e2473c6d50b41 0x14326495f91c2 0xf24129420f841e 0x211c40f88110ac6) (w 0x2c943e4841708d6 0x150c4218b790bae 0x149c41a85110a7a 0x10a4473852b1002))) (q (q (w 0x30441544179056 0x16ac56285e492cf 0x259c4238a0b8ac6 0xb7c1518277082e) (w 0x20d4019817f05ba 0x105e41588e70a4e 0x207c40880b91125 0x1f244be846b0ebe)) (q (w 0x2de45ab85d70532 0x20d429e85431086 0x239c29588010a4e 0x105e20b873f1056) (w 0x14fc2a182b516e9 0x224e4c6882a8a7b 0x2a241da826b1179 0x27742e38439041a))))) (q (q (q (q (w 0x260c431857b0af2 0x1b4c37e8a1d11da 0x216c35e88e110da 0x204417c84ef0d6e) (w 0x211c2b185ab1126 0x139c20b85470a7a 0x149c29588351002 0x239c28887e70a66)) (q (w 0x247a20bc6d50f62 0x260a299c5c71246 0x1b1c47c453d91f6 0x260c29e87090b0e) (w 0xf9a29ec3270ac6 0x150c4a646d585f2 0x7cc27747e78a7e 0x121c1fe41f389e6))) (q (q (w 0x1722400c327079e 0x2dfa449c5af04f2 0x1cfc20b883f0c0e 0x20fa421c8431056) (w 0x260a473c4170a32 0x18043f348fb8b56 0x21b447d88470fcf 0x20ac473859f0dc2)) (q (w 0x253620b883f1086 0x259e27382f90f25 0x15342e383710af1 0x1ba414d86e30dee) (w 0x2a2630085f2948f 0x79414882d30ebd 0x42440880ab03cb 0xb72055c23d0b36)))) (q (q (q (w 0x150c53942d38566 0x344336453f8a7e 0x204441a87db165e 0xb5413b81e513ba) (w 0x1b8c08181710dee 0xcc248859f0ef6 0x1f2411e88e70f62 0x14fc42385ab04d2)) (q (w 0x121420b883f0e7e 0x2aa019c843129a 0x1f242cf86e30dee 0x14fc42388e704d2) (w 0x20fc4a684850e7e 0x2db401940ab882e 0x211c055881f0922 0x20ac4a684850a7e))) (q (q (w 0x2ae1e486b08067 0x7963038473145d 0x284a29fc0e112b5 0x105c41f8033083a) (w 0x20fc0bf806d16d2 0xce4158033082e 0xcc42387e71055 0x1604285403391ce)) (q (w 0x150e2b18983082f 0x166e10682110a15 0xe461cc83910af9 0x185c336c32f0801) (w 0x3b42a6857e8d63 0x76c31686da81db 0xe5444e462d8a76 0x11721cac48d07fa)))))) (q (q (q (q (q (w 0x151c22ec65b0d5e 0x158c511832d0b62 0x1b8443688e10f1a 0x18b232dc6e90536) (w 0xbc074462d8a72 0x2bb2357ca7f1506 0xa3c3ac87650c02 0xcc11e82610522)) (q (w 0x6343a782608e7f 0xf9c27980af0176 0x216c44c82e305d2 0xa4c30381a885d3) (w 0x181c239879c8e9f 0x16bc2e4475f82f6 0xb7c30387748ef7 0x1e023cec2930c1e))) (q (q (w 0x5ec3ba47b18c1e 0x88c16d47c982ce 0x6c19f87a08fb7 0x8ee002823a8fcf) (w 0xd5a3afc2990ebd 0x121c24685ab0156 0x207e07a87749023 0x2cda415c0f50edd)) (q (w 0xb7a41ac2fb0646 0x179a41fc2930c0e 0x16c452545b38b66 0x179e193832d0ac6) (w 0x1a1a157c033055d 0x20ba421c453089a 0x211e41887c3111e 0x1f3a473c601160d)))) (q (q (q (w 0x1d724a6c84d14fe 0x20d24adc82908e6 0x1004194c2f50652 0x284e05b83c9106b) (w 0x16e45334a2f8912 0x29ce0b5874694cf 0x292c1b783770afd 0x12240628391145e)) (q (w 0x29a615a8a68958b 0x1d8a583c6071061 0x21343a1882f052a 0x17ec5834b398066) (w 0x2d4615a85f0960f 0xd5c5abc3930801 0x2da618d83c9004e 0x2db64178a830f85))) (q (q (w 0xb625b7c81f0e71 0x2dc6019817f10e2 0xab20f3c03303cd 0xcc48e42ad8066) (w 0xa2e019828a923b 0x24ea482c0331209 0xcc4d4493b8066 0x272e01989ca9353)) (q (w 0x28f2519c0331465 0xcc1464a3d8066 0x2e019800a851b 0x230a3f8c0330fe1) (w 0xcc52948c38066 0x3e019800e94a7 0x1c5a008c0330021 0xcc43847178066))))) (q (q (q (q (w 0x1b7e01986de90e3 0x2baa576c03315d9 0xcc1434aeb8066 0xa560198294850f) (w 0x22ca0ffc03303fd 0xcc54648b38066 0x26d601989b4951b 0x982019c0330add)) (q (w 0x85c49d456f9276 0x18040bf8b7105ba 0x1ce40b8872696e3 0x5fc3ac4b779112) (w 0x24f43ac4b7982e6 0x21c45b885f296fb 0x2dc611182d490e3 0x1b62575c60115d5))) (q (q (w 0x26e42e74b7f8016 0xda414149b993e6 0x13b62e184ec8507 0xca333c62b0ccd) (w 0x35412f40339432 0x1ce43e18759047a 0xbfc35883569703 0xf941f18a770162)) (q (w 0x226443083c91572 0x2e0e2cf86e30dc2 0x8f44ef893b05b1 0x2dbc5bb86010576) (w 0x125a4efc7450e4e 0xf8c17f8b6f96ae 0x1b8444c82e910c2 0xba61e4859f0dc6)))) (q (q (q (w 0x8ec32681d50361 0xadc285832f000a 0x139c47086db09ce 0x18044b0882e8c9b) (w 0x19342b08a5b0be6 0x163455c83e50146 0x1b8c37088990dee 0x91c2cf84e70792)) (q (w 0x12141748355087e 0x1d940c68aa68147 0x1b8c05780bb13e6 0x21342a3859f159e) (w 0x22ca051c9df0146 0x180416e82d9050a 0x1c9c39c8b770576 0xa3c49642e98e8a))) (q (q (w 0xd5611e8aed032e 0xd52052c1210149 0x26e2090c06d0c02 0x48439c43558dee) (w 0x122424784851706 0x63439f40a38146 0x1b8c05780bb13e6 0x21342a3859f159e)) (q (w 0x28e24280a30e8a 0x22ca326c2550b9d 0x18045a882dd0b7e 0x1f0a4dcc73916ee) (w 0x2fc490876b15d6 0x1b452d89b9159e 0x1f3c13487449373 0x1b1444c8a4093bf)))))))) (q (q (q (q (q (q (q (w 0x6b44da8a1d0e4a 0x15844fc8a191166 0x2d442f985930b7e 0x1ce43968601056a) (w 0x26d61e4806d0e86 0xb64553c2291351 0x2ae615a860105ba 0x24843e18b8382f6)) (q (w 0x26d45678b87817e 0x121403680a313be 0x167c1aa86e28147 0x23a448f43558a8e) (w 0xf2405781d9100e 0xd524dacacf0f6e 0x5fc4384355815e 0xd5441788718c02))) (q (q (w 0xa3c1574355815e 0xb625c4c2dd05be 0x8a4116893b055e 0xd545674b899712) (w 0x2de40618a2086ab 0x19344f94b8b91b2 0x151c2cf86e30dee 0x2762326c7c3159e)) (q (w 0x95449448839106 0x1bdc4f9861b0b9e 0x7642a3859f0dc6 0x2b3c32684eb015e) (w 0x8b4150461b9716 0xb7416c82a18b7e 0x2ce415a8b510266 0x186c417860102fe)))) (q (q (q (w 0x12141aa806d021a 0x5fc4da43558146 0x28e05183551062 0x173a1aac4e709e5) (w 0x67c13b825f1136 0x29f230dc73b11ea 0x20e43a188f50176 0x1d640b887468c9b)) (q (w 0x2c143ac489b8f92 0x18045c449b5904e 0x2ec44d89b514fb 0x199a174c0af05d2) (w 0x15e40f7820b0b5e 0xdbc07680ab0b9e 0x10041948a4b0dde 0x7430d80bb0162))) (q (q (w 0xa6c1f18a7705e6 0x1ba444c86f710c2 0xf242cf86e30dc2 0x1224057824700da) (w 0x7603682e9091e 0x2ec47a82910ec9 0x3b605787451076 0x2bc076801d0c99)) (q (w 0x24ea00ec06d0146 0x7456741ef8366 0x16bc1bb8b54803b 0x26a42e585cf040a) (w 0x26e44ef42e984ee 0x16be11182de8653 0x123c2448ac505d2 0x218414d83e30652))))) (q (q (q (q (w 0x1b8437488990dee 0x1c940bd859f0dc6 0x1ce439686010186 0x277c242831b0e86) (w 0xba6051801d0792 0xca6008800f16fd 0xb6416f822d055d 0x1b45c382e88c37)) (q (w 0x76567801d13be 0xf8c37b82f30de1 0x9dc2cf88e90dc6 0x20bc0cf88f5141e) (w 0x2bc43883c9104e 0x2444f742e9890a 0x2464094815901e6 0x8a4118822d1166))) (q (q (w 0x24615d817305aa 0xaee46c80c316f1 0xe42326ca5b05a9 0x16a45a843918446) (w 0x1b8c13b86f70b96 0x1f0c300859f0c36 0x1d62438c4850f9a 0x186c30087750122)) (q (w 0x10fc1bb8b6e8123 0x21841f185cb0b9e 0x1b8c37088990dee 0x9dc086831b0b3e) (w 0x2461e484850122 0x20bc3bf8aeb0ec5 0x173a048c4850122 0xf8c50986ef04a2)))) (q (q (q (w 0x1b8444c86f710c2 0x3141e4859f0dc6 0x24459c8489091e 0x21c4061810d0636) (w 0x1b405182e90576 0x9dc3784091803a 0x9460cf88f5141e 0x1da415684cb05b1)) (q (w 0x4fc09e84710102 0x8c411688b30252 0x2063c0817f0c9a 0x9dc2e5843f1069) (w 0x2dc51787650102 0x201c12887cf0186 0xbcc418817f03b2 0x226437b886107c6))) (q (q (w 0x20ec2cf86e30dc2 0xf240578091109a 0x1b4086831b0146 0x29a200ecacf003a) (w 0x24600e8081890a 0x28e15688b305a9 0x2bc05d875f0ec9 0x2444188acf0e8a)) (q (w 0x2a0a05bc01d09d6 0x20ec4ef813d833e 0x7403680b70122 0x94614488b2816f) (w 0xa2415788b305b9 0xaee2fd861b052e 0x2d62174c3770af1 0x22cc4618b670b76)))))) (q (q (q (q (q (w 0xa4c41f822912fe 0xb6415588b286ef 0x22cc3fa443f85be 0x186e21f8289147a) (w 0x2c1c418864d82fe 0x2dc04887b70de3 0xe8c2ba401d803a 0x54c445409189be)) (q (w 0x79c121827504ce 0x1cb405886b0816f 0x3d43b5475f8792 0x1ce405f87c28ec7) (w 0x7360da81cc8f03 0x1cb2019c5b70065 0x1fd649087250186 0x20d63e280bf0e75))) (q (q (w 0x1d6241fc5610be5 0x25420b2c16514e6 0xcc14646958d2a 0x21c62a384f48067) (w 0x6b44d8488b831a 0xb041c9839904ce 0xe663ee8775092e 0x216c39f88c91369)) (q (w 0x167c08586e3014e 0x51411e89f9036e 0xfe422b84530732 0x7421c84850792) (w 0x112c42387ab047a 0x6745034399803a 0x24b414e80328e7f 0x1cfc5c08457105e)))) (q (q (q (w 0x12143d58399021a 0x1214090823d003a 0x48604680988067 0x1d343e18b830f3d) (w 0xa76019801d08ae 0x17c415f80910f59 0x7fa048c5f90b6e 0x17e41ccc5f1057e)) (q (w 0xa743e6873f8b6e 0x112c24280330f86 0x9a439c4033803a 0x2523d6c033053b) (w 0x49c03988bd14f6 0x18a40c781470296 0x1bbc52582390e26 0x1b3c00a861100a6))) (q (q (w 0x216c08680f701e2 0x1f741ab86250c46 0x1da44df40538676 0x1eac1fc8053085a) (w 0x34c36740538eb2 0xd240124073818e 0x10b436781b300ba 0xb5408f80f11352)) (q (w 0x14c38e823100ca 0x9c1f380f700e6 0x125c1ab82b50cda 0xf241fc83db1086) (w 0x1bb431387dd0b3a 0x238443086e31132 0x1eb40b9859f0dc2 0x1eac21c803308a6))))) (q (q (q (q (w 0x2d5c00e84570eb2 0xf242cf86e110c2 0x1dfc0818690804f 0x9c040882e80a7) (w 0x1765c18724804f 0x9c02e82690065 0x29a43a1405d80da 0x121402e845704d2)) (q (w 0x1d2a02ec033003a 0x5fc55c8065852a 0x2d4415082dc80e7 0x20630082b5087e) (w 0xcc12385c100e6 0x1740bf8065090a 0x24459c4065804e 0x112c242817f00ca))) (q (q (w 0x1740868027003a 0x1740bf802680cb 0x1ce53487b480bb 0x1214039873f0101) (w 0x4cc01382470896 0x7403284570066 0xe443d8402780ba 0x982019c7f3092e)) (q (w 0x2bc1f080ed1116 0x17622b87650522 0xfc13382c90391 0x63405086ab036e) (w 0x13b418087130d62 0x214411e87f30792 0x5ec3db8291087e 0x20c43e784570eca)))) (q (q (q (w 0x67c496406590c2 0x16140f885c880e7 0x151c38980650326 0xa44039883b0602) (w 0x1edc3e784570eca 0x22641e4805d07ce 0x1b8437186f710b6 0x1f4c322848f06ae)) (q (w 0x167c374829b0066 0x114c21c883102f6 0x115c3b282910fe6 0x9c3db87cf003a) (w 0x1edc148885111d6 0x1f3c00e84570eca 0x23aa019c269004e 0x276202ec8a50ed2))) (q (q (w 0x20643080658792 0xcc3a28ac900b9 0x1d9441887b702f6 0x76013801d08ae) (w 0x5ec019c0a70d5d 0x25344188b0706ee 0x17642683db0f9e 0x2460bd8299087d)) (q (w 0x17204ac25105a5 0x1d1400e87b704d2 0x21343db86f1004e 0x764f88027003a) (w 0xb5c114822d016d 0xeb42594027856a 0x24b202eca4d12ae 0x10c19c40b7832e))))))) (q (q (q (q (q (q (w 0x10e25284c5069a 0x1c9406680df0d69 0x34e2d68440818f 0x292076c5290f89) (w 0xfc0e440a58472 0xad411682dc824f 0xaac0f341478c02 0x9dc1f08a048297)) (q (w 0x1cec2a389dd12c2 0x20420f8c0af165e 0x21841e482e50d62 0x7c405e80b10dc2) (w 0x1b42d5885b0dee 0x100400e859f0dc6 0x167c37088610792 0x4a4459860e83e3))) (q (q (w 0x22843bb42a18522 0x98409f818d0542 0x216c248829111ea 0xa8600e859f0dc6) (w 0x139c431826b0505 0x2cbc3ad828393ba 0x216c03682a10b56 0x112c370886d0dee)) (q (w 0xb8c32e866907ca 0x123444c83c907ce 0x16ac2cf86e30156 0x2884248889b090e) (w 0x88c32d42a1803a 0x40c307868b0557 0xa0c3bb42c980e6 0x33406f80730592)))) (q (q (q (w 0x1bdc42d806d0522 0x197433486e110da 0x1b8c055848d05c6 0x226c24385ab0b3e) (w 0x1d6a141c01d0922 0xb26039860f0556 0x6cc01580a70025 0xb24142893b1166)) (q (w 0xa8414187470206 0xf942d580ab00da 0x22641e483e705c6 0x124444d859f0dc6) (w 0x7c600e81f11442 0x4fc051c1290145 0x218405e875e8507 0x1cb43dc88110dc2))) (q (q (w 0x7c400e859f0dc6 0xb5411682828543 0x151c00a85e68507 0x172407e84010db2) (w 0x40c3dc85ab04ee 0xa405386d88593 0xa0c11680a30282 0x40c15982c905aa)) (q (w 0xa841f383e50896 0x1dac0b889790e9a 0xf240f887c30e5a 0x1bdc44c849100da) (w 0x21842d586e30156 0x742cf86e110da 0xa8653f887883e3 0x20ba164c60706ed))))) (q (q (q (q (w 0x3f4029434994fe 0x9840ce81f70efe 0xac40d9836483ef 0x7de1a481f7134e) (w 0xf6c01942a18542 0x22b21a4c8790f92 0x67436788b30152 0xacc11e879d0526)) (q (w 0x1dd44178b6d0206 0x158c5c2878286cb 0xacc2cf86e111c2 0x1244164877f1072) (w 0xdde039823d003a 0x6cc01580a700a5 0xddc14289a71166 0xa841a483650592))) (q (q (w 0x1b400e849103e2 0x5c404a843e850b 0x1dac1a4c6070543 0x1b414287c30f9a) (w 0x27c40f8801d0922 0xa1614989e083e3 0x1db2048c6070121 0x9840ce80f501e2)) (q (w 0x17242a3875a86ef 0xddc13b829113da 0x16ac24880f7165e 0x742cf86e30dee) (w 0x222405781f706ef 0x1d1a1c8c01d0922 0x32406c80130206 0x1244510837701aa)))) (q (q (q (w 0x7da1bbc391003a 0xddc00e84911112 0xd94164805283ef 0xddc0fb80c901b2) (w 0x12440f8806d1112 0x12443b14053803a 0x14e029801d03e2 0x2d6c16f822d0559)) (q (w 0xa244598a3283e3 0xac40a541f7852e 0x14e02989f08297 0x6d60da80570391) (w 0x1b3a164c2fb1691 0x185a1b2c0fd0206 0x1e0a1bbc0b1017a 0x15ac2f243918ac6))) (q (q (w 0x12742538328885b 0x125e0ec882a8883 0xf9c05f866d16d1 0x1b8c370889910c2) (w 0x14c1e484530b3e 0x29ba24ec01d090e 0x30c22e837906e2 0x1ba444c829b07ce)) (q (w 0xf242cf87850dc6 0x74246848700a6 0x11761a4874286f3 0xf24590849d06f1) (w 0x276c053876c86f3 0x1dbc453849701ee 0x115c0b287471592 0x111a24bc01d0922)))))) (q (q (q (q (q (w 0x125c3bf8ac9114e 0x1244242844b01ea 0x2b1c3b74497803a 0x2bc061816503b2) (w 0xf2424b80f5159e 0x207c00e849100a6 0x14a0b2c01d0922 0xaac16a449784d2)) (q (w 0x1bdc15989dd04ee 0x226452085ab0156 0x14c00e859f0dc6 0x9a435a42ab8792) (w 0xaac1828015093b 0x193c338810301fa 0x121c24685ab0156 0x1b8c370808105c6))) (q (q (w 0x20600e80530b3e 0x202155c56b0af5 0x2060b8837902ca 0x124404082690e4d) (w 0xa74029801d02ca 0x1bba040c05302ca 0x2cec13c80c5035e 0x2044f28acf1226)) (q (w 0xde4171848d090e 0x23842d580ab0dee 0x742cf86e30dc2 0x1174393405380a6) (w 0x7424884970e72 0x27c4036805302ca 0x1fd40488742803b 0x1c92029c247017e)))) (q (q (q (w 0x72a040c7430122 0xd02055c0250356 0x257c37040c586e2 0x59629c85370b3e) (w 0x8ea0d7cb7114ad 0x20cc05084ef0602 0x9dc42880730d0a 0x14d422b85c90eba)) (q (w 0x1f9429c81db0a76 0x6c428540a18f8e 0x75c316864b03b7 0x19b447085390a6e) (w 0xd2442041d790c2 0xc0588acf0142 0x40c07a873d03ae 0x178c24888290ef2))) (q (q (w 0x216c37b858d10da 0xf242cf86e30dc2 0x1ebc29c85370a76 0x14dc4e14003803a) (w 0x23844fc80a18a72 0xc422859f0dc2 0xe00e87c7047a 0x21142f282a3035d)) (q (w 0x9dc41489f902f6 0x14d452085c90eba 0x1ffa0d7c5370a76 0x20a40ba81d902ca) (w 0x2fc061873d0eba 0x7400187af015e 0x21142fc84d882cb 0x1de42bc84910762))))) (q (q (w 0x14dc29a842701ea 0x9a439e41d7890a 0x2b3c225882903ae 0x2840d7884102ca) (w 0x14ec2c6823511c2 0x21b4374829b0a72 0x1b8c44c86f70dc2 0x1ffc1e480030b3e)) (w 0xe4f8801d1592 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66527433515093),(2,1823994134176776196),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(16,792726454290980997),(18,1044931881915957381),(19,633902378359451043898707943576),(21,792726454291046533),(22,125357748953229),(25,9335007363934308204693),(33,5172571589354438780066507030536328),(40,21763099804354644795244548),(41,68008313037435123691593749),(46,633902378470176560832933511326),(48,7969898762884168753285),(50,188022327517257),(54,168),(55,3166850113202627131669033295454382120826470417),(57,125906699329705),(64,8301796025077529280536),(66,1860047126223577158),(72,139103321792669),(74,9445872480360206696607),(75,12147204133),(81,56825859963045235924377755),(82,130869245478019521155596307),(85,70126110063690805182537894),(90,17114800344),(91,103366241132713),(96,140204444491929),(98,99135754550044025355288644),(99,6678405983748827086872),(105,126035128804232467466305562),(117,954862087519273109),(118,8597088060841141239860),(139,227057406296151),(144,53199193144132843315757192),(147,792726454291169415),(158,139103590326441),(163,1148541611648819360),(165,1564844),(166,5760439563852157033776580529463316),(194,140204444410069),(195,197370861011038),(196,15906668685),(197,7969754636150751002757),(201,1315079681447600132),(202,1315106069726666756),(210,8707908163811694452869),(211,28412966877236173257998344),(212,77380587534779238151790760),(216,161631296610310),(218,6494042136800291659911),(220,209465488941118),(230,8560077473055761301639),(237,108209708036477792544997382),(238,1769972931565568044),(240,188022797295689),(241,1135011022027219100),(242,139104060448925),(243,12483674284),(247,103915996913831),(248,9445579735388707348633),(249,881501563393400308432514744324),(251,9445872500152758247583),(255,9445872513898734149806),(256,1067465272343003277),(260,1720444884831576111),(263,886396503815519383892395081732),(265,572024229194293333),(268,9445777897071450554528),(271,1958031),(296,139100905939113),(297,272378244440727803628008054837),(311,9335178524913900683425),(321,544751048198735983864832041108),(322,1153060607593193620),(323,16980385937),(325,103915996954781),(326,139100905971886),(330,140202833322137),(333,3481969),(334,123155503849525),(336,1153060607928639647),(341,13577375654783513657391),(342,12819202207),(343,17114325164),(347,1612349146718314566),(349,140204712468640),(356,2150158272886700121074969509773318),(360,267426484283635822124312592404),(361,140749300826271),(368,80273342496835),(372,13577299091389214728261),(373,108311694327940),(374,109411205955716),(375,116008275722372),(376,124804368744580),(379,32519615815150316170870776291770212797987491790892),(382,99135754586070623149162501),(385,14315051745353585434628),(387,11953940565911115702276),(396,1026937276964864197),(397,548888),(398,1026932878649892996),(399,125359158239381),(404,981897982156111924),(408,12027664488512367419431),(410,113263121064070),(411,117661167575174),(412,117661570228358),(420,139103321792671),(424,1139534415213011140),(426,1603338648727093284),(427,15053020595190753755202),(429,112709740839044),(431,9335065929974877429893),(432,113809252466820),(434,15033688196),(435,120406322233476),(436,13134550210374361653293),(437,66526762426441),(441,1860056470931497033),(443,15089819494548301324294),(445,9445872495206566863053),(449,1153060606586691772),(451,1711436584052031547),(456,1612358493708001318),(458,115465033918169381509677135),(459,9150490364358582894712),(460,9445881522749269852380),(461,1153060609606779061),(462,128452427041132916653998094),(471,140754334113952),(500,2535558722513623052041774440882196),(502,15053034108739421585474),(522,140754200223945),(523,1612356293946572838),(534,1720444884831682607),(542,140750240481341),(543,140750106206368),(544,8302039248048468779060),(546,7859218291844506132628),(547,9335065933273747882137),(558,8301796028927699812376),(575,8117414157133615939717),(590,5608467797629438206005),(599,140202833797279),(602,9371954918370355814558),(611,25233924169),(628,1868003),(665,309521886043794948981476966473),(670,4686022491057678901321),(671,8449599696438547423365),(672,572025878931292208),(673,14094924830806664527910),(676,13134550210374361784388),(686,130307430383788),(687,138554371571884),(694,38387490355314592152240172),(695,99517480599700),(697,17047609550),(698,16040706222),(710,1878068121400131634),(717,1612345847780466735),(722,136904567357609),(727,140750106132529),(728,1720444884026613847),(729,1720444882952609823),(730,9445872513899069669533),(750,9335178530960543547549),(756,572012684321996838),(757,945894395922114293123911499846),(758,1153061709118423246),(773,32038674276312695781498884),(774,218256145440774),(776,1787965337157812228),(777,140750106255527),(778,15237379929192672763923),(779,1842008532686258180),(780,13134568226422340083780),(781,140754468282528),(782,3547445),(783,881516070650823149021578166292),(784,3910970977696532979718),(789,1751958533056086060),(794,3514649),(795,3547417),(796,3416349),(797,1866192158128120523177374324523020),(798,3547421),(799,3547423),(801,3252517),(803,3350821),(804,3252519),(806,1153060607928639641),(807,14352044320389790793794),(808,13134550210373355151433),(809,1711436585126027349),(810,1819512527466643500),(811,1842030525603495980),(816,8560320698774741164228),(817,1866130252360779871084523250941964),(818,7674606730970861240456),(819,32038784983802034472189980),(823,3252549),(825,3252551),(827,16913375373),(830,274854728576339464525260996652),(831,3481929),(832,15827774833589406449672),(833,1544795152307732550),(834,80273342496875),(835,14610298737421724516418),(836,92368775725188),(837,1026900988382969956),(838,900800198816596040),(839,954843394345042004),(840,1134987379439861884),(842,12581174911410308309065),(843,3449173),(845,3514709),(847,454911396825079844),(849,267426484283635822124312633364),(851,3514711),(853,1143994578694602878),(855,9335007363934308204690),(856,123625283020400502434316292),(857,963850593599782998),(858,684627416702812184),(860,3121495),(861,3449189),(862,3481957),(863,16711950489),(865,4612235518061845119014),(867,3449191),(868,3481959),(871,123155101302916),(874,12544240880419607224340),(875,12101519022650443767878),(876,810728206269186100),(877,1860053722890649650),(878,1711437685778645052),(879,17114833056),(882,77380661294731738014687439),(883,900803498022150168),(889,1117012568181407864),(891,3416445),(892,13221699716),(897,3137845),(898,4612077878329112698909),(905,195720318328868),(907,1148541615004549255),(912,9445746396616225054880),(916,17114833134),(917,990910679573217413),(919,186922681524277),(920,9445872513899875238061),(932,139104932765849),(935,9335079445721897148584),(936,9445872513899271258316),(947,140204712960173),(948,7969754636151019479173),(957,1711436585125773371),(960,1008905282778734613),(961,1612355194434920486),(963,462804790410955565399615852606480080601094),(964,77380587534781988810170516),(965,8302025743298712903840),(966,196821105025094),(967,1878069770868924493),(968,37783433336941040001228877),(969,563016480653590596),(970,139100369035433),(971,16712007905),(972,8458606640825314068308624958464037),(973,71637267518359673010102420),(976,247610980104290664207699984388),(977,900818887359651892),(989,137454256013490),(996,10805813278),(1003,9371972920119111884869),(1005,1153025970829262897),(1007,1026937271394050132),(1009,16980582616),(1011,247610980067397176060280905734),(1012,98966315237428),(1013,1148555909729329329),(1015,1116972980930379896),(1016,140750106132625),(1018,810733705034899477),(1024,1540300897656692809),(1039,15033638942),(1050,8412526029114077519893),(1055,1153061707239112815),(1057,119688268305299409180672066),(1059,1008927271266779188),(1063,1540282755446358089),(1064,846776247090651269),(1065,14093884498192089202719),(1066,188022797295701),(1067,114860497212369227316109380),(1068,9408852908468805959840),(1069,3416421),(1070,33249445004552116728627268),(1071,9408812373322977894598),(1072,3383639),(1073,210015244755006),(1074,1153061708313116883),(1075,8117540287063193264261),(1076,1153061709319864540),(1077,1531274456680013844),(1078,3383679),(1079,3137917),(1080,13134644787616005259300),(1081,3121521),(1082,4686036004056255397968),(1083,17249017980),(1085,136903761535048),(1086,119305065267224),(1087,391859901724917780),(1088,140204712886460),(1089,187472571678793),(1090,136350247354398),(1091,12950091770787864870978),(1094,1148557008301686972),(1095,140204712886453),(1096,9408852909568586088608),(1097,1711436585125765173),(1098,2941271),(1099,1153058408301666473),(1100,3416405),(1101,10804772892),(1102,1720444885033402462),(1103,14094852773213029195807),(1105,8302007727800893153481),(1108,1720444885033402430),(1109,1153061709319864508),(1111,125359358943337),(1112,136904567431369),(1113,12483698857),(1114,8117540287063462060180),(1115,1724939137671037008),(1116,3023207),(1117,136903694819497),(1118,262470492037476332793191841836),(1119,1153040265285402696),(1120,117110606307475),(1121,9445872497403912134830),(1122,9335025395928627650708),(1123,12617949332),(1125,15200585535083281694728),(1126,2924885),(1127,31435797935134301074259988),(1128,1026904286045216792),(1129,139100368904325),(1130,572025878931538000),(1131,140204713124072),(1133,117658549952598),(1134,3449209),(1135,4464580494630958309396),(1136,3383655),(1137,188022327418899),(1138,1139534415481462938),(1139,9408852908468268695711),(1140,22885113960),(1141,139648245465214),(1142,196819158687817),(1143,25569468520),(1144,136904768757961),(1145,1157562007659987028),(1146,1031427680908943508),(1147,8560320698775009566884),(1148,13208364209916231737417),(1149,210015244755038),(1150,3449161),(1151,1153061709319880926),(1152,262468981064678267941168398340),(1153,972865490711117959),(1154,9298203974172413624516),(1155,9298226493818341236872),(1156,11990861078954968186946),(1157,12148048020),(1158,9187460452736961183945),(1159,9335097462319832735940),(1160,139100368904339),(1161,1711437685778645084),(1162,1531278304836354068),(1163,12544200349122673680409),(1164,140204578291884),(1165,3514697),(1166,140749300818077),(1167,12544240884268099321929),(1168,810733700538114069),(1169,3121493),(1170,114860497212360430753120276),(1171,1026930674592751688),(1172,8412616116498780954676),(1173,1013427024415588488),(1174,12617949348),(1175,66497856896837421320347788),(1176,1026930671908069381),(1177,38388006841633956014825492),(1178,37783433354950489835978772),(1179,15200680126069894455316),(1180,13134635782615975370820),(1181,12685058222),(1182,12147990676),(1183,2924873),(1184,103366241173637),(1185,16980582632),(1186,257515709381291294091886362632),(1187,9335097462319832473764),(1188,27808430166941764950327304),(1189,104464342556721),(1190,1143995677669294132),(1191,855787295105867921),(1192,13208364209916433064009),(1193,414379000178745364),(1194,1126004373065261210),(1195,1153061709319880894),(1196,7674638256168252850185),(1197,139103052849180),(1198,137454121820307),(1200,1711436586065633372),(1201,1711436586065240109),(1202,1026940575633997924),(1203,563016480653484105),(1204,4686036004056255414320),(1205,136904768757913),(1206,9445881514501254799550),(1207,4612235505416387600413),(1208,1540300897388142623),(1209,1612349146718167110),(1210,33249297354026786837020680),(1211,9445872506202488479932),(1212,12544348967910376710169),(1213,954848893111279748),(1214,140754200305879),(1216,12101532526851584565256),(1217,210015244730462),(1218,12544348966810663755796),(1219,140748226289725),(1220,38388006954236043609112624),(1221,4612077878329112502292),(1222,140754200305877),(1223,16711950549),(1224,117658348617861),(1225,9445809430515112214672),(1226,16711950551),(1227,117110136447109),(1228,1607853794636169276),(1229,12617949317),(1230,1013430327178879174),(1231,136353871331448),(1232,139104932864153),(1233,140204511600855),(1234,423388948346871828),(1236,12685000861),(1237,1153061709118447775),(1238,1950076232515354632),(1239,197368176328774),(1240,4058752118411607195686),(1241,38388006841633956014825497),(1243,77379554476576516559077533),(1245,1116996073828696184),(1246,267426484283635815526437519368),(1248,4058770142157039075366),(1250,572025878931275814),(1251,572025878931177510),(1252,999917878962176135),(1253,140749300826269),(1254,1612356293946572870),(1255,77379554481080115515695264),(1256,77380587521266241387438240),(1257,12581242475300793319484),(1258,12581165904211053658180),(1259,703177750965524787600768081940),(1260,188022327492681),(1261,7969898751339095335045),(1262,1711436586065633340),(1265,4612231011163079073852),(1266,4686036011203080978492),(1267,9445746398265559466160),(1268,9335065929974743187652),(1269,6493974569610130817105),(1273,126035128867289459990429732),(1274,75564874335441879278280861),(1275,210562785665109),(1276,17114218662),(1277,68010268698602297154412704),(1278,103366240837765),(1279,103366240018453),(1280,7969952822025031950489),(1281,9150287690829337960533),(1284,124807187701924),(1285,572025878931292220),(1286,12101532526851450347528),(1288,1008923426667438233),(1290,13208364209915493425190),(1291,14020088513048594579485),(1292,16040476847),(1293,1153061709319389359),(1294,1612349146718314534),(1295,37783396443444095414935572),(1297,1657394489109315632),(1298,11946737727),(1299,1612344197774909478),(1300,210562785665106),(1301,572004986935386150),(1302,1720444882952806479),(1304,38388006850642804537008153),(1305,1153045211477541023),(1306,12752142471),(1307,7896062245344027803797),(1308,9335065929974743187604),(1309,102762421323924269040902169),(1310,16980091054),(1311,6641539505101927538740),(1312,12544348966810663952413),(1313,12101532534548837507140),(1314,1153061708312854707),(1315,13909408048608015351885),(1316,77380587633865579531305157),(1318,1153061709319749822),(1319,1130533264211607716),(1320,9298185943824139460677),(1321,12483698833),(1322,1153061709117513823),(1324,136353871233054),(1326,6973441285742484324444),(1327,1153060607593251003),(1328,9335025395928628043977),(1329,1540281106178916383),(1330,1612398076529279077),(1331,9372085538152712339582),(1332,17114833118),(1333,2576128491667288936085707345477676),(1334,1153060609606779037),(1336,1711437685778587708),(1338,1711436584052023325),(1340,76170185763930494244798588),(1341,1612345847981678639),(1342,1148541612185690272),(1343,16980025492),(1344,1603340847951945796),(1345,16980025508),(1346,990910129817288852),(1347,7221171720673890716718013046562884),(1348,1148548761964495038),(1349,940942028867007175288410374204),(1350,1013429776952729733),(1351,11658626014899555631132),(1352,1720444884026376251),(1353,623989487689483388551901184148),(1354,3088743),(1355,981902380337037398),(1356,7708197100478522779962659396091940),(1357,14295670941),(1358,8449581680390569533588),(1359,68916741670855888258367620),(1360,1121517267924459668),(1361,1148557009912430780),(1362,1008921229187940551),(1363,103915728478365),(1364,12654952880505891864644),(1365,136903493492905),(1366,1153061709319749838),(1367,107599010100150317097787465),(1368,1022438075987951764),(1369,7674638256168252850309),(1370,104465551450281),(1371,1148538315999994054),(1373,63145591533838133689800915740856385574),(1374,77379554490087314904653984),(1375,77379554463060768935116959),(1376,77380661420837475920101550),(1377,139104932864216),(1381,140204444491992),(1382,12752167047),(1384,16040845486),(1385,17114800360),(1386,9445881514501254660255),(1387,140754200305817),(1388,140204712829085),(1389,8265145769249180598430),(1390,12544200348022960726041),(1391,139104932782293),(1392,136349710483542),(1393,4058752124459726594118),(1394,8265136760400524206236),(1395,136904768676041),(1396,136904567349449),(1398,1153061707239014572),(1399,1148555360644874430),(1400,1153045212417196191),(1401,2924853),(1402,1121518367436087431),(1403,8449622216635707965641),(1404,4685864848025203187729),(1405,12101532526851450413073),(1406,139104932864215),(1407,136902687924377),(1408,22079807592),(1409,9335025395928627650713),(1411,17249050750),(1412,8449599696438547783828),(1413,25233924197),(1414,123159933731020),(1415,8449581680389965119635),(1416,1139548159779504309),(1417,1153061706366836926),(1418,67103352950441143683924100),(1419,1153060608667254995),(1420,628941550262556261794629034137),(1421,138554371571901),(1422,999919528296767623),(1423,67103352950441144154128518),(1425,140204712927447),(1426,140204713124056),(1427,140754200207513),(1428,126035018141776923609833493),(1429,24093073512),(1430,1148557009039925461),(1432,981901280825409620),(1433,7822126636516986896468),(1434,1031427681311695017),(1435,262470492037476332790507159556),(1438,7859218291844841676948),(1439,454915245249994790),(1440,1153060608667254963),(1441,262471399174598936929398964252),(1442,13909417055807135875151),(1443,11946811561),(1445,990909029500002437),(1446,66498890031625530464845957),(1447,1612358492567126054),(1448,140754603163870),(1449,107598235323386772274618404),(1450,2535571103424878000936832075251758),(1454,1153061705090981983),(1455,1067469673342738564),(1456,140204444491991),(1457,210021687222394),(1458,140204444549345),(1459,125906632220841),(1461,972865490711109768),(1462,123156309180468),(1465,140754200338601),(1466,1148555360645005502),(1467,10804772888),(1468,10805780508),(1469,1013427024415490181),(1470,123157450227740),(1473,140202833420445)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722917,get4 s2722917 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722917 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7621f8aa71395 0x9fc4e940a182e6 0x1fba0b2ca4108ae 0x23c20d7c10301fa) (w 0x2ec3a041d78a56 0x22544ec41d98ec2 0xc1621288968477 0x2d921bccaa913b1)) (q (w 0x19dc01a44978a4e 0x212262c505094f 0x1e8c20144ed8f46 0x5ec304801c8a77) (w 0x183e0fa86668bcf 0x1f0a311c52b0b41 0x62c3f446258bce 0x1fd43e1842902fe))) (q (q (w 0x24ea313c7cb0c4a 0x8f412e8629968e 0x2bc31380af0c5b 0x6bc3be46278006) (w 0xa2c05b464b8922 0x96a05bc2bd055a 0x1bfc55d42bd832e 0x1a4c34d848511c2)) (q (w 0x212422b8985134a 0xc1e48277051a 0x99c0d681b31282 0x29c07489910582) (w 0x1d8411e83f907b6 0x49c08542c18006 0x99c05b8215024f 0x96411e828b0366)))) (q (q (q (w 0x1a340eb8364816f 0xf24081868b119e 0x33405b4259831a 0x115c4a9868c816f) (w 0x3a4009869115fe 0x3dc074428b87b6 0x99a32dc0a7000e 0x96c0cb865d8296)) (q (w 0x24f406687ef036e 0xc1488851047a 0x2b3412c810a8ccf 0x1cc0cb83f90296) (w 0x3541fc80b7125a 0x199c49e80df019a 0x27e442540b78c4e 0x24ec2e581b30b56))) (q (q (w 0x231c06ac23d04ee 0x115c4c2869b0dfe 0x20da12cca7f1092 0x1bfc06a807312c2) (w 0x16ac22b89850d36 0xb04357884b1092 0x29c32d87ef01b2 0xc3b0825907b6)) (q (w 0x8f431440d58792 0x4643f1828a84b3 0x196c12c899b01d2 0x3541ed862d014e) (w 0x24a205bc627016e 0x1f0c1f3849703ae 0x1c342a140d59132 0x3a635286a70d92))))) (q (q (q (q (w 0x1a82145c6030b69 0x1ef41e489d901aa 0x149c2a387c481ab 0x24d43e186090b42) (w 0xb061e484570b56 0x24a43de869507cd 0x158c293852b0f8a 0xb043e686050b42)) (q (w 0xb0600187cb0792 0x17fc2d0852b01a9 0x18943a682c10f9e 0xc31380b70f96) (w 0x35643989dc816f 0x1bca160c4630de5 0x247a24bc3bb077e 0x232a2a1c3c91106))) (q (q (w 0x2732191c3730646 0xe5c0e643738ac6 0x90401882eb03ce 0x282412d8501128e) (w 0x14a40cf8b3504c2 0x16d60bb82d4839b 0x218a312c93912c1 0x2c6426c462790da)) (q (w 0xd641ae837f09c6 0xd02314c7510bae 0x824155462d8aee 0x196e0f5857a8557) (w 0x140427f803116bd 0x8fc0cb81e68ccf 0x2d5211fc25d04c2 0x27541f1466d8a9a)))) (q (q (q (w 0x1bbe54383e28d2b 0x720ffc21d03fd 0x11c4160401d82f6 0x126c25286f2843b) (w 0x23d450486668583 0x1bc6295842e8ccf 0x225a34ac2f90d29 0x11bc194442b8856)) (q (w 0x22643cc473f88c2 0xf244ec869f0d42 0x13ca34fc4e705f2 0x216c2c683e7049a) (w 0x16041bc424d9132 0x151c1e482f90d3e 0xd4c1cf833886f3 0xc9c3c644f3869e))) (q (q (w 0x12341968ae28e97 0x240c078868a8ebf 0x1d6c21481750ed2 0x91c05780c3106a) (w 0x68418885048ec7 0xef437947698a52 0xc4425387688edb 0x63438944a78342)) (q (w 0x84e24882128ef3 0x212c2d580f50efa 0x1dfe001882d0c02 0x20c4109c5ab0425) (w 0x3d430487750bfe 0x55c09f477f8efe 0xde405b413f8506 0x4fc16781c882af)))))) (q (q (q (q (q (w 0x254c515844b035a 0x55c41b81a10792 0x2dc2d5896f0ec2 0x15f2141c003035e) (w 0x136c01583b10446 0x121422581ad0da2 0xc9c4a98a2b010a 0x1e161e485630a7a)) (q (w 0x1e662b1832712e9 0x16c391879d876e 0x6bc3c28283008a 0x16ac4b7876102f6) (w 0xc05b86011096 0xcec2188741017e 0xc05b83db07f2 0xa9c2b488bc8507))) (q (q (w 0x258c42985e30b66 0x114c22686f70e1a 0x21544d286a10d4e 0x15a62d580bf0922) (w 0x1bec0e486bb0ef1 0xb3c4d485c90366 0x1d84225813f04ee 0x20dc2a38165126a)) (q (w 0x129e0d78063094e 0x8b416780a30281 0xb540d989a88b67 0xeac1a6402b8056) (w 0x133c265821d02b2 0xb3c2d980a30976 0xc4014802b045a 0x6bc03184a701d6)))) (q (q (q (w 0x2fc12383db0566 0x180442585ab0e82 0x1df444282831006 0x1d04300884b0ad2) (w 0x2dc00183c90fda 0x113445e402b8efe 0x182401540a388a6 0x1a7c2d288268057)) (q (w 0xcec2178003105a 0x2dc2d583f907b6 0x26a40d980248507 0xa42d944a7859e) (w 0x112c253813f05aa 0x59449a87591136 0x4fe3ba83650566 0x15142a38769104d))) (q (q (w 0x14ac3ba8365027e 0x16ac2b482830ff6 0x1e0439c85ff1062 0xf24015882d0fba) (w 0x1dfc05b82470006 0x4fe13f89b28057 0xc01588771091 0x213c2c086828057)) (q (w 0x15d2141c53d064e 0x2b045a844a7894a 0x212c15a81471232 0x78c13b80c31266) (w 0x91c00e843f0ec2 0x24642f844cb9092 0x132a161c22d0586 0x1d041e4882d02fe))))) (q (q (q (q (w 0x15a6001802b016e 0x2dc1e481710995 0x132a2d9c0030056 0x123c4d244cb8792) (w 0x185c038812506ae 0x11c0258139026e 0x1a744a4863d014a 0x1c8c520845704fe)) (q (w 0x56c0bd81810ec2 0xf242d9877d0996 0xc42487ed0056 0x20b405b8569017e) (w 0x129c161448f8006 0x2542161c9190bde 0x18b416844a78ac6 0x19fc273832712a2))) (q (q (w 0xf9c349869911c2 0xc1441c8a51100a 0x2582265c3c916e6 0x21f42d145698b56) (w 0x2dc00183790b67 0x2bba1bcc48f0056 0x8a41578b7515a2 0x279c05a45e3845a)) (q (w 0x16a45a882b50bc6 0x1d4c09f8165100e 0x1fec49383c90bce 0x13ac247802b016e) (w 0xac311815706f2 0x10ac3fe4157891e 0x262c3ad43798e76 0x209c1bc87630bce)))) (q (q (q (w 0xac247815716e6 0x149c2d34379816e 0x179c09f875a8c5b 0xac5b988270792) (w 0x2dc1bc8157091e 0x209c18287fc827f 0x1d6c4418a4086f3 0xf24413883b1706)) (q (w 0x2dcc1bc468396e6 0xac05b813f0d06 0x20ea09fc157091e 0x55e2d38527016a) (w 0x149c41c823b094d 0x20bc40283c912d6 0x123c01587430856 0x2fc265423b827e))) (q (q (w 0xf9c5b98a50894f 0x123c01584a68997 0x20bc05b823b027e 0x304417423b827e) (w 0xc140328804894f 0x29441f3869310c2 0x1d0c05f83c9060a 0x8ec4268b73094e)) (q (w 0x2dc09f802b091e 0x2cda015c13f105e 0x20b2032c32f065a 0x8ee001813f8c0e) (w 0xaa247c0190685 0x2540f8423b8476 0x1934416409582d2 0x1d0411d802b02d3))))))) (q (q (q (q (q (q (w 0x29a442541f18006 0x13c2253c4850922 0x63c12b85890a96 0xa9415381350caa) (w 0xd5c0438151029e 0x11c0258617000a 0x1874052885b0226 0x1aa435086370c7e)) (q (w 0x269442a8455089e 0x2dc05f87ed0792 0xa1c39180910ec2 0x7c411d861b02b6) (w 0xac1a4877d094e 0x1640e440878006 0x94c3f781ab1006 0x6cc50d8991048a))) (q (q (w 0xa5c51e82cd0ac2 0x16dc15a80270bde 0xfe427580871096 0x43405b82470792) (w 0x8ec30d834903e2 0x1e82043c02b0006 0xf9c023804b009e 0x18dc05288990226)) (q (w 0x215422a86a90d42 0x11e05f83c9134a 0x7c43f680b7010e 0xa1c39180910ec2) (w 0x129c11d861b02b6 0xc01583490efa 0x9a025c003105a 0x12a013c61b0b6e)))) (q (q (q (w 0xa0a015c02b0c0a 0x216c37740878ac6 0x1a7c35085a91132 0x139c17c83c913b2) (w 0x9342d486ee826b 0x209a0a7c89910b6 0x54609a8b730ec6 0x1b1436b8577056d)) (q (w 0x139c168814f0cf6 0x268441341f185f2 0xf240a881f116e6 0x54600185b3064e) (w 0x2dcc02981f10e75 0x16cc19381510e72 0x14e2e080030792 0x54627382f9029d))) (q (q (w 0x14e0158053016d 0xa2c16f85bb1165 0x1d4a0f8c29902f6 0x1bc42d1423b8c46) (w 0xa843b7424d8b42 0x13340ff4253884a 0x2d415d85f111fe 0x7fe18288070b6e)) (q (w 0x2940a7893100c9 0x115422786a90d42 0x26941ff8ae30476 0x1f44273849103e2) (w 0x14ac1bc856304a6 0x16845b985a3049a 0xac1e483f907b6 0x53e05b80bf021a))))) (q (q (q (q (w 0x1c7a0f8cb730eed 0xa1c3ad815b008e 0x7dc0f88b730c36 0xff435088990e5e) (w 0x93414c83c9064e 0x5441ed83f9021a 0xf2419383fd0d42 0xb5c2b185ea82a3)) (q (w 0x5442ed85bb1166 0x1b2438683e50896 0x1a8435286a71132 0xc9c05f83c907fa) (w 0xa8409a81f082a3 0x9340a781510922 0xac029810d016e 0x186a0a7c3db07f2))) (q (q (w 0x5460ff85a30982 0x55c36f84c114d1 0x4d42d085271076 0xfe4086824d02a2) (w 0xac029814f07b6 0x230a029c06d016e 0x1d9c1574135842a 0x17bc1d68a4c829f)) (q (w 0xb8c16441518b6e 0x7c65b9806c82af 0x1ffc0fbc6a31066 0x14d41e487e3084a) (w 0x1cf405f86050a72 0x256c14241ff9342 0x1ffc0fb80af0176 0x14d41e487e3084a)))) (q (q (q (w 0x268439e86050a72 0x7fc3e341f79052 0x14e029882903ee 0x14e02985111285) (w 0x1eca0fbc2970355 0x148441b41ff8c36 0x94e11482d68477 0x1eca10bc2170ae9)) (q (w 0x4fc029874102d2 0x1464001416980a6 0x1ba0b4c1690507 0x12a037c13900e2) (w 0xa142c7b30a36 0x16ec4aa428b8a3a 0x9e013884a8543 0x52a164c7950cb9))) (q (q (w 0x144c41b42d18f2a 0x144c02341cd839a 0xa1c24887610e46 0x20b4442815b0122) (w 0x12c3f681690c36 0x1f2a048c053107a 0x1ecc0258091039a 0x1ecc0138053107a)) (q (w 0x14c0b4810d07f2 0x9e0298803027e 0x73c2538045034d 0x186c0d9815b110a) (w 0x1ecc02588b30a22 0x248451e8289107a 0x9c14981690532 0x9e029813f00a6)))))) (q (q (q (q (q (w 0x1a32048c03f00d5 0x4fe008800b001e 0x69e41383490eed 0x2aa013c283004d) (w 0x148402540ab8366 0x129c02341cd907a 0x56c44287610e46 0x20b430d801d050e)) (q (w 0x1fb43e587b3039a 0xa2c013816900a6 0x14c4164047804e 0x9c14580470c0e) (w 0x8ec0cf8666808f 0xf6c3d9804b0a22 0x11c14980270676 0x9c1458053107a))) (q (q (w 0x11e185890e804f 0x175a029c57512ad 0x11020b4c55508f6 0x2afc39f84dd13a2) (w 0xde61bf8750839b 0x175a029c15100a5 0x2a34559437986f2 0xff62b2867c875b)) (q (w 0x2cca100c38b0401 0x102c1af444181ae 0x1156290865086bf 0x240223dc6011355) (w 0xf3c53142e785ce 0x15de28c8a228a73 0x2922d3c2e50fcd 0x14d433640a58166)))) (q (q (q (w 0x19617280648167 0xfa2172c53707f9 0x146c29e43e98186 0x21e28d808687fb) (w 0x2632191c3b30645 0x145c4a845378c06 0xe601c85a68a7b 0x2b0a2d3c5350f0d)) (q (w 0x11cc0d445b3884a 0x118431441a9853e 0x2bcc12b429f8b72 0x188e28d88028bd7) (w 0xc7e08f831f0699 0xa361468a5f03cd 0x231231fc3d50de5 0x542326c0cf07ae))) (q (q (w 0x14dc3e14151856a 0x1cc443446518f7e 0x3840a146678b6e 0x4d416f466d80ea) (w 0x7f40d5413585b2 0x79a33ec1cb004a 0xef41a94215842a 0xf5c53680e68d07)) (q (w 0x11ac57b83f70b22 0x1a7e18686070832 0x15e2351c0cf0db1 0x106458446a98a46) (w 0x3c00882ea8daf 0x4d2377c3170626 0x5c43b546f182f6 0xa6430386f08e3f))))) (q (q (q (q (w 0x1cbe13488128de3 0x11ac20c86d70f11 0xd641ae84b28daf 0x1cc624284468967) (w 0x1d8e06580db0d9d 0x4d23b3c6070c35 0x1d9c3d3477f8c0e 0x17423287508ecf)) (q (w 0x16dc53482b50966 0x11941ea83ee8f0b 0x186c0aa8a688f0f 0x1eb62cc82668f43) (w 0x1ec6391804f1005 0x3c17780e707e9 0x155437780110016 0x99c0d68b3e8fa7))) (q (q (w 0x940fb85d88fcb 0xfba0fbc67d0396 0x11d458647e78b22 0xae44b6446588ca) (w 0x1fa629e87328573 0x298204ac0950539 0x25402e48118842 0x199c1ae82af0f56)) (q (w 0xfe42e08751108e 0x17641688310b6e 0xf543c3811b07e9 0x1d8c08e83f0812b) (w 0x13dc27d81b503a2 0x9a439c82bb012a 0x28f4586822907aa 0x211c43488810aaa)))) (q (q (q (w 0x1eac41885c108ca 0x46e5ae8084812b 0x216208ec1511061 0x27a20dac41d02fe) (w 0x1bbc005801105de 0x1074223849b0e2e 0x13de596855508d6 0xdec00782eb07dd)) (q (w 0xa7c2c880db0196 0x5fc314878909c6 0x1d4214fc46b083a 0x5fc390437b94ce) (w 0x15c415c4629883a 0x6d427b83788573 0x42a0dac5b708d6 0x13042968043007e))) (q (q (w 0x29a41a480ab12ba 0xe1444786670c36 0x28f459685b70ea2 0x13a444682891166) (w 0x29a2021c3f908d6 0x6d402187d30936 0x11ac5968ad9111e 0x34451a835a8157)) (q (w 0x253411e82d1132e 0xa262e0837b0f9e 0xe6c0cf859304b5 0xae451e43798526) (w 0x136215cc46b111a 0x17ca1bdc4190772 0x29c07343858aea 0x2bdc1bd863e89d3)))))))) (q (q (q (q (q (q (q (w 0x11ac314829e89ef 0xaf42ae8976853f 0x11ac3a885930526 0x18fe2db87508ae3) (w 0x1e1a333c23105b9 0x27a238bc5b91492 0x11ac37787d3162e 0x5a400782ee8f57)) (q (w 0x27a4326853f0b22 0x5a623586ef0f56 0x18fa29fc85b0ef1 0x130426685ed06b2) (w 0x18fe2db8b250576 0x1de62b0848515c5 0x21a08bc1171305 0x176a043c3fd0b06))) (q (q (w 0x3741fa43fd8fce 0x45e436811681bb 0x2c0c1fa84210059 0x1e6c0a185dd0b22) (w 0xa6423c80d702e6 0x159419682b6805b 0x17762b185b08acb 0xd4a37cc6f907ed)) (q (w 0xc3421080690a52 0xd0400d83068f37 0x16540234341868a 0x167c08b86e0808f) (w 0x161c1fd85088f57 0x1f4e29488f687f7 0xce400780471021 0x1e6c3c3834f073e)))) (q (q (q (w 0x11e186842100d2 0x1cca3cdc51d0f79 0x5c40e647e78a3a 0x1f3c2b1889f0ed6) (w 0xb342ae88aa839b 0xaec23a81f7045a 0x2c1c418805d0b6e 0x2384513874b035a)) (q (w 0x14b43fd859f0dc2 0x209c457806d0b3a 0xaee07b876283ef 0x1be62108b4b0df2) (w 0x166451e82c51569 0x8040fe80349023 0x164440885d90aba 0x3c4367830f07e6))) (q (q (w 0x1084034802d01ee 0x186c08a861b02fa 0x3cc3b1420188ea 0x1ce43ba8b77167a) (w 0x1954197800488eb 0xa9c20281e9014a 0x3a40f386cd054a 0x6b40d98a1d0bd2)) (q (w 0x16641e3826704ea 0x1b3c00a830f07e6 0x47c07b80f10596 0x28443e18829088a) (w 0x12442b1842100d2 0x17542e884750576 0x7dc37c8201160e 0x1ce4508802d0eb2))))) (q (q (q (q (w 0xc6c03688af104e 0x18a40da829e805b 0xb41fc846b0c0e 0x3a659587e8814b) (w 0xc4395881107f9 0x1bc4018c4e90c36 0x10643c4846b048e 0xc241fe41b58c0e)) (q (w 0x1cb40f4c5710526 0x158c0748419036a 0x1cec30380430e8a 0xb42358519014a) (w 0x1f0a016c06d0b3a 0x54423240a584d2 0x1e34583883100ba 0xc9c2cf86e111c2))) (q (q (w 0x1762ce88270ff6 0x15c2074c74b0f79 0x11ac3e7828906b2 0x2b341ad41b58c0e) (w 0xb444cb857101a2 0x9a40da80e914fe 0x10c2cf86e111c2 0x1674086805d0c0e)) (q (w 0x21c24881a681d3 0x10c07487fd1076 0x4342ce805d0c0e 0x3a63d0878480bb) (w 0x9a43e1823d0591 0x20c42b18a1d035a 0x238403683f901d2 0xb4413859f0dc2)))) (q (q (q (w 0x265c05240e98a32 0x158c44f877506ca 0x218443680e9160e 0xb4036859f0dc2) (w 0x11ac0f440a58a32 0x732074c4190c0e 0x1b84430886d04d2 0x106402180e90b3e)) (q (w 0x167402e80a50c0e 0x1464016810d00da 0x10e242836a805b 0x83a02ec04d05f9) (w 0x212052c32711c6 0x47404a40e9865e 0xae40554095960e 0xb7208ec59d0157))) (q (q (w 0x1d140bf877f04a2 0x2c1c04a846b023a 0x69e0a78830812b 0x1e1c10c84fb0bad) (w 0x12dc51e85b90e2e 0x5fc31484470efe 0x4743a28349083a 0x2c1c04a81a708d6)) (q (w 0x14a4023409587f2 0x1b404a802c808f 0x4762b18084812b 0x1b843fd81a7864e) (w 0xfe439c80470b3e 0x11e04a802d00da 0x10742358731022d 0x1eaa08bc59f0dc2)))))) (q (q (q (q (q (w 0x45c1a487270922 0x14640368047012a 0x2563038378808f 0x45e57b85950fa5) (w 0x9a43e1819f16d9 0x68408b41b58b82 0x2543e741178d3e 0x2c1c235859d0156)) (q (w 0xb40238269036a 0xd2451f40ab80da 0x6d42358095010e 0x45c3de41cd84d2) (w 0x9a405581cd012a 0x11c0da846b021a 0x253a016c06d005a 0xedc4a240478462))) (q (q (w 0x218447080a4812b 0x12842078408814b 0x1eba055c9a30b22 0x1f1c11e894104b2) (w 0x404084868504d2 0x2d844144117903a 0x211440e8117107a 0xf4c2058408822f)) (q (w 0x3ec08b873c836b 0x23745854117903a 0x203c22b89130df6 0x1a1442889970eba) (w 0x96403981091066 0x404134806d0f8e 0x21044ca883d0a6a 0x207408b80fb0e7a)))) (q (q (q (w 0x6f60de82d6822f 0x2a0c149860704ce 0x9a43e3823d05a2 0x1cf40368afd107a) (w 0x45e08b881d01f6 0x20a20e6c2f907d1 0x63c17241e9822e 0x216c36487130a7a)) (q (w 0x16b420086a10d4a 0x151c2e4877b0b06 0x1bd435b8aaf064e 0x9c409d812c83ef) (w 0x4ee2ed8153015a 0x1cd20a9c2690f81 0x9a43df420184d2 0x24a430f87c4841f))) (q (q (w 0x1d142b186a88433 0x9c42ed42518e66 0x177a096c5b9025a 0x2b40964271852e) (w 0x29b4303846111ca 0x118430385b9020e 0x16e4303813a815b 0x20442ed412d88c2)) (q (w 0x1efc01387c08277 0x1cdc13488208513 0x4ec1378448853f 0x11842dc860700da) (w 0x13e40d5412d825a 0x24409dc1cf0392 0x28f40d989910bae 0xe6c0968297059a))))) (q (q (q (q (w 0x2b430385b908c2 0x1b40bf818102e2 0x4ec02c810a8123 0x6cc1338991048a) (w 0xa5c16282cd147a 0x2441cd85db0bae 0x181c2dc846100da 0x2460bf8171015a)) (q (w 0x4b6013802d0f4d 0x1fda137c49b16a1 0x1a3a15cc719009e 0x1ea215dc02d004e) (w 0x24405686070c36 0x106c30d87a6815b 0x7fe30381ff1586 0xb2605680270122))) (q (q (w 0x2b4164861b0259 0x1f2a048c6070122 0x2b63df8651005a 0x4b63b3802d03fd) (w 0x212c0ffc0871005 0x10645348537005a 0xb444284a70982 0x13ec1fe42c98a6e)) (q (w 0x181c541829312ee 0xe9c5a642cb88d6 0x181c27b869f0772 0x212c0ff835908d6) (w 0x181c165816902a2 0x7fe01685370122 0x11ac30380310f11 0xb240ff817b0f66)))) (q (q (q (w 0xb40968885094e 0x22cc16b40318a6e 0xa4c16885bb0597 0x7fc0188b110e9e) (w 0x14dc44284a70592 0x4b4303802d08d6 0xce0198a7e8063 0x7fe018812d02f6)) (q (w 0x205a164c0310f4d 0x1fdc15c85110f3a 0x181c2d985a10c7e 0x2b4164872f0e32) (w 0x1cd4096818103fe 0x9a4056412d8062 0x181c5b98813027a 0x1e9c09680310e6a))) (q (q (w 0x184c13340318062 0x52c16b8233015b 0x8f414986070346 0x1aba096c2871506) (w 0x11ac40481ff8202 0x181c09681a90e9e 0x4043d4412d8062 0xccc20441a98062)) (q (w 0xd7c0738a388593 0x1ea417ec3d30816 0x6a43d3846b0de2 0x267a096c12d0062) (w 0x2c520d4c82106be 0x5a424f81b50202 0x5a61e9840b06be 0x5a439b813d02a5))))))) (q (q (q (q (q (q (w 0x244303813d0352 0x4f629b812d0062 0x1f0429b8031053d 0x94c14641538062) (w 0x54c149879505a2 0x54e235812d0c0e 0x181c14983830ae1 0x7408082fc82d3)) (q (w 0x4f40a9835102d2 0x204a09ec12d0c0e 0x740ff8afd041e 0x4b409e88090e6a) (w 0xb2a018c6070062 0x22ca096c24304c6 0x252209ec2d704ea 0x72402287bb078e))) (q (q (w 0xb1c132855703fa 0x176c225813d0296 0x4bc30d815b0bb2 0x4b40488349003a) (w 0x84101412d8c0e 0x174c20482ed0332 0x4f62c884bd099a 0x54e37982690651)) (q (w 0x200c0b4c2f91419 0x86413488370e46 0x18cc44c885b0cfe 0xd8403181130c62) (w 0x724288804502a6 0x155c2ad81fd0cfa 0x99409e85df0a8a 0x16ec45982d70296)))) (q (q (q (w 0xa1c57e8091025a 0x74490861b02b6 0x4b608081090c0e 0x2c1d583a90441) (w 0x12f4266840905da 0xdfc005413d88de 0x6a620484d9073e 0x1ef2107c2690e29)) (q (w 0x1ec4107804f04d2 0x23c2b98220841f 0x54a047c1a9093e 0x2bf4047836106b6) (w 0x14643f7408f827a 0x4ea0a9c511004a 0xbe4540406b80d6 0xf7430a81568277))) (q (q (w 0x2514037832b089e 0x2c1db8a0d071e 0x200c09d88370aaa 0x1f2c44287610e46) (w 0x1bac035859f0fda 0x18d431c885b0cfe 0x44c318862f0c66 0x23c2078153041e)) (q (w 0x99c09e8b410a8a 0x28f440882050366 0x9dc14b82c5059a 0x24840808109025a) (w 0x186c143815b03fe 0x244303801d0692 0xc4013811707b6 0xa82035cafd1646))))) (q (q (q (q (w 0x1be16388b3059a 0x155c39981690e75 0x1444101804500c6 0x66401280210392) (w 0x99401285111602 0x2bf43a082d70296 0x4bc03782870e22 0x42435a86070c36)) (q (w 0x4cc22e80310202 0x2442e0806b0102 0x18c37382508043 0xa6c12b818d0392) (w 0x167c37686e90c3a 0x8d42a280250a22 0x6cc09e82671682 0x9dc1628a3d1022))) (q (q (w 0x2bf43a08b230042 0x1bc39682870fea 0x1ad4303861b025e 0xf6c0ff81010212) (w 0x204099845d0062 0x8604885c100d6 0x151433d885b0275 0x13c17c85df141a)) (q (w 0x1fe4288881b099a 0x16cc2d08b730b46 0xa1c38d86070c36 0x1f0439b829f004e) (w 0x181c1ed801d0066 0x960108031004e 0x99c0d58245024d 0x2644134882116e6)))) (q (q (q (w 0xb141668a3d0366 0xcc3e08025052e 0x1cdc00e83490c36 0x9c1ed86070042) (w 0x103c16440218062 0x840364025893e 0xce153842c8063 0x1ae207849f1579)) (q (w 0x5fc303861b00d9 0x9c59840318062 0x3c19a406f952e 0x14a40364081873e) (w 0x2460e4806c811f 0x290a02cc05900d9 0x40417541178a36 0x60404e41278212))) (q (q (w 0xbb41778408825b 0x54e38185e4827b 0x202a0b4c0f50ee1 0x139c0fb41998d7e) (w 0x96449641a98a2e 0x16844fc852f037e 0x2e404a41ab847a 0x1d540ad87190572)) (q (w 0x70c00e8147025a 0x16840dd8b130382 0x17cc0ef821f0aea 0x1f94020848515da) (w 0x66439a833b13f2 0xad419385170bfa 0x2bbc3bc85ee803b 0x6ac3df801d0b26)))))) (q (q (q (q (q (w 0x139c2fe833b056a 0x76193880d0a2e 0x21840428a550805 0x5ec4d482d88357) (w 0x70e053810a8377 0x1e9a0e4c5e111e5 0x7240cc83f9049a 0x1244043401d803a)) (q (w 0x182411882d28393 0x1e641db871902de 0x5be24887710a2e 0x5bc02680490c2d) (w 0x238c4ec845506ae 0x1b2c24386b70d4e 0x1d2c571875f010a 0x1cd440787d50ac6))) (q (q (w 0xc9c28b84e70332 0x202c00e8817101a 0xb4405401d8f4e 0x24ec11f416f804e) (w 0x1f04016828883ef 0x83e20984e083ff 0x1252062c3750189 0x112c2e74219910e)) (q (w 0x8fe23889fa8443 0x4a121c3931179 0x1a04365424584fe 0xe7c19a424d876e) (w 0x94e23489ce84a3 0x83a131c9e307c9 0xfca107c6010942 0x153442b426581ce)))) (q (q (q (w 0x9a436c428785ea 0x142c1988508851b 0xa8623683f6852f 0x158c2d580d50af5) (w 0x287a06ac5470a26 0x127215cc45713c6 0x1272162c4e3083a 0xb1630082c502fe)) (q (w 0xcd41d482b50be5 0x1022163c6010942 0x15342e342c98822 0xb3619e84ee8597) (w 0x12168c453050d 0xfca002c0b1017a 0x24ec12e42d38816 0x9a43f7425d847a))) (q (q (w 0x6d425d83ee85fb 0x2c6c16a43318816 0x2d9c0cf88b30a06 0x135c346896712ca) (w 0x2274242813d081e 0x1a3c2cf86e110da 0xbb417582f10662 0x14642b182a305de)) (q (w 0x26543f786070d22 0xd6c1b383610d12 0x99c0de892c8663 0xcc40dec23d04b2) (w 0xd8458682a30d12 0x1272198c36706b6 0xcc619886d901f6 0x1bcc1a4c9951619))))) (q (q (q (q (w 0xd6c1b383610662 0x23604689a88663 0xd6c1b383610691 0xd4620583ee8693) (w 0x144428f890512c9 0xde631386e086bf 0x1a441af83838b3e 0xd9c1b082eb05e2)) (q (w 0xd243f7833106b6 0xd6c1b08b0d0062 0x225c036433186ce 0x1b6415a81bc8693) (w 0x1b430087ef04d2 0xbbc17684a10592 0xd8407d86b5161a 0xcc4355835b06ce))) (q (q (w 0xb743f582d88593 0x149448243318be6 0xe6e23683ee8727 0x107c210849d0fdd) (w 0xd6c1b08367027e 0xbbc17583ef074f 0xd3c03383c48757 0x35c24e43c58696)) (q (w 0x14ac3f782bb0902 0x2a5c17682eb078a 0xd841b3813f0592 0xf761d5868906b6) (w 0xa6c2bc82b5107d 0x173c43a86fd0d56 0x1444294868b0a8e 0xd3c1d884b9099e)))) (q (q (q (w 0x39c13f8069069a 0x27a423686910026 0xbb417583f307ba 0x1a24123813f05de) (w 0xd6c1b083ab0896 0x14a4482434d86ce 0xd361d3834c869f 0xbc43f7835f0095)) (q (w 0x1a3c54b82eb0d0a 0xd6c1b382c900de 0x1a2409f890d06c2 0xd841ad8367069a) (w 0xb241418a968097 0x1a3c1ad836106ce 0x75c1e2434d869a 0xd34379852b074f))) (q (q (w 0xbb417586890096 0xd6c1b08367027e 0xbb417583a68097 0xd841b3813f0a56) (w 0x144c345434d86b6 0x1a3c03780b70726 0xbac178834d083e 0xd9c09f82c9152e)) (q (w 0x1be025835b06c2 0x151c4f980970b9d 0x4fc20c8b0c812f 0xaec1af80b70d1e) (w 0xbc4175806f0fde 0xd6c1b082c9152e 0x25a1a6c04b06ce 0xd3c4b240978dee))))))))) (q (q (q (q (q (q (q (q (w 0x112c2cf86e3012e 0x2dc347834d07de 0x1fbc15d835f0d22 0xbbc17582f100de) (w 0xd9c09f82c9152e 0x12c36c835b06c2 0x1be28d804b8d12 0x241204bc41b1595)) (q (w 0x263c586413f8a4e 0xb2454b80b70d1e 0x91c1b3835b06c2 0x4a037c68900de) (w 0x179c17c84e707d2 0x1a140158b730d16 0x9c348806f0db2 0xd6c1b082c9152e))) (q (q (w 0x1a24025851b06ce 0xd9c1ad8361161a 0x13d412a8a8a869b 0x226442d86f70daa) (w 0x106c4f4425585f2 0xe6c122434f961a 0x238458681a90836 0xbbc17582e10e96)) (q (w 0xd6c1b082c9152e 0x1a3c03786d906ce 0x9920d4c04b069a 0x2c3420d80c10736) (w 0x4fc34581a90d56 0xd34347869105e2 0xd8417582ef00de 0xd9c1a7836706b6)))) (q (q (q (w 0xbbc1ad836105d6 0x1be344834d0d1e 0xfcc24080e30519 0xbbc175843307de) (w 0x148c001868f0676 0xd841648a970576 0x1bc3f7836706b6 0x23e2071c6b50096)) (q (w 0x1bc17e413f8ac6 0xfec4ec41a98d6a 0x218429185631306 0x131c370886d11c2) (w 0xaec34885ab0096 0xb2454b806f0fde 0x9961b3835b06c2 0x9ec14082ab1179))) (q (q (w 0x42a146c45908a2 0x9943558a7d02e2 0xb2434481a90db2 0x10741f740e381c6) (w 0x1a3c07182ef161a 0x1fbc02585230006 0xd841648a9700de 0x42e175836706b6)) (q (w 0x112c23682450b95 0x107450086d90216 0x1a3c17782eb161a 0x1b8c37b85230006) (w 0x2a5c15d8691098e 0xd9c1ad83610592 0x38c025806f0fde 0xfd449584808217))))) (q (q (q (q (w 0x95c03680af038e 0x25944828503031a 0x9fc2e785450a8e 0xbbc17582f10026) (w 0x187429180030d1e 0x131c37186f70dda 0xb2454b82bb0d22 0x1fbc1b3835b06c2)) (q (w 0x1614071804b00de 0x107415040138216 0xbac0098441161a 0x12c29180030d1e) (w 0xb2454b806f0fde 0x38c1b3835b06c2 0x280420e8b0c8027 0xbbc17580130db2))) (q (q (w 0x12c29180030d1e 0x2a5c03787ef01c6 0xd9c1ad83610592 0x180433383c28027) (w 0xad4586817f058a 0x112c06e86d900da 0x42c2d586ab0026 0x1a44001868f01c6)) (q (w 0x1bc3f782bb0a46 0xb2454b804b0676 0xbac1b0835b05de 0x12644e4401386ce) (w 0x1be0bf88908097 0x3761a586611209 0x195c05982810b91 0x160c2c0869481c7)))) (q (q (q (w 0x6a606d83f28217 0x10611e804113f1 0x244c5a2828d13b9 0x1b8c37b85470b56) (w 0x1ba414d86e110da 0x99608585c6848b 0xa3607880f70d65 0x29602680490149)) (q (w 0x26604f83a50131 0x8ac4d442a182ee 0xb164c688308577 0x212c16286091061) (w 0xb862c289dc858b 0x2a162c2c5102d 0xa8623b84670542 0x99c46081b70d55))) (q (q (w 0x6740a5823d04b2 0x9a43db87cf032e 0x173a162c2c5102e 0x62a175c2810a9e) (w 0x10740bf88eb005e 0xb143a288171062 0xdbc183402f8f6e 0x1bf41708256858b)) (q (w 0x1c4c36086bd0c3a 0xc3c0d442e18a8e 0xd4c1de89068353 0x168a177c3110ed2) (w 0xbf621482f190ee 0x102c1f8872b09d1 0x12021a5c3d908be 0xca21a6c35906c6)))))) (q (q (q (q (q (w 0xd3e22183a106fa 0x35606a89870a81 0x9dc15181b90b91 0x35411182df05ba) (w 0xca206ac5ab0a8e 0x4ea1adc3bf0776 0x1b21afc6fb0d76 0xd8608f805f80be)) (q (w 0x1efa085c10b0a65 0x264c2f74367816e 0xe6e2038b2486df 0x39a1d0c1070ed5) (w 0x2bf43e640e7800e 0x14dc14443a58f86 0xa263e187cd074a 0x21c06a84910e3d))) (q (q (w 0x75c29387bd0f8a 0x1f0430482890f3e 0x372144c797132a 0xc843d184e5061a) (w 0x8240d8850f0a16 0x16ac26d83b10afa 0x1f3447d84850ac6 0x10643d1811c81bb)) (q (w 0x27943e2844b01ba 0x1bdc00187bf13ba 0x1ba414d88e10dc6 0x23ec24686870c92) (w 0x1b8443685b10f8e 0x158c2cf8a470f72 0x7fc3e685ab0a32 0x139427e40dd87f2)))) (q (q (q (w 0x1ef43e2859b061a 0x2be42a285470166 0x11c11187150af6 0x37413b826b05aa) (w 0x5c407a872d01d2 0xa8c248848d0ed6 0xa6c2d885e511f6 0x1b8437488e110da)) (q (w 0x1f342d587b90b3e 0x1efc2b183f903fe 0xa243e585190006 0xcac1a140478f3e) (w 0x28a06ec3e106ee 0x7ac38940a3854a 0x1b20f5c54b0aee 0xd9c3e0437783ae))) (q (q (w 0xada1b3c4110836 0x1bec47086bb059a 0x1f3a166c4e70dea 0xe9656582898512) (w 0xe941b3851116c9 0xa263e1806d0512 0x29c1fa43678f96 0xe9e2898a80874b)) (q (w 0x21b447d43ab8a8e 0xf16555806c8787 0x85e2f7821705ad 0x1fc21afc35f04c9) (w 0xcd215dc9cb0576 0x18421eecab7163a 0x1f0a1f4c04d0092 0x3ec0ff43f58772))))) (q (q (q (q (w 0x7fe08381fe87f7 0xff602789ad0dd9 0x1c54396859f02be 0xfec3df874d0fea) (w 0x1ef423584730776 0x57e3e183f50f36 0x57e0af81ff0ed5 0x57e0af873f0f85)) (q (w 0x23616a808d02b1 0x153417285af0af9 0x98c2c182770b8e 0x1fd453a82eb07ca) (w 0x117c23187bf0e9a 0x13441dc8329086e 0x1bdc14d87c3099e 0x167c37186e91132))) (q (q (w 0xdf422583b10f72 0x3ec28c815f0f9a 0x3e43fa88de83ff 0x3e619082510a12) (w 0x218c13b82a305b5 0x3e455b87cf13ca 0xbac172857d0446 0x1efc3a6828714ea)) (q (w 0x1ee421b845f08c6 0x226428c844b0762 0x21b447086e30dee 0x131c374829b0dc2) (w 0x57c3e681ff0f7a 0x217a07cc4d1099e 0xa8c3ed428790ca 0x158c43182770afa)))) (q (q (q (w 0xe8c14387cf13ca 0x134407c83290102 0xd3c22583b1099e 0x1b84436851906fa) (w 0x1ef426386e90536 0x2060af87cd03fe 0x11f407cc3d30811 0x2041e08aa506c6)) (q (w 0x57c0ff837d069e 0x20426487c28103 0x117c58983288103 0xdf415a87c3099e) (w 0x2043e080030f7e 0x89453541ff8a32 0x1c544c1854d0afa 0x1d341ad856314ea))) (q (q (w 0x7d43e1846d08be 0x1bdc436829b1226 0x167c37186e10dd2 0x7fc3e785ab13ca) (w 0x2043e080030f7e 0x1ee40af87cd0a32 0x20622583b10f8e 0xd9a07cc40d01f1)) (q (w 0x16541c940818102 0x57e20f8a9d061a 0x14220fac8e904c5 0x3fc36c41ff85ca) (w 0x98e2b1829681ff 0x1422033c06700d9 0xf1c2c384090642 0xee01d8620850f))))))) (q (q (q (q (q (q (w 0x3fa14bc3590969 0x20426e40ff820a 0xb9c1f1408189c2 0x22e42bc42db817a) (w 0xd6e07086a2869f 0x3e457a80a705d9 0xbb6234832881f3 0x3fa18ac315024d)) (q (w 0x25843e282d3062e 0x167c37186f70b56 0x14641e98a390f9a 0x49a07fc2890f96) (w 0x49e1e982d3062e 0x15b445e859b0bc9 0x49c3e284e70aa2 0x23842d587c70f72))) (q (q (w 0x1f342cf86e110da 0x1f2c28c83d31472 0x122c47d41278512 0x244c07f876b024e) (w 0x9ec14086f710da 0x167c4f286e30dc2 0x1f2c51c87cd0a32 0xf4c1c7874d0512)) (q (w 0x112c236845f0652 0x3fe1e983f10f86 0x49e07f831507ed 0x49c13dc4690f85) (w 0x60433240ff81fe 0xb4e122859e824f 0x29c084872b0db1 0x9ee07f83d304f6)))) (q (q (q (w 0xca2006c00d01cd 0x1c52073c499093e 0x1ef4093859f07fa 0x940148023073e) (w 0x1b4080813d0812 0x146439683d302ba 0x4cc00680af0f96 0xa2419483a101f6)) (q (w 0x9ec3e180e701fe 0x3ec099834a824f 0xd6a093c7c3024e 0x39c093874d1392) (w 0xf4c07f827b0f86 0x3fc20587c281ff 0x49e4d482d481ff 0x8ac52989a9125d))) (q (q (w 0x8ae2de85ec827b 0xe7c12883bd0652 0x18040da89c909b2 0x1f3c1e9840b0942) (w 0xc5c542427b81fe 0xc5e2db8398862b 0x103439580f91541 0x117c17640f987a6)) (q (w 0x216c37b8a8a85db 0x151c30c86d48697 0xd6e42d889905f2 0xd9e2bb894b0db9) (w 0xe3e2fa859304cd 0x8521c9cb0b1019 0x4a10ac26d03f2 0x13f2066c0cd01be))))) (q (q (q (q (w 0xc3e040df8dde 0x2082136c7bf0f96 0x183a1ccc813004e 0x156c138439f84d6) (w 0x1804250838484e3 0x171a1c2cb47056a 0xd5c08980b301ba 0x122c0a482a7054a)) (q (w 0x23ec4318a470926 0x21b437186f70b56 0x376375891b0dc2 0x137a16dc2db07d5) (w 0x181c0f2855501ce 0x210c0f987cd0f8a 0x2f400286110c8a 0x1ee43e387f50162))) (q (q (w 0xb22073c44b0e5a 0x540f2c1010212 0x60407383e705ce 0x1f0c2ce83db04da) (w 0x216c3e3872d05b6 0x141c26386e31132 0xec4192832b0a46 0xedc38a833d076a)) (q (w 0x1f3c2c38b4e81cf 0x22644708b8307ce 0x115c37186e10e9a 0x1b401087cd098e) (w 0xcf407387c30a46 0x2c405e861081cf 0xcf416d80e71086 0x1cb43dc87c7076a)))) (q (q (q (w 0xb9a05ec3250656 0x43c1f383eb08a6 0x1b8c44c8347009a 0x862073c6eb1236) (w 0x1f3c2b188fb01ba 0xf943a6844d1706 0x1f0c3dc87c7130a 0x1b8c44c86ed0c6e)) (q (w 0x2a3a06ec6e110da 0x194c43189e50a9e 0x2e0c0ab86690f9e 0x2ec05883e1000a) (w 0xbec17380dd0fea 0x2f4073833f05ea 0x1ee43e3832b064a 0x1bdc44c85230006))) (q (q (w 0x131c370886d0dc6 0x1b439680210f9a 0x11a437940058f86 0x17ec0a8402188be) (w 0x2f623584648163 0xaf206ec0fb0519 0x106445140e7851e 0x5460bf820e821f)) (q (w 0x12a0f9c5bd04dd 0x12b4372404b87b2 0x4fe28d813e841f 0x4f2137c535073d) (w 0x146c3cc413d82ee 0xaf628b82cc851b 0x912164c06305dd 0xb1c19b42458a3e)))))) (q (q (q (q (q (w 0x2e0058012858f 0x244a166c1ed0db9 0x16ac05980e308b6 0x38e32786ad06ae) (w 0xb6e2d684390b95 0x2722173c3110a01 0xdd416542ef8942 0x834108850e8597)) (q (w 0xd1416283428423 0x226405f84ca858b 0x146c350802b016e 0x20141e4884113b2) (w 0xc1417e8743102a 0x21dc4c688230f6a 0xac43b897c8057 0xbf623688668057))) (q (q (w 0xc161ea845f15ed 0x67c5b388b30395 0xcde015882e8397 0xcfe01582831091) (w 0x8ca08cc11909e5 0xb640fc836f075e 0x20ba0fcc2b505ba 0xf340ab4233867e)) (q (w 0x55e1f583e50796 0xc0a19fc16d05b9 0x43c19443038c9e 0x164425084a504da) (w 0x18040f985ef0be6 0x9bc2e5410f856a 0x7ca137c5ab1226 0x3ec13643438c02)))) (q (q (q (w 0x1e8c0da87c0868f 0x6b44fc43218642 0xc842b085930a1e 0x238415a85f316a2) (w 0x1f0c28c859f0dc2 0x1f02190c2890f96 0x1b8407f856309da 0xa243e585190b3e)) (q (w 0x128429d87c081ff 0x1804190436f890a 0x218407f87cf06de 0x14643e1859f0dc2) (w 0xd1c07fc2890f96 0xc8614487cb0a32 0x13c1db80050689 0x14643e181810e2a))) (q (q (w 0x1efc26386eb1236 0xa243e587bd01fe 0x7fa1a3c3210e5a 0x237c1758a750796) (w 0x1d343fa8457130a 0xb4437088e10f72 0x131c37188990dee 0x7e20ffc2890f96)) (q (w 0x18045c181f98576 0x140c0d0853085d7 0x124c051436f89fa 0x153c083876b04de) (w 0x218c151821106ce 0x4cc17587cf11f6 0x1f343dc87c703fe 0x146413687c30062))))) (q (q (q (q (w 0x21b447086e30dee 0x131c374829b0dc2 0x1f2c3de80ff0f7e 0x141a383210512) (w 0x1efc3de82890f96 0x2162002c32101fe 0x129419482ed077a 0x20620c86010102)) (q (w 0x106419482ed13f5 0x22f4166857a8147 0x124c15282a70166 0x291c083876b0916) (w 0x1f1c2d5856310c6 0x146401887cd0f72 0x1bdc3e182890f96 0xa6c370886d0dc6))) (q (q (w 0xccc1c240ff8dd2 0x7fe4d180ab0b26 0x167c37080ff0785 0x9b403681ff0f9e) (w 0x1f0c01887cd07b6 0x1414487cb0a32 0x9ec01282ec81ff 0x1efc00287c307a6)) (q (w 0xbcc1f741ff81fe 0x106414487cb0f26 0x1f1401887cd09ce 0x3fc3df800515ee) (w 0x226c051426d8f86 0x1eac12284850922 0x11c29487c50b3e 0x2d1c2ba810f0f9e)))) (q (q (q (w 0xc43e687b90f8e 0x1414487cb0a32 0xf542cc81ff0f82 0x1efc3e182ed04da) (w 0x23ea051c79f01fe 0x136c3e7810f890a 0x106401887cd0102 0xee41b180ff0f7e)) (q (w 0x9be3e180050146 0x124426c86010f9d 0x5c43b583ff090a 0x106413683c704de) (w 0x28c1dc80ff0f7e 0x1b844368861000a 0x14640ff87c10b3e 0x9b614487cb0f86))) (q (q (w 0x16fc2e588b30879 0x9be15a8b510b52 0x1f3c13dc49111f5 0x12f4269876b04de) (w 0x21b437186f702e2 0x7fc3e0859f0dc2 0x1f0c01887cd0a32 0x9b422582890f96)) (q (w 0x11c12280ec84df 0x1d3413780810f9e 0x1f1c2cf826d08da 0x1f0c01887cd0f72) (w 0x1414487cb0a32 0x7fc3e080ff0f7e 0x163cf80a306c6 0x12023c3630455)))))))) (q (q (q (q (q (q (w 0xa4c00240819276 0x7dc4608a788147 0x39c32e40ed9276 0x6dc07640e7847a) (w 0x39e01680e70366 0x3b64d4813d0241 0x4a07fc3731305 0x2052090c0f301de)) (q (w 0x11a09ec8230466 0x33c00940478956 0x11b426e40cf81c2 0x11a445a41f782f6) (w 0xad448c827483ff 0x7bc0e5422b83ce 0x7be050806c8397 0xb22122c1010025))) (q (q (w 0x3c4009426d8a52 0x1cd4141873684df 0xa26141881684eb 0xa0c3aa4293904a) (w 0x10640ff42c98eae 0xb3613f81f483ff 0x12176c8931179 0x72c03943219536)) (q (w 0xa9415388bc8397 0x4f407387b48653 0x5bc40c40e79046 0x77433582a8868f) (w 0xaa60cc873483bb 0x1b21b3c5a500d9 0x9c40c41a18342 0x7600e87f686e7)))) (q (q (q (w 0x42a132c92304c9 0x2bea085c5470a42 0x5ec17543858cf6 0x115c1328a3a85d7) (w 0x11e455042658a8e 0x7e62ff81f8873f 0x189200ec01d1011 0xe862a3885b0dee)) (q (w 0xe8e2a3827f1531 0xebe1e9840d07dd 0x952176c96305d9 0x151c1d0835b07be) (w 0xdcc40542558a42 0x151c17c834a86e7 0xbde1b482f68697 0x1aec27785870215))) (q (q (w 0x17dc18b410b8df6 0x115c05d8934862f 0x44007800a86d3 0x151c08585688017) (w 0x21c413b89fe801f 0xbe442d834b06b6 0x148400740118a42 0x1484132400f85f2)) (q (w 0x9961de800a8217 0x2d421a5c59d117d 0x16a42f182b513ce 0x2dc015892702ca) (w 0x10443fc83c9004e 0x2e0c3fb8753016a 0x14442958527131a 0x29c205ac5fd15a6))))) (q (q (q (q (w 0xb921e3c8fb10de 0xb962bd857f06e2 0xf2e3048b730ff9 0x3541b4817b0ea5) (w 0x16ac30483cb0a8e 0x1fdc01383c90056 0x104420d887d0ff2 0x2d605a88070b3a)) (q (w 0x2d605a86090695 0xd2e304817f01a9 0x27720ebc1d70169 0xc3c27943cb849e) (w 0x6960fd81a487ab 0xfba0fdc2910009 0x15341a042918dde 0xa3c12d43d98a8e))) (q (q (w 0x23b40ab41a38346 0x2504002428f8b0e 0xf862c883f287bf 0xf8e2a5865b09e1) (w 0xf761b184ab07b9 0x12120c2410009 0x8242be43e79336 0x180410743ef8ad6)) (q (w 0x1c04492420f82a2 0x14a43d943f38d3a 0x65e0cb800487eb 0x1212dc25b0009) (w 0x984002425f84be 0x326064800484c3 0x12068c0d10009 0x39400240d981b2)))) (q (q (q (w 0x6760ce800481cb 0x1211ec23d0009 0x24b4002419f833e 0xff6469800487f7) (w 0x121ffc90b0009 0x26ec002440593fa 0x78e12381e28813 0x12214ca7f0009)) (q (w 0x231c00244339506 0x10f65668004886f 0x3aa030c0610009 0x91c3c040eb848e) (w 0x96612c80048883 0x12063c0c70009 0x1cc00244438ade 0x111653e800480e7))) (q (q (w 0x12223cb7d0009 0x91c27444499222 0x6f60de8004889f 0x1212ec25d0009) (w 0x10400244559182 0x33606680048083 0x12006c2470019 0x39c00241cb8396)) (q (w 0x46008800481cf 0x6f2002c1a30009 0xb4a0d1c601056a 0x144452e41bd8a2a) (w 0x206a0e5c1cb00e6 0x68c14981cb037a 0xb2422b806d053e 0x20742ce817f02f6)))))) (q (q (q (q (q (w 0xc409e88090fb2 0x146447785688347 0x98a0e5c1cb1036 0x2384343867309ce) (w 0x1b8c3708b450022 0x206c28c85470b3e 0x114c16481fb00e6 0x16ac0e58457089a)) (q (w 0x1f6440e84450526 0x68c018813d1012 0xaac17641cb80da 0x16ac2a38b450ca6) (w 0x1b8443686e30dee 0x1b8c3c786e90536 0x1f6440e82478b3e 0xa4c018813d1012))) (q (q (w 0x9b406e42638a3e 0xb32222c06d084e 0x122c19442cd88ae 0x3d43b983298926) (w 0x1fe416888fb10c6 0x1f6440e8963088a 0xa4c2d5859d053e 0x1bdc44c8031027a)) (q (w 0x167c370886d0dc6 0x72c131881b0a32 0x78c161413d9012 0x51c15a843f05ba) (w 0xa7c09e8601052a 0x68c018859d0396 0x36c1b0413d80da 0x206446d813d083a)))) (q (q (q (w 0x1afc41040dd81ba 0xbc206ec81901ba 0x2c8c1cc4147884a 0x51c42485f90dae) (w 0x16541fa8904828f 0x17041868a9d02be 0x57e0ff8419028e 0x18040ff81f30de5)) (q (w 0x9dc13f84368347 0xe9c35e86fd0b9a 0x151c1798b510b52 0x68c1bd844b0ec2) (w 0xb0420c81f7106e 0x2d420d1c60103fe 0x106430081a307c2 0x57c0a381ff0582))) (q (q (w 0xee41324097812e 0x57e50c8574828f 0x8744db876d09c5 0xa42035c06b081e) (w 0x4a0d1c40b07a6 0x103c1e981090e56 0x9400541cb8202 0x72c234845f07a6)) (q (w 0x72e0538012804b 0xe8453a801f0c15 0x7ce2a386f713e6 0x285a013c0270465) (w 0xb243b041ff84fe 0xa2c41e8284843b 0x120c390423395c2 0x1ba131c35906c6))))) (q (q (q (q (w 0x1be250815106fa 0x54628d84e70399 0x73628d854706bd 0x1b2132c37f0abd) (w 0x1cc036419f833e 0xa16068825e80e7 0x2c3a145c2af0bdd 0x18c1cb80a7814e)) (q (w 0x18c036429180da 0xa4420c882c80c7 0x51c1fa83528523 0xc344168419060a) (w 0x8c403642918522 0x267402583348463 0x82410384168097 0x160c5b18286840f))) (q (q (w 0x2b9418b42098ac6 0xa1e2fb8047155a 0x1b214ac59b0859 0x78441042298452) (w 0x2d43d241e19006 0xa7e24c86f2816b 0x1b20c3c1870f19 0xc439c419d833a)) (q (w 0x66e0cd806c8587 0x14641c142c98406 0xb0c3a1898f0e82 0x1ce415a87450546) (w 0x103c13681e485a3 0x22c43a0827500da 0x1d0c1bc84c684db 0xb4439c826d0e66)))) (q (q (w 0xa8c15a87450586 0x26540e4873685e3 0x9b439982f10e82 0x1c9c15a87450e72) (w 0x9b616882c30566 0x1c9437b84570ad1 0x354431817b0e0e 0xbc639d87350c12)) (q (w 0x91e39e831b048d 0x31c22b81b912c1 0x16ac0cb81090886 0x1cdc468824700da) (w 0x1cd417887410506 0xb4413687390e76 0x52c3a282c30e86 0x31e15182b50562))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,125906028175412),(5,14631420108),(6,702645114753835061),(7,4686036000207159337033),(8,15385147562958229413940),(9,9798992004),(14,9187505487084370067540),(16,9150598491986426708088),(18,123709488275657),(19,8322211925),(21,138555177050236),(22,139102516093015),(23,139649050722388),(24,2072801),(25,1720444884831559711),(28,3689691127350883926025),(29,3911029531088892821543),(32,17113866292),(33,122603667382345),(35,140754602909911),(37,8302021240249378259144),(40,21763099804354644795244548),(41,1153061709319487662),(44,13490004103),(46,99135754586070623149301765),(47,10268778629),(48,7969898751338826735668),(49,13490004101),(50,32039855025575894636969988),(51,13490069641),(53,633900261816934025358023565432),(54,168),(55,9408852906269715570841),(57,15369470004),(64,12685000756),(66,1860047126223577158),(67,69825297309769),(70,549702807913115114248862908561),(71,15638241481),(72,96768164659336),(74,257513593650255363414106972168),(75,9408852904619508138104),(76,7637744768020833730696),(80,140748831039641),(81,16980090932),(82,1022569908136987779176476123145),(83,1031443076219478163),(85,1148541614467653830),(86,1153025970829410479),(88,17114833103),(89,37782953658532082238308398),(90,136904298790984),(91,761165517469425716),(94,139103053717710),(96,140204444491929),(98,12101532537847171063878),(99,12819038232),(100,84122639949876),(102,86321663098932),(103,117108525670534),(104,117107988783156),(105,126035128804232467466305562),(106,1153009474060918885),(108,84122639835188),(110,14362550358),(111,71335183677961896652873934),(113,517250301749823220952529400501151098945582),(114,117107988668468),(115,1135024762164027444),(116,1860047126223577095),(117,954848893111279669),(118,544750744934218374433322664072),(124,1121518367771648213),(127,14094924830806664527942),(133,4612140928723895689241),(135,210021687222397),(139,1477228511902638148),(140,574468863176239737494884647046),(141,1022615853110874662035910221894),(142,1860056472072413254),(144,10671562884),(147,855780697901891741),(150,8301971678658546483336),(154,1153060607593250976),(157,13134568226422340100169),(158,1013427578130604118),(159,1612358492164382793),(163,123709689569481),(165,1564844),(166,5760439563852157033776580529463316),(167,140204712960191),(168,4612140928723895885853),(169,1391682112034029630),(171,841831266642862133021270769670),(175,16040706226),(178,37783433354946641343717405),(180,116558500888606),(183,139103254290519),(194,140204444410069),(195,572024229664112710),(196,15906668685),(197,7969754636150751002757),(201,1315079681447600132),(202,1315106069726666756),(203,95119098552372),(204,136903425990740),(205,15369347237),(206,11074052148),(207,15369281588),(208,15369281669),(209,69219305198682468769243342),(210,8560320682279919001733),(211,1860056472072413257),(212,7969952822025367265413),(213,124831036756731552491823174),(215,136350113235064),(216,161631296610310),(218,1013431976379195590),(221,1153045212417081501),(222,38388007003776739491463197),(225,963857191877648518),(228,69824827432991),(229,10000318596),(230,563005484933226569),(235,136904298537032),(236,9150287705672744869909),(237,108209708036477792544997382),(238,3910993502291873857566),(240,12618689956786088116318),(241,1135011021691519029),(242,1761412),(243,12483674284),(244,876630),(245,13578406989544683249709),(247,17181155481),(248,17181909221),(249,69288544843963920460381197706117611549),(250,37783396443447943907213332),(251,9445746397715736731805),(252,1148554805452734621),(253,12684861492),(255,14020088513048594522141),(256,954846692007116853),(259,115465624213971495018700847),(260,115465624614849587759087699),(263,9408852906269715587225),(264,1612345845901418543),(265,572025877991956511),(266,12819341489),(267,9445881521097049358524),(268,262472003637517751443241058334),(270,1117010369560412188),(271,1958031),(272,1711489362825150524),(276,1450159),(277,9408686252190030200986),(280,1450129),(281,1116976828281167945),(285,1117018059967373385),(286,1466420),(287,68010268680581851062206621),(288,12013690932),(289,2150170653798176453410861072367660),(290,14429503620),(294,13245230659421576765448),(296,114912388505734),(297,77379554463064067738771616),(298,126035128835753815359127605),(300,12684959796),(301,103366039732276),(302,11678154804),(303,97867541938228),(304,103365100077108),(305,633901470742758149637293736092),(306,138554371612844),(311,10268754052),(312,1153060607593390253),(314,963886878691368984),(317,1720444885033213983),(321,8120885333),(322,959364588171845684),(323,631425893781122042577962041500),(324,1144030862041358423),(325,1153061709118554284),(326,572004986801168392),(327,7261944469373940873908886010232838),(328,1117018615965098104),(329,1144031967324389497),(330,115465624213978092088868911),(331,1144037465621373086),(333,3481969),(334,123155503849525),(335,74961702855361106359713912),(336,547233879157993619320214716549),(340,136903425425432),(341,115465993148859566548385839),(342,12819202207),(343,17114325164),(347,1612349146718314566),(348,37783396443444093938540564),(349,140748227059857),(350,14056914439506095644745),(352,9408956494009484279928),(354,6653432566578965862610439078215684),(355,1148541613461004422),(356,8707894630471481794700),(357,1711436586065436741),(358,37783396443444093468778516),(361,314474553374939051565683064861),(365,1711436584253612092),(368,4612140914978658222100),(370,7464194160627803167890289442816044),(371,8560320698774203957381),(372,13577299091389214728261),(373,17114603677),(374,517249969381982002508687944186045084901422),(375,9408852906269715611783),(379,32519615815150316170870776291770212797987693215790),(382,8302007727800288780421),(385,2150158272584468679683760567369732),(386,1031448024424554697),(387,11953940565911115702276),(394,8449599695888791535749),(395,1148557009912316124),(396,1026937276964864197),(397,548888),(398,1026932878649892996),(399,4624936624419614004798504805015688),(400,14295474228),(401,4685941416917530648584),(404,314468810017930061362114166815),(408,9445881521647878914208),(411,16913473660),(412,117661570228358),(415,1153025970023948433),(416,6653432566578965862614287772098630),(417,17114603739),(419,139103255052409),(420,140754200232137),(421,9187491942744678441061),(422,1135030266232430748),(423,1616852746614145104),(424,8302025743299115630788),(426,1603338648727093284),(427,15053020595190753755202),(429,126035128849273411139608596),(434,15033688196),(435,16711983320),(436,37783433354946641343520793),(437,66526762426441),(439,74962108710758372645306501),(441,139103255052500),(443,16711950537),(445,77379554490089514330611913),(450,15348159483824331497489),(451,1711436584052031547),(455,1148548761762906278),(456,1612358493708001318),(457,1693478818444943444),(458,115465033918169381509677135),(460,1139547059529613432),(461,1148557009912324311),(462,128452427041132916653998094),(463,9335174015816043831444),(465,7708197100478375192494320417800221),(466,990909030104334483),(467,195720318328900),(469,195721459179588),(470,68010120926460533521105029),(471,1121517267924459716),(481,227057674985566),(482,16711852233),(483,572025878931554364),(485,14020088513049668263973),(490,574469468118841478306992275589),(492,6653432572926158547058609550336070),(494,1148538315999994056),(495,103366039478324),(497,111234309981779505667915821),(499,12617556020),(500,14647043593583743614985),(502,15053034108739421585474),(503,115465993148859566279753775),(505,15938549880221713530900),(509,12617809972),(510,139098758094900),(511,11007066164),(514,103363288014900),(516,1116996070674464820),(522,140754200223945),(532,16979755060),(533,1153058407294771353),(537,16979886132),(539,12617678900),(542,12751790132),(544,1008889885119389717),(547,123155234848796),(548,139098758209588),(551,702645114753810485),(554,117110606028852),(573,140204511600799),(575,8117414157133615939717),(583,99135754459968184181366789),(587,9150598490336890331256),(599,140202833797279),(601,1008928926440464542),(610,623991905946860888497117528197),(611,25233924169),(667,139104932864213),(668,188022595969055),(670,1612349146516873289),(671,229259248238693),(673,454914145738465353),(676,13134550210374361784388),(687,138554371571884),(690,1612345847981989967),(692,1711437685778587740),(694,38387490355314592152240172),(698,16040706222),(710,1878068121400131634),(717,1612345847780466735),(722,136904567357609),(723,56494725391956002173115378825762603014),(730,855787295105851537),(750,210015244476503),(757,13171245513746675957780),(758,1153061709118423246),(774,218256145440774),(778,15237379929192672763923),(779,1842008532686258180),(782,3547445),(785,136352864600169),(787,227057674985534),(789,1751958533056086060),(790,1153058409174204585),(795,3547417),(797,1866192158128120523177374324523020),(798,3547421),(801,3252517),(803,3350821),(804,3252519),(805,9150179605537792712791),(806,1139529467276009619),(807,14352044320389790793794),(814,11946786982),(817,1866130252360779871084523250941964),(822,66498779238544706290983045),(823,3252549),(827,16913375373),(831,3481929),(832,15827774833589406449672),(833,70125999545371894375547016),(835,14610298737421724516418),(843,3449173),(845,3514709),(851,3514711),(856,123625283020400502434316292),(860,3121495),(861,3449189),(862,3481957),(863,16711950489),(865,4612235518061845119014),(867,3449191),(868,3481959),(874,12544240880419607224340),(877,1860053722890649650),(879,17114833056),(889,1117012568181407864),(891,3416445),(898,4612077878329112698909),(905,195720318328868),(916,17114833134),(917,990910679573217413),(932,139104932765849),(933,1612358492365709385),(936,9445872513899271258316),(945,1008923424788226182),(961,1612355194434920486),(965,8302025743298712903840),(968,37783433336941040001228877),(981,572023680109625431),(982,14161526950),(984,9150485859658302169097),(996,10805813278),(1003,9371972920119111884869),(1007,1026937271394050132),(1009,16980582616),(1010,7010564444274947711049),(1011,900803496478842904),(1016,140750106132625),(1024,1540300897656692809),(1039,15033638942),(1057,119688268305299409180672066),(1065,14093884498192089202719),(1069,3416421),(1070,33249445004552116728627268),(1072,3383639),(1073,210015244755006),(1077,1531274456680013844),(1078,3383679),(1082,4686036004056255397968),(1083,17249017980),(1085,136903761535048),(1086,119305065267224),(1087,391859901724917780),(1090,136350247354398),(1097,1711436585125765173),(1100,3416405),(1102,1720444885033402462),(1108,1720444885033402430),(1115,1724939137671037008),(1117,136903694819497),(1118,262470492037476332793191841836),(1126,2924885),(1128,1026904286045216792),(1130,572025878931538000),(1131,140204713124072),(1136,3383655),(1137,188022327418899),(1139,9408852908468268695711),(1142,196819158687817),(1148,13208364209916231737417),(1149,210015244755038),(1150,3449161),(1153,972865490711117959),(1156,11990861078954968186946),(1161,1711437685778645084),(1162,1531278304836354068),(1163,12544200349122673680409),(1164,140204578291884),(1165,3514697),(1166,140749300818077),(1171,1026930674592751688),(1177,38388006841633956014825492),(1178,37783433354950489835978772),(1179,15200680126069894455316),(1183,2924873),(1185,16980582632),(1186,257515709381291294091886362632),(1193,414379000178745364),(1196,7674638256168252850185),(1201,1711436586065240109),(1204,4686036004056255414320),(1205,136904768757913),(1207,4612235505416387600413),(1208,1540300897388142623),(1209,1612349146718167110),(1212,12544348967910376710169),(1213,954848893111279748),(1216,12101532526851584565256),(1217,210015244730462),(1220,38388006954236043609112624),(1221,4612077878329112502292),(1223,16711950549),(1226,16711950551),(1228,1607853794636169276),(1230,1013430327178879174),(1231,136353871331448),(1233,140204511600855),(1236,12685000861),(1239,197368176328774),(1240,4058752118411607195686),(1241,38388006841633956014825497),(1246,267426484283635815526437519368),(1248,4058770142157039075366),(1250,572025878931275814),(1251,572025878931177510),(1252,999917878962176135),(1253,140749300826269),(1259,703177750965524787600768081940),(1260,188022327492681),(1261,7969898751339095335045),(1262,1711436586065633340),(1269,6493974569610130817105),(1274,75564874335441879278280861),(1275,210562785665109),(1276,17114218662),(1281,9150287690829337960533),(1285,572025878931292220),(1290,13208364209915493425190),(1292,16040476847),(1294,1612349146718314534),(1298,11946737727),(1299,1612344197774909478),(1300,210562785665106),(1302,1720444882952806479),(1304,38388006850642804537008153),(1305,1153045211477541023),(1307,7896062245344027803797),(1309,102762421323924269040902169),(1310,16980091054),(1314,1153061708312854707),(1315,13909408048608015351885),(1319,1130533264211607716),(1321,12483698833),(1324,136353871233054),(1330,1612398076529279077),(1336,1711437685778587708),(1341,1612345847981678639),(1344,1603340847951945796),(1348,1148548761964495038),(1352,1720444884026376251),(1353,623989487689483388551901184148),(1354,3088743),(1359,68916741670855888258367620),(1360,1121517267924459668),(1361,1148557009912430780),(1368,1022438075987951764),(1377,139104932864216),(1386,9445881514501254660255),(1387,140754200305817),(1388,140204712829085),(1389,8265145769249180598430),(1390,12544200348022960726041),(1391,139104932782293),(1393,4058752124459726594118),(1395,136904768676041),(1396,136904567349449),(1398,1153061707239014572),(1399,1148555360644874430),(1400,1153045212417196191),(1404,4685864848025203187729),(1405,12101532526851450413073),(1406,139104932864215),(1407,136902687924377),(1423,67103352950441144154128518),(1427,140754200207513),(1428,126035018141776923609833493),(1440,1153060608667254963),(1441,262471399174598936929398964252),(1443,11946811561),(1445,990909029500002437),(1448,140754603163870),(1449,107598235323386772274618404),(1456,140204444491991),(1461,972865490711109768),(1466,1148555360645005502),(1467,10804772888),(1468,10805780508),(1469,1013427024415490181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722917 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcfa09dc5170275 0x22dc2f241b994a6 0x4c07e81c2848f 0xc440c426d887a) (w 0x7460e8806c8587 0x1b20cbc19700d9 0x149c036405780ae 0x4be097822a85a3)) (q (w 0x9ba115c367104d 0xa4441b426f81ee 0x186030812085e3 0x1b2090c25900d9) (w 0x8f421b8081168e 0xc9c08e86e08103 0x3dc00942598b3e 0x20406c80c9066b))) (q (q (w 0x109c18f84e28103 0x75c21587fa8193 0x2bba06cc5ff00da 0x2020ebc5ff0662) (w 0x7e206cc0d90e0a 0x2de42ff87590142 0x9ba050c0d90182 0x7bc3ac40c193b6)) (q (w 0x124440f40d995ae 0x1b20f7c609010e 0x21ec3fd81f99176 0x364304883103de) (w 0xf2449940d98142 0x20406c80c304fe 0x36435f883081b3 0x16ac0ff40a18142)))) (q (q (q (w 0x7be07d80dc81b3 0x17fc41840a18142 0xd2c3ba41ff8c12 0x28401381ee863f) (w 0x6643a483368143 0x2840cc43318142 0x2844c788268143 0x108c2d283310a8e)) (q (w 0x182441341998142 0xbcc1d58b270b4a 0x284211833107ee 0x1d6430482de867f) (w 0x146c2bd822316f2 0x112c19f80d70ea6 0x17242e3827704fe 0xcc437a86b70da2))) (q (q (w 0x1dda16fc0a10102 0x1dd418f896b0a4e 0x32c06d801301e6 0x18b2065c0a10662) (w 0xf5c3ba8a9f0c12 0x62c481801301de 0x284211810d16ee 0x7ba065caff0196)) (q (w 0x21b447d80cb0922 0x16ac57f819905be 0x32e03685630662 0x2c9a06dc52b00d9) (w 0x28606580a103fe 0x32e05084c71059 0x83a077c26b1521 0x2ec15c40f38826))))) (q (q (q (q (w 0x62e20c82fc8177 0x20ea0ccc1b700d9 0x239a0dbc84d0756 0x25e401341ef82e2) (w 0x9ae2898564841f 0x6a2129c41904a5 0x104c03741a98842 0xae64b7802680df)) (q (w 0xaea16fca31004d 0x8f432e42bb82ee 0xb8e171830285fb 0x81a150c0750541) (w 0x5b407642078416 0x82e28c87aa81db 0x2ca2046c16d0119 0x139c2a1813b0b86))) (q (q (w 0xd5443f806d016e 0xf244ec86a110b6 0x2de17c80270a2e 0x1b2116c22d00d9) (w 0x70403641c5838a 0x1a6034806c8383 0x1b202dc05b00d9 0x6cc036405580aa)) (q (w 0x71e0e3806c8367 0x1b20dfc1bf00d9 0x52c093406d839e 0x73e54a8a26824f) (w 0x26a2181ca4504cd 0xb1c0da431f8366 0x275a163c0250942 0x18ea0ecc76103b2)))) (q (q (q (w 0x6c00b86630b16 0x1b2c07f40178032 0xc4426240198e1a 0x10841ea401b8342) (w 0x127c14f4007800e 0xa7e1e9835081ff 0x106c20c85190c45 0x212c2b0828a8663)) (q (w 0x28da19fc13f11f2 0xd2e2cb8a330296 0x1804425864b010d 0x1c8c3d8898086a3) (w 0x1b2c118891b06ab 0x66c1a8833f0696 0x163c2728ab10342 0xd741ac80df0a0a))) (q (q (w 0xc9c20e87410662 0x11a4189829f1042 0x106c1c584191006 0x1c8c3d8824c81bf) (w 0xc9c1168231067e 0x936272858f1006 0x1c8c3d881630129 0xd2c03e807b0ec2)) (q (w 0xcc455880af049a 0x2084193841d0e82 0x200c2348313053e 0x272a03dc41b0832) (w 0x12da03ec07f02f6 0x60426f82dd055e 0x7140cd8a3300fa 0xd6403d850306de)))))) (q (q (q (q (q (w 0x11a4189829f06ba 0x106c1c583810832 0xf5c1d2407b81be 0x4b4044807d8026) (w 0x1fe1c0831308d2 0x1ec4044c3b70519 0x7140e3807f0e46 0x1df406f850306de)) (q (w 0x10743a080870922 0x208420c88030716 0x212c2348313053e 0x1fe20d807b0c02) (w 0x1fc558802906a1 0xc4c14f882100f6 0x106c20c880308d2 0x1ee1aa88028053))) (q (q (w 0x27c02d805500f9 0xc4c0c08231077e 0xabc544407d88d2 0x21442584850ac2) (w 0x218419389710806 0x200410382ec80ff 0x212c2d58af90646 0xdfc2aa884903de)) (q (w 0x1fb441e836d0a8a 0x2b542b08084812b 0xe3426a828d1096 0x1fc3be82ad012a) (w 0x238443083b7064e 0x4fc425409590da 0x135425f84e50bda 0x66c1c68503149e)))) (q (q (q (w 0x1bdc47080950ab2 0xd6403d867b0cf2 0x1ec43918803064e 0x11a4014838c812b) (w 0x1419f40298626 0x140c527859709ca 0x25433c819f11c2 0x135424b838100f6)) (q (w 0x1d04198835d0052 0xa7c4108327083a 0x106440184690626 0xa3442540058836) (w 0x19e403f877d03de 0x1c8c3d8807b076e 0x156403e8803064e 0x141bf85550cee))) (q (q (w 0xa7c41083310832 0x10743a084690626 0xecc1a040058836 0xfa430b86870cea) (w 0x242014c04d0092 0x26a01fc215007e 0xea01ec09f007a 0x218c2858509041a)) (q (w 0x9f443688e10ac6 0x2dea026c53504f2 0x2dac19a405f80be 0x1f402b801280fb) (w 0x49a02bc0f100be 0x24404f81b300ee 0xb439a405f8462 0x5cc08f407d8e86))))) (q (q (q (q (w 0x2a4a03fc0d700d2 0x2562c885bd022a 0xb443fd813b104d 0x6fc003409b81b6) (w 0xad403481a90f5a 0x15d42fa400784de 0xe2456d808303be 0xd40be8095069a)) (q (w 0x4c08f8b4b061e 0xad407a80f70ec6 0xd1c034800701e2 0x20b2003c0a1105a) (w 0x113a041c185053a 0xa9401d40958e56 0x142428588630556 0x158c36286d30e0e))) (q (q (w 0x92417040d78b56 0x82436d40df8496 0x1dd208ac8e110da 0x384009411f820e) (w 0x1dd2093c39f0c9a 0x1b8443680f504f6 0xfe41a3882f0b3e 0x20b428c80a1105a)) (q (w 0x1fc003412d8142 0x10c1c740078842 0x21437080ca8087 0x1fec19380430ac2) (w 0x20c41fc82b5000e 0x20b4001880b025a 0x20b428c81ad0142 0x146441640438142)))) (q (q (q (w 0x1c405407f8142 0xfe43fd807f0006 0x4b441880a1105a 0x14342c389d8800f) (w 0x131c370886111c2 0x284416851d0086 0xfa003c007064e 0xb4427f403f8332)) (q (w 0x10e27284e7104e 0xadc44e859b0485 0x16ac273856d0bca 0x154c0c784f080ff) (w 0x32e13e85531332 0x2c7a0b9c0fb0539 0x2a0bec4a105de 0x1be079804700de))) (q (q (w 0x6d42f983a902f9 0x3ce25083d30816 0x15e20e817f00ad 0x138426e845f028d) (w 0x126c005417d8832 0x5f6129817d094a 0x268c2f9859302bd 0x2420afc4a1056a)) (q (w 0x20620cfc19900aa 0x24542854007800e 0x1e4045800a8353 0x2a01ec03d013a) (w 0xf4045c3bf0776 0x27606182cc807b 0x744066822d025d 0x10140d9852d04c2))))))) (q (q (q (q (q (q (w 0x27e40398101033a 0x167411e812103ca 0x41c14e80c38212 0x167407d843507ba) (w 0x6fe0188742825f 0x716300806f04d2 0x27413482eb0e49 0x18040378519038a)) (q (w 0x30e08380c2813b 0x4bc300809d008e 0x11c07d8200808f 0x11c1a180c2808f) (w 0xc40c4047825e 0x202c023809d8a32 0x8a448c81aa8187 0x5fc15a82dd045a))) (q (q (w 0x4f428e83270c02 0x4f414187f70402 0x1fdc28e859f0dc2 0x11c061813d0506) (w 0x158439480e68187 0x6b440d8a1d0022 0x8f409089f900e6 0x1b8447086e30006)) (q (w 0x146400187f90b3e 0xe4a001c0c3008e 0x1cc0d6880d039e 0x202411e812113f2) (w 0x30c02380030fee 0x109c0ba80c08007 0x306047801a808f 0xb92061c2ff0a91)))) (q (q (q (w 0x742097c44d0b8a 0x5ac0304045808a 0x86c0364061884e 0x53c02985ef0452) (w 0x16d2029c5fb0b6e 0xc7c036414f8462 0x19e1188067029e 0x1804055833302bd)) (q (w 0x2ae001817300db 0x46400d415f813a 0xa0c09e401b8622 0x2ae055815f0233) (w 0x8f409083df03c9 0x1ca055c0ab02bf 0x46404e40738242 0x6c009409d8156))) (q (q (w 0x3c407b80fb00a6 0x80400dc08f00d2 0x6ea029c003013a 0x2ae0bd82dd0452) (w 0xce2078c09d1015 0x5fc07b80c904c6 0x1804034806f084e 0x1a61a1814705d6)) (q (w 0x14c07880310402 0x85a001c003013a 0x8b448c8aed094a 0x6cc405860105ae) (w 0xad411e812113f2 0xf02001c09d0006 0x27c04c820306fe 0x1c39c405380ee))))) (q (q (q (q (w 0x27617c825480df 0x15ec2bc822313d5 0x60452983ac8193 0x3de040873a81e3) (w 0x4a08cc279070d 0x1ce202ac05500b6 0x1804079416b81f6 0x9a400182b502d6)) (q (w 0x3ec04140f382be 0x20e00180f3004a 0x18c04781a103a1 0x386070831481e7) (w 0x13c20b5c60103ed 0x5ce42d86f70796 0x2b9a041c08302bd 0x41414b415f81b6))) (q (q (w 0x5d628d8732820b 0x200a0bfc72b133d 0x6ae28d851305e2 0xf4c20680951541) (w 0x26241d980b28377 0xb9a0e2c56312d2 0x4a0e3c2d10342 0x5e404c803d00ea)) (q (w 0x1e4005403d80aa 0x5e424b803d013e 0x2541f8403d80aa 0x6ec084812680f3) (w 0x6204ac44b081a 0x2b200cc51b0d02 0x158c12340998562 0x2bec49f809a813f)))) (q (q (q (w 0xaec2ef871d0a8a 0xbe428886050532 0x4a056c2d1104e 0x15418c819f006a) (w 0x79c080827103fa 0x6240c1809914a6 0x177c09a85930b76 0x168416884150bb6)) (q (w 0xd607581070c0a 0x24404d818d0bd5 0x8d45a080550a8a 0x40416e82670306) (w 0x28f411481b30562 0x41c056803504ee 0x1fec40584410e72 0x25430285a1082a))) (q (q (w 0x42406740358896 0x2562258aa10376 0xe7411380930689 0x22f432c83b3064a) (w 0x1c2c2b181c50c56 0x146c47d870911fa 0x50405481428127 0x66c029807700aa)) (q (w 0x5dc118814f0296 0xedc112898880a7 0x8144d480530e3a 0xcac30640998ff6) (w 0x23b4284850b1086 0x95c2a2818d0086 0x24c11b82791126 0x2ba43fd851b0132)))))) (q (q (q (q (q (w 0x158c3ee88290896 0x115c3ac8453089a 0x1c24363870f0c3a 0x23ec38386f712c6) (w 0x29ec01d40438b56 0x61c50e8279025e 0x10c41383c70a26 0x1bdc363829b12c6)) (q (w 0x23ec38387090e16 0x16ac2b187dd1052 0x1b1c0d881a88087 0x1c2400082fb1132) (w 0x95c2f281950e0e 0x192411b8279054a 0x210c10c88bd0c86 0x6229844d0b56))) (q (q (w 0x54a049c493023d 0x16ac45e8001054a 0x6229844d0432 0x52411180450225) (w 0xa6c0d088a90af6 0x1bf40f2863710da 0x153c4b187010dea 0x8942be40458b56)) (q (w 0x1c2c38e829b076e 0xa9c4d485e500a6 0x8640228001040a 0x2ba43fd851b0126) (w 0x112c1fc84eb05a2 0x16ac2b187dd1052 0x115c3ac8453089a 0x24c06b8218808b)))) (q (q (q (w 0x1f7441483f9013a 0x144c2d580cb0a8e 0x57c3fd405389ce 0x10c022882700a6) (w 0xcdc2208453089a 0xd404a87391016 0x1f8c2038316806b 0x1c741ad83848087)) (q (w 0x209c17c85170576 0x1d6420a87fb03e2 0x61440580bf08ae 0x20c40ff8043066e) (w 0xd622580350e72 0x3b2021c01f060d 0x59c336807500b6 0x14e070899e808b))) (q (q (w 0x5fa01ac0351059 0x204c20583d30896 0xc4424876108ae 0x127c0d14093806a) (w 0x272412840958932 0x136c01283d3036a 0x17a04cc17b0816 0x99202fc1a100b6)) (q (w 0xc440798505045a 0x136c08080130342 0x200c207808f0212 0x16c2b180c88153) (w 0x18c0f2405b80ea 0x203ac30b06a6 0xa6c4b188fb07de 0x18bc31986f710da))))) (q (q (q (q (w 0x2fc2d581130c62 0xc9400c40018ac6 0x1ec40b080010926 0xcec3f6883d0e46) (w 0x135402540018a36 0x5ec02f803d0776 0xedc00040098012 0x2415d40018e46)) (q (w 0x21241fc80010462 0x267c19d84eb0062 0x112c04c88130003 0x112c05481070efa) (w 0x260bd884b0062 0x2bec391805b133d 0xbe404e867b0da6 0x264409817b0476))) (q (q (w 0x212441b85470896 0xd3c53240198062 0xec44ce85630a26 0x1e2c11f84db0de6) (w 0x151c00c8803081e 0x212c2258009106e 0x260bd80311092 0x204c25180010ef9)) (q (w 0x1d2000c44b012a 0x200c207808f077a 0x2407f884b0002 0x1c1c42d87128003) (w 0x151c1e38983049e 0x242428001106e 0x1d0442585ab0126 0x601a80311092)))) (q (q (q (w 0xd400082eb0125 0x272c116814a8003 0x2004c17b0156 0x607d8035132a) (w 0x574431814d1305 0x18f443681070efa 0x16ac2e587010dea 0x1d0405c80011096)) (q (w 0x20b4018884904fe 0x6417782c68033 0x20b420583d30ec2 0x23b419581568033) (w 0xd647086970a12 0x161c37a86fb0ac6 0x212c49980d90a36 0xf613f883d0002))) (q (q (w 0x87c08980f10f61 0x1df42f985bf02ba 0xad41a189a303ca 0xf42508601095e) (w 0x2e400083f30c6e 0xc4424876104fe 0x1d0400c8813105a 0x43c04c40199006)) (q (w 0x21b423680311092 0x14c41b85690dea 0x11b401888490002 0x5aa01ec019105a) (w 0x102c01e884b0942 0x13201ec019105a 0x1bdc1f285c70b0e 0x16ac318862f1132)))))))) (q (q (q (q (q (q (q (w 0x1422025c63707e6 0xf3417a81130072 0xf941f581490b0e 0x21b434b85e51306) (w 0x158c37a86fb11c2 0x1ec40b081128073 0xb22026c0bf0e46 0x8c40a7814b00ee)) (q (w 0x9dc2a2804d00a7 0x12c01c85cb0b8e 0x20dc083877d0a36 0x442585ab001e) (w 0x6441680311092 0xf440980bf1006 0x20b400c82eb0e82 0x1b1c14783e48033))) (q (q (w 0x23ec38387091132 0x14140d2855e807b 0x684026c08f01e6 0x404009805b8622) (w 0x17e207823f0212 0x302036c06d1059 0x63c03f407780c6 0xe9c389851305fe)) (q (w 0x1fb441e88370a8e 0x1fc03b899e80ff 0x1aec09b81d90246 0x1bec31e88e110da) (w 0x3640ae87010dea 0x43b080eb04fe 0x204c05f80311092 0x1b44258741004a)))) (q (q (q (w 0x1de41681070efa 0x144c27380df0229 0x441b85690dea 0x130c03a407f8b56) (w 0x1fc047805f01fe 0x212c03b817b00d6 0x103c018884900da 0x640128813017e)) (q (w 0x6607d8741105a 0x242012c2ad05b1 0x1c740c6823100aa 0x287457d8b53035a) (w 0x238433f86bd0202 0x158c27386930d32 0x1d644138a3b05f2 0x103439c87fb1016))) (q (q (w 0x168428881f10822 0x17e20888310c0a 0x24740b3822d0049 0x2bec15d871c804b) (w 0xbe41f586990cfe 0x2fc28d81f1104e 0x1ce43fd880b0c0a 0x402f8411081a)) (q (w 0x161c01a405f8032 0x3644d986f50df6 0x146c2b180bf04fe 0x21b41538862806b) (w 0x169c24586930166 0x1244a2406b807a 0x124c03540498656 0x4642e58049007a))))) (q (q (q (q (w 0x73408387750072 0x20a43ee804b0b56 0xf628d8875017e 0x7342e58039023d) (w 0x146c05f804b0b56 0x584029871c8073 0x151401e81070eea 0x734413851b10ea)) (q (w 0x9dc41480350eb2 0xcf44b9403d8072 0x226436383eb07ca 0xa8c43187070e12) (w 0xf41db871d029e 0xd43ac803904ee 0x20bc05f85630a36 0x1ce441487fb1016))) (q (q (w 0x64208840d0002 0x64208883100be 0xf62ff81f08073 0x2a8c14c839b050d) (w 0x1a6435e809b0a8a 0x235c41382f907d6 0x202c220880b007a 0xeaa024c411081a)) (q (w 0x12e17c83eb119a 0x12c029c03d104d 0x202c2208049105e 0x104420680010ff6) (w 0x1f8c01cc0390032 0xaf443a40498032 0x158c02fc5470ad2 0x2654418882700d7)))) (q (q (q (w 0x61419b83670a36 0x6400080390092 0x202c007822a80db 0x12a007c3371062) (w 0x1d640b883b017e 0x17c40680350eb5 0x1d42b181e90012 0xfe430483670a36)) (q (w 0x1cea007c337001e 0x1d140ba806b06ce 0xcdc01c8001001e 0x3e03680190092) (w 0x202c41384410095 0x1b4007803d16c2 0x640008049066e 0x405a87fa8003))) (q (q (w 0x62000c0fb0032 0x2212000c00102be 0x440188210392 0x10c247400f9096) (w 0x26bc09f4019832a 0x6412b85890b16 0x2e413f86430cde 0x258c0628b430d0e)) (q (w 0x123437a865f0cf2 0xc9c04381a70872 0x208441e87ed0a36 0x21242d580011006) (w 0x13ac425882d0062 0x4ac046403587b6 0x83c26d87610116 0xacc40984310462)))))) (q (q (q (q (q (w 0x1a4c3be803500f6 0x69c24284910cf2 0x208428d8327010e 0x1d0400088030896) (w 0xbda01ac84b105a 0x1c2c4ee88930556 0x1b2437a86b70da2 0x139c0d38439091a)) (q (w 0x151c2d580870e96 0x1ec40b181128073 0x8ec01c40438e46 0x21240078035106e) (w 0x20f43f6882d0062 0x440188211096 0x2124018882c801f 0x238407481da806b))) (q (q (w 0x1a1c32482ed0dea 0x1b4410686268073 0x74c11282e51382 0x158c2d5803903aa) (w 0x11fa024c44d08a6 0x8b40f381af0252 0x12e15989a905aa 0x12c11480f3035d)) (q (w 0x217202fc4910efa 0x61a036c37506e2 0x1d62d5832d091a 0x5ec02f89f711f5) (w 0x204c22b882d0ec2 0x112c00088210522 0xa8c3d6807880ef 0x9fc4e28a0b035a)))) (q (q (q (w 0x204c5a184190266 0x1d4225883d0fda 0x139c03680011042 0x20b42b185470a26) (w 0x1b14383829480f3 0xf2406f858d0072 0x20f43f68079017e 0x208403a87410b56)) (q (w 0x144c273806d0002 0xe642585630a8e 0xf1c38382490b19 0xe4243843b0bba) (w 0x208403b883709ce 0xd442585ab0002 0xba408b400f801e 0x1b2c470891b0da2))) (q (q (w 0x245c4094039876a 0x172c08e86f480db 0x200c193851b0b56 0x12a03ac0011042) (w 0x21c248877d040a 0x27a025c82d08da 0x22f40ee80b3076a 0x12c41040778b56)) (q (w 0x844431404b8002 0x21ac34988e110da 0x1dc0258813017e 0x9fc13c827d0ec2) (w 0x1234248888500ea 0x21c28d8327090e 0x208441e87ed1006 0xb8a025c7410002))))) (q (q (q (q (w 0xeac3898791003e 0x20dc2a384e711aa 0x20f41ed82910356 0x1234036833b0b56) (w 0x21b434b86bb11f6 0x441086f50df6 0x11c402d81ae80db 0x1a4c43688fb00be)) (q (w 0xf94416877d110a 0x204c05f83c90426 0x20dc13f82910ec2 0x1d0403685690b96) (w 0xd402585ab0b82 0x212c0008821001e 0xa4456e881280b7 0x226437b8569106e))) (q (q (w 0x16c1e785dd0e0e 0x441087410096 0x3e4258035001e 0x22140ac80fd0261) (w 0x17c42df83430efa 0x2562025c601056a 0x44c0c0808b14a6 0x574042862f0086)) (q (w 0xc9c3b080b90096 0xd0c40180011042 0x17cc2b085f10b7e 0x87c17582b50c02) (w 0x200c28d87410be6 0x3c4168601056a 0x15840d683028087 0x1441b853d144e)))) (q (q (q (w 0x1ec0c0808b09c6 0x784352867f0d92 0x121425282c10042 0x20b430083430086) (w 0x441083270e82 0x3c15a88030a36 0x254c1758a02800b 0x1440980bf105a)) (q (w 0x44108803006a 0x1d82002c00f0e82 0x340e1402185d6 0x25c0b8817b001b) (w 0x14416860102fa 0x20b2021c001001e 0x10c40984570042 0x12a010c00f006a))) (q (q (w 0x5142548ad5043e 0x19201ac601056a 0xcbc00b805100e2 0x185420081130272) (w 0xd43be853902ba 0x20f43f6876104fe 0x1a7431e8637004e 0x2fc1f2869310c2)) (q (w 0xbac00088210792 0x840218813105a 0x3c3a080050676 0xb6c35c89d8800b) (w 0xf240b2400f879e 0x9411489a8802f 0x27d40f34021923a 0xb741148a3c804b))))))) (q (q (q (q (q (q (w 0x18040be403585b2 0x122409280d28087 0x1402b88128097 0x8cc0024051905a) (w 0x20b2028c0511006 0x1bd202dc00500ae 0x212c06c84910786 0x208402d8813004e)) (q (w 0x1df402387610002 0x14028882d01ea 0x11c00d8068808f 0xe64028882d000a) (w 0x132002c00100b6 0x23c18881a10d06 0x11e01888488037 0x20c440c804f0111))) (q (q (w 0x438e806f0ff6 0x12440b68774809b 0x1fec4188819010e 0xd2026c001009a) (w 0x1dd400286050566 0x20c43fd80870922 0xd602680010586 0x95c11c83e90225)) (q (w 0x1a1c32386710032 0x29c422c83ed0c9e 0x19e42e585c912c6 0x69c37a862f0cbe) (w 0x16ac193851b0172 0xb7c043848d090e 0x6641487dd04fe 0x19c4162801506c9)))) (q (q (q (w 0x29c422c864f0222 0x69c37a86790b96 0x123416f87750032 0x9fc2d58491090e) (w 0xcdc28d8087064e 0x1f7441488190eb2 0xd403787fb1062 0x1d4200ac0050002)) (q (w 0x2f40aa84b3007a 0x17dc5a880b10dbe 0x41b985b7000a 0x15845714019802a) (w 0xd63f2859316ea 0x8bc13985750515 0xb740dc81e30962 0xa2026c7f103ae))) (q (q (w 0x285408983d10072 0x18bc33c89b10d86 0x27e415c8085035a 0x164c2d48561001e) (w 0x17fc15a8b510be6 0x9fc28d83270172 0xcdc41487dd090a 0x1fec40c87590032)) (q (w 0x1400a800100de 0xc9c2738034801f 0x146c0298029856a 0x43fd8819001e) (w 0x132007c005002a 0x1c743ba85ff056a 0x3c0ad816302ba 0x5400c806f0eb2))))) (q (q (q (q (w 0x1d12007c0050002 0x28439d40158142 0xf144a188148033 0x107c3f1403581b6) (w 0x13601383371016 0xb7c027c1ff0b41 0x9fc06d83c51016 0x1bc40c8759009a)) (q (w 0x3e0028001001e 0x20240a881f11035 0x1fe44118609131e 0x13600280010586) (w 0x1ac2028c031066d 0x11ec1ab876f0c2a 0x30c0c885a90b5a 0x144c13583a3002e))) (q (q (w 0x201c3fe892709ce 0x1bfc4c587d10ffe 0x1a6c43088e10d7a 0x115c16f86930d32) (w 0x7c400e83c9041e 0x2e40008609131e 0x134028800504fe 0x1cda00bc00f000a)) (q (w 0x7c400c404d81ba 0x263c39982a902a2 0x5c0508609037e 0x7200bc00f000a) (w 0x6630181f10a6e 0x3c00b83770009 0x7c405b875a802f 0x1d5430483770ea6)))) (q (q (q (w 0x140008757131e 0x208a007c017001e 0x12443e440178586 0xa6423c8135010e) (w 0x1fec00b833710ee 0x2b6419b40519062 0x4002800f00a2 0x1400b8027006a)) (q (w 0x5c013880b0002 0xd9c00e40358002 0x10941a44051885e 0xd401586030032) (w 0x40028017004e 0x26a40e082d68033 0x17cc2c98a1913f2 0x2062015c2b516a2))) (q (q (w 0x40c00940358002 0x154150405381fa 0x3f40298231008a 0xf641658908808b) (w 0x158c2d581170af2 0x1234243851b064e 0x1b4433c86f5010e 0x1140d3871d076e)) (q (w 0x21c28d84910eea 0x3c3ee88290ff6 0xf1400c803507b6 0x1640094045800a) (w 0x1214015405580c6 0x209c28887fb0052 0x7fc01e85a1078a 0x3c01a80451062)))))) (q (q (q (q (q (w 0xa6002898f000a 0x12015c0a10e4d 0x4086842f0456 0x233436a403d8052) (w 0x1441e480bf0276 0xf42a3810d0002 0x1400c8029006a 0xf6000806f0ff6)) (q (w 0x8a4167822d0049 0x71c079858f0b2e 0x144c02440218042 0x84413854709ce) (w 0x20a43ee848d06ca 0x1dd415980670e3a 0x23ea012c0db0426 0x961e480251452))) (q (q (w 0x151c413802106c9 0x1dd41598025126a 0x43422085ab0426 0x202c06d804f0792) (w 0x640078005006a 0x4037803d0052 0x1824004800e8003 0x22000c001000a)) (q (w 0x9a400040058c12 0xdaa007c7390013 0x6619380010236 0x142a010c0311029) (w 0x99a012c5090076 0x258c19440298366 0x16ac4318a470e4e 0x158c0df810711f6)))) (q (q (q (w 0x3c39b80830e8a 0x1b8c37b873d0636 0x1f9c2cf86e110da 0xd6000833b0012) (w 0x2419d87e704b1 0x6201dc0350002 0x167c370800f0c02 0x4063833b0fce)) (q (w 0x2401d8745006a 0x21340418822801f 0xd60b7882e8033 0x20e201dc4e70195) (w 0xc4418403d8062 0x6600c80170106 0x5c141802d0041 0xc40b4021868e))) (q (q (w 0x12345168394805b 0x240838736808b 0x139c0b980d68093 0x1cec46885470076) (w 0x6fc018801b0b56 0x20c3a2873d081e 0x79403180490e4e 0x2439980010e6e)) (q (w 0x6e0048739001e 0x2018c02700f9 0x1bf4110403b8a32 0x2c35e84a506f6) (w 0x2e17983091502 0x173c225800d07ed 0x10c0b882eb0832 0x151c1a186010016))))) (q (q (q (q (w 0xc41fc82750076 0x2439980010036 0x35c393400b801e 0xbac42d80530e8a) (w 0x9f439284f10316 0x9d439e827f049e 0x139c01d873307f2 0x6c018800f0a8e)) (q (w 0x1d12006c0010012 0x1b8c37b8a710016 0x6c018800d0b3e 0x2439c803b0002) (w 0xd4c05380548017 0x23c1868305028e 0x9d420c800b0e76 0xfe400787330e72))) (q (q (w 0x2600080090036 0x15c003400b81f6 0x37400440078012 0x1c0018288801b) (w 0x12440b4400f8002 0xa0c00780070416 0x2c00680010012 0x12a003c0730003)) (q (w 0xa12004c3cf08a2 0x244a005c0010482 0x38a006c54d08b2 0x214c0048033054a) (w 0x2637b800d0b56 0x5a006c1ad1449 0x412d400f804e 0xc6000825e8037)))) (q (q (q (w 0x342019c00104c1 0x4072403b8002 0x12600081928087 0x28a025c0010479) (w 0x41fd404f8002 0x15600083fc80a3 0xf9a02bc00107fd 0x420440598002)) (q (w 0x17e000842880b7 0x10f2031c0010865 0x41ef40658002 0x1a6000844680cf) (w 0x972036c0010891 0x422a40718002 0x106000804080e7 0x39a03ac00105f9))) (q (q (w 0x419040778002 0x1ee00081fa80f3 0x4203ec0010199 0x40f940118002) (w 0x206000808080ff 0x672041c00104d9 0x40cb40858002 0x18600080608113)) (q (w 0x3da045c0010241 0x1afc40140018002 0xcdc424408d8e66 0x24e4ca8812811f) (w 0x1863a080610ef9 0xa4a016c02d1025 0xa0419440958006 0x218c47d8a470176))))))))) (q (q (q (q (q (q (w 0x158c370886d0b56 0x9dc0c68050812f 0x1cc03380128133 0xec02180128137) (w 0xc604280308077 0x154009409d8086 0x224048405580da 0x214019406d845a)) (q (w 0x424045809a8123 0x10c048409f8096 0x1544bd40438026 0x12c084805f00ce) (w 0x91202ac04f0102 0x10a02fc109010a 0x1f4019404380e6 0x1ce03d810900be))) (q (q (w 0x20bc03e81bd0eb1 0x22c02f80630066 0x209c3ee88290212 0x18e4168819000e) (w 0x3e401d81050639 0x1034550872b075e 0x21600385e107a6 0x202c08580730eb1)) (q (w 0x145c035844b010a 0x209c19b87390ff6 0x1c031815f0102 0x1ac56f805480d7) (w 0x212202ac81900c6 0x19401d406380ee 0x17447186168077 0xdc48d86a706ae)))) (q (q (q (w 0x123424386cb0072 0x21c09f83270086 0x13c2d1841f0ff6 0x139c2b1851310ee) (w 0x209c01a882f105a 0x1f7402a83f900de 0x218a01ac0071052 0x23844368a1d001a)) (q (w 0x209c2898563006a 0x1c4a006c0070096 0x1bd435b8a710132 0x209c01a8547001a) (w 0xacc041400d800e 0x1ec3ba806900b2 0x151c1b487590426 0x202c01383c90b56))) (q (q (w 0x209c037812d001a 0x36003805507f2 0x861fc802100c5 0x40c03e8031035d) (w 0x1c01e40318096 0x18ac3208048806b 0x1c4ca8836806f 0xc041f180368073)) (q (w 0x139c28982a50b36 0x218c1d587130ac6 0x238443686bb0536 0x15a437a86fb0dfa) (w 0xcc03e876108ae 0x27c02f808b0126 0x7a4084899514b2 0xe600680390a8e))))) (q (q (q (q (w 0xf6085898f1011 0x79200fc01f006d 0x8e03a806d0046 0x238401181ad0721) (w 0x22c019859f0dc2 0x3401a851f00be 0x23c57e8046806b 0x167a01ac00d006a)) (q (w 0x1ddc406875b012e 0x600387e10002 0x1c4c15580ef003d 0x216c368870b0756) (w 0x1b1447086c903da 0x158c3618391138e 0x6b400085470b56 0x7a4019807d0046))) (q (q (w 0x42402f808b0a32 0xe401a8107013e 0xb4c3ab4001806a 0x20743ec813d00f2) (w 0x400b881b0a3e 0x1d5a00fc007001a 0x3543fc817b007a 0x7c410860906ee)) (q (w 0x440d804d002e 0x84000c007001a 0x14c3bb40178b3a 0x218443680450012) (w 0x1972004c6e30dc2 0x26c00d81990112 0x242cf401f8096 0x20cc28c80790eb6)))) (q (q (q (w 0x5c00082830fc2 0x26003804b013a 0x1bdc5388277003d 0x2428f859f0dc6) (w 0x3bc0124009802e 0x203c2b184e703d6 0x1bdc53888e110b6 0x1ba414d82ab0dc6)) (q (w 0x21b440685470b56 0x1f7c00b859f0dc2 0x1c00082830012 0x1d5410987468013) (w 0x11c00640178002 0x14fc028401f8012 0xf1c4c182770e0e 0x20dc00f85470b56))) (q (q (w 0x10a010c0070012 0x192c01040258116 0x12c04e80090002 0x7c10980008043) (w 0xda4018821c806b 0x3401a877d00c2 0x7c2a385ab07f2 0x8440983c9106e)) (q (w 0xc600380010012 0x200c00886c50e95 0x401088130062 0x1c00f8009106e) (w 0x2b0c212801c8023 0x34013808f0a6e 0x44004800107f2 0x21f40fc401d800e)))))) (q (q (q (q (w 0x44004800d011a 0x203410987768013 0x7e003801d0002 0x86008898f0019) (w 0x401581c90011 0xddc3fb40098022 0x400681c90426 0x9e010801d0022)) (q (w 0xf240028369002d 0x44000800d0ee2 0x2400f85470b56 0x6013801d0042) (w 0x182404582b315e1 0x60008011001a 0x1602582bf0051 0x2c00d803f0025))) (q (q (w 0x27402b803b0096 0x12c40b8009805e 0x24016400b8002 0x1fa004c0010096) (w 0x167c3c186e30ace 0x24dc0d6828111c2 0x147c2a3802303ea 0x22c02f8033015e)) (q (w 0xcc03e876508ae 0x64084805f0116 0x241ed8283012a 0x442588451076) (w 0x1040124009800e 0x360008009005a 0xc020808b00b5 0xe004800d07b6)))) (q (q (w 0x1c2004c0011061 0x10404580670396 0x24002c04b000a 0xddc00288068013) (w 0x3600080030012 0x400180050029 0x2e002800a8023 0x6dc4de80a50d6d)) (q (w 0x1f5c2a384e7064e 0xddc3f9883b104a 0x2c00785c10022 0x3428d8009132a) (w 0x1400080070006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h48 h51 h56 h58 h59 h64 h75 h81 h91 h96 h115 h120 h122 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722917 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4109,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1112 85),(R (R (R Z2194 u11 11) u44 44) u59 59),(R u96 Z3300 96)⟩,⟨(R Z296 u69 69),Z1520,Z2379,Z3658⟩,⟨(R u91 (R u75 Z554 75) 91),Z1732,(R Z2591 u122 122),Z3879⟩,⟨(R u96 Z823 96),(R u101 Z1935 101),(R u57 Z2923 57),Z3980⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4130,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1180,Z2264,Z3351⟩,⟨Z406,Z1551,Z2414,Z3718⟩,⟨Z619,Z1765,(R u56 Z2659 56),Z3913⟩,⟨Z925,(R u101 Z1986 101),(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4158,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u121 Z1271 121),Z2299,Z3488⟩,⟨Z477,(R u91 Z1598 91),Z2468,Z3783⟩,⟨Z721,(R Z1839 u44 44),(R u101 (R u85 Z2745 85) 101),Z3937⟩,⟨Z1022,(R Z2058 u120 120),Z3158,Z4040⟩⟩,⟨⟨Z182,(R (R Z1340 u92 92) u122 122),Z2358,Z3564⟩,⟨Z503,Z1659,Z2486,Z3858⟩,⟨Z782,(R u101 Z1894 101),Z2806,Z3958⟩,⟨(R u85 Z1062 85),Z2135,Z3211,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4114,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1131 21),(R Z2217 u123 123),(R u96 Z3309 96)⟩,⟨Z331,(R u96 Z1530 96),Z2395,Z3666⟩,⟨(R u91 (R u75 Z558 75) 91),Z1749,(R (R u51 Z2615 51) u59 59),Z3883⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1940 101),(R u57 Z2927 57),Z3990⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4135 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u96 Z1213 96),Z2268,Z3401⟩,⟨(R u65 Z437 65),(R (R Z1574 u27 27) u32 32),Z2418,Z3724⟩,⟨Z647,Z1774,Z2689,Z3920⟩,⟨(R Z932 u81 81),(R u101 Z1996 101),Z3105,(R Z4024 u20 20)⟩⟩,⟨⟨⟨Z150,Z4165,Z150,Z150⟩,(R u28 Z1289 28),Z2325,Z3501⟩,⟨Z488,(R u96 Z1641 96),Z2472,Z3789⟩,⟨Z734,Z1861,(R u56 Z2765 56),Z3941⟩,⟨(R Z1036 u92 92),(R u57 Z2067 57),(R (R Z3180 u58 58) u64 64),Z4045⟩⟩,⟨⟨Z187,(R u28 Z1410 28),Z2366,Z3603⟩,⟨Z507,(R u37 (R u1 Z1678 1) 37),(R (R Z2537 u81 81) u115 115),Z3862⟩,⟨(R u96 Z809 96),(R u101 Z1901 101),(R u56 Z2814 56),(R Z3963 u20 20)⟩,⟨Z1076,(R Z2142 u58 58),(R (R Z3236 u59 59) u64 64),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4119,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1144 21),Z2255,Z3321⟩,⟨(R Z349 u69 69),(R u96 Z1538 96),Z2401,Z3684⟩,⟨(R u28 Z582 28),Z1754,Z2647,Z3895⟩,⟨Z903,(R u37 Z1960 37),(R u121 Z2940 121),(R Z3999 u48 48)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4140 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u96 Z1225 96),Z2273,Z3433⟩,⟨Z463,(R u96 (R u91 Z1584 91) 96),Z2428,Z3752⟩,⟨(R Z669 u69 69),Z1787,(R (R Z2698 u115 115) u120 120),Z3927⟩,⟨(R (R Z957 u20 20) u27 27),Z2011,(R u57 Z3117 57),(R Z4029 u20 20)⟩⟩,⟨⟨(R Z164 u20 20),(R u28 Z1300 28),Z2339,Z3519⟩,⟨Z495,(R u96 Z1648 96),Z2476,Z3826⟩,⟨(R Z749 u11 11),Z1869,Z2770,Z3948⟩,⟨(R Z1041 u92 92),(R u57 Z2080 57),Z3187,Z4079⟩⟩,⟨⟨Z262,(R u85 Z1481 85),Z2370,Z3632⟩,⟨(R u91 (R u75 Z541 75) 91),(R u101 (R u65 Z1704 65) 101),(R Z2563 u58 58),Z3866⟩,⟨(R u96 Z813 96),(R u37 Z1907 37),Z2852,Z3970⟩,⟨(R u21 Z1081 21),(R Z2166 u122 122),(R Z3260 u123 123),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4124 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1166 85),Z2260,Z3328⟩,⟨Z400,(R u96 Z1542 96),Z2409,Z3712⟩,⟨(R u75 Z595 75),Z1759,(R u56 (R u51 Z2652 51) 56),Z3907⟩,⟨Z921,(R u37 Z1972 37),(R u121 Z2944 121),Z4011⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4146,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1245 57),(R u37 Z2278 37),Z3452⟩,⟨Z471,(R u96 Z1588 96),Z2463,Z3776⟩,⟨Z697,(R Z1817 u115 115),(R u37 (R u21 Z2719 21) 37),(R Z3931 u48 48)⟩,⟨(R u91 Z979 91),Z2042,(R u121 Z3137 121),Z4036⟩⟩,⟨⟨Z177,Z1331,Z2349,Z3545⟩,⟨Z499,(R u96 (R Z1655 u92 92) 96),Z2482,Z3830⟩,⟨Z774,(R u101 Z1889 101),Z2798,(R Z3952 u48 48)⟩,⟨(R u21 Z1053 21),(R u121 Z2102 121),(R Z3206 u122 122),Z4083⟩⟩,⟨⟨Z288,Z1507,Z2374,Z3652⟩,⟨(R u75 Z547 75),Z1726,Z2580,Z3875⟩,⟨Z818,(R u37 Z1913 37),(R (R u56 Z2880 56) u64 64),Z3975⟩,⟨(R u85 Z1104 85),Z2170,Z3293,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4111,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1128,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3302⟩,⟨(R Z297 u69 69),(R Z1521 u32 32),Z2380,Z3661⟩,⟨(R u91 (R u75 Z555 75) 91),Z1734,(R Z2592 u122 122),Z3880⟩,⟨Z825,(R u101 Z1936 101),(R u57 Z2924 57),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4131,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1182,Z2265,Z3353⟩,⟨(R u1 Z414 1),Z1553,Z2415,Z3719⟩,⟨Z621,Z1770,(R u56 Z2664 56),Z3915⟩,⟨Z927,(R u101 Z1987 101),(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4159,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u121 (R u91 Z1274 91) 121),(R u101 Z2304 101),Z3491⟩,⟨Z478,(R u96 Z1634 96),Z2469,Z3784⟩,⟨Z723,(R Z1842 u44 44),(R u101 (R u85 Z2746 85) 101),Z3938⟩,⟨Z1025,(R Z2060 u120 120),Z3166,(R Z4041 u48 48)⟩⟩,⟨⟨Z183,(R u91 (R u75 Z1379 75) 91),Z2359,Z3566⟩,⟨Z504,(R u37 (R u1 Z1666 1) 37),Z2487,Z3859⟩,⟨Z788,(R u101 Z1895 101),(R u56 (R u51 Z2811 51) 56),Z3959⟩,⟨(R u85 Z1066 85),(R (R Z2138 u44 44) u58 58),(R (R Z3232 u59 59) u64 64),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4115 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1133 21),Z2250,(R Z3311 u120 120)⟩,⟨Z333,Z1532,Z2398,Z3668⟩,⟨(R u75 Z560 75),Z1750,(R (R u51 Z2616 51) u59 59),Z3884⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1941 101),(R u57 Z2928 57),Z3993⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4136 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1216 96),Z2269,Z3403⟩,⟨(R u65 Z441 65),(R u96 (R u91 Z1580 91) 96),Z2420,Z3735⟩,⟨Z648,(R u51 Z1775 51),Z2693,(R Z3922 u20 20)⟩,⟨(R Z934 u81 81),(R u101 Z1997 101),(R u57 Z3106 57),(R (R Z4025 u20 20) u48 48)⟩⟩,⟨⟨⟨Z152,Z4166,Z152,Z152⟩,(R u28 Z1290 28),Z2329,Z3503⟩,⟨Z489,(R u96 Z1642 96),Z2473,Z3791⟩,⟨Z739,Z1865,(R u56 Z2766 56),(R Z3943 u20 20)⟩,⟨(R Z1037 u92 92),(R u57 Z2070 57),(R (R Z3181 u58 58) u64 64),Z4047⟩⟩,⟨⟨Z189,(R u21 Z1449 21),Z2367,Z3608⟩,⟨Z508,(R u101 (R u65 Z1692 65) 101),Z2541,Z3863⟩,⟨Z810,(R u101 (R Z1904 u69 69) 101),(R u56 Z2815 56),Z3964⟩,⟨(R u21 Z1077 21),(R (R Z2143 u44 44) u58 58),(R Z3237 u59 59),Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4121,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1156 85),Z2256,Z3322⟩,⟨Z359,(R u96 Z1539 96),Z2402,Z3707⟩,⟨(R (R Z587 u11 11) u44 44),Z1755,(R u56 (R u51 Z2648 51) 56),(R Z3900 u20 20)⟩,⟨(R Z904 u20 20),(R u37 Z1969 37),(R u121 Z2941 121),Z4001⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4142,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1231 u120 120),Z2274,Z3436⟩,⟨Z465,(R u96 (R u91 Z1585 91) 96),Z2430,Z3756⟩,⟨Z671,Z1796,Z2700,Z3928⟩,⟨(R u91 Z967 91),(R u56 Z2017 56),(R u57 Z3118 57),(R Z4031 u20 20)⟩⟩,⟨⟨(R Z165 u20 20),(R u28 Z1302 28),Z2346,Z3521⟩,⟨Z496,(R u96 Z1652 96),Z2477,Z3827⟩,⟨(R u75 Z751 75),Z1870,Z2771,Z3949⟩,⟨(R u21 Z1044 21),(R u121 Z2093 121),Z3192,Z4080⟩⟩,⟨⟨(R Z272 u5 5),(R u85 Z1482 85),Z2371,Z3635⟩,⟨(R u75 Z543 75),Z1712,(R Z2565 u58 58),Z3868⟩,⟨(R u96 Z815 96),(R u37 Z1908 37),(R (R Z2853 u115 115) u120 120),Z3971⟩,⟨(R u21 Z1083 21),(R Z2167 u122 122),(R Z3262 u123 123),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4125,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1168 85),Z2261,Z3331⟩,⟨Z403,Z1543,Z2411,Z3713⟩,⟨Z604,Z1760,(R u56 (R u51 Z2653 51) 56),Z3908⟩,⟨Z922,(R u37 Z1974 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4013⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4147,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1256 u27 27),(R u37 Z2281 37),Z3454⟩,⟨Z472,(R u96 Z1589 96),Z2464,Z3778⟩,⟨Z700,Z1818,(R u37 (R u21 Z2720 21) 37),Z3932⟩,⟨(R (R Z985 u81 81) u115 115),Z2046,(R u121 Z3138 121),Z4037⟩⟩,⟨⟨Z179,(R (R Z1336 u92 92) u122 122),(R Z2351 u48 48),Z3559⟩,⟨Z500,(R u96 Z1656 96),Z2483,Z3833⟩,⟨Z777,(R u101 Z1890 101),Z2799,Z3953⟩,⟨(R u21 Z1057 21),Z2117,(R Z3207 u122 122),Z4084⟩⟩,⟨⟨Z289,Z1510,Z2375,Z3653⟩,⟨(R u91 (R u75 Z548 75) 91),Z1727,Z2586,Z3876⟩,⟨(R u96 Z819 96),(R u101 Z1932 101),(R (R u56 Z2881 56) u64 64),Z3976⟩,⟨(R u85 Z1106 85),Z2181,(R u96 Z3294 96),(R Z4105 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4112,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1129,(R (R Z2196 u11 11) u59 59),(R u96 Z3303 96)⟩,⟨(R Z298 u69 69),(R u96 Z1527 96),Z2382,Z3663⟩,⟨(R u75 Z556 75),Z1735,(R Z2593 u122 122),Z3881⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1937 101),(R u57 Z2925 57),Z3983⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4132,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u56 Z1192 56),Z2266,Z3380⟩,⟨(R Z429 u11 11),Z1569,Z2416,Z3721⟩,⟨Z622,(R u51 Z1771 51),Z2687,Z3918⟩,⟨Z928,(R u101 Z1988 101),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z4022 u20 20)⟩⟩,⟨⟨⟨Z141,Z4160,Z141,Z141⟩,(R u121 (R u91 Z1277 91) 121),(R u101 Z2311 101),Z3495⟩,⟨Z479,(R u96 Z1635 96),Z2470,Z3786⟩,⟨Z724,(R Z1843 u44 44),Z2753,Z3939⟩,⟨Z1028,(R Z2061 u120 120),Z3178,Z4042⟩⟩,⟨⟨Z184,(R u91 (R u75 Z1384 75) 91),Z2361,Z3570⟩,⟨Z505,(R u37 (R u1 Z1672 1) 37),Z2488,Z3860⟩,⟨Z804,(R u101 Z1896 101),(R u56 (R u51 Z2812 51) 56),Z3960⟩,⟨(R u85 Z1068 85),(R (R Z2140 u44 44) u58 58),(R (R Z3233 u59 59) u64 64),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4116,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1140 21),Z2252,Z3317⟩,⟨Z334,Z1533,Z2399,Z3670⟩,⟨Z565,Z1752,(R (R u51 Z2618 51) u59 59),Z3885⟩,⟨Z883,Z1957,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3995⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4138 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 Z1219 96),Z2270,Z3410⟩,⟨(R u75 (R u65 Z443 65) 75),(R u96 Z1582 96),Z2425,Z3742⟩,⟨(R Z665 u69 69),(R u51 Z1782 51),(R (R Z2694 u115 115) u120 120),Z3923⟩,⟨Z936,(R u101 Z1998 101),(R u57 Z3111 57),(R Z4026 u20 20)⟩⟩,⟨⟨⟨Z156,Z4167,Z156,Z156⟩,Z1296,Z2335,Z3505⟩,⟨Z491,(R u96 Z1646 96),Z2474,Z3792⟩,⟨Z740,Z1866,(R u56 Z2767 56),Z3944⟩,⟨(R Z1039 u92 92),(R u57 Z2074 57),(R Z3183 u58 58),Z4048⟩⟩,⟨⟨Z191,(R u85 Z1475 85),Z2368,Z3613⟩,⟨Z511,(R u101 (R u65 Z1698 65) 101),Z2547,Z3864⟩,⟨(R u96 Z811 96),Z1905,(R u51 Z2823 51),Z3968⟩,⟨(R u21 Z1078 21),Z2161,(R Z3258 u123 123),Z4097⟩⟩⟩,⟨⟨⟨⟨Z35,Z4122,Z35,Z35⟩,(R u85 Z1157 85),Z2257,Z3325⟩,⟨Z374,(R u96 Z1540 96),(R Z2404 u48 48),Z3708⟩,⟨(R u75 Z592 75),Z1756,(R u51 Z2649 51),Z3901⟩,⟨(R Z906 u20 20),(R u37 Z1970 37),(R u121 Z2942 121),Z4005⟩⟩,⟨⟨⟨Z87,Z4143,Z87,Z87⟩,Z1235,Z2275,Z3437⟩,⟨Z466,(R u96 (R u91 Z1586 91) 96),Z2432,Z3763⟩,⟨Z681,(R Z1814 u115 115),(R u37 (R u21 Z2710 21) 37),Z3929⟩,⟨Z968,(R u56 Z2023 56),Z3129,(R Z4032 u20 20)⟩⟩,⟨⟨Z173,Z1305,Z2347,Z3524⟩,⟨Z497,(R u96 (R Z1653 u92 92) 96),Z2478,Z3828⟩,⟨(R u75 Z757 75),(R u37 Z1882 37),Z2796,Z3950⟩,⟨(R u21 Z1050 21),(R u121 Z2096 121),Z3200,Z4081⟩⟩,⟨⟨Z284,Z1496,Z2372,Z3641⟩,⟨(R u91 (R u75 Z544 75) 91),Z1723,(R Z2567 u58 58),Z3873⟩,⟨Z816,(R u37 Z1910 37),(R (R Z2855 u115 115) u120 120),(R Z3972 u48 48)⟩,⟨(R u21 Z1085 21),(R Z2168 u122 122),(R Z3263 u123 123),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4127,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1170 85),Z2262,Z3339⟩,⟨Z404,Z1544,Z2412,Z3715⟩,⟨Z609,Z1761,(R u51 Z2655 51),(R Z3909 u48 48)⟩,⟨Z923,Z1983,Z3052,Z4015⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4156,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u121 (R u91 Z1265 91) 121),(R u37 Z2284 37),Z3458⟩,⟨Z474,(R u91 Z1596 91),Z2465,Z3780⟩,⟨Z718,Z1819,(R u101 (R u85 Z2736 85) 101),Z3934⟩,⟨Z1016,Z2048,(R u121 Z3143 121),Z4038⟩⟩,⟨⟨Z180,(R (R Z1337 u92 92) u122 122),(R Z2353 u48 48),Z3560⟩,⟨Z501,(R u96 (R Z1657 u92 92) 96),Z2484,Z3835⟩,⟨Z778,(R u101 Z1891 101),(R Z2802 u120 120),Z3955⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2122,(R Z3209 u122 122),(R Z4085 u48 48)⟩⟩,⟨⟨Z293,Z1518,Z2376,Z3654⟩,⟨(R u91 (R u75 Z550 75) 91),Z1728,(R Z2588 u122 122),Z3877⟩,⟨(R u96 Z820 96),(R u101 Z1933 101),(R (R u56 Z2884 56) u64 64),Z3978⟩,⟨(R u85 Z1109 85),(R (R Z2191 u44 44) u59 59),Z3296,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4113,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1130 21),(R u75 Z2203 75),(R u96 Z3306 96)⟩,⟨Z309,(R u96 Z1529 96),Z2394,Z3665⟩,⟨(R u91 (R u75 Z557 75) 91),Z1737,(R u51 Z2610 51),Z3882⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1938 101),(R u57 Z2926 57),Z3989⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4133 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1203 u20 20) u32 32),Z2267,Z3399⟩,⟨(R u75 (R u65 Z434 65) 75),Z1573,Z2417,Z3722⟩,⟨Z630,(R u51 Z1773 51),Z2688,Z3919⟩,⟨Z929,(R u101 Z1995 101),(R (R Z3103 u92 92) u123 123),(R Z4023 u20 20)⟩⟩,⟨⟨⟨Z146,Z4161,Z146,Z146⟩,Z1288,(R u101 Z2320 101),Z3496⟩,⟨Z486,(R u96 Z1640 96),Z2471,Z3787⟩,⟨Z728,(R Z1844 u44 44),(R u56 Z2764 56),Z3940⟩,⟨Z1031,Z2064,(R (R Z3179 u58 58) u64 64),Z4044⟩⟩,⟨⟨Z186,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2362,Z3598⟩,⟨Z506,(R u37 (R u1 Z1677 1) 37),(R u57 (R u51 Z2490 51) 57),Z3861⟩,⟨(R u96 Z806 96),(R u101 Z1898 101),(R u56 (R u51 Z2813 51) 56),Z3961⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z2141 u44 44) u58 58),(R (R Z3234 u59 59) u64 64),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4118,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1142 21),Z2254,Z3318⟩,⟨(R Z348 u69 69),(R u96 Z1537 96),Z2400,Z3680⟩,⟨(R u28 Z579 28),Z1753,(R (R u51 Z2619 51) u59 59),Z3886⟩,⟨Z901,Z1958,(R u121 Z2939 121),Z3997⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4139 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u96 Z1222 96),Z2271,Z3432⟩,⟨Z459,(R u96 Z1583 96),Z2427,Z3746⟩,⟨(R Z666 u69 69),(R u51 Z1785 51),(R (R Z2696 u115 115) u120 120),Z3926⟩,⟨(R u51 Z955 51),(R u101 Z2000 101),(R u57 Z3112 57),(R Z4028 u20 20)⟩⟩,⟨⟨Z159,(R u28 Z1299 28),Z2336,Z3517⟩,⟨Z492,(R u96 Z1647 96),Z2475,Z3823⟩,⟨(R Z746 u11 11),Z1868,(R u56 Z2768 56),Z3947⟩,⟨(R Z1040 u92 92),(R u57 Z2076 57),(R (R Z3184 u58 58) u64 64),Z4049⟩⟩,⟨⟨Z261,(R u85 Z1478 85),Z2369,Z3620⟩,⟨(R u75 Z539 75),(R u101 (R u65 Z1703 65) 101),(R Z2562 u58 58),Z3865⟩,⟨Z812,(R u37 Z1906 37),(R u51 Z2824 51),Z3969⟩,⟨(R u21 Z1080 21),(R Z2164 u122 122),(R Z3259 u123 123),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4123,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1159 85),Z2259,Z3327⟩,⟨Z398,(R u96 Z1541 96),(R Z2406 u48 48),Z3710⟩,⟨(R u75 Z593 75),Z1758,(R u51 Z2650 51),Z3905⟩,⟨Z920,(R u37 Z1971 37),(R u121 Z2943 121),Z4006⟩⟩,⟨⟨⟨Z88,Z4145,Z88,Z88⟩,(R u57 Z1242 57),Z2276,Z3439⟩,⟨Z469,(R u96 Z1587 96),Z2434,Z3775⟩,⟨Z694,(R Z1815 u115 115),(R u37 (R u21 Z2716 21) 37),Z3930⟩,⟨(R u91 Z970 91),(R u56 Z2030 56),(R u121 Z3132 121),(R Z4033 u20 20)⟩⟩,⟨⟨Z175,(R Z1313 u58 58),Z2348,Z3525⟩,⟨Z498,(R u96 (R Z1654 u92 92) 96),Z2480,Z3829⟩,⟨(R u75 Z762 75),(R u37 (R Z1888 u5 5) 37),Z2797,Z3951⟩,⟨(R u21 Z1052 21),(R u121 Z2100 121),(R Z3205 u122 122),Z4082⟩⟩,⟨⟨Z287,Z1500,Z2373,Z3645⟩,⟨(R u91 (R u75 Z546 75) 91),Z1724,Z2579,Z3874⟩,⟨(R u96 Z817 96),(R u37 Z1911 37),(R u56 Z2862 56),Z3973⟩,⟨(R u85 Z1103 85),(R Z2169 u122 122),Z3291,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4128,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1171 85),Z2263,Z3341⟩,⟨Z405,Z1545,Z2413,Z3716⟩,⟨(R Z617 u92 92),Z1763,(R u56 Z2658 56),Z3910⟩,⟨Z924,(R u101 Z1985 101),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4157,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u121 Z1268 121),(R u37 Z2290 37),Z3467⟩,⟨Z475,(R u91 Z1597 91),Z2466,Z3782⟩,⟨Z720,Z1822,(R u101 (R u85 Z2742 85) 101),Z3935⟩,⟨Z1019,Z2052,(R u121 Z3144 121),Z4039⟩⟩,⟨⟨Z181,(R (R Z1338 u92 92) u122 122),Z2356,Z3563⟩,⟨Z502,(R u96 (R Z1658 u92 92) 96),Z2485,Z3854⟩,⟨Z779,(R u101 Z1892 101),(R Z2803 u120 120),Z3956⟩,⟨(R u85 Z1060 85),Z2124,(R Z3210 u122 122),(R Z4086 u48 48)⟩⟩,⟨⟨(R Z294 u69 69),Z1519,Z2377,Z3656⟩,⟨(R u75 Z551 75),Z1729,(R Z2589 u122 122),Z3878⟩,⟨(R u96 Z822 96),(R u101 Z1934 101),(R (R u56 Z2885 56) u64 64),Z3979⟩,⟨(R u85 Z1111 85),(R (R (R Z2193 u11 11) u44 44) u59 59),(R u96 Z3297 96),Z4108⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
