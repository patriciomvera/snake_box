import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2755182 : Store4 := (node (node (node (node (node (lf 57349) (lf 12953460905) (lf 9076798001593970114710) (lf 1144052860663316666)) (node (lf 2951623176328392572936) (lf 68723570860085) (lf 17114587343) (lf 3326247)) (node (lf 6510092321) (lf 125908377247941) (lf 66527500755045) (lf 3309935)) (node (lf 8560118009301034107016) (lf 14027448463) (lf 130857454665904) (lf 126458199326806))) (node (node (lf 9463472261) (lf 33538661720085) (lf 16846119067) (lf 9335178535360133824700)) (node (lf 7748434236364146507923) (lf 864795044787683500) (lf 1013431976714764448) (lf 3309885)) (node (lf 55528894275589) (lf 117661570228358) (lf 16712016101) (lf 139647641436176)) (node (lf 7315365933) (lf 14027432081) (lf 2023635) (lf 138555109113976))) (node (node (lf 10134560903) (lf 9002857885867424645268) (lf 123709890928845) (lf 3162371)) (node (lf 5838659603) (lf 17114325179) (lf 486445941139456036) (lf 3293515)) (node (lf 3154452519) (lf 745551) (lf 15906480301) (lf 123156577386536)) (node (lf 7449468967) (lf 1744981) (lf 16443547861) (lf 7449468967))) (node (node (lf 139273) (lf 1531963) (lf 12913288357382577635406) (lf 3277077)) (node (lf 155037179535378) (lf 7121298999747529801888) (lf 56631493189671) (lf 3342687)) (node (lf 57727112241189) (lf 15906513101) (lf 16040714415) (lf 117660629778496)) (node (lf 26941055115281) (lf 9003002018649834291348) (lf 1121531562716496056) (lf 26941055115281)))) (node (node (node (lf 1106053) (lf 1466419) (lf 136904298930389) (lf 68726792364093)) (node (lf 7674638247921714299016) (lf 68723570810925) (lf 53332689952801) (lf 3260715)) (node (lf 15100813457) (lf 125358017388676) (lf 66527500754985) (lf 3219847)) (node (lf 163831125229612) (lf 16040845519) (lf 1007667) (lf 125359358771296))) (node (node (lf 11074183301) (lf 32988905898004) (lf 68725987057755) (lf 69827243532351)) (node (lf 46732801122323) (lf 69823350956091) (lf 1859683) (lf 3309887)) (node (lf 99517413531813) (lf 7047012421) (lf 1117020816129425576) (lf 1736788)) (node (lf 12684992677) (lf 5839167571) (lf 2056371) (lf 12684992677))) (node (node (lf 11208417415) (lf 4161159206) (lf 1008927827197329612) (lf 3252619)) (node (lf 5838659603) (lf 35738356260897) (lf 130307766132901) (lf 3162451)) (node (lf 3154436103) (lf 1794255) (lf 1135037413527748780) (lf 138549740404776)) (node (lf 11879702695) (lf 50583239802900) (lf 16712130791) (lf 11879702695))) (node (node (lf 79174032212100) (lf 4228341811) (lf 123710025162959) (lf 3326235)) (node (lf 10805797007) (lf 869299194036617376) (lf 468430992672604198) (lf 3342691)) (node (lf 57727649128485) (lf 15906611405) (lf 1144045712428351662) (lf 136352327729216)) (node (lf 106114751783081) (lf 51682885648454) (lf 8389615707) (lf 106114751783081)))) (node (node (node (lf 1089541) (lf 483379) (lf 136354476007636) (lf 563017030879117372)) (node (lf 1543675923) (lf 11658900736126696718380) (lf 53332622835744) (lf 3211569)) (node (lf 29140078370853) (lf 6912925767) (lf 7047258153) (lf 105562780467216)) (node (lf 12483674284) (lf 6510223437) (lf 67076786634802) (lf 139653010145376))) (node (node (lf 1105927) (lf 103916265447573) (lf 68725987057741) (lf 69827176415294)) (node (lf 46732801122309) (lf 8523341883) (lf 15436906723) (lf 3162439)) (node (lf 125905424130181) (lf 5436383241) (lf 59930162339885) (lf 1884262)) (node (lf 15906218125) (lf 5839151123) (lf 9224480056518695862450) (lf 15906218125))) (node (node (lf 1122313) (lf 106115288703145) (lf 69825498701915) (lf 3350935)) (node (lf 2214780949) (lf 35738289143840) (lf 8707908163813707907236) (lf 3178845)) (node (lf 96218610196615) (lf 6241787981) (lf 69826438094895) (lf 117659824472116)) (node (lf 16040452263) (lf 121510599237781) (lf 16577781975) (lf 16040452263))) (node (node (lf 112161729912964) (lf 16845873339) (lf 15101321423) (lf 3195173)) (node (lf 855771900466610318) (lf 6778626117) (lf 131407143297191) (lf 3260781)) (node (lf 468400752277356552) (lf 6376005711) (lf 16040927409) (lf 123159530176596)) (node (lf 11879702673) (lf 119311441748167) (lf 8255135803) (lf 11879702673)))) (node (node (node (lf 2483200005) (lf 12550824083) (lf 6241869851) (lf 1139548161054703836)) (node (lf 5570224147) (lf 106115557138605) (lf 123709890961569) (lf 3326257)) (node (lf 55528088969221) (lf 12027736550504854511622) (lf 128108608659625) (lf 125353990062096)) (node (lf 7315267629) (lf 12396644407632502292496) (lf 2007251) (lf 139653278580836))) (node (node (lf 1543626759) (lf 9002857885867424759972) (lf 12839492372788973043788) (lf 1148555360443547838)) (node (lf 98966046916740) (lf 140200686117051) (lf 55531981545509) (lf 3162443)) (node (lf 1026919682631073957) (lf 57179973926920) (lf 15906676941) (lf 98967321215016)) (node (lf 4228259887) (lf 14698586323) (lf 16712114357) (lf 4228259887))) (node (node (lf 1140924421) (lf 105565532881064) (lf 69825364451415) (lf 3211535)) (node (lf 2147663892) (lf 106115691389105) (lf 1892455) (lf 3211615)) (node (lf 126455515504774) (lf 7315628109) (lf 16040911055) (lf 136351522422836)) (node (lf 1450033) (lf 8117540287063797563540) (lf 1121531563521933528) (lf 1450033))) (node (node (lf 13892722831) (lf 16845856923) (lf 17114587355) (lf 3162407)) (node (lf 999903581216882830) (lf 6778560517) (lf 9076843046387410583718) (lf 3211631)) (node (lf 6789194545579406164104) (lf 7449862223) (lf 130857723298000) (lf 138552693194836)) (node (lf 106114751766673) (lf 8191327264458147414166) (lf 16980598971) (lf 106114751766673))))) (node (node (node (node (lf 155653) (lf 11879653521) (lf 123709622509781) (lf 2072701)) (node (lf 2951695233922430500872) (lf 35738221977645) (lf 1843297) (lf 3162411)) (node (lf 53330676293649) (lf 125908377182341) (lf 7047274597) (lf 3342703)) (node (lf 385069) (lf 14966972615) (lf 129757943038128) (lf 136353804124246))) (node (node (lf 11074084997) (lf 32988906012708) (lf 9224371956933029675162) (lf 1139544861982818492)) (node (lf 1220629) (lf 1135012671898730668) (lf 1013431976714698912) (lf 3326269)) (node (lf 10773132750418941878276) (lf 126457663250566) (lf 15638241449) (lf 1376296)) (node (lf 11879686309) (lf 15101206673) (lf 2023603) (lf 139654620758136))) (node (node (lf 11208302727) (lf 4228276247) (lf 139103322218709) (lf 3187075)) (node (lf 188423) (lf 17114325167) (lf 468429893160960036) (lf 3342667)) (node (lf 56628003282983) (lf 181425459019852) (lf 139104127590605) (lf 125355600674856)) (node (lf 4228243471) (lf 51132995624981) (lf 16443547829) (lf 4228243471))) (node (node (lf 335881) (lf 4228358203) (lf 123710025195735) (lf 3293461)) (node (lf 14698373275) (lf 869299194305118384) (lf 61029808136231) (lf 3162467)) (node (lf 26940786663433) (lf 14832738501) (lf 140203773452495) (lf 123158187999296)) (node (lf 35737416572945) (lf 1761367) (lf 1121530463204868280) (lf 35737416572945)))) (node (node (node (lf 1204357) (lf 434227) (lf 123159866687700) (lf 68727664902236)) (node (lf 7674638256168252850316) (lf 11658630518499585720364) (lf 53332555735073) (lf 3309867)) (node (lf 15101075617) (lf 1630279) (lf 7047274537) (lf 3309947)) (node (lf 1433773) (lf 1712209) (lf 811091) (lf 126458870415456))) (node (node (lf 13221666949) (lf 101716973740197) (lf 68725718605909) (lf 69826438225983)) (node (lf 3556941829) (lf 4362592303) (lf 6913040483) (lf 3350935)) (node (lf 125905692598437) (lf 4765294601) (lf 1941613) (lf 1753174)) (node (lf 15906218149) (lf 6107603027) (lf 1859795) (lf 15906218149))) (node (node (lf 13355901063) (lf 4161159190) (lf 1135030266232520908) (lf 3260675)) (node (lf 5838659591) (lf 35738356162593) (lf 128108474179749) (lf 3227987)) (node (lf 6912598055) (lf 14631420108) (lf 1957999) (lf 139649252048936)) (node (lf 12819243183) (lf 46734747664404) (lf 16712130775) (lf 12819243183))) (node (node (lf 1207006484530069517) (lf 4501284810151336230938) (lf 140202833862871) (lf 3211553)) (node (lf 12819112091) (lf 869298094524989600) (lf 495453140528185382) (lf 3178861)) (node (lf 468400752277372964) (lf 15906480269) (lf 16040960233) (lf 138551351017536)) (node (lf 11879702697) (lf 51682885648406) (lf 8389615675) (lf 11879702697)))) (node (node (node (lf 1409359877) (lf 417811) (lf 6376104027) (lf 68726725247036)) (node (lf 3422724115) (lf 106115557187765) (lf 53332488618016) (lf 3244337)) (node (lf 55528357437477) (lf 5839052807) (lf 8121032745) (lf 116557896908816)) (node (lf 1417261) (lf 5436448785) (lf 2023669) (lf 126459138850916))) (node (node (lf 1543577607) (lf 101716973625493) (lf 68725718556749) (lf 69826371108926)) (node (lf 10182981059645083369476) (lf 8523341871) (lf 1876069) (lf 3211591)) (node (lf 125906229502117) (lf 57179973926980) (lf 1639370194458083372) (lf 2031736)) (node (lf 8707709976289488437388) (lf 6107586579) (lf 16980582645) (lf 8707709976289488437388))) (node (node (lf 2751537159) (lf 136902151184565) (lf 53332690001999) (lf 3178765)) (node (lf 1543675913) (lf 35738289045536) (lf 9003056068993060733092) (lf 3277149)) (node (lf 127005338443943) (lf 7315529805) (lf 1648378493358686254) (lf 123157382692916)) (node (lf 16040583343) (lf 119311307415701) (lf 1144050661371723990) (lf 16040583343))) (node (node (lf 1216014783430647814) (lf 12819325107) (lf 17114603743) (lf 3227941)) (node (lf 999903581619568790) (lf 5167947781) (lf 9076870068535266394310) (lf 3309933)) (node (lf 101716168335525) (lf 7449747535) (lf 16040730801) (lf 125358553464916)) (node (lf 106114751766697) (lf 122610110881991) (lf 13946306041455445753914) (lf 106114751766697)))) (node (node (node (lf 4630683653) (lf 102266662445202) (lf 6376087635) (lf 1139548161054703804)) (node (lf 10134659219) (lf 139101174472885) (lf 123709890896033) (lf 3178813)) (node (lf 29140078338053) (lf 127008023109831) (lf 16712016103) (lf 126453501706256)) (node (lf 4094009381) (lf 15101206735) (lf 2007219) (lf 136354877866086))) (node (node (lf 2617434119) (lf 9002857885867424759956) (lf 123709890978005) (lf 1148555359906676926)) (node (lf 116560313360530) (lf 12953575599) (lf 57731139018789) (lf 3195211)) (node (lf 1026915284316102788) (lf 57179973910536) (lf 15906676909) (lf 105564391079976)) (node (lf 7449485359) (lf 14295916691) (lf 16980549861) (lf 7449485359))) (node (node (lf 2751537157) (lf 136352328261812) (lf 69825364418639) (lf 3178773)) (node (lf 1476558856) (lf 106115557171377) (lf 57731273482279) (lf 3244383)) (node (lf 1384489) (lf 6241755149) (lf 16040911023) (lf 138550545711156)) (node (lf 35737416622121) (lf 9003002018649834406036) (lf 1121531563521933496) (lf 35737416622121))) (node (node (lf 13892968591) (lf 1548349) (lf 140202699579599) (lf 3211559)) (node (lf 1318945) (lf 55531042086981) (lf 9076870068535266164902) (lf 3244399)) (node (lf 8560118009301034123428) (lf 14027448519) (lf 130857723297968) (lf 139652204838996)) (node (lf 12953460909) (lf 9076798002144061571222) (lf 17114816731) (lf 12953460909))))) (node (node (node (node (lf 155655) (lf 12953460881) (lf 136903762043093) (lf 68727732019293)) (node (lf 88520417992845) (lf 68723839311925) (lf 53332690051153) (lf 3195179)) (node (lf 1297089473536073744) (lf 125358554316997) (lf 57731273498665) (lf 3252619)) (node (lf 483373) (lf 16040714439) (lf 1007715) (lf 138552827412566))) (node (node (lf 13221568645) (lf 32988906012692) (lf 1810525) (lf 2089087)) (node (lf 3556941843) (lf 1564735) (lf 1013431976446263456) (lf 3211583)) (node (lf 10773348923201055662084) (lf 126458200121478) (lf 136904835899561) (lf 1474612)) (node (lf 12685025453) (lf 1008921229322190992) (lf 2056419) (lf 139654889193596))) (node (node (lf 13355786375) (lf 3422871575) (lf 139103322218701) (lf 3195139)) (node (lf 5838659591) (lf 1581121) (lf 486445941139210276) (lf 3178833)) (node (lf 2751782919) (lf 1695949) (lf 139104127590573) (lf 126455112319016)) (node (lf 7449600047) (lf 51132995510293) (lf 16443416757) (lf 7449600047))) (node (node (lf 92918464454791) (lf 4094124083) (lf 140202833862875) (lf 3195163)) (node (lf 119859250946194) (lf 869299194305118368) (lf 495453140528414790) (lf 3195235)) (node (lf 57727649128487) (lf 15906480325) (lf 140203773452463) (lf 125357211287616)) (node (lf 11215841098488869093392) (lf 52232641470535) (lf 2056315) (lf 11215841098488869093392)))) (node (node (node (lf 1204359) (lf 3959857203) (lf 136354006221012) (lf 68727664902204)) (node (lf 7674638256168252850312) (lf 11658900736126696767532) (lf 53332622934096) (lf 3326251)) (node (lf 123708011454609) (lf 5839118407) (lf 8121032805) (lf 3342715)) (node (lf 1532077) (lf 6510223439) (lf 811059) (lf 136354475212896))) (node (node (lf 13221798021) (lf 101716973740181) (lf 53332555767885) (lf 69827176546398)) (node (lf 5704425477) (lf 8523358271) (lf 194620404039779) (lf 3227973)) (node (lf 99517145063557) (lf 5436399625) (lf 68726792429645) (lf 1835104)) (node (lf 12684992653) (lf 5704933395) (lf 1859763) (lf 12684992653))) (node (node (lf 13356032135) (lf 3355754518) (lf 1826911) (lf 3293443)) (node (lf 14429642899) (lf 35738221944865) (lf 9003074085041039229124) (lf 3277139)) (node (lf 6912532487) (lf 1679437) (lf 69826438291535) (lf 105565196386356)) (node (lf 12819226791) (lf 50583239688212) (lf 17114783975) (lf 12819226791))) (node (node (lf 1207006484530044932) (lf 12819341499) (lf 15101321431) (lf 3293473)) (node (lf 12819112087) (lf 1613893) (lf 128108608413863) (lf 3195245)) (node (lf 468396903785332744) (lf 1695823) (lf 16040960209) (lf 139650862661696)) (node (lf 106114751783057) (lf 47834259308566) (lf 8523833435) (lf 106114751783057)))) (node (node (node (lf 2483101701) (lf 12550840499) (lf 6241869907) (lf 139105067049149)) (node (lf 5570207763) (lf 139101174472891) (lf 123710025212121) (lf 3260721)) (node (lf 29139809902597) (lf 6912794631) (lf 15638257893) (lf 117657408552976)) (node (lf 3288703013) (lf 53331750395921) (lf 2056437) (lf 136354743648356))) (node (node (lf 2617319431) (lf 103915996881045) (lf 12839366271999406669900) (lf 1148555360443678942)) (node (lf 117110136283283) (lf 11732696719620923932718) (lf 59930162520133) (lf 3293511)) (node (lf 125906229436549) (lf 43985163288584) (lf 1639378441399271468) (lf 2064508)) (node (lf 1433647) (lf 12470404365078758055954) (lf 16712114405) (lf 1433647))) (node (node (lf 73735) (lf 136901614280873) (lf 69825498701911) (lf 3195149)) (node (lf 2214780937) (lf 35738154827808) (lf 9003074083391570215076) (lf 3293533)) (node (lf 127004935774343) (lf 6241755205) (lf 1648386740299874350) (lf 125356405981236)) (node (lf 16040452239) (lf 121510330671253) (lf 2039929) (lf 16040452239))) (node (node (lf 9731956871) (lf 12819325083) (lf 140202699612375) (lf 3309861)) (node (lf 999903581619568782) (lf 6778691653) (lf 9076870068535266394278) (lf 3342701)) (node (lf 101716705222823) (lf 6375989319) (lf 15906709713) (lf 126458065109076)) (node (lf 97318390276241) (lf 119311441649815) (lf 17114833147) (lf 97318390276241)))) (node (node (node (lf 4630814725) (lf 1482805) (lf 8255168603) (lf 1139548161054572732)) (node (lf 12013707411) (lf 139101174472877) (lf 123709622460577) (lf 3244349)) (node (lf 55528894341157) (lf 118211393151111) (lf 15638257833) (lf 136349106503696)) (node (lf 3020201997) (lf 14027448465) (lf 2056439) (lf 138553901154406))) (node (node (lf 4764917767) (lf 9002839869819446395028) (lf 139103322218715) (lf 1148553160883421374)) (node (lf 1237015) (lf 140200686117039) (lf 59930162274341) (lf 3244363)) (node (lf 1026919682631049348) (lf 647245) (lf 16980484301) (lf 116559507521576)) (node (lf 4228243495) (lf 14698602707) (lf 16980549845) (lf 4228243495))) (node (node (lf 73733) (lf 136351858458792) (lf 12913153249393756520526) (lf 3195157)) (node (lf 2147663880) (lf 106115557171361) (lf 57731273252903) (lf 3293535)) (node (lf 26940786663461) (lf 14027432133) (lf 17114718415) (lf 139650057355316)) (node (lf 26941189333009) (lf 9002984002601856041108) (lf 1121531563521802424) (lf 26941189333009))) (node (node (lf 44533509398537) (lf 35738222026805) (lf 14967038159) (lf 3227943)) (node (lf 4362346513) (lf 55531042021381) (lf 9076870067985174806694) (lf 3260783)) (node (lf 8560081976655523119240) (lf 14966989007) (lf 1071986469257216176) (lf 123159664394326)) (node (lf 11879686289) (lf 9076770979996205891734) (lf 17114816699) (lf 11879686289))))) (node (node (node (node (lf 141838207991812) (lf 7084346957107568115856) (lf 136904298930391) (lf 68727731888189)) (node (lf 114909770817673) (lf 68723839311917) (lf 53332690051105) (lf 3244331)) (node (lf 12953329809) (lf 116561924366468) (lf 8121032807) (lf 3187075)) (node (lf 483375) (lf 13893165199) (lf 1007699) (lf 139652339056726))) (node (node (lf 13221601413) (lf 29140413874196) (lf 53332555817045) (lf 69827243663423)) (node (lf 5704425491) (lf 4362592315) (lf 1013430876934635680) (lf 3277119)) (node (lf 10773348927599370608644) (lf 5436399685) (lf 16712016041) (lf 1572928)) (node (lf 15906250925) (lf 1728595) (lf 2056403) (lf 15906250925))) (node (node (lf 13355835527) (lf 4228177943) (lf 139103053717709) (lf 3227907)) (node (lf 712727) (lf 35738356260913) (lf 130307766132933) (lf 3293521)) (node (lf 6912548903) (lf 1794253) (lf 130307497500845) (lf 136350717116456)) (node (lf 4058562945784431820814) (lf 50583239802948) (lf 17114800375) (lf 4058562945784431820814))) (node (node (lf 92918464454789) (lf 8254890043) (lf 15101321435) (lf 3244315)) (node (lf 10805797015) (lf 869299194305052832) (lf 495453140528414758) (lf 3228003)) (node (lf 26940786647049) (lf 13758931085) (lf 131407143362735) (lf 126456722931776)) (node (lf 11215908654132681342992) (lf 52232641372183) (lf 8523849851) (lf 11215908654132681342992)))) (node (node (node (lf 9798992004) (lf 3557187603) (lf 136354476007638) (lf 68727664771132)) (node (lf 7674638256168252833928) (lf 11658900734477227950124) (lf 53332622934048) (lf 3178801)) (node (lf 1351717) (lf 6912860231) (lf 66527500738601) (lf 1179664)) (node (lf 1532079) (lf 53331750412305) (lf 679987) (lf 138553498501216))) (node (node (lf 7231862348606289805445) (lf 103916265447589) (lf 68725987057749) (lf 69827176546366)) (node (lf 5704687637) (lf 69823350956079) (lf 15504023779) (lf 3293509)) (node (lf 125906229469349) (lf 7047012361) (lf 68726792429613) (lf 1867876)) (node (lf 15906349229) (lf 6107619411) (lf 1728691) (lf 15906349229))) (node (node (lf 7305658333200028598407) (lf 4161060886) (lf 53332690034775) (lf 3326211)) (node (lf 14429642887) (lf 35738289143856) (lf 9003074085041039229092) (lf 3342675)) (node (lf 10847144907794660253702) (lf 5436448837) (lf 69826438291503) (lf 116560312827956)) (node (lf 11745419407) (lf 121510599237829) (lf 17114783959) (lf 11745419407))) (node (node (lf 95117487743109) (lf 12685107355) (lf 140202833862863) (lf 3178789)) (node (lf 14966595727) (lf 5704884293) (lf 127008828350631) (lf 3244397)) (node (lf 468400752277372936) (lf 5436465223) (lf 16040960177) (lf 117661971955796)) (node (lf 12953460911) (lf 51682885550102) (lf 8523833403) (lf 12953460911)))) (node (node (node (lf 4630585349) (lf 12148170899) (lf 8255152219) (lf 139104127525053)) (node (lf 1812127763) (lf 139100906021045) (lf 123709890961617) (lf 3309873)) (node (lf 55528894308389) (lf 56630687883271) (lf 136904835916005) (lf 123154966773776)) (node (lf 4094042157) (lf 6510223377) (lf 2007267) (lf 138553766936676))) (node (node (lf 4764803079) (lf 6936804533563976614036) (lf 12839492374438441861196) (lf 1148555360443678910)) (node (lf 117110136283269) (lf 12953575611) (lf 59930162520101) (lf 3342663)) (node (lf 810742502202318980) (lf 57179302821896) (lf 16980484325) (lf 2080894)) (node (lf 3288719399) (lf 14430150867) (lf 16712114389) (lf 3288719399))) (node (node (lf 2751537159) (lf 136902151184553) (lf 69825498701903) (lf 3260685)) (node (lf 2214764553) (lf 106115691421881) (lf 9003074085041038983332) (lf 3342685)) (node (lf 95668787273862) (lf 7315497029) (lf 17114718439) (lf 126455917625396)) (node (lf 8781505959783715618958) (lf 9003002018649834406084) (lf 136905775325369) (lf 8781505959783715618958))) (node (node (lf 11745239183) (lf 12550824091) (lf 14967070935) (lf 3326245)) (node (lf 999903581619536014) (lf 5704818693) (lf 8781695141208057757862) (lf 3162479)) (node (lf 101716168335497) (lf 7449731143) (lf 15906513073) (lf 136353669906516)) (node (lf 11879686313) (lf 9076798002144061571270) (lf 16980599003) (lf 11879686313)))) (node (node (node (lf 2508919334607006007301) (lf 29140480991253) (lf 14967087323) (lf 1139548160517701820)) (node (lf 12013756563) (lf 139100905971885) (lf 1013431976714764496) (lf 3277117)) (node (lf 55528357404677) (lf 127008023044231) (lf 136904835915945) (lf 138548129792016)) (node (lf 7315234853) (lf 15101206733) (lf 2023651) (lf 139653412798566))) (node (node (lf 4765048839) (lf 9002857884217955877012) (lf 139103053766869) (lf 9408965512754617893054)) (node (lf 188435) (lf 17114341567) (lf 486445941139456068) (lf 3260747)) (node (lf 1368103) (lf 745549) (lf 16980484269) (lf 117659019165736)) (node (lf 3154436111) (lf 14430134419) (lf 16980549813) (lf 3154436111))) (node (node (lf 2751602697) (lf 136352328261800) (lf 12913288357932669026382) (lf 3227925)) (node (lf 2147647496) (lf 106115557105825) (lf 61029808365639) (lf 3318163)) (node (lf 22542605918217) (lf 14832771277) (lf 17114718383) (lf 116561118134336)) (node (lf 35737416605737) (lf 9003002017000365523092) (lf 9187586568371679461560) (lf 35737416605737))) (node (node (lf 44533509529617) (lf 68723839311931) (lf 17114587351) (lf 3309863)) (node (lf 6509830161) (lf 11953940565911115702276) (lf 1908841) (lf 3285391)) (node (lf 8560118009301034123400) (lf 16040730831) (lf 130857723101360) (lf 125358687682646)) (node (lf 106114751733905) (lf 9076798002144061472918) (lf 16846119099) (lf 106114751733905))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3623d3c31107d1 0x166c12047a9815e 0x179c3184237846e 0x1eb61d483ea8f57) (w 0x1ebe3058587078d 0xae615c82bd0321 0x187a3d8c5870c61 0x89230fc6230b2a)) (q (w 0x1ece1058623815e 0x135a3dac31107dd 0x922268c4d10b2e 0x4940c482b30282) (w 0x190c324866f0d0e 0x135e00386410c8e 0x18d23dbc0c701b1 0xc223dcc5a10b4e))) (q (q (w 0xf5c1ed85370056 0xee42de85f70c32 0x1ef603080dc8f77 0xfaa3dfc5890495) (w 0x16641ec47c18b1e 0x169c1ed43d987c2 0x92a1f0c5bd0c32 0x17d430c47c38416)) (q (w 0xea41e447c58b7a 0x1f262e783fa8f8f 0xfe61fc85a107fd 0xffe3ad85370ea9) (w 0x1f2e3bc85370ee5 0x1daa3e6c59d0c31 0x6423e7c78f0216 0x139215bc2b70576)))) (q (q (q (w 0x17d430e47d18956 0x1e3408587688fa7 0x1f5e1d483e88fab 0x17823ecc55f03ad) (w 0x1f122f0c5e30b26 0x1dac3b687650a6e 0x1c2435d45e38ebe 0x1b4c37f86f08fb7)) (q (w 0x1f762df87d28de3 0x6423efc5b70bb1 0x162c26147e18586 0x1f962d985dc8fc7) (w 0x186a3f3c5870c59 0xab431847e98bea 0x1fb628087888fd7 0x642332c7090cc9))) (q (q (w 0x6fc12441f383e6 0x80417541bf8386 0x1fbe10582268387 0x186a3f8c5370c3d) (w 0x15ea2cdc59b0b52 0x16f43a747f38402 0x1b7c36047f58b7e 0x1fde0c483430d16)) (q (w 0xa5414e855f0321 0x1fee2e585dc8ff3 0x1ff605a82170475 0x18723ffc20105c5) (w 0x1872400c5bf0536 0x1a32401c42504f6 0xb8a346c1890ca2 0x201614d81290572))))) (q (q (q (q (w 0x642403c58d0985 0x68c0c848098bf2 0x203629e861e9017 0x176a407c5c70bb5) (w 0x14ac30f481184aa 0x20561d483ca9027 0x108a40bc5ed0c61 0x111424f48198bee)) (q (w 0x20762c783ca9037 0x1772345c68b0311 0x804174481f8b8e 0x208e2ce861c9043) (w 0x94c0ab818f0435 0x45c114482584ae 0x20a61058224904f 0xb4a415c5e70c1d))) (q (q (w 0xab4124482d855a 0x20c6142882a905f 0x183a419c5ff0b61 0x163c11248358b12) (w 0x20e61528248906f 0x1be241dc45507d1 0x154c41ec3430fb6 0x21062c487ea907f)) (q (w 0x40c2484843905e 0x211e2fa8634908b 0x191a424c1c90b01 0x1c343884b8e0a) (w 0xa5c14f8190909b 0x1c42586bc909f 0x82c111484b8686 0x214e2c284c090a3)))) (q (q (q (w 0x133a42ac2f5078d 0x82c12448578a86 0x193e328864e90b3 0x182a328c0a30799) (w 0x162c25f485b8a56 0x216a42fc3c710bb 0xbb426648618bce 0x8ac12c4863878e)) (q (w 0x219e08b816a90cb 0x16c2434c2ad10b1 0x14ac2bd486b8bee 0x179c437c60b10db) (w 0x21ce2c4824890e3 0x183a43ac42f1055 0x14ac3f94877850a 0x21e623f86348fe7))) (q (q (w 0x1d3443dc101091d 0x10bc2ed825504ae 0x1f5c3a8487d889a 0x16e423f844d0616) (w 0x55c27685c910fa 0x1d923a8c04d039a 0xa9442c47d785ea 0xf242c7824890fb)) (q (w 0x1d4405782a5085e 0x2bc1e44751827e 0x17641f9840a90ff 0x17243a886370b2a) (w 0xf0427884ed0906 0xdec2a0834a8ea3 0x5d4440c5810af6 0x55c442c1911107)))))) (q (q (q (q (q (w 0x17ec2fe81cd0bb6 0x1d4431a863d0b2a 0x13c4276804d0b92 0x16040d385788ea3) (w 0x22261f98634910f 0x222e2ed85e10b2a 0x18dc1f985950bb1 0x10142ec488d8c7a)) (q (w 0x220c2ed488f8b6e 0x55c2ca85fb0322 0xe0c1904883809a 0x220c449c6351123) (w 0xf8c02681cd0582 0x22560ba81569107 0x224431e48978392 0xf8c02688831123))) (q (q (w 0x220e27884ed0b92 0x176c44585b70edd 0x18d423f876e9133 0x221244dc5950b6e) (w 0x18d40ab85fb0bfa 0x13444683f3039a 0x22762fe8190910b 0x160444386350392)) (q (w 0x2214190837b0706 0x220c44c889b0bb2 0x13b402685c90ea2 0x22542c0475189e2) (w 0x31c1f748499092 0x1602442c4551107 0x2266190889586f6 0x226e02681570392)))) (q (q (q (w 0x226244fc4ed09e2 0x13c4026889f02ea 0x824417489f89da 0x227c44787289143) (w 0x88a44fc4ed0b92 0x16dc39448a384f6 0x229e05e80dc914b 0x176a454c51102d9)) (q (w 0x227c27685c9114a 0x764080882c913f 0x182c3f9886d0e9a 0x13b42dc875d0bce) (w 0x124a3f9c42f09e2 0x179c305486d8716 0x5d4438875c914b 0x17243f985db04aa))) (q (q (w 0x1fce21784f109da 0x204242dc85b099d 0x13c443848118b72 0xf22438c4ed085e) (w 0xa143d948ab8b0e 0x21c4457c76d115b 0x176c0ba82570fe6 0x89a438c4ed0b92)) (q (w 0x2bc1e6820b097a 0x191c00348b1885e 0x22c439746478c92 0x19262f3842f0c16) (w 0x6ac17580870301 0xd842a483a5035e 0x120c2c0857b06f6 0x13c412b82010c06))))) (q (q (q (q (w 0x22bc43885b509da 0x1fcc43885b50c92 0x1e642da885a810f 0xf22324c10f022e) (w 0x13323f9c0af0b1e 0x192411348718b6a 0x1d2c45580af0fe6 0x21c21784ef09da)) (q (w 0x192644f80af0ea2 0x21ba3f9c2f50799 0x13b402681570392 0x192421785e709e2) (w 0x192644f8751010e 0x21be0e681c905cd 0x22ae057842f0fe5 0x3c30084210141))) (q (q (w 0x8ac11981350b62 0x108407c40a1831e 0x2c41285b10c02 0x7340508259026e) (w 0x55c0c5818f039e 0x8ce2da85db0c06 0x15ec2c083610a91 0x144419b44218392)) (q (w 0x55c0c584208c03 0x18c30044218c06 0x14ac11984ce8c03 0x1eba119c5e70c16) (w 0x133c269852b05da 0x1d740ab80a11163 0xfd421786030466 0x176420583f107e6)))) (q (q (q (w 0xf0427784830b92 0x227c04386490842 0x13427684f10ea2 0x13b402684210b6a) (w 0x1d4444f808709e2 0x8ce17a83368143 0x1ce43aa80630a22 0x2842ed85b90b6a)) (q (w 0x21c27685c90616 0x21e3248751113e 0xc1a050c05f01b9 0x2f4127442186ba) (w 0x1d461de88328c93 0x1c0a419c30b0c01 0x1c24322489f8d1a 0x22ce2a980070df2))) (q (q (w 0x1c8a45ac3570c15 0x18c0b748b780c6 0x22ee0a981909173 0x1fba45ec0af0799) (w 0x21340c448bf815e 0x23062f2860a909b 0x2bc461c5890449 0x62243bc877050a)) (q (w 0x163412446878d0e 0xf242c3860a918b 0x23262c4860a918f 0xcda465c585097d) (w 0x1af41a148cd80c6 0x233e14981908d7b 0x183a468c6010e75 0x23561e388d38b0e))))))) (q (q (q (q (q (q (w 0x176245ec2f51179 0x22262d985f51112 0x13b42e487370e6a 0x14dc26748d789e2) (w 0x8bc0d4813691b3 0xb418383630c3e 0x5cc43248db90e2 0x23762a188da90cb)) (q (w 0x4e246fc35f0af1 0x237c30f822f0352 0x17dc1a588dd0a7a 0xf0416288650b62) (w 0x23762d985db02e6 0x94c09c818b02ad 0x236c393813982e6 0x234246dc1730782))) (q (q (w 0x5cc09c87650fae 0x4dc00588248273 0x17dc2d8822b10ca 0x6ac09c85430696) (w 0x13418588dd11b6 0xfc42d985db02e6 0x13c427685c90bb2 0x4e62d9831b09de)) (q (w 0x8ea115c81d044d 0x2bc11348258352 0x3cc042802e90cb 0x9cc00780bb01f2) (w 0x17dc07185b10432 0x14dc182834b0322 0x15ec1b083a50a7e 0xfc40ba81771092)))) (q (q (q (w 0x17642ed83f307ea 0x16cc1e0804d0906 0x13bc18d81530272 0xbe2e484ed09e2) (w 0x2162d982570bb5 0x17242768811005d 0x2ee0578724805f 0x124204fc09f0435)) (q (w 0x82411f40f38202 0x5de2a284ce8273 0x27e129809f01f1 0x176a10cc3f10bb1) (w 0xc162d982738b92 0x7340e7818f013d 0x1c9a04fc04d02ae 0x40439341cf9142))) (q (q (w 0x16c404f81ce874b 0x15ec29e834b0bee 0x4fc2e483f307ea 0x7242d9831b09e2) (w 0xbc182804d02ae 0x13b4277808711ae 0x27e2c48630805f 0xbc2ec41cf905e)) (q (w 0x8642d984ed0b92 0xbe27685c90b66 0x8663218641000d 0xbe043802f0e69) (w 0xea4182c0c707d9 0x17ec23c863e8c83 0x2126226848e8c87 0x1cd2468c0c301b9))))) (q (q (q (q (w 0x41c17048d7810e 0x236e2fa863685c3 0x235c2d9840b0bb1 0xf0401784ed0b92) (w 0xea41f6402f8906 0x1d7c202889a91af 0xd2c450886a9137 0xfc43bd857b0a7a)) (q (w 0x4fc44a8321111e 0xbc27784f1009a 0x13b42e485b30bb2 0x7240a988db1136) (w 0x176401784f1039a 0xfc62d984ed0b92 0x7142a982a9113d 0x1dea277c62d0c62))) (q (q (w 0x22243af874f10d2 0x9540ba8899111e 0xbc278804d027e 0x16cc27685c90bb6) (w 0xfc602683f102ae 0x2262444c20b0499 0x22562d985d9080a 0x1f2c44dc1171151)) (q (w 0x1cf43a780630af6 0x2141298897112a 0x4fc2e485db07e2 0xbc27884ed009a) (w 0x55a042c5b30c06 0x163c12643f1809a 0x31c185889587da 0x22a618184d29143)))) (q (q (q (w 0x123a46ec06301b9 0x21c3bc48df88aa 0x238e05580de91c3 0xbe042802f11c1) (w 0x225241ac8350449 0xe5c24848e1818e 0x21161cb884491cb 0x1cba473c06301bd)) (q (w 0x18c44d4827904e 0x1cfc22a874a91d3 0x23b6160863e91d7 0x21c3c2813f11c1) (w 0x216042830b0636 0xbc042888f0641 0xbe2e4804d09da 0xfea042c42f0c1d))) (q (q (w 0x9dc2d84087876e 0x78c16a427784f2 0xd0c3ed86d884f3 0x23b2230c4610fb7) (w 0xa6446748ed8bfa 0x23be2958612919f 0x55c0e6888d1121 0x3ec251488d809a)) (q (w 0x220444e4891884a 0x11cc31a48f18bf6 0x225c446815311e2 0x13427885c909da) (w 0x23cc441877c91e7 0xc2c4788635089a 0x22340a9804d112e 0x172427684f1005e)))))) (q (q (q (q (q (w 0x11fc478863491e7 0x225c446815311e6 0x13c4276804d0b92 0x222c2ca8892911b) (w 0x1342e4888d0bb6 0x1dea445c4f109da 0x95c457488d8c82 0x1dec17a86010e96)) (q (w 0x16d42db87a50f32 0x17242f085d90b66 0x22343c348938616 0xc2c44984070812) (w 0x7242038898911b 0x20442dc81570bb2 0x1343c8888d0eba 0x13b4278802f1116))) (q (q (w 0x43c11444ed8b92 0x222e1db83dc89e3 0x2236113858d0981 0x224e2c083610af5) (w 0x177e2db84050bbd 0x22661f6858b09c9 0xba417281ed119d 0x186c264823891e3)) (q (w 0x17842ee859d0b46 0x14842ed44c98b72 0x1fee20387fa91e7 0x186c2d481a30471) (w 0x7bc17448f5834e 0x16dc20485dc91ef 0x172428d85da91f3 0x145c25784f891f7)))) (q (q (q (w 0x16e43fd48fd8b92 0x23fe23483f68ff7 0x24061de846307ed 0xbaa481c4730c71) (w 0x1f5c1e5490583f6 0x85409d8238920f 0x153c3fb4909831a 0x162c274490b8a9a)) (q (w 0x241614c8904921b 0xb9417581fb056d 0x244623684a4921f 0x244e1cd84690949) (w 0xba248ac30b09f9 0xa6446782b70392 0xbac0fc82b6922f 0x1dc0eb491985ca))) (q (q (w 0x245c15b81ed1237 0x245e48c8299119e 0xfb248ec5a90475 0xc2c274491f921a) (w 0x21e20180869243 0xfb2491c5370c35 0x72c40549258622 0x8ec12082151017)) (q (w 0xae447b424185d6 0x165c2d6823891ef 0x24a62ab8634924f 0x24ae2cb85ad0479) (w 0x1a496c36b00e1 0x174427c464f8c9e 0x139a497c4af0a2a 0x209411e49318956))))) (q (q (q (q (w 0x24ce23587c8904b 0xc4449ac4ab09d1 0x24e62f28620926f 0xba249dc89d0c6d) (w 0x235a49ec10b056e 0x110c1ed48d78622 0xa7414a8190927f 0x250e25784f29283)) (q (w 0x22724a2c5e70c5d 0x251e31e86390abe 0x179412582a50c71 0x1f844a349498b12) (w 0x252e2e6855711da 0x18644a6c5a509a9 0x6441608638929f 0x9041724951913a))) (q (q (w 0x167431e42418536 0xbd43cb463b8c76 0x223e2e5888e8c7b 0x215a2efc5cb0bbd) (w 0x16ec0bb48578b76 0x22a62e088a882ef 0x253a49bc503126d 0xa7c47a494f8b76)) (q (w 0x2466083891891eb 0x1a48bc107122d 0x1914003464d8c9a 0x1e32580068c8b) (w 0x622325c6830311 0x1a240c446838d0a 0x1a1635c83428313 0xd0a344c6bb0685)))) (q (q (q (w 0x1b041a146b98d7e 0xd0e36183428d77 0xed235fc6cb0769 0x1b3c1da46c18d9a) (w 0xed636483b48d87 0x12b2364c6e70959 0x1b9425646cb8dd2 0x12b637184ac8d9b)) (q (w 0x17ca367c70d0be5 0x1c1c33c45f38e16 0x1ac638386b08cf3 0x192a371c7070ded) (w 0x1c1c342464b8e0e 0xed638383b48d0b 0x1952256c7070959 0x1c2432e46558e12))) (q (q (w 0x19c638486708cbb 0x1912372c7090dd9 0x1c2434146458e12 0x1a2638486888d07) (w 0x197a366c7090d99 0x1c14339465f8e0a 0x19f6382867c8ce7 0x1afa356c7050d59)) (q (w 0x1c1436446bf8e0a 0x1b9e37f86fc8d93 0x1a5232bc6ff0cad 0x1bfc00346958dfe) (w 0x62637f8188800f 0x198a35cc6ff0d71 0x1b7c33646638dbe 0x1abe36f86ae8cdb)))))))) (q (q (q (q (q (q (q (w 0x1b1a35ac6df0d69 0x1b7c36a46c78dbe 0x1b7636f86dc8dab 0x1aea326c6df0c99) (w 0x1aac33b46bb8dbe 0x19a635586688cef 0x1a8a340c6ab0d01 0x1aac34c46a38d56)) (q (w 0x1aae2df88f48d33 0x201236fc3470f75 0x45c44646e984a2 0x1bde08b84c48ddb) (w 0x1bf608b88070445 0xa8237fc2850e69 0x18642c185f903ee 0x148c2dd85370c3e))) (q (q (w 0x14e41cf85788e0b 0x1c260d7861c8e0f 0x130c0cc83570fed 0xc443ab470b8982) (w 0x14742ab857a8e1b 0xec418986468f77 0x1e62402c3eb07de 0x14343b9488d8a1a)) (q (w 0x254e1cd849e91eb 0x14343aa495588de 0x2566286879692af 0x18ba4adc2ed07bd) (w 0x824125495d8a96 0x2586014823892bf 0x644484c909042a 0xbac17286ab0396)))) (q (q (q (w 0x161430549638482 0xeac42549658982 0x20741124967875a 0x18740d38808903b) (w 0x10142ee41a78c3e 0x18e2404c5cb0b6e 0x16fc4b149698bea 0x6ac09d49638536)) (q (w 0x16a411c823b0052 0x8ea4b5c61f0c3a 0x642484c2151212 0x191a0f6c1f903da) (w 0x84438541f9817e 0x114440b496d8b1a 0x5bc12380da902f 0x25e04b80e092df))) (q (q (w 0x25c606d8163049d 0x5ba4b9c1471261 0x212a4bac0dd048e 0x179430e4977817e) (w 0x25ee108884c92f3 0x25f60b682490232 0xf244bfc0d10495 0x3444af823e9303)) (q (w 0x30c327495f8146 0x37c06e80ad014e 0x2fc05380d89307 0x16c029864e930b) (w 0x26264c28983130f 0x193c10880bf0495 0x44c0a281410d1a 0x262e0b8816f0232))))) (q (q (q (q (w 0x2fc4c6c2130495 0x263c4c3898a931f 0x262e21383c6930f 0x26462138451091d) (w 0x264e2e7847f12d1 0x123a4cac5cf12d1 0x11d41a54997884a 0x266e2c7824a9333)) (q (w 0x1a7a4cec5f90c39 0xa3e147899f8312 0x268623f82bf1329 0x2cc06180070cc1) (w 0x269605b83da9347 0x93c125815d12d9 0x113422b8401017a 0x269e05e83fa92db))) (q (q (w 0x26a603182f50675 0x25ea4d5c1450499 0x93c12580ad028a 0xe924b8c98f12e2) (w 0xf224bdc0fb05ce 0xafc4bd49ad884a 0xb9a4bdc3a50e6e 0x30c0fc49af857e)) (q (w 0x36a4d8c24d03f3 0x26c412182130166 0x90e32f816d0232 0xa2a32fc42f0925) (w 0x99c4d9c64b0d36 0x2b40538646936b 0xf243438145136f 0x16242c385eb049a)))) (q (q (q (w 0x183c13189b29373 0x9224dcc9711372 0x59c0ae86870486 0x16242c285eb0982) (w 0xad40c486a69377 0x182a4dfc263137b 0x11824dac613136a 0x2706415860f0bd2)) (q (w 0x183a4e1c2110b21 0x193433a49c58bd6 0x18fa4e4c127138f 0x33c00749cb8b9e) (w 0xac434149cd819a 0x6640f389710d22 0x6e40dd862e92e3 0x6e40dd8632939f))) (q (q (w 0x25762f2895c93a3 0x26062c485871301 0x274e317854b0afd 0x37a4c4c9890685) (w 0x97c11b49d58146 0x37401d816c93af 0x1b9434849d980a6 0xd4c372c1e70a6a)) (q (w 0x12244e889db8332 0x25ec17a89a910be 0x3fc08081d90536 0x26ac4b349dd874a) (w 0xf1c05680d10b1e 0x26a41c8838d079a 0x14d24eec9dd0c7a 0xd4c4efc6850dd6)))))) (q (q (q (q (q (w 0x21524f1c19913c3 0xdc44f189e58756 0x217a4f3c493091e 0x27744f389e985ea) (w 0x279e02d816c93bb 0xce24f5c2b705cd 0x273c244896d0616 0x186c2ce85e50c62)) (q (w 0xa9415b88170a7e 0x25ec45b83b705ce 0x7640ad829b0e52 0x25b61d285bf01f6) (w 0x273a4bdc19913bd 0x21ce0dc81b710e6 0x5b4255803f0631 0x79c0c281950e16))) (q (q (w 0x1a2434886b310e6 0x18b2385c37508a2 0x192c34749ed8aa6 0x13124f8c1e713df) (w 0x25b439a49f38036 0x25742bf496d93ba 0x1a14362495d8c36 0x27d615882488d8b)) (q (w 0x13142c6815d0491 0x66429a49f7897e 0x27d610889f493f3 0x27ee06e81630499) (w 0x18024fec01b01bd 0xd0c385864f05f2 0x37c06e80910186 0x1c2e228837100c6)))) (q (q (q (w 0x27fe1cb82c50722 0x1bd40b681190c9d 0x6644ed8535036e 0x43c09c4a01858a) (w 0x2ca09cc4c10b22 0xbe4501c0070cc2 0xc6432786b6940b 0x281426286010232)) (q (w 0x106c20e81390956 0x2440618a0108c2 0x18c06f80dd0146 0xa6c2df8371043a) (w 0x124c4ff83970722 0xbe44254139891e 0x30c38582ad13ee 0x37c06e89e30122))) (q (q (w 0x11441b880630722 0x180417c82188e17 0x76c2aa89730632 0x1bac35886e30e4e) (w 0x2441b881990a6a 0x18c06e80c301be 0x155c4b987669403 0x1db42e788470a96)) (q (w 0x282617c8644940f 0x282e0488a050989 0x25f432682a70d15 0x77c505815d0232) (w 0x30c5008a0703b6 0xe4406f80dd0122 0x4e41cb870b00c6 0x123c22689dd043a))))) (q (q (q (q (w 0x18ba09cc96d0926 0x2cc06f470b8aa6 0x1a1403182f90cb6 0xab44c789f7069e) (w 0x11444f189ff0ed6 0x13a24f1c371043a 0x281430049f78b1a 0x2f406184010616)) (q (w 0x18c06f80dd0122 0xedc4f187a50b9e 0x123c22681390ef2 0x8744ee896d0926) (w 0x79c34c83428273 0x182c4e781970a5a 0x179c415845108ae 0x6e40db824e8d33))) (q (q (w 0x79a4dcc9b912db 0x19140b68691036e 0x30c1e682fd097a 0x26e406a80d1017e) (w 0x6e44da49b98332 0x184c30581971302 0x3fc080821d1372 0x30c00f86469303)) (q (w 0x12d425b80d501a2 0x19542c8824b00d6 0x263c348869304ca 0x6644df81e713e2) (w 0x1c08c816c9373 0x93c34f80d50186 0x6e40db828b131e 0x17a420d89b9030e)))) (q (q (q (w 0x66429684611382 0x27760dc82489383 0x65c2c489bb02ba 0x2596309860b12ca) (w 0x26e44df898f0769 0x27c434785eb0c1e 0x26ee296819903ce 0x46414586470d39)) (q (w 0x30c2c4816d0c1e 0x263c127824901aa 0x278e0c381b9036e 0x6644e083411376) (w 0x3fc4c0869912ca 0x274a4b2c21d0202 0xb1e2f381d9058e 0x14ac16383970d31))) (q (q (w 0xe2c2f3882b0c16 0x65c30942c78926 0x11824c0c52f0d33 0x26ee249837113ca) (w 0x270629682fb10bd 0x9fc4e249bb9376 0x18044b9831893a7 0x244059800105f2)) (q (w 0x155403180df01ba 0x197435886e313cb 0x26040f386910d1e 0x180232ec49306e2) (w 0x280635b89ff8632 0x12f406189730c9e 0x3740b680bf0232 0x11842f4860b00c6))))))) (q (q (q (q (q (q (w 0x182a502c49306e2 0x232e296834f1196 0x19740dd81b71409 0x259424988cb043a) (w 0x1ad438189e48cbb 0xdc4345868d0cc6 0x19740ed89d30926 0x19764b28981043a)) (q (w 0x1972331c4b70b21 0x124c16389bb072e 0x27c2163c13912ca 0x20ac3d589d104c6) (w 0x259623f876c8cbb 0x130a4ddc98113c5 0x9240ae81451412 0x1a244df858b0766))) (q (q (w 0x8441c6860f1372 0x26d44f886910bd6 0x4044c089bb03ce 0x3fc32e88cb01fe) (w 0xb1c247848d0202 0x4e610e81391302 0x24c2163c03d09d1 0x27ea32ec1bb036e)) (q (w 0x1a4410886450186 0x1e724c0c1e713e2 0x1daa4dcc63b0aae 0x2b406f49bb940e) (w 0x12ac26049d180b6 0xf3417d896693c7 0xde427249e58792 0x280c4734a0586ea)))) (q (q (q (w 0x27f602d89fc940f 0x37c06e80910c9d 0x1cd2504c1670232 0xec1634a0b8536) (w 0x283615f8736858f 0x3ec1d28a0b05ce 0x16344ed84c0941f 0x3744fd896d02ce)) (q (w 0x284e23f87a49423 0x12fa50ac5570b01 0x18c0b64a178956 0x27ce08c89f29433) (w 0x1bd410c8a0913cd 0xd644ef49e78dd6 0xd541ac84c49437 0x1b4c0538438943b))) (q (q (w 0x287e35e86b90c8e 0xf0c20a80950769 0x1b960cc86e48787 0x288606180bf0c89) (w 0x4640f380dd0d22 0x27ea511c19502ce 0x13142c689fd12ee 0x276450e897b0982)) (q (w 0x2041ad806c92ef 0x86432c865300e6 0x37406180bf0c8a 0x6540b381191446) (w 0x1214209845712ee 0x25c425f435b890e 0x934121858d078a 0x5740b380db049e))))) (q (q (q (q (w 0x28840ca81e70d26 0x65408c81e70d22 0x194e18c83388487 0x1a4e2a987010d6a) (w 0x51434983770671 0x5b2349c24d02c6 0x18b434980d5048e 0x13042c685850c62)) (q (w 0x90c50e86e513c6 0x90e43980ff0916 0x18b437d83730aa5 0x2fc2c289fd0c8e) (w 0x278c26084c513b2 0x21cc4ed8a231422 0x90a349c491072e 0x90e09c8487043a))) (q (q (w 0x18721adc87306b5 0xa6c35ac23f0b52 0xd6c34946e58b7e 0x25ea121c2430272) (w 0x1be4385435b86b2 0x16143fb86890552 0x1a4e50e84c113c6 0x27e44b8c68d0de9)) (q (w 0x276e21380b292f7 0x19844ed838d0fed 0x9ec16882a90312 0x37c051809113ae) (w 0x43c0b3811901ba 0x76c162815b043a 0x404248835103be 0xd6c154881693af)))) (q (q (q (w 0x161427749fb92f6 0x13be4fd84c113c6 0xaa42c2897b0981 0x13bc1b986330c5a) (w 0x13be24889d706a2 0x275e50f803d0671 0x37c4eb83550675 0x1a4c0b3811901ba)) (q (w 0x1214209845706b6 0x13bc0ef81db0202 0x77c0ed81010272 0x288412642438486) (w 0x27c40f382110d22 0x193c35b865286b7 0x194e0ec8a0e89df 0x275e126816301b5))) (q (q (w 0x12fa329c2430ca5 0x10b450149e386b2 0x1c33089db0686 0x37c05f80c30c9e) (w 0x16fc35a49db81ba 0x27ee2ab863a8d6b 0x283e3d2879d1426 0x25ca4ddc9651375)) (q (w 0xafc507863b0a96 0x1b94507c7a51426 0x59c06f80a31376 0x1de24ddc425021e) (w 0x1a8c1484a118b8a 0x27e44bd86f504d6 0x27cc20c84170332 0x37c50e89db12ee)))))) (q (q (q (q (q (w 0x5b41228247036e 0xf14503497791ba 0x191c37789f9098a 0x2fc50e89d9043a) (w 0x10e24bdc0df11ba 0x27444f989f90de2 0x37c4bb834112f6 0x2602378ca1d043a)) (q (w 0x9240dc82b5030a 0x1a9c4fc84c10b1a 0x17c0b1800713ce 0x237405f86f100b6) (w 0x194c4dd89d9143a 0xb1a121c1390486 0xedc1ef46538956 0x1bc613d82d08d4f))) (q (q (w 0x9ec16882a70d0d 0x30c0518647046e 0x46406e80df017e 0x77c0ed810f02ce) (w 0x281c1e280de92ef 0x1a2c153824902c6 0x27e426284c10b1a 0x76c327864d0dea)) (q (w 0x27fa0b1ca1d03be 0x1ac436a84390682 0x51c4fc86eb0de6 0x27444fe816d098a) (w 0x237405f816300b6 0x97c4bb89d9143a 0xb1409c815b043a 0x18620b1c2430202)))) (q (q (q (w 0x26406d42438a56 0x12dc2c883b50786 0x27c413482630c1a 0x121c0f387ab0d1e) (w 0x273c214842f01fe 0x27b204cc1950bce 0x79c0408485071e 0x1b8c32b869500da)) (q (w 0xe4329865b0cc2 0x37c0488a030166 0x59c08c809901ba 0x273c218842f032a) (w 0x18c19c40398bce 0x20629784c480db 0x115c24883730c59 0x14bc0cb860c8133))) (q (q (w 0x27c415887aa84d3 0x179c4e780ff090e 0x51c123870a890b 0x79c02f816d01ba) (w 0x1a14344868f0df2 0x87401c84850132 0x9a44e784290862 0x2444d140398bce)) (q (w 0x464242c0dd01be 0xaa416844b782ce 0x1a4c3fb86090caf 0xe40808099096e) (w 0x10a4218842f043a 0xe62f38269139e 0xa2c30684bd0675 0x30c00385890d3e))))) (q (q (q (q (w 0x6e44b6898f0492 0x3fc245835b030e 0x5740b38195043a 0x181433140078232) (w 0x874003848486b7 0x1e08c8167085e 0xf419c838d0d09 0x2440598a030cb6)) (q (w 0x1c08080dd01be 0x10c410e81670232 0x280a003c42f0852 0x2fc50340b38122) (w 0x91c30482d082cf 0x16c4fe816d098a 0x4044ec88dd02ce 0x58c003842f043a))) (q (q (w 0x199407044858272 0x27c40f3826b0d22 0x91c2c281990c12 0x130c26281b7048a) (w 0x59c02d89fd02da 0xe5c19d4167817e 0x37c05989fd096f 0x276446e816700be)) (q (w 0x59e2178429043a 0x9a6297885304d1 0x191403582f9003d 0x6dc0f386910caa) (w 0x34405f80c302da 0x12d419d401f81aa 0x35c4df85910c1a 0x1a3c4eb824b0786)))) (q (q (q (w 0x27c40f385eb0422 0x122c134801f12da 0x1c242816701fe 0x4e40b184310072) (w 0x14fc09d40078e5e 0xe602988d0803f 0xd0a035c01902d9 0x66434c41398722)) (q (w 0x59e2ab863e82c7 0x79e08c805b02e1 0x25d20afc15f0499 0xf0e00382d300c6) (w 0x37406f803b0165 0x16fc508448582de 0x195605b800e8c0b 0x196e2e7855709f5))) (q (q (w 0x8740f380630909 0x19862e28728890b 0x198e35e89790131 0x1cda242c0070909) (w 0x282c39a87d30cc6 0x27444c280390c8e 0x198c2df87348cc7 0x10bc21684270e4e)) (q (w 0xf0e21283c3090a 0xddc23f86330e6d 0x263c05e84ef0802 0x28c2e8896f01b6) (w 0x51c1db83df0e62 0xcec17684870e52 0x5bc19c803f0616 0x1c212848b00c6))))))))) (q (q (q (q (q (q (q (q (w 0x1c1e181e70cc2 0xb9c152863089df 0x18742f28a0b0e6e 0x1cd43e9870f040a) (w 0x16fc07d80ff1416 0x13bc21783a50e6a 0xf0e21283c3090e 0x372277c10f0989)) (q (w 0xd4c42f4661934e 0xec4b34663869e 0xe3406e816f078e 0x37c056833b0cc6) (w 0x183a347c06305ea 0x1a0c4c385f1137e 0xc6435986b70d12 0x14b419b833b071a))) (q (q (w 0x5040a289b5097a 0x44c0b78101028e 0x17c610e806302e2 0x138c2a98263113d) (w 0xe343168631038a 0x12f419b833b0912 0x17c441585e70c16 0x18c0b8811302de)) (q (w 0x1a5637d85528d27 0x198c1c6803f1095 0x26a419b83ab075a 0xbd4031816f078e) (w 0x1a7e22b86308d33 0x18ba358c2630495 0xd8c22546b38bde 0x157442346d587ba)))) (q (q (q (w 0xa7c29f87e88dc7 0x1c347470b8b7e 0xe94242c4850786 0x12141e185f08d1f) (w 0x268439b45f1800e 0x17c634785f1141e 0x214e13d882b1415 0x179414880e104d5)) (q (w 0x1a6c3338687048a 0x86432380db0c36 0x263c40b895f0a7e 0x1cd417382a5056e) (w 0x40407d821d040a 0x5140a080ff0e1e 0x1a4c08781130c0a 0x18c34c817102de))) (q (q (w 0x1a3c2f881e710a6 0x1cbc00383c3090a 0xd3c1a987ae800f 0x1aec379853283cf) (w 0xf0e38185528523 0x183a003c513000d 0x9fc32b44858bd2 0x76c0ef868a8be3)) (q (w 0x195e15782d28c0b 0xd2a003c0070e55 0xac4145468f8902 0x1a661c884928d27) (w 0xcea429c27b1055 0x1c399495f80c6 0x25be15582d2800f 0x10024bac5a50c7d))))) (q (q (q (q (w 0xeac1e34977876e 0x2106420824a92f3 0x24ea4bdc2b9128d 0x24ee0fd81ef0572) (w 0x130a4c0c2f9066d 0x51c0b649858956 0x269e1a9860a9347 0xb9a4dac2b10d15)) (q (w 0xfe2102c205020e 0xb8a4ddc0bd0616 0x19344da49d7854a 0x5b40ee811912fa) (w 0xd8c18441dd82de 0x2d44bec3db07ba 0xd2422549d98016 0x276e28d888e8897))) (q (q (w 0x123a4f3c5f90c35 0x74c4a849ed86e2 0x27ce3858995108e 0x186a4fcc2ad0f55) (w 0x27f60c8884f0a7e 0x172c1db84050cc1 0x20608980808cc3 0xf5a4ffc5111351)) (q (w 0xd8c1a54997932e 0x13d2503c3db07ba 0x146c2ab86350b4a 0x18d42d284f2941f) (w 0x283c2ab802f1423 0x152c4984a0f8a36 0x288616189469263 0x288e22b84510d75)))) (q (q (q (w 0x261c01c8a0902d9 0x25be0ed896e930f 0x282622b84510d79 0x3cc1c688170d79) (w 0xbe417881f91412 0xd0a079c2ad049e 0x261e2288457130e 0x372512c589105d)) (q (w 0xe342484a2783f2 0x16042a586329453 0x12441c582d303b2 0x1c33087289457) (w 0x594169466180c6 0x1934040868a82cb 0x144406f80a7015a 0x24c43ce408185ea))) (q (q (w 0x172c50789950c76 0x28b651386869263 0x144404089310e6d 0xaac15382ad054a) (w 0x262e1d5898a9263 0x202498c0391261 0x2064b7842f13a6 0x922517c9f30f39)) (q (w 0x289c3438a318422 0xbd428889850232 0x172c5078a2e9467 0x2045198737141f) (w 0x30c4b782d303be 0x44c5194a2f849e 0x28ce17a8511130a 0x144451981db02dd)))))) (q (q (q (q (q (w 0x1a6621686989467 0x28942888631130e 0x372498c931145e 0xe444c44987848e) (w 0x28be40b833b071a 0x283c39b851105ea 0x261c0a281470102 0x282451440819262)) (q (w 0xbdc1778a271312 0x5941568a2f102e 0x1c040872e82cb 0x20603186610e4e) (w 0x19861db8405132d 0x3cc498c47f0ef5 0xbb422685b90cc2 0x261e4ea8a0681e7))) (q (q (w 0xedc202847708fa 0x16e415689311313 0x101441983fc932f 0x20ce2e58931076e) (w 0x283e1db840507b5 0x93c05e81cf1065 0x1c079844d132e 0x73e23f879881e7)) (q (w 0x11dc4c34a27855a 0x93c05e83fd0706 0x1dcc1db8405144e 0x1c2e585b901e6) (w 0x196c1f985d881e7 0x172c3bd87750a36 0x3c05b8a0687e7 0x20cc067847708fa)))) (q (q (q (w 0xbb41db840513b2 0x196e2dc844d0cc2 0xfcc32d89db0f25 0x229c1fe43f38b72) (w 0x198417686010616 0x172c2dc83b7080a 0x28aa32dc44d000e 0xfcc32d87750a36)) (q (w 0x3cc0a38997027e 0x1dca079c44d000e 0x1c2dc80f31312 0x16e44c4875e81e7) (w 0x204031800701e6 0xe44c18a0081e7 0xbd450043f385ea 0xa9c519465b9306))) (q (q (w 0x261408c8113145a 0x12444b7838d07e6 0xfce22682f50a22 0x51c248838d0cb5) (w 0x73c1f9844d028a 0x594226884287e7 0x3cc39383f3055a 0x233a040c0630102)) (q (w 0x246448b88f103a6 0xe5424940f3820e 0x7ec0f7819082cb 0xfcc50682e287e7) (w 0x56c48482530cb7 0x1cda330c2530b72 0x172c330829912f6 0x1c4c0c981dc8cc3))))) (q (q (q (q (w 0x3cc15b80bf0186 0x51c17182a5049e 0x18c3b9877507e6 0x1c3c1cb89a883bb) (w 0x24240ee872f01e6 0x21d450541dd82b6 0x7760ee872904f6 0x146c27f88090cc2)) (q (w 0x16e404082530bb6 0xae2330c0070b96 0x242432d48338e16 0x16a411e465b82b6) (w 0x37c31b810f0146 0x64415c89850abe 0xa4c14c87370e62 0x73c03182f50cb6))) (q (q (w 0x146c27f88091262 0x16e404082530bb6 0x77433080070b96 0x20242ed84ff0a36) (w 0x20412985cb0b72 0xc2c2004081800e 0x13e20eec0bd039f 0xcea32dc4010b56)) (q (w 0x122603185110912 0xd0c35186930c61 0xe341e3852f0756 0xe92330c8d510be) (w 0x1982349c80904a6 0x179c244848d1382 0xbd42888101085e 0x198607987128913)))) (q (q (q (w 0x241439b847f12f5 0x282c244872e8d47 0x3ec10e86a3121e 0x1a4c1d282530cc2) (w 0x1c2e5808101fe 0x20605a8654800f 0x8ea244c2ad1081 0xefc007465592c2)) (q (w 0x19862f3862c877f 0x1f12003c0070e55 0x18da349c53d088e 0x1762351c55f0586) (w 0xf5411f48418b8e 0x195400f82389087 0x7e2ce85a30c36 0x12da18cc6b70631))) (q (q (w 0xdd424844b780c2 0xb5235bc38d0666 0xcb406e4875850e 0xaac32e82d291e3) (w 0xbc429684be8cbb 0x7dc0f58190922f 0x25be1b2830892c3 0xcd24c3c30f0665)) (q (w 0x281424849898616 0x14b417d87ae932f 0x26a64f684928f5f 0x9224e0c15902f9) (w 0x9324ecc2ab0296 0x19340fc89ed829a 0x1392500c68b0d0e 0x265c506c37306de))))))) (q (q (q (q (q (q (w 0x289e23a83f6932f 0xbf617e80ad0799 0x13cc276c4ed09e9 0x1832515c5c70c4a) (w 0xe141914a2d850a 0x239607f88e4945f 0x22c046802100e1 0x1c62db83dc8043)) (q (w 0x1862120c5bf0481 0x28d62dd8a338a6e 0x155c49d4a378bee 0x14ac25f4a398b9a) (w 0x1fa251ec4ab1477 0x157c4a082e30ade 0x14fc30f4a3f91b6 0xfec1c183229483))) (q (q (w 0x291629085e09487 0xb92523c5cb0fc9 0x1d12524c9050572 0x132c09d4a4b8a0e) (w 0x24343d344cb805a 0x14ec09984ce949b 0x13cc01784f4949f 0x294625784ce805f)) (q (w 0x294e28b84af10e1 0x28fa1fec3b707f9 0x16d44794a3f9066 0xba52bc5c714ab) (w 0x29662e48517095e 0x296e2e485170bb5 0x23ca52ec19f13bd 0x1f362da85370f9a)))) (q (q (q (w 0x25a2479c3110671 0x110c30f4a5f8b8e 0x10a4227848e94c3 0xa1c0b182d494c7) (w 0x104c20d83c894cb 0x29a605783ca94cf 0xf6a535c2510385 0x16dc536c3d70056)) (q (w 0x29c60a3824c94df 0x18ea539c10101b1 0xe8c2514a758abe 0x59e2e6816694ef) (w 0x24a253cc07b01ed 0x99c4e149298b9a 0x29f6105859094f7 0x157453fc46f0c75))) (q (q (w 0x12941c080f69503 0x248e2dd89228703 0x8da541c513066d 0x29e2542c12f04a2) (w 0x11cc31d4a7988e2 0x1574240863a950f 0x17d414e861a9513 0x1a8a545c5450b76)) (q (w 0xab41674a8d8bea 0x2a4603080de951f 0x2a4e2e5840507f5 0x8ea54ac0af0f6d) (w 0x17242ec4a9784a6 0x2a6e15682d09533 0x2a762d98409127d 0xb4a1edc6d507b5))))) (q (q (q (q (w 0x146c2ec46d583c6 0x145c54c4a9f8b92 0x2a8e29085d89543 0x24ca552c1090949) (w 0x12c1fd4933819e 0xedc2028aa787ee 0x172c2ec4aa98b96 0x33c2004aab8b66)) (q (w 0x172c20385d8955b 0x2ac61cf84a6955f 0x133a559c5571455 0x14f41844ab5845e) (w 0x16e454b4ab78a6e 0x2ae6063824a952f 0x100255dc0c701b9 0x169c553431d863a))) (q (q (w 0x5544974abd8b3a 0xa6c5354abf863e 0x2b0e02f80de9583 0x279a562c46b093d) (w 0x11c425249e78a6e 0x2b260e5857e958f 0x2062565c4af09a5 0x17ec211481988c6)) (q (w 0xdfc31d4acd88ca 0x169c30c4acf86fa 0xd741b083d715a3 0xab41254ad38b7a) (w 0x2a962398aa495ab 0x2a5256bc3bd154d 0x10bc43b4a958202 0x16e412985da95b3)))) (q (q (q (w 0xa14051882895b7 0x2b7e08784d095bb 0x14a2570c5610af5 0x15742c04ae382b6) (w 0x2b9e19183f695cb 0x1342574c3bd07f5 0x17d45194aeb8a76 0x7042aa4a338b76)) (q (w 0x12fc212824295db 0x2bbe2d985da8487 0x2bc622185bd07ad 0x2bba579c4430f89) (w 0x10943104af58a36 0x1b8e23786e295ef 0xb421e9c3d309a5 0x1f041264af9850a))) (q (q (w 0xfec18f83be95f7 0x7ca1dfc5d107f2 0x173427941e983d2 0x155c2e684fa83e7) (w 0xac415987f695fb 0x1f7e20487de95ff 0x6a4580c02d026d 0x18642d284cf10e2)) (q (w 0x26ba581c5370fe2 0x10bc46a4b058216 0x10f41de8818960f 0x1f063e0824a9033) (w 0x9b40c84b09818e 0x2c2e30e8619035e 0x27604e822d0435 0x8b62e783bd144d)))))) (q (q (q (q (q (w 0x4922a3c54709a9 0x193433980cb1356 0xfb2513c68b0d0e 0x2c36065824d007e) (w 0x2b6a587c4550f59 0x40446e4b118a36 0x2c5622683ea9627 0xf1a58bc52b0981)) (q (w 0x1f9c1f54af795ee 0x2c6629e87e88fcf 0x2c6e2e7846b12d1 0x176a58ec5af0479) (w 0x31c3d64b1f8a4e 0x2c8e15289929643 0x2c962ab85cd11b5 0x1b02593c3570665))) (q (q (w 0x113431d4b298d72 0xd941834b2b8a96 0x2cbe2d38400965b 0x11543164b318c7e) (w 0x31c5874b338bce 0x2cd605e8400961f 0x292448288f7119d 0x13d41c2832091ef)) (q (w 0x2cde21783c89493 0x220a59cc27b1025 0x2cee22a88838622 0x129a59ec5a707bd) (w 0xd4421c437d86fa 0x21ee22a887a967f 0xb525a0c38b0921 0x146c5594b438202)))) (q (q (q (w 0x160c1bf85689567 0xb41834b458af6 0x14f41cf8582968f 0x16f4201893e9693) (w 0x179431c493f876e 0x283e2db8a0e9697 0x24d2549c3b71525 0x140432949358a02)) (q (w 0xbe2e4802e8ca7 0x18e2569c35f15a5 0x16ec4f34b4d8b8e 0x26962e289a493cf) (w 0x1eba36fc43f0dbd 0x94c12047af8866 0x7e2c9801e969f 0x2c0a4b5c5bf12d5))) (q (q (w 0x16fc4fe4b038b6a 0x25ce282897293fb 0x112a134c19504d1 0x167c27d444b868a) (w 0xd4433144f789ee 0x198e2908b0289f7 0x79a465c3511195 0x173c4f941e78866)) (q (w 0x28fe2df8a3e93e7 0x2c0e284850f0f25 0xd0a5a8c1170fdd 0x292a5a9c427085a) (w 0xb1c4264a4b8a26 0x88c0dc82630122 0x2164126816b044e 0x88a5aac1470416))))) (q (q (q (q (w 0x82c5aa816b032e 0x4c1134b55828e 0x2d560b6820b16aa 0x45c25581470a0a) (w 0x2d66090822696af 0x160a5adc3a910a9 0x18625aec53f03fa 0x15640174b5f935a)) (q (w 0x2bbe2938aee805f 0x2d8649185a5099d 0x24da5b1c3650c3d 0xe9446e4b65828e) (w 0x2da6188864096cf 0x2dae063806301b5 0x133c5b6c363168d 0x2dbe29b87cd099a))) (q (q (w 0xc441d880c107d9 0x2dce20684a096e3 0x2dd613182650491 0x6e4462c8c509cd) (w 0xc442724b778376 0x31c06d4b798956 0x2df62fa816696f7 0xa7e29f829f0c3d)) (q (w 0x117a5bfc0c107d5 0x10025c0c6890db2 0x9325c1c5cf077a 0xf1a5c2c0c90426) (w 0x49a5c3c433116a 0x29c4e44b89832a 0x36c0ca80ad015e 0x2726031816f02da)))) (q (q (q (w 0x18fa5c5c0c715f5 0x67c29a4b8d8aca 0x14d62c584c3097e 0x10021bec37d0941) (w 0x12325c7c5cf08d6 0x2bc25c8c4150836 0x106c3604b938806 0x2e56143860e8d83)) (q (w 0x2c23680cd077d 0x2e663df862e972f 0x2e6e22c845b0fed 0x188a5cec50d0665) (w 0x19fc0a74b9f841a 0xc4c459467f8c9a 0x22ce3d3883b06ee 0x211a4e3c9c70249))) (q (q (w 0x101c3f24ba18b8e 0x171c2e4879e9747 0xb541538604974b 0x16342734ba785a2) (w 0xacc42c4ba9849a 0xd8c5b14bab8296 0x2eb63fc88da96c7 0x8e0bf802302f5)) (q (w 0x10d25d7c0af0e51 0x106421ac6850da2 0x89400c89c68833 0x63c15046858446) (w 0x4741114bb18316 0x114c22786bc9767 0x2ede0dd8552976b 0x24525dcc2ef1095)))))))) (q (q (q (q (q (q (q (w 0x17245884915827e 0x2ae61058ab89623 0x145427a4bbb854a 0x13d402684f2977b) (w 0x2f0617a83ca977f 0x922556c31f1559 0x51c0b74bc3828e 0x2f0e1058bc2978b)) (q (w 0x2b9a5e3c0af01b5 0x2f262e58aa9076e 0x219a5e5c1471715 0x18ac1274bcd828e) (w 0x2f461408828979f 0x18da5e9c3110665 0xc2c27b4bd58b9a 0x2f6634683c297af))) (q (q (w 0x133a5edc02b060d 0x4fc4504bdd821e 0x1332450c4f509e6 0x12225efc4cf1602) (w 0xb4a5f0c455018e 0x27c1244be38202 0x2f9e4cd830497cb 0x2fae1568be9818e)) (q (w 0x29b25c9c3b71725 0x2fb622185bd076e 0x2fbe33d819b0d05 0x13021f3c3e7049d) (w 0xb3a5f8c19b0342 0x14145e64bf3850a 0x2fd60318bc4979b 0x2fde0a389f7105d)))) (q (q (q (w 0x29325fac50917e9 0x32c48f4a4d8622 0x51c526491f862e 0x2fee339868697f3) (w 0x2ff62f4842b0c15 0x27de0a389f70491 0x2ffe2c985a30471 0x2fa2600c06302e1)) (q (w 0xf9c5f24c038622 0xf9e0a382ad17ee 0xb52602c04d0645 0x179c3064c078442) (w 0x302e08b82229813 0xf1a606c28510a1 0x2bc40e4c0f8752 0x46417c84c29823))) (q (q (w 0x78c07e882c9827 0x305e1d383c8982b 0x2f02023c0470645 0x2945004c19815e) (w 0x7e43434c1b8156 0x307e0148136983b 0x1b0a610c0bf01b1 0x83411146c38c9e)) (q (w 0x27d64fa89f09847 0x309622b854d0c59 0x2072613c01b0165 0x213240ec0af05ea) (w 0x19d4091426984d2 0x30ae21589789853 0x77c0b84c2d85ea 0x1b141cc4c2f8226))))) (q (q (q (q (w 0xcec1aa84928d8b 0x278c2494c318722 0x362619c39105e2 0x19143484c3583f2) (w 0x30de0f2805d00aa 0x1a3261cc2a90d65 0x10cc3054c3b8382 0x1a1c0a28646987b)) (q (w 0x17a4209860a987f 0x304062864e9883 0x17ac140860c8183 0x31160808af89887) (w 0x31c01b80351129 0x53c341867a912b 0xabc154868a988f 0x31261d48b868553))) (q (q (w 0x93a625c5d1010d 0x16142734c4d827e 0x5962188164989f 0x139a48fc14d123d) (w 0x88a273c1bd038a 0x82c167885902ba 0x45c2558b5482bb 0x215417a87e296ab)) (q (w 0x162c11084c298a3 0x5ba629c8550fe6 0x5c262ac037007e 0xc5c1f64c57803a) (w 0xf1a18bc0c10c9e 0x164262cc2fb13c6 0xddc3304c5b882e 0x317e22d83e918bb)))) (q (q (q (w 0x10de35c86d3086d 0xfb2369c47314ed 0x3156060864f18aa 0x287a242c42b0909) (w 0x215418984fb0826 0xdd405683a913fe 0x193c616834298c3 0x3196297860c98c7)) (q (w 0x318a633c3a91781 0xdd44ff8c6109f6 0x5ba630c0a7015a 0x514029824f0596) (w 0xc146338c610072 0x1c8c06387ad0752 0x31ae14d872698d3 0x114c06c80c116a5))) (q (q (w 0x31b61d483c9090e 0x14c1f6803f02d9 0x1a9415a4c6f818a 0x6e462c86831736) (w 0x1634108816f0226 0x2c340298c6f049e 0xc146338c61028a 0x31a406387ad0752)) (q (w 0x2df615f8b7c98b3 0x183262ccc590e45 0x2e246374c618bd6 0x315633b8c550c9e) (w 0x257a634c4e10b21 0x31be5b583c506a2 0xd0a638c2ad0c5d 0x31541f6837518de)))))) (q (q (q (q (q (w 0x2dac05680a7018e 0x104c1d4821d18b2 0x17d439b4c6f9642 0xbbc1a14c73946a) (w 0xfb41ba845918eb 0x170c31e4c778752 0x66c11e86110b7e 0x18140b8810f033e)) (q (w 0x50410482110d16 0x1b2c32689c90b22 0x107403183110626 0x1c9c12f8c7708be) (w 0xfb41ba80a30baa 0x31c62a86e11642 0x31645b580ad014e 0xea463783c7043a))) (q (q (w 0xd0a637c0c716ce 0xf14209895f06a2 0x29c62a83ed06ea 0xf161d4821d015a) (w 0x20a63bc4590685 0x1a2c0f08171033a 0x117c20e85910422 0x4140a0807318ee)) (q (w 0x19344e486590cd6 0xc4c06e86cb0c8a 0x18c18882ef064e 0xfb41ba83c5078e) (w 0x2b40538c550dc2 0x1ce16283a9043a 0x20e0b68b8902dd 0x113c5a98c75078d)))) (q (q (q (w 0xdd462a8c6f00e6 0x2b405380c707da 0x8741d48b2116d6 0xcac06d407398b2) (w 0x5c06f419d87da 0xf2c1e48c6d090e 0x6741e541e18752 0xf16063819d8752)) (q (w 0xad232cc4e3049d 0x1a94350828b0306 0x1c8a335c6450c9a 0x267c146407380e6) (w 0xd0a352c1970d43 0x116422d85e71892 0x267e05d83c48dc3 0x404249407380e6))) (q (q (w 0x2e2605783c49393 0x236a62ac28718c9 0x31662e685650586 0x17342ab8473108d) (w 0x31b6108868a98cb 0x1d6c3ae8a330ea9 0x318613f8c6098df 0x212e17b830d1095)) (q (w 0x315a63ac29b05d5 0x14ac2774c57802e 0x1aa277c61f0d6a 0x640b8406b8026) (w 0xa0c11446b58026 0x6640b84c778222 0x31ee2ad84fc98f3 0x45c105811109ad))))) (q (q (q (q (w 0x13e03a804e89af 0x14542ab84af03e5 0x10cc21586bc98fb 0x308e1408c2298ff) (w 0x105e20b82670d9d 0x1b3e2dd861709a9 0x2c605881150fdd 0x253a640c29b1245)) (q (w 0x1fc413d84f189e2 0xc4c4254c838a6e 0x18ac27542ef85de 0x2f52425c1471786) (w 0xd5c2994c858aae 0x2ef2644c613190f 0x2ef62e684af0aae 0x19d2645c14709d5))) (q (q (w 0x1b8c1a546af8d5e 0x31bc371c43d088a 0x1332637c7530eba 0x14542664c8d8b4a) (w 0x326064898c991f 0x4fc0a38bbd0f39 0x163441c863a931b 0x51c64584e90a96)) (q (w 0x323e2578c8e9073 0x1d343ae8b7d0ead 0x270e2f589c296fb 0x2512648c2ab0d15) (w 0x2e02649c1c1037a 0x2df43ad4c9595fe 0x325e0848a7696fb 0x1c3a64cc15b00e5)))) (q (q (q (w 0x208264dc727020e 0x37412780fb054a 0x1cd46318895007e 0xc1417e80c704a2) (w 0xf1c17d83c9014e 0xc141ba87270752 0xf2217dc0730752 0xbec1d488218176)) (q (w 0x327643f874c85f7 0x24f2586c20b1619 0x1cb264fc201120a 0x168c4bd4ca18216) (w 0x170c542823d0532 0x944226872f025e 0xbec39b80730146 0xf2405d83a90792))) (q (q (w 0x4ac5754ca38752 0x9ec3084aeb8a46 0x16b42958949047e 0x148c26984d10b3e) (w 0xf1c17685c3025e 0x1dac22680a3018e 0x327464c873b0eda 0xbec65187650752)) (q (w 0xfb217dc3a90792 0xea406383c705de 0xea422783c9014e 0x328412080ba85df) (w 0x1cc05d82510146 0xbbe17d82ef0f8e 0x7a217dca850e5d 0x8dc11d86e9042a))))))) (q (q (q (q (q (q (w 0x1ffa11dc5bf0536 0x1c9a308c29b1066 0x1a8c4a842ef85de 0x1ffe1618a748dd3) (w 0x32c4b64833909e 0xaac06482d30c8e 0x274c532868a9293 0xa1430949499292)) (q (w 0x184c16487be94eb 0xdc1f647bf9892 0x29c06080dd0c9e 0x114c1a183a90202) (w 0xea41e3801b089e 0xf1c1ab87be9893 0x162411147bf8752 0x31241a789c8993b))) (q (q (w 0xbbc3e383a9078e 0xfb419583c69893 0x12cc31e432b8752 0x1b2a651c3a9078e) (w 0xaac25a84e10d1a 0x24c0648b850b22 0x1b6c36e89488127 0x6c063845f0f7e)) (q (w 0xea41e3833f067a 0x12d61ba8304867b 0x318c29947bf8752 0x93c01f86470dde) (w 0x24c19580dd0592 0x12145ca80c707da 0x1efc5c0841d1882 0xea41e3801b1892)))) (q (q (q (w 0xcf417789d30f8e 0x24e3e38c4905de 0x1e74177c5191595 0x1e5c09785c30622) (w 0xc141e382ed1946 0xea40498c990e92 0x1a140ca82ce8657 0xa0c345433d8446)) (q (w 0x2bc3ad441d84fa 0xea419583c90126 0xcae05787528127 0x1d2625e8c9d0c1d) (w 0x1efe3e88aed1269 0x13424a4c0fd0e1d 0x1cc2565c5230a6e 0x1cbc097831105de))) (q (q (w 0x24c1d483050b7e 0x2d6c1d483c705da 0xc4c1f6409380e6 0xea4049882095db) (w 0x17341618b8c8127 0x2e362a5863a9043 0x287a576c0cb15d9 0x31c05680dd112a)) (q (w 0x10b4243842f0826 0x1f72243c09308a6 0x121c0f047dd9066 0xea425a8b80890f) (w 0x1cd404984330826 0x29c5768646896b 0xd5436d83cb015a 0x19041ba843708be))))) (q (q (q (q (w 0x180c04984130752 0xb42049c487096a 0xd541e5448784fe 0x1b6e1c28634896b) (w 0x15fa347c4790d1d 0xa5c42789610abe 0x14f430c861b06be 0x1f72419c5bf0bea)) (q (w 0x1f72419c8330d1e 0xa0c5d94b9588e6 0x24e0498b209767 0x324624c1bd029d) (w 0x2c3c04940c9970a 0x2b4189864e970b 0xea41e28305014e 0x1cd2370c0930dc2))) (q (q (w 0x1c9c0518ca10482 0x267c5c286e1078a 0x267c12887268483 0x2002039c0730482) (w 0x9062df829b123a 0x24f2039c0731641 0xf1614e829503d2 0xf0e0a786810785)) (q (w 0x93c27181c1007e 0x116c1d483ed1732 0x1b8664c8093055a 0xf0a48ec2f71771) (w 0x2f941bb84e30382 0xf464c82ad0c66 0x24c3d683a907d2 0x29c056864e807b)))) (q (q (q (w 0xf0e0ca82d48127 0x154a370c0c70dc1 0xd4419d499f838a 0x1cc370803c970b) (w 0x1ce1d48a68807b 0x1b863178bb7059d 0x3232534c39b0945 0x28d429185370b76)) (q (w 0x318e0cd81249773 0xb9a1a8c3510665 0x42c64f4c8d87e6 0x292427c4c9984a2) (w 0x6844d94a498a3e 0x10de1aa8436993f 0x5da139c51f04e5 0x24943cd41778256))) (q (q (w 0x329607e80dc9947 0x124a653c55b09e9 0x31c080830511e2 0x32a601e873291e3) (w 0x128a655c47114d1 0x15842bf4cad86c2 0x213c30b81eb195f 0x32ce23c834a9963)) (q (w 0x32d629b8523099d 0x204265bc44d0f4d 0x249265ccca90a4e 0x24c1a14cbb818e) (w 0x31c46b8730997b 0x32a465c85c911af 0x8f42d18b1e9973 0x2cb265fc12f0b72)))))) (q (q (q (q (q (w 0xae26984cf0056 0x32fc015859f163d 0x168c015823c963f 0x2c3c39645a38b3e) (w 0x32fe08087b6965b 0x42c49e81a905d5 0x32e665c87249983 0x11345a6c2bf1699)) (q (w 0x90e12183c69987 0x240a662c0fd0f79 0x2542481c5c70bea 0xe6c6584a219442) (w 0x14940978b1e9963 0x331e20f8448963f 0x2a1654289270055 0x2c7e2dc8255163d))) (q (q (w 0xb8c30d853f056d 0x8042ce829b1993 0x9542dc8aef0e4e 0x64445d8ca69997) (w 0x1ba2666c5a50bf2 0x11141a546e9889a 0x151415b4ccf887a 0x130a668c61b05ca)) (q (w 0x87e2c883cb043e 0x27e2261c20b15a9 0x15406d4cd388b6 0x335e2a584f699ab) (w 0x1fda66cc8ad1971 0xf2a66dc4330856 0x6f44df44b98972 0x337e55c824d19bb)))) (q (q (q (w 0x1eca4b8c9710a65 0x2e6c3d64ce184f6 0x2ae414082890566 0x31c1e484330f66) (w 0x2e6e65c80af0752 0x22ba671c0c70985 0x337a457ccb91736 0x82c06387b30512)) (q (w 0x22bc3128cb919b2 0x1ea41648ab8915f 0x1dac5cdc0c70f66 0x1782457ccb9115e) (w 0x2bc6334cd98a3e 0x14942da85da99bf 0x339e20585e099cb 0x2ae2524c5c91491))) (q (q (w 0x8043d9827b13ae 0x22bc12b89d79972 0x3ec17248af9952 0x92c3db827b054a) (w 0x33a610580c70f66 0x9340de819b137d 0x33b60a6884c99d7 0x49266bc30b19ad)) (q (w 0x10dc1e44bfb97f6 0xdfc1a544378796 0x33c61c5833299df 0x3242679c53f0321) (w 0x169465a4c91854e 0x1fa267ac5bb146a 0xe7c1a54cf78a8a 0x17dc67dc39b19f3))))) (q (q (q (q (w 0x2dca382ca350e0a 0x42c22683e30782 0x2bc1d489ad0f1a 0x33f60cd86a096e7) (w 0x338c65c4cff84c6 0x87c2f282429a03 0x16cc1d482f50956 0x90e4018224843f)) (q (w 0x1cdc2e38bbb12d1 0x32e46808b21089a 0x2c82401cca9115e 0x22be05781e183c2) (w 0x21fc2128ce10c39 0xf140e1487f8752 0x2bc67443c58216 0x9ec4118ce49953))) (q (q (w 0x1f1c3d98765084a 0x2bc2d989d7043e 0x42c0e1421f9972 0x1d9c3c587b304f6) (w 0x9cc65c88af043e 0x2fbc0a741c38b66 0xea42598906843f 0x241834823815e)) (q (w 0xbbc42b8a4913af 0x22fc126810f027e 0x147c4118765095e 0xf8c1e08b690ece) (w 0x95c10580c70b66 0x135a0e1ccb90386 0x90c3e342ef822a 0xfa642583e88487)))) (q (q (q (w 0x128a0d3c1cb034d 0x248a0e5c38306f6 0x10943f844d78b4a 0x1e4a3e3c7c704f6) (w 0x1302411c51b0a42 0xae2425c4ab022e 0x15c449d48579516 0x18dc1c489688ae3)) (q (w 0x12644b5493b8bea 0xada4b1c29b12c6 0x1aae63a82e50d56 0x2b0a4b1ca5512c5) (w 0x3fc0504a4981fe 0x2a2e08b88be8143 0x22fa561c0af16d5 0x12bc5eec53717ba))) (q (q (w 0x2b0c66f8bef8e86 0x1d1263ac5b30a36 0x31d41d48ac31976 0x102c12987e498eb) (w 0x94c05d47e58ea6 0x32e65b585b311f6 0x1772674ccbb0ead 0x94c5a782410932)) (q (w 0x9062d980a30176 0x2daa4b1c9630bb9 0xf8c1e087e50482 0x94c4b1424198ea) (w 0x16cc12087390e82 0x9060e18b0f18ea 0x21c4267829d1601 0x82c12147e59246)))))))))) (q (q (q (q (q (w 0x16742d9887e8487 0xa6c00f487f8482 0xea4674801f84a6 0x2ec5b549638b92) (w 0x16744b18c81169f 0x132424c8cd092c7 0x94c14d8801003e 0x9040e1896298eb)) (q (w 0x31d43a0496390fe 0x2c3c43f89630e72 0x70c2d982410b3a 0x17d466187ac8387) (w 0x70e06381c30e6e 0x2222120c253147d 0x2ce4376487f818e 0x18c5e346ed8452))) (q (q (w 0x213c67b895092c7 0x1c9a4a8c9690586 0x14fc15c41c38386 0x1ce465c87569673) (w 0x2b0c5f7874498eb 0x95c56d8c7519be 0x70c27f85b30bb6 0x22fa5f7c3a91976)) (q (w 0x1c9a0b0c87f02c2 0x1f1c3d94bef97de 0x16cc5b747c7815e 0x2fbc2e4873096df) (w 0x1d1263ac1c30a06 0x94c12b87571586 0x13fc1e0879316de 0x1f92561c5c90b3e)))) (q (q (q (w 0x180c0b0875507fe 0x167c2ce84ff0b66 0x29f20b0c25704a6 0x2ae4126862909b6) (w 0x1ce4063820b0f5a 0x94c12b81610e96 0x58656185c70752 0x32a226dc50b1585)) (q (w 0x70c5f78c7502c2 0x1d0c64087388c53 0x332c3aa47e58b3a 0x13fc1e087e516de) (w 0x136c314859f0386 0x2fbc0e18c7502c2 0x15642bc41618e4e 0xc1c14e8b628387))) (q (q (w 0x1334267802d1602 0x12bc2dd85370a2a 0x2c9459c857a89b7 0xc1a314ca390aae) (w 0x2b0e09a87e596c6 0xada580c94105cd 0x143c3c44b39853a 0x16ec46c4bef8e82)) (q (w 0x5fe0f4817e91b3 0x2b0a0f4c56509e9 0x136c26784cd0536 0x1d0c2dd84af0a6e) (w 0x133226dc4ff1496 0x32d429b81310fca 0x218a2b2c5bb095e 0x1fc449184250b4a))))) (w 0x3f2c5bb0a6e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1026920227353051177),(15,76473745681688467896443048),(16,62871669684270893737582734),(17,8560118009301034123397),(21,73753035317191154599231637),(23,9187523510829667967073),(28,2751725575),(30,66527433515093),(35,126457663250575),(39,7305658333200229924999),(53,468396903785209861),(54,57179973926953),(56,9187451443338951557268),(57,47834460618805),(64,117110136283270),(65,722988418703555085364703068164),(66,563017030140862524),(67,9076811516241478590614),(73,224855832305670),(75,155037179535383),(76,572024229395554336),(78,102266997989525),(79,69825297104947),(80,53329065590801),(88,46732801286149),(89,3099287204209620992004),(93,12080291861),(96,224855966539780),(100,10847144930334648459270),(121,106115221594257),(156,1837521980321570894),(174,292768064666509353),(175,225202523840102409),(176,1139547600761561152),(177,68725651152941),(178,563003284902903825),(179,1148555359436914878),(187,9335097462319832473769),(191,70124818818631641123307656),(196,220455974060076),(206,47834460241940),(211,9335151500565209907377),(223,3355828239),(225,1062977070912110799),(229,1013430876330582176),(231,9076798001593969721415),(238,9076798001593969074199),(240,53332153114644),(243,68725181653069),(244,77078097843478997297914022),(246,106115355779217),(249,9408911461862038323398),(252,26642407428),(258,106115624304785),(268,213856219611140),(271,252558206272996199300352745478),(277,382843355278901268),(278,1148538315999994054),(281,468429892288561160),(283,846777897163456660),(285,77078355922229802220986516),(288,9408979025203304079541),(289,76473782561588293614870548),(308,2535558722512147150374194114510852),(313,1121530463137497257),(315,9076897086833086128283),(316,292766963879641105),(327,4575067281746565644332),(328,4021840617514677665836),(335,139102986346669),(340,1819524072808636460),(347,12953575596),(348,140200686117036),(355,468430992672219143),(368,7121298999747529801873),(375,38385534833790349327089670),(381,7121289988698977501284),(382,55531511914501),(386,5839142982),(395,15089900570890291265540),(396,15053002578593220976646),(398,74357129229057803783684231),(405,1008905279020638229),(414,2028401911310838193864330094723078),(417,224306412503116),(424,468425493705179204),(429,37782953708079925550268453),(446,1013430876934627488),(448,68010268680582949835636886),(466,12885696545),(474,14351972260597132320786),(479,8523395679932774531204),(481,292766964148117536),(482,1139534413736378537),(489,604184865318429941228973097109),(492,990910679573102740),(493,623995532539951399431013286036),(496,9335115471769868869780),(499,4685941425714160476201),(500,314468205850217707619343573033),(504,109413085282471),(505,12953534641),(508,999917878962077846),(510,9076770979996407218326),(511,1067452076055625780),(523,15053110685878018875453),(524,3542193743102302847003),(526,1819489987679658030),(528,116562259910788),(538,3542193746401240399948),(539,37480242588286357860892692),(549,138553499295951),(560,4649007398023202455628),(578,68725584339004),(579,562985691710447648),(580,69825297129494),(598,213861857525859),(602,418881500093194260),(603,57181114761233),(604,3726688205987186515988),(609,69823350874134),(612,76473745600617077198487733),(613,1049447026616762533),(616,1062977070777794724),(619,139103590703292),(621,626461740068041878162002182184),(627,468430992672546863),(630,616568497283720817802066059390),(631,626464157735272228321751769156),(632,626468994951359367653427159060),(635,1071984270166769830),(637,468429892288651341),(666,110016824845891427021455428),(675,73752924623204367514050724),(690,76473118420332918764699817),(696,1148553160547639473),(717,139104060145843),(721,611616132442295039256306294948),(751,1121523864994226360),(752,136904768684216),(753,66498004196050638557839424),(760,572025876515348512),(761,14905536733288342437946),(768,55530035380265),(770,1819489987478298665),(776,9408978994412817653929),(783,139104060407996),(785,46733271146546),(788,1148557008771539137),(797,140203706269886),(798,1135032458745126981),(800,5839167558),(801,1148553160883396798),(802,216055242866692),(803,218254266122244),(804,10133946406),(805,213858904293420),(806,222652312633348),(807,224851335888900),(808,81919790981188),(809,544992186538844167),(810,9002857885867424759941),(811,571992890025566240),(812,499956188252192790),(813,609136625549340423124380074134),(814,3837386693622905561120),(815,563003285440167968),(816,69827377872990),(817,9335174023513095176360),(818,3219739),(820,3350811),(821,2555742085427971425037309714677764),(822,3318049),(824,3219749),(825,3252517),(827,3350821),(828,3186983),(830,3252519),(831,30829305680793252013326340),(832,3350823),(833,216057927548972),(834,247606143699950350403966746630),(835,217707194990636),(836,216060075294796),(837,222105241501740),(838,224854020571180),(839,17114587340),(841,140204712829133),(842,1783486482179801134),(844,53332018831392),(847,572024229395554366),(848,4575080794195117850668),(849,140204511772847),(850,4575080794195117875246),(851,9003002018100078477460),(853,9334921799391558148256),(854,3252549),(855,2662693),(856,33539064479766),(857,69826370846779),(858,468400752277233669),(859,468427692862636064),(860,220458121805900),(861,222657145061452),(862,217709342736460),(863,14647120165776485146642),(864,14757823148216879308818),(865,27204004159657834113449988),(866,3542180230654153293840),(867,3318097),(868,218259904036963),(869,224307217989731),(870,216060880781411),(871,76473007717346079250292900),(873,1148541614802862225),(874,292768063391268881),(877,9408965512753544028359),(878,3318111),(879,139102919524565),(880,906210496653136089734894305340),(881,1148557009711014109),(882,9335043399330074755220),(883,3285359),(884,1148555360443138143),(886,626464154635858883737326747668),(888,103908211408928),(891,3984965149812410720297),(894,3837377668281373466665),(895,138542827675701),(898,76473007712841929598599337),(899,1071984270032773325),(900,9335178535360200933549),(901,140204712566957),(902,1035926876180766772),(932,37782953708079374922121269),(936,74357940935341591244529842),(979,56631157776466),(980,46732801212438),(981,69827377741886),(982,51682885672982),(983,68726255427661),(984,69825297276990),(985,5704745013),(986,56631157776406),(987,5838733332),(988,140203706269907),(989,1148547662855143593),(990,2147663889),(991,906210194384796718875747663942),(992,51682885484566),(993,4161183766),(994,1148557009039884501),(995,1139536605645283381),(996,9408839395470833500310),(997,1067469668241670228),(998,1139547610292125880),(999,1134995625105686592),(1000,495453140528439366),(1001,1148557009576755388),(1002,1116981226327769152),(1003,1026926273861558336),(1004,9408695258289840373902),(1005,192970331111500),(1006,1148557008100360373),(1007,1121531562716569813),(1008,140200551858348),(1009,468429892154327076),(1010,9335097462317281615954),(1011,572017632124526614),(1012,1148557009576886460),(1013,69827176415297),(1014,8412724170455587283040),(1015,3557064724),(1016,139103590645948),(1017,55531511914516),(1018,139104663273524),(1019,3320765255823988736044),(1020,1148557009240989885),(1021,1121520016703291573),(1022,9002970478057333629075),(1023,17114579119),(1024,1139548159443738805),(1025,761165517469425729),(1026,1787980734951243780),(1027,468429891147554852),(1028,136903627808952),(1029,105015844151461),(1030,139102986543292),(1031,1148554810553598136),(1032,1121531562716209321),(1033,139102986403949),(1034,47834460618772),(1035,69825498669118),(1036,1139534415481462938),(1037,9335065933273479381197),(1038,55531041947701),(1039,1148554810553467064),(1040,1148555359436914863),(1041,136904834859108),(1042,9002839869819446468756),(1043,1026853703946412052),(1044,4026966036),(1045,69827377725500),(1046,69823350833184),(1047,69823350849574),(1048,572025878327337013),(1049,1148557007965823145),(1050,563000534983155732),(1051,45633759518740),(1052,9408839333890665005097),(1053,572010484829143110),(1054,201766424133708),(1055,4095636601008770613294),(1056,1148554810553598168),(1057,604181540181999570305777287332),(1058,53332622712849),(1059,1148557009711120606),(1060,122602056810528),(1061,3984965150914136940585),(1062,2140029502323630850052),(1063,139100905971886),(1064,4026966052),(1065,103912372674652),(1066,55531511914578),(1067,1148557008569901247),(1068,4161183782),(1069,604184865318429912086009036892),(1070,486445941139333188),(1071,3984965149814021595204),(1072,130300651741276),(1074,46732801359908),(1075,3837377660034230853670),(1076,69823350874150),(1077,76473634987712128990462130),(1078,114905475416096),(1079,869298093920936096),(1080,9187541525778134745284),(1081,8523227183),(1082,562985690770808864),(1083,563000536660975669),(1084,1148555360443678935),(1085,572010485164728385),(1086,12818227238),(1087,5838905382),(1088,8781695134059420057773),(1089,6912983127),(1090,69825498636358),(1091,130857454665901),(1092,3557081110),(1093,9002984003701568995476),(1094,1144039658134380649),(1095,136904768676053),(1096,1013431975908450337),(1097,130857454641328),(1098,5838544903),(1099,101716705206406),(1100,4058752127208035762198),(1101,454892702174330888),(1102,140204578291884),(1103,201764276387884),(1104,9076870068535266394199),(1105,103907406004260),(1106,69827377856604),(1107,10133700616),(1108,8560320698775009263749),(1109,563005485268770869),(1110,68725181521973),(1111,53332153114677),(1112,604184865318429912086008791125),(1113,2576140871672403003661194046357508),(1114,563017029805252677),(1115,1376265),(1116,57177826205734),(1117,1040433780048076967),(1118,55531511914549),(1119,5704687652),(1120,137997098778716),(1121,67623992074260),(1122,495453140528119846),(1123,563009333223923732),(1124,68726725247027),(1125,563007134804615245),(1126,57179302821929),(1127,106115557138606),(1128,2147549191),(1129,68725651431484),(1130,563000536661000252),(1131,15435751509),(1132,1139538264443338916),(1133,1148557009711120574),(1134,2751725590),(1135,572010485164728352),(1136,5839044646),(1137,29139205685253),(1138,6510329873),(1139,2751725588),(1140,55528894308390),(1141,9371909852130196578344),(1142,1148553160883421371),(1143,130300517253180),(1144,436899747228958785),(1145,468430991934488584),(1146,1026937271394050132),(1147,1148524020201070752),(1148,1121531562246709432),(1149,136905574113464),(1150,1121523316177813670),(1151,74357239914028594649227462),(1152,9076811514592278274246),(1153,1148557009912340670),(1154,869295895300382880),(1155,8412580035474758303764),(1156,73752887558569537844977832),(1157,38387490413869084560539692),(1158,468430991665971238),(1159,106115490054304),(1160,1013428677844271264),(1161,1013428677844263072),(1162,9076870067985173766183),(1163,563007134804754509),(1164,106115490054289),(1165,8781505959783715618961),(1166,3320796782121629925382),(1167,57181517570055),(1168,896273507364388902),(1169,139105000005820),(1170,56630687973398),(1171,1022420481855627428),(1172,140204511650014),(1173,1022418282630906004),(1174,130303671771268),(1175,1040457422433992870),(1176,1004420928631717972),(1177,9408852906269715611783),(1178,544992186539229222),(1179,56631627538470),(1180,9335151509363249086587),(1181,1148557009710866622),(1182,1013416031379914924),(1183,1139534415213011092),(1184,139101174472878),(1185,9076870068535266418886),(1186,69827377872958),(1187,1148553159809417388),(1188,9664208929),(1189,140203236507820),(1190,9261364533069014925476),(1191,9335115476717939490980),(1192,77078356160953571042115765),(1193,1013431976714764495),(1194,1148541614803321039),(1195,1026919679208005684),(1196,1135032458745421929),(1197,9003002017000365129797),(1198,626471413061198966357920571454),(1199,57179973910569),(1200,12483698857),(1201,46732801286166),(1202,1004420927289540672),(1203,3136320334185749331972),(1204,1148557009710989502),(1205,76472970796818191319736488),(1206,3288719382),(1207,130307430326404),(1208,4021840609816753848364),(1209,60480052568105),(1210,9408947493957323702462),(1211,9076798001594171441302),(1212,50583642480708),(1213,1148553159809441964),(1214,73752887684684622807072900),(1215,34088216174613),(1216,468429891281420293),(1217,224855832395784),(1218,468430992873914404),(1219,468430991464718404),(1220,109406776229896),(1221,53332421550148),(1222,9408974510600371904551),(1223,507923),(1224,572010485097603104),(1225,140204712845502),(1226,1148557008100319422),(1227,3837386691975785865248),(1228,1148540514956067020),(1229,5570543638),(1230,1139544860908814523),(1231,1648378493358686271),(1232,140204712845505),(1233,468430988847120392),(1234,8117540287063797440645),(1235,563017029805285453),(1236,53332488609824),(1237,27490542338055),(1238,121501739794452),(1239,1148524020469465248),(1240,218256413868036),(1241,2361457992901419450412),(1242,1819524072674279468),(1243,218258762539014),(1244,9408974506756511072358),(1245,999917878961037335),(1246,4648867771589467684908),(1247,4648867771589669011500),(1248,574473697957081921931403395206),(1249,68726054076475),(1250,68725651243067),(1251,30224768984008543076139012),(1252,53332488618049),(1253,9408965508355497582782),(1254,14429642884),(1255,69827176046639),(1256,46731995906053),(1257,68725651284027),(1258,9999482888),(1259,116561924366471),(1260,56629211316271),(1261,136904701567189),(1262,27491079413798),(1263,4575283472122610548780),(1264,4575283472122811891756),(1265,3837377684776262672452),(1266,30528771529027799841030148),(1267,139103590383803),(1268,486445941139406933),(1269,869298093988085920),(1270,56628204453895),(1271,167679415926828),(1272,2361444477154332344336),(1273,1148557008100319413),(1274,38385756176707584581222416),(1275,468430990793490473),(1276,69827377741889),(1277,140203236507838),(1278,1139548157161939118),(1279,55531042111529),(1280,31131979902594524645572612),(1281,3099287203109908037636),(1282,468430992672809039),(1283,73752518749803148616515732),(1284,1783495277937418316),(1285,106115557138556),(1286,468430992672694351),(1287,1121517267924459668),(1288,77078097870501145153880262),(1289,1135029716073300092),(1290,1148545463832150192),(1291,486445941273698372),(1292,57177356419108),(1293,4575283473772683313196),(1294,468429892825489444),(1295,307037240588845604124800106500),(1296,140204243140780),(1297,1824027674583752780),(1298,69827243286566),(1299,2028456379463271964571826162647044),(1300,53332622827552),(1301,9408961004756541432034),(1302,563017030878896181),(1303,131407076188294),(1304,4161232934),(1305,140204712960220),(1306,139105000005852),(1307,139103590645979),(1308,140203236270257),(1309,1067410293070250052),(1310,1067410293204492356),(1311,9408979023550479794357),(1312,139102986404013),(1313,609136020532996765652402487430),(1314,136904567357624),(1315,1139547609419669688),(1316,53329065574417),(1317,126455112474729),(1318,468430992404308006),(1319,9003056068993060610221),(1320,9003074085041173471396),(1321,1121526065091354820),(1322,136905708314808),(1323,140204444524728),(1324,1121527164602982497),(1325,1121530463137865912),(1326,4575283472122610548773),(1327,1148557009912316094),(1328,1139540463198052540),(1329,563003285842878496),(1330,563000535318634528),(1331,52232909922324),(1332,1013431976714690720),(1333,869298094323605664),(1334,9003002018649834406021),(1335,9187469459386929922181),(1336,56628204609558),(1337,53330676203540),(1338,563009333223759925),(1339,1013431976714305681),(1340,8301967182757513920662),(1341,53881573187643),(1342,67076786634805),(1343,1148548761964372158),(1344,140202833731774),(1345,544974042382540808),(1346,40546159957508599493538202699957608612),(1347,140203706294462),(1348,17114456254),(1349,55531041890345),(1350,140204713099439),(1351,69823350931504),(1352,2147647505),(1353,1121518367436087446),(1354,436896998315532341),(1355,9187347846801680384148),(1356,1121530463204991192),(1357,69823350931488),(1358,9335174021313602404500),(1359,136905574113496),(1360,1121530463137865944),(1361,1121531563521908952),(1362,1148541614534819985),(1363,9076798002144061571207),(1364,1121518367436087431),(1365,1139547610493419735),(1366,9076838537839242788999),(1367,1121530463204942039),(1368,1013430876934611104),(1369,140204444541154),(1370,604186074354943536045479108789),(1371,139104127328388),(1372,5838979125),(1373,5838733320),(1374,1130525566757953671),(1375,1040457422433755271),(1376,1139516820744904864),(1378,9408852908468806017232),(1379,1013428677374501024),(1380,1071986467646464175),(1381,1139536612960837796),(1382,9408852908469007302810),(1383,140201759989950),(1384,1139544861982818515),(1385,1139529467276435661),(1386,69823350849558),(1387,9076798003793396162695),(1388,563003285440045109),(1389,1121531562716307637),(1390,81922005409845),(1391,1062977070777794597),(1392,1062977069301235887),(1393,1117020816129425449),(1394,1148545462288638128),(1395,609136020754362200886062203014),(1396,9076798003793396162710),(1397,125907236135081),(1398,5839142919),(1399,1139547611432681641),(1400,9335065929974743187652),(1401,1148557009039925461),(1402,1139547611433066680),(1403,626473226745202394264494555204),(1404,562985691710398496),(1405,51682885287958),(1406,1148545463832068262),(1407,4685878361574743728172),(1408,9334921800490532847776),(1409,1035953266741813289),(1410,1148541612991152304),(1411,563003285440069692),(1412,6308945982),(1413,9335178535359059845294),(1414,47834259169287),(1415,69825498636373),(1416,136904701386933),(1417,53330676359190),(1418,122601385639958),(1419,1067410293070250020),(1420,1148557009576632508),(1421,1148557008301646014),(1422,9002961468658854166676),(1423,1121522215525195945),(1424,6308946005),(1425,140204712845375),(1426,140204712976574),(1427,490949539357368390),(1428,27204004159657838140555282),(1429,140200484135007),(1430,123153825849429),(1431,9261373532570748764310),(1432,631423777755100336306609701014),(1433,572025879535558743),(1434,9076798001593970114583),(1435,563003285440184340),(1436,139101174489277),(1437,69825901371479),(1438,9261364524271848161428),(1439,12839492372788973043793),(1440,114905475432480),(1441,53330676514864),(1442,9372008966515296960686),(1443,116561924366501),(1444,1139538264174731440),(1445,1148553159809417339),(1446,1148555360644874433),(1447,98961885667369),(1448,55528894308372),(1449,1837521980522930254),(1450,3837386693622100205606),(1451,56631627259945),(1452,454892702778163205),(1453,55531511930965),(1454,1139538263033618577),(1455,76473782561670207231377428),(1456,76473561164710336339083428),(1457,139101979844796),(1458,56631627538473),(1459,105559626162198),(1460,6912925781),(1461,5838807060),(1462,121510263562405),(1463,76473745614135025456545976),(1464,6912925715),(1465,614076594583995997694806630453),(1466,4094124070),(1467,468430989384081446),(1468,495453140528439383),(1469,5838635016),(1470,67102024384000184250007604),(1471,51682885648403),(1472,4649011904371877331020),(1473,9408839397120100843670),(1474,468425493705162760),(1475,563017029335531597),(1476,5839167541),(1477,6308945958),(1478,140202632265839),(1479,9408852905719624155286),(1480,53332421533776),(1481,1139534415213011140),(1482,1148557008301686965),(1483,1040455223477985427),(1484,69826370846742),(1485,47834460594229),(1486,544991085618315332),(1487,46733271195701),(1488,1148557009912447198),(1489,9335174032859279843512),(1490,136905774579814),(1491,1819489987612450848),(1492,495453140527923222),(1493,69825901010991),(1494,9408979023550479843517),(1495,14227513365),(1496,105565801316527),(1497,454899300049502253),(1498,1783478785128718412),(1499,1648378493358686257),(1500,1139536614571671721),(1501,12818505781),(1502,140203236565158),(1503,9076870068535266394247),(1504,55531042127892),(1505,56629010014249),(1506,468430989316923400),(1507,46732801130504),(1508,75264118773202451481403598),(1509,56631157776425),(1510,463926290513526825),(1511,572018181947047958),(1512,68723436593172),(1513,468430991934488644),(1514,1148555359906750654),(1515,1071984270166507591),(1516,4095636594410358423596),(1517,116561924366485),(1518,76473561146694288359989301),(1519,604186074354943536044875022504),(1520,69825498636353),(1521,53330676531248),(1522,69825297104934),(1523,47833453936662),(1524,5839044670),(1525,69824827408449),(1526,9335065929974877429893),(1527,8412724196295184293984),(1528,468429893160902701),(1529,562985691710398512),(1530,66527366086697),(1531,4685941425713019625513),(1532,468430992404308009),(1533,30225285519868054475153412),(1534,68726725238869),(1535,1112492474403037348),(1536,57177826205732),(1537,6912925758),(1538,126457663250599),(1539,2398315446753254703125),(1540,69827377856572),(1541,454896551270432809),(1542,68723839246372),(1543,50583374045252),(1544,46733808074805),(1545,468429893160738821),(1546,69823350775825),(1547,116004651442196),(1548,55531042127925),(1549,31131979916107522685370389),(1550,261234070107906052),(1551,810742502202318997),(1552,2147647507),(1553,68723436593188),(1554,572024229798355023),(1555,3099363781346339233798),(1556,14905203422929881440260),(1557,68725584339012),(1558,68726255476821),(1559,3837377666631099293704),(1560,468427692728123400),(1561,3837377684776531107872),(1562,218255205761028),(1563,14811038588914363713847305),(1564,69826370871355),(1565,1842033274382549031),(1566,563017030879060045),(1567,17531121683047830522052612),(1568,68726725271643),(1569,68726724976693),(1570,563003284097843253),(1571,30829748429675369062522886),(1572,10847144917140509089798),(1573,8523409194030192042134),(1574,11207688214),(1575,554003234286264358),(1576,468429892758446116),(1577,31435797966661147397955637),(1578,563017030409134125),(1579,468412297619251205),(1580,140204712976559),(1581,441403896880578610),(1582,572025878461669447),(1583,572025877991931983),(1584,68726725025851),(1585,10773348932546904498180),(1586,140204712976609),(1587,55531176370196),(1588,4501469469831491633191),(1589,139100905971776),(1590,222104771739692),(1591,626472015457704107058121146420),(1592,69827176546369),(1593,139103590645886),(1595,292763115857453076),(1596,4021858607171692167176),(1597,9076838540037124907174),(1598,140203236565190),(1599,1783494178157273166),(1601,9335083946571133788180),(1602,140204511649982),(1603,1639370194458026028),(1604,110016861721360227189096492),(1605,495453140528185385),(1606,869299194305134752),(1607,1099008066954502340),(1608,222105711403052),(1609,69827377356839),(1610,29017724957491957525372972),(1611,123709958094993),(1612,123708011618473),(1613,10805051408),(1614,67623992074276),(1615,4021678471983831351342),(1616,12953329760),(1617,9150620954450769625110),(1618,35735604437000),(1619,9076843046387410395302),(1621,123709823770784),(1622,8744770122915042140320),(1623,1062963875161702575),(1624,76472860120867794385805481),(1625,140202699505868),(1626,9335151505515360886948),(1627,122602459422802),(1630,3320796782122099712006),(1631,53332152950804),(1632,1013416031379914917),(1634,4362256401),(1635,1008928926910283980),(1636,76473782561646574644428976),(1638,76473819464163364680597673),(1639,139103322218702),(1640,626473226745170871822795079840),(1641,572025877991907393),(1642,1476558855),(1643,1044962118283944007),(1644,1121523315305283753),(1645,37782363340203724858834988),(1646,4648867771589668995111),(1647,55531176370229),(1648,12684271669),(1649,69824827367477),(1650,1121531562514907305),(1651,9187523506980572004536),(1653,38083524784862568810586134),(1654,31131979884579026288918532),(1655,131406270963916),(1656,114905944997956),(1657,139104127238318),(1658,1139536614571450532),(1660,123709689569486),(1661,15101280465),(1662,4575080794195117850661),(1663,4575080795294830805029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755182,get4 s2755182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56c431c21d04b9 0x1eb422a8b729587 0x5843994b73818e 0x32062dd879498eb) (w 0x323243fc14710fd 0x318c3d94ca9856e 0x12ec40a4cb9917e 0xbea25dc03d0fde)) (q (w 0x33ac55c42fb8146 0x82c06387b3117e 0x26b45dc4b7d96fa 0x20561d4881505da) (w 0x1d621c0c4710701 0x25024d6c16116e6 0x8042b2857b0ab6 0x180c4ab875707fe))) (q (q (w 0x141c26d8b8909fe 0x26b401e85130a1a 0x279c1f943ff8782 0x9440978a848acb) (w 0x3ec17d87b692af 0xa6c1e084db14d6 0x31d401e850d0a26 0x11345be42fb87fe)) (q (w 0x31d401e85071642 0x1e621ffc60305f6 0xa6c12889570c22 0x13fc26d83ff0b7e) (w 0x31d401e85130a1a 0xd2a17dc3c105f6 0x248c2bd85f70ab2 0x13340d481a316c6)))) (q (q (q (w 0x14dc25784cf17be 0x14243b287670b76 0xffe27f815b0a1e 0x1d3425dc0af0975) (w 0x136e17d81610ed2 0x1cec26d88150ec9 0x5843b4803d07fe 0xffe17d874d015e)) (q (w 0x17340c888bb03d1 0x136e29e858283d3 0x1da4308c50d0079 0x1d9a40ac16105f6) (w 0x133c25789ad8a0e 0x14dc289873b025e 0xf427f88150eca 0x16fc0b082fb0ed2))) (q (q (w 0x1694017416187fe 0xbee1628258805f 0x15ea1ffc2c10321 0x15ea40ac53f034a) (w 0x14144254a6b8392 0x2a161568bc29097 0x29aa5b9c5610af1 0x45c4284a6b83a2)) (q (w 0x83e107822696fb 0x248c5ef81a9099d 0x14dc2dd859d0b3e 0x68c2674b898a42) (w 0x4fc66b41a397be 0x1f8616087e098eb 0x12fa51dca3b0af5 0x333a409c4251026))))) (q (q (q (q (w 0x70e30b84970386 0x21c42678b63168d 0x14dc2d989230b4a 0x2ec5af4cbb8a42) (w 0x18542d985370752 0x185633183c11976 0x1d0a5afccdf0e71 0x18565a78b5f0c2a)) (q (w 0x1cca528c51514a1 0x11c424f46158c2a 0x2d3e326841c88e3 0x2d7e30c85a517bd) (w 0x372661c2ef0445 0x404473405380a6 0x335e13682a09997 0x88a66fc1a909a9))) (q (q (w 0x15c0b74ce98222 0x2e0e23a8b8280af 0x2fb25d1c5cb1745 0x181c20b4bed8806) (w 0x181e2da8aa0882f 0x8ea369c1090da5 0x16ec65a423b84a2 0x27ce23f89f29543)) (q (w 0x2f225e2c5091789 0x174432d4bc9880a 0x1d6e637875a8cb7 0x2dba2d1c5930b45) (w 0x170c4ab4b6f8a42 0x2dde0a58b7692af 0x1aca064c0050191 0x16ec66846b38562)))) (q (q (q (w 0x19ae131866a98df 0x17842638a6f0611 0x10242d083d706ca 0x23e42ce84430c32) (w 0x140c5bc43658b66 0x23e62e48af4898f 0x24a4152844d1611 0x2dba57ac5f5164a)) (q (w 0x5825b7ca550b3e 0xb044fe4b79997e 0x32ec1178a50996b 0x23e463387430a6e) (w 0x32fe5b585b30782 0x2dac65f8b690e89 0x2a543c84cbf8c2a 0x17e46794a958eba))) (q (q (w 0x1342668c61d0c3e 0x16cc1214ceb860e 0x17d42e386030eb6 0x90e6338b790e6e) (w 0x200a3adc0fd1521 0x70c382480389fe 0x1d5465d85b31532 0x2c3c3a98b690eae)) (q (w 0xb141e08ce318ce 0x32fc12181611006 0x2c7c633872e8387 0x70e1e08cbf0386) (w 0x1cca121c2a51785 0x156c42741c38386 0xc1c1cf8b630af2 0x12bc52884cd026a)))))) (q (q (q (q (q (w 0x200e29b85bf0a2a 0x17d462c8cb51649 0x2c7e08a82269533 0x1cc25b1c05f1949) (w 0x102c54f80c7124a 0x16fc1d483c107c6 0x31662a5897296f3 0x24225bccb790c29)) (q (w 0x2542484c5bf052e 0x1cca4a8c5c70b7e 0x158c5154b7996f2 0x1c3a515c4af0a2e) (w 0x329607d80fd14ee 0x11345ad80dd084a 0x1cbc06381610f5a 0x1eb65bc872300c6))) (q (q (w 0x31c49288030e61 0x18545bc83a90782 0x2ec0e146158f5a 0x1eb62d988408387) (w 0x70c12a827311ad 0x70e39985b30c2a 0x2c0c3a185010e89 0x144c28687428c2b)) (q (w 0x1d2c284879e9007 0x230e16488c29607 0x20ec5f28c750c65 0x16ec57b483b88aa) (w 0x119c2504af78a6e 0x200c01e4b79887a 0xab441d4cbf8386 0x33ce2ce8ca69077)))) (q (q (q (w 0x213c2128a6b146a 0x133417687e5078e 0x33de29b85bb095e 0x12bc52881a917bd) (w 0x16ec27f8a4b0353 0x33dc5254bdf8a6e 0xea465f87e517be 0x1f960e1803d09fe)) (q (w 0x11e44b0888103d1 0x155c49482c103e6 0x2a540f4c5f5164a 0x70c01e84ff02c2) (w 0x14fc3dd4bdf8fca 0x2a3416089610322 0x1f940b08a95164a 0x1cda3ddcbdf0b3e))) (q (q (w 0x108a3ddc7bb18ca 0x14043cf4a9581c6 0x14043ab4bdf8f32 0x1fb43c54c658eaa) (w 0x12ee25d81c28fdb 0x12ec65fc5070f25 0x70c01e87bb18ca 0x1eee41d87528977)) (q (w 0x1d52308c6110385 0x58425d861119c6 0x133417680728977 0x13fc25785bb0a6e) (w 0x1d72039c1c3007a 0xea40f480730f76 0x12ec3f284af02c2 0x1ce0e1803d09fe))))) (q (q (q (q (w 0x1cc3828445060d 0x12bc52884cd0262 0xb1401e84ff0782 0x16ec3f281c302c2) (w 0x2142039c4bb0a6e 0x21b42c141e984f6 0x1e2a308c2d503b2 0x1f1c25d47058a0e)) (q (w 0x12ec28387568977 0x1ce0e1803d00e6 0x12ee0e1888d0079 0x12ee25d8a9900e5) (w 0x23c23ddc4251065 0x1fb43dd87c78752 0x58401e84bb17be 0x58603987e50386))) (q (q (w 0x2c3c25dc50d0f11 0x5860e18161007a 0x2bdc4278a8d0e6d 0x169456582ed0b3e) (w 0x1cc1d4812f1542 0x58659687e502c2 0x16fc427899d0321 0x1fb62868cbe8f77)) (q (w 0xf441dc50d0e5d 0x32c41a5486d8386 0x10f422285a51246 0x21b40978cf51542) (w 0x1ce3f2807302c2 0x5862d285970c39 0x1f960c2827d0d09 0xd2a376c1170dd9)))) (q (q (q (w 0x129c1be8ad316f2 0x21b622180fb06fb 0x145429b81a90fe1 0x23c6223834a911b) (w 0xa41ec499d887e 0x17d438487c48053 0x9f430243d98b7a 0x2a860ed86568e13)) (q (w 0x69e17281a705d5 0x5ec01181ab0279 0x2b2e12b8272827b 0x2c2a569c4430e51) (w 0xbe44034af78b4a 0xc22403c12116b2 0x8341124b2d86ba 0x152c5eb8be896f3))) (q (q (w 0x31c62680c71732 0x2f7e156851d17af 0x98c0de8055043d 0x92c1268b7b1052) (w 0x87e063820b0fde 0x1c92626c3b10cfd 0x31960ad84d9043e 0x221457d8c750fcd)) (q (w 0x1fbc0af821e98eb 0x1ce20afc0c70416 0x31945bd815f16d6 0xacc626415f89b2) (w 0x31c5848afb07d6 0xa0c1e18228989b 0x11540638c748453 0x319614a83f28787))))))) (q (q (q (q (q (q (w 0xfba63ac51b0785 0x32941684cb1807e 0x32fe2fb834a994b 0xb42180c3010695) (w 0xddc34a4cf58202 0x1a561f787e7100a 0xcda67bc0fb01b9 0x3140294d01869e)) (q (w 0xfac0e287b080a7 0x1c9a062c6950fce 0x1a0a34ac0c70986 0x154c03186f9185e) (w 0x145410881410eaa 0x93c5cc845b09fe 0x1ce42448bd70496 0x1a543a682ad17be))) (q (q (w 0xcd234ac0c709b2 0x1ca42de83df05da 0x1cb456984a30716 0x22141f780fb089a) (w 0xd401f83a701ba 0x1cc0ad867f161a 0xacc10580c7049a 0x4445134b0d9572)) (q (w 0x9ec1118723022e 0xfc4424a278416 0x11540638afb189a 0x3ec65080dd00c6) (w 0xacc1588a2705ca 0x2c3412e8ab9054a 0x2ac06380a309b2 0x57e34a815f014a)))) (q (q (q (w 0x31c57d8cb11899 0xa541f9893c8d2b 0x69e08581a7053a 0x5c20afc15f0e49) (w 0x10243964a27980e 0xf0c2d98a9f17bf 0x1cc394815f0a36 0x16cc2048a9e82bf)) (q (w 0x30be0af8736980f 0x30be6178bbb1649 0x23c25d0c4811741 0x1a8c58584790902) (w 0x17342fa8b251252 0x1cc3fa874f0d47 0x57e617815f0eba 0x11643a7c3af07d5))) (q (q (w 0xec61d88b7e8feb 0x23c6159814110b1 0x256a065c0cb1355 0x16f437686fd0146) (w 0x17e429f8ca88dfb 0x2bc24d5c61d0c3e 0x16ec5284b7f8612 0x26742ae857a989b)) (q (w 0x32a651985370a46 0xd2c263836d0aa9 0x29432687010dbe 0x1a4c31280d90156) (w 0x12ac55c84e7123e 0x804654872f0a02 0x1dc3ec4ca9818e 0x3fc173870f1282))))) (q (q (q (q (w 0x93409f8ca901f6 0x31c15f820b0402 0x1f661058a7080ef 0x1cc43ec80770e45) (w 0x1fe431d4077818e 0xd2c4ce84790fa6 0xafc54486930b7a 0x187407182a08ff3)) (q (w 0x168421f842307b2 0x16f454486390696 0x32a62fa86930d1e 0xbb45e9c38b17a5) (w 0x28c1ee81a50afe 0x205413d84ff1052 0x14fc2ae87e90f72 0xb0421f81910696))) (q (q (w 0x1a3c3ff8ca91616 0x8742de80770ece 0x6a203bc6930bea 0x5c20d4c5370a2a) (w 0xb8a1eec1170a22 0x31ea658c20104a2 0xa7c0b087bb0b3a 0x8e263dc29b1002)) (q (w 0x1352681c2510252 0x16a468148439086 0x9446588cc9056e 0x1cda658c29b0402) (w 0xb045444d038ff2 0x34164fe834b0583 0x64238ec0610e39 0x1f743ff899d0582)))) (q (q (q (w 0x1a4c160c70b0d1e 0xa7415c8bac9a0f 0xf7c005896e8573 0x15fa04ec09d0436) (w 0x33920d2c53f034a 0x2a246594bad84ae 0x17d42de8b0b14be 0x297e2e38a8d0d26)) (q (w 0x2674546c55d1741 0x150c1a54a5f94be 0x17d41618b0a8a87 0x2e864b783d68587) (w 0x32ce2de861914de 0xadc10280a10e1d 0xbc4ce40a18a7e 0x228c050861f0c36))) (q (q (w 0x1cbc2de851b022e 0x1c8c063887f0e62 0x33bc2bd402f8416 0x169449182db0b06) (w 0x111c2ec83cf099a 0x14845c48a55087e 0xbc2de86630a6e 0x28659d8798805f)) (q (w 0x14dc3e683cf10e1 0x16842eb8cb285b7 0x17dc18045d78b3a 0xc02451ca351772) (w 0x294c2ac83cf146e 0x16f454f853714b2 0x9062e38240946f 0x171c2fa86e91105)))))) (q (q (q (q (q (w 0x2bd43a246e98e16 0x90406383a511ba 0x132400f42418dd2 0x7e14d82530bba) (w 0xf4454b85a91991 0x7c484896b07e6 0x13262de829b04a6 0x148452a859f05b5)) (q (w 0x1c9c129801f0992 0xbb437b401f8b7a 0x13262d3852b07be 0x169c2c68b170c31) (w 0x110c2de86fd1816 0x132430e46e9822e 0x28c374827b14c2 0x132622185bd0dda))) (q (q (w 0xdf622182dd06f9 0x69e22185bd034d 0x16f41ef80a31905 0x29a41c4857e8dd3) (w 0x307c1ef43898736 0xfcc65744d589aa 0xa82376c2951282 0x21fc3c942a184de)) (q (w 0x1bf623289288def 0xc4437482ed1199 0x28cc3ae874b0f3e 0x169c2de888d1496) (w 0x1ffa374c443146a 0x42c655487f8902 0x223640085f70696 0x16f437284cb07bd)))) (q (q (q (w 0x13ba265c8010b4e 0x169c14d85bd12b6 0x14f444644ef9002 0x1b96221829b14c2) (w 0x223639b84431729 0x304a466c0c711b9 0x110c63949098a22 0x294e4a08cd092b7)) (q (w 0x64254bc2bf1511 0x17e40bb896115c2 0x2b8629185370b4a 0x174c28e815309ed) (w 0x12a410d83210b62 0xc2425f800b0012 0x89405183df05da 0x186430e852b04f6))) (q (q (w 0x16f41a385f70772 0x15fa005c18f0886 0x2c1a5853d073e 0x27409e400b8402) (w 0xee430c85b10ad6 0x27622185bd0bee 0x2941588a011619 0x28c090811d1572)) (q (w 0x298413d82250446 0x174c04e834b0a7a 0x2c2ad81d10962 0x63c10083e30416) (w 0x16f42218a53036a 0x2e392872f0c4a 0xf8404ec53d0695 0x1ffc0c8413d8dbe))))) (q (q (q (q (w 0xee42328acd04de 0x110c1ec85bd0fa6 0x108a0e8c6930696 0x187429f84670542) (w 0x16f42fb83b90c32 0x131c3cf426f8886 0x2d242bf851d0a96 0xe7c30c85f912c2)) (q (w 0x1e64137834b0a7a 0x74622185bd03a2 0x18ea137c67d0df5 0x15741ec846f19ae) (w 0x1cdc22185bd0fa6 0xc5c20d88048543 0x1c0c37d86890182 0xbe417885550df2))) (q (q (w 0xc4425f8b710fa2 0x2e543cc879f0956 0x160429584ff0a3a 0x6d40f585610afe) (w 0xa7c1cd836d0f76 0x2dfa060c4430542 0xa8622185bd14da 0xbe651a8ae11145)) (q (w 0x2382184c14711c1 0x25a218bc1470622 0xf7c2d083a7162a 0x2ae441482a50146) (w 0x2e321a3c0c70b7a 0x31c5f48899054a 0xf662d083de8773 0x2ad21f0c09b0171)))) (q (q (q (w 0x1f343f886630b4a 0x11962908537146a 0x1d32237c3110f15 0x169c150456b8992) (w 0xdf4530861d0a7a 0x2bc21bec4430b7a 0x298430e896f0b4e 0xd92118c231016e)) (q (w 0x32dc24f42fb85f6 0x2a7409e83a70736 0x11c22d0c4090886 0x4f6221813d0736) (w 0x8c622185bd0461 0x21b403189d50b41 0x175c2ec882308e3 0x10242de83650886))) (q (q (w 0x16743ef45a18e86 0x174e2218521146a 0xc042a18ad115e1 0xfba2a1c4430b7a) (w 0xe6c56345d9889a 0x1f3629f857e8cc7 0x1eea402c0ab100d 0x156c66787bb853e)) (q (w 0x24341f448238ab2 0xfa60a383110a26 0xee606385d90771 0x2d520b9c17311f9) (w 0xf6446d45d9828e 0x185c25f82c305da 0x2b3a1ecc5bd0a56 0x1f142bc899d19ae)))))))) (q (q (q (q (q (q (q (w 0x205441480a307b2 0xffa1ecc21d04f6 0x26741ffca8910fe 0xf643f4861d0a7e) (w 0x16f425584c70a96 0xf6626c8a4b0bea 0x322c52682a51655 0x1d0c18881471786)) (q (w 0x175429487f907b2 0xb0a1ecc4d91496 0x24a45928481133a 0xf642fa85bd0e62) (w 0xf665b287228587 0x1f743ff843f1a09 0x1a4c2fa87570d1e 0xf662de83d90d46))) (q (q (w 0x1a4c1ec82c10ea9 0x91c3d842c18586 0x23ac52687b50f4e 0x17643a083e30e96) (w 0x57c39842c38a02 0xb0e16082c3043a 0x1d0a1ecc15f0f25 0xb0c3cc83d907d2)) (q (w 0x1db2161c2c1043a 0x57c3ab43d99a06 0x62c0f8802087d3 0x169c05b8ba0897f) (w 0x16f440084ef0c3e 0x4643f144ef8536 0x221406283eb064e 0x13bc212848d018e)))) (q (q (q (w 0x2aea193c50f08aa 0x103c1938063074a 0x2f2c2ea83e307d2 0xb041ec84550e46) (w 0x22ca161c72d0586 0x2f942c281c11826 0x1fac1d887b10c66 0x1c8c39b8455055a)) (q (w 0x1cb416082c30a1a 0x1fe43b342c18e5e 0x1d32161c5f51252 0xf62193c3d90ff2) (w 0xbb41a343d99a0e 0x2a2443f8cb4868f 0x1bb21f4c99d0bea 0xc0427f84ef97a6))) (q (q (w 0x13545af874505da 0x17dc14e829b0352 0x28d43f885a50b4e 0xc022bcc5370b7a) (w 0x1e7c58182ed09de 0xa7414d81a909aa 0x1fc42d285a70bee 0x180c2f18a33146a)) (q (w 0x14dc25985bd00e6 0x1b3c2cf863889df 0x88c5e1810f054a 0x1fa413d820b0586) (w 0x1dc1e785bd0a6e 0xb0e22685f51252 0x167c15c8bf90ecd 0x82c111810f0d9e))))) (q (q (q (q (w 0x6a403b83cf04f6 0x14dc2de87e90586 0x144c19384ef0e6e 0xac4661407787b2) (w 0x9ec10580cb0762 0x28d42f286310fe2 0x33c2161c07708aa 0xfcc176857f0e1a)) (q (w 0xa6c14e81a909aa 0x16943f885370b7a 0xc9e51a85f90b4e 0x15fc0f883970e21) (w 0x1eec1d284910716 0x152c16183270e9a 0x14dc51a85e50c5a 0x2672161c07708aa))) (q (q (w 0x15942bf43278dda 0x248c2f2862d0a96 0xc9e22a8537064e 0x8604581ad0041) (w 0x12341c583270749 0x11541618425091e 0xb04391851300ee 0xe2c0ec857e80ef)) (q (w 0x152c080849105aa 0x8d41ef408b8c5a 0x15fa0d6c5bd129e 0x14dc04542359682) (w 0x1fc413d8a350bca 0x2a22045cc7308aa 0x1cdc4ce87310486 0x8742de81a90e46)))) (q (q (q (w 0x1fa439b41a98116 0x21ec29b85bd0352 0x1c920d4c08b084a 0x6a4045873707d2) (w 0xe740f880208487 0x2674387884f00f6 0x237c07d81030e4a 0x642010c447084a)) (q (w 0xe7403c8133097e 0x1c944ce870f1086 0x16a446f80fb0206 0x8449189e70b4a) (w 0x109422381a90486 0x14dc2de80770116 0x642010c72d0582 0x31ac392407783e2))) (q (q (w 0x6a624180208117 0xfaa02dc05b11c5 0x1cda121c3af018e 0x267c31642c188aa) (w 0xc9e2c387b10587 0x18421d8c0fb05d1 0x28cc491842504f6 0x13f21e7c5370bea)) (q (w 0xc441dc43d98b4a 0x2ae41528ca887d3 0x193a223c21d0ff2 0x1c9225fc0ab014a) (w 0x36405187270476 0x7fc387423b818e 0x22c39382bf05ce 0x111c11d80fb01fe)))))) (q (q (q (q (q (w 0xebc59f41ff8352 0x8ee248848f07d6 0x155444c83e518d1 0x8ec229844f0be6) (w 0x86432686f90da2 0xa9c44a867f0c8a 0x93405580a50556 0x31c5398ab901ba)) (q (w 0x6a40ad80730c06 0x4040ff820b0c4a 0x2674419423b83fe 0x263c1528a890e4a) (w 0x37444a80131406 0x7fc11d80c714e6 0x7fc08080730352 0xc9c137814e83ff))) (q (q (w 0x1cdc3f3837709c6 0xfc1f581a902b6 0x2bec0de80c707de 0xb0406381ff1612) (w 0x1ec0eb41a983fe 0x1d9211dc56103ff 0xd74266426f8a1a 0x13741f742c186c2)) (q (w 0x14043b2436195f6 0x141c39843e58ece 0x1cda26ec1a9088f 0x13740af8d070786) (w 0x1e7a0d4c1a909fe 0x69c01043c38a0e 0x1d920d3c5d504ba 0x840d3873b0ad6)))) (q (q (q (w 0x158465f41a78c2a 0x169c150849d0b02 0x1d9a12ec1ef1692 0x13be39d84dd862e) (w 0x69e01081a70dca 0x1d043c485d90ea5 0x2d943aa456b8f16 0x1cda2c2c7390eae)) (q (w 0xc4406383b90986 0x1bda2ecc6150e8a 0x15ac2c285d90992 0x2faa2b5c6150352) (w 0x17663a285858622 0x22342ec83e70e61 0x69c2b586150042 0x15ae2bc873a834f))) (q (q (w 0x15e63b387d90e99 0x42c26a8cab0601 0x31c2b58579053a 0x169c2fb85a514c2) (w 0x110c2de85370c32 0x13ba2b5c021034e 0x14dc530856b0536 0x128a277c021034e)) (q (w 0x764226838919f2 0xb4407d8a8f0fd6 0x1794530827b055a 0x16f429b86190bee) (w 0x840d386e90886 0x3ec1c4456b89de 0xab454782d103b2 0x15ac4ad81ad0602))))) (q (q (q (q (w 0x9ec2d385f709de 0x842218a610c32 0x862de81a70a6e 0x1cb20d3ccdf09a9) (w 0xd1c50b41a98352 0x2bcc3e9852b04f6 0x6b639b84430b7a 0x294c005813f0475)) (q (w 0x31c55c824d054a 0x110c2ea85bd0416 0x1e62005c21d0402 0x2e00581ad07d2) (w 0x1c920d6c70d0771 0x1fb4010800b1932 0x18ac3b6400b8352 0x31c5f483b90f6a))) (q (q (w 0x1d941f284c70622 0x266c492400b8016 0x2dc44028a008477 0xd1e005820b1766) (w 0xd1c44681ad0eb9 0x12ac27381a9054e 0x8740e841ad8016 0x6b460140c18182)) (q (w 0x22340608754835b 0x2c0d482c5035a 0x1744c040c18042 0x74600d8336835b) (w 0x1fb400585850181 0x30622182f88017 0xd1e44c824709d5 0x2fa444c862b07dd)))) (q (q (q (w 0x3040d44389818e 0x1f92005c0210016 0x17419b4021841a 0x2e0436c864505e6) (w 0xfbc1d7837908be 0x31c48f83051132 0x1cc2060cb710622 0x134190400b8016)) (q (w 0x2a179c4f309ea 0xab45eb43e582be 0x6a444683e488bf 0x7bc12e82e6898f) (w 0x1c9c221829b1002 0x2c2638bd7054a 0xf940d484430f76 0x974265872684bb))) (q (q (w 0xf940d48443053e 0x132e44681a884bb 0xab4584844d1949 0x97c4b5827b0996) (w 0xf940d484430baa 0x2dea12ec25d058a 0x97612e80a3116e 0x1a2265c18f0f75)) (q (w 0x31ec0868023008a 0x944560820102fe 0xa7c26588bb0e4e 0x6a4221800b0a3a) (w 0x131a011c25d07ca 0x974005851d08be 0x29ac67940238046 0x12bc51a85150a6e))))))) (q (q (q (q (q (q (w 0x110c011800b109e 0x110c3f881a907ca 0x1e6a005c0230352 0x2c3ca874716ca) (w 0x1d1c017873a8047 0x1d9a0bfc00b0e82 0xc5c3cd878b005e 0x1ce2017c17f0016)) (q (w 0xbc0bfc757062e 0x8e52f8022805f 0xf8c3a288eb1105 0x51c49b80a08353) (w 0x284671879e8143 0xc5c3a040a18352 0xbc01180a10f16 0x27bc0f2402382fe))) (q (q (w 0xbec1be873a805f 0x2c3a3840906ca 0x2c26487948143 0x13242d0417f8a16) (w 0x8c050817f0a16 0xdf417d87668143 0x2843cd840906ca 0x11c2050c0230016)) (q (w 0x1d643ab87390812 0x8e00580230142 0xc4400583090e8d 0x5fe120874a8143) (w 0xc5c1888741110a 0x28639880230142 0x2c3cd83170e8d 0xd94118813c8353)))) (q (q (q (w 0x28401181a90812 0x28600587328047 0x2c4a09ec21d02bd 0x31d401141a9818e) (w 0x5fa118c0a10e5a 0x57c118872d0352 0x57a0bfc0230142 0x8c050817f003e)) (q (w 0x7c6038022803f 0xac4318401f8142 0x101c42040238bde 0x5fe0578cca82bf) (w 0x6a61db840307ed 0xfda118c5591285 0xe9c20042418b32 0xa7e41b83c884bb))) (q (q (w 0x50461f42fb84f6 0x29405589b10613 0xfc4279437d8416 0xa4c1f943e589ea) (w 0xa4e482890f127a 0x28f21f8c6df0eed 0x18643cd82f50a06 0x28d42c985d10f2a)) (q (w 0x1e0c40c80e715d2 0x12842fb83f100e6 0x140c50b43f1887a 0x1e043bf83f385ea) (w 0x2a7c51a85751556 0x10f42d986190a56 0x1b7c3b744718bee 0x186423885751556))))) (q (q (q (q (w 0x11c62fb843d0b66 0x1f2c3ba850311e5 0x1b7c54f871300c2 0x70c2d9838b0c06) (w 0xfc42d9861908e2 0x1284084849f0bee 0x2c39441c3887a 0x642238c07307e3)) (q (w 0xfe42e88c0503ae 0x15b4395834915d2 0x39c07580e90aee 0x12840e1847101c6) (w 0x186430e81af093e 0x1caa071c5f7087a 0x70c23880e31032 0x39c1fd872a81c7))) (q (q (w 0x38c2c985990846 0x12842fb81c308e2 0x2a9c19140e3887a 0x3740ee833881cf) (w 0x3ae1f8872a81d3 0x38c07584030e51 0x6be14e8a4081d7 0x3aa0e1c0610e25)) (q (w 0x6dc0b840eb88ce 0x5c608b80631136 0x15fa1f8c2dd0c3d 0x11b42514423870a) (w 0xf2c295885c898f 0x1326608827b0c3e 0x9ec60882ed09e1 0x211a26ac5370c3e)))) (q (q (q (w 0xdec1a544ef8b9e 0x38e23180e289e3 0xc92120c5930481 0xc6c0f9432587ea) (w 0x4c06c41f38ac6 0x47c260401381ba 0xfd60ef8874823f 0x15ae53289d30d0d)) (q (w 0x36406f803313c9 0x145c279456d85fa 0x2ef22bac5c9095e 0x33a22bccc7d009a) (w 0x147466645858512 0x4d449588a88b43 0x178e0cd816a8bb3 0xf24019801712cd))) (q (q (w 0xce06c80df079a 0x37401a803709d1 0x25b416940378ca6 0x84401a884c8be7) (w 0x92c127801301ba 0x1d822f9c98f0be6 0x145c2694611807a 0x9e607e82788c2b)) (q (w 0x18ae039800b0ee1 0x3132347c0070e7d 0xd541a846a38a6e 0x1b3e3ed845c86a3) (w 0x2e62368c46b09dd 0x28344c346d9855a 0x1b962fa89228dbf 0xf22374c3750fed)))))) (q (q (q (q (q (w 0x1c3605486f7875a 0x311239cc37b0645 0x11ac043473b854a 0x1d0608589108e7f) (w 0x12823a1c35f0941 0x72c19047458876 0x172c20383f68397 0x29c056864c8e8f)) (q (w 0x1c620280708e97 0x1714212808107bd 0x1d36204881e87bf 0xa8a3a9c463154d) (w 0x9b6136818b057a 0x1e9215ec0a50c89 0x2ed42474755885e 0x9ce12a82728eaf))) (q (q (w 0x124a3acc3170f3d 0x8c23aec3910862 0x16dc54f42318636 0xa601680288f4f) (w 0x1c23d8c45307dd 0x18c4d14071876e 0x15401d80dc8f8b 0x1f6e03180e88fa7)) (q (w 0x1f8e2e8831b11fd 0x2ac221dc43b0695 0x66416a47e58882 0x15446847e98342) (w 0x201614083088ff3 0x20560f282a713dd 0x1852419c5131801 0xc0230ac5b5095e)))) (q (q (q (w 0x16cc640483788ee 0x2e94276857490bb 0x79c24944ed895e 0x148444741e7885e) (w 0x136e1d084da90db 0x3a43ac25715dd 0x27341df487b819a 0x2e600480b8877f)) (q (w 0x21fe255850b09d1 0xd942eb85270fbd 0x1ce425245d78886 0x220e23684a08e73) (w 0x10ea446c25719b1 0x10ee44189130fca 0x41c17448838806 0x226e1088308912b))) (q (q (w 0x228e15882b31365 0x296a459c5b51545 0x1340e548b78b6a 0x145c257857509ea) (w 0x13444b41cb8b92 0x93a026c4f309ea 0x25042b24575966a 0x1744118456583de)) (q (w 0x22ee29c8c8e8463 0xc8a468c34b0602 0x191a116c22d15ae 0xc8246dc05d00aa) (w 0x228a46fcc7d0af2 0x40432f48a3855a 0x23ae16389ec8cbf 0x215e2e788571275))))) (q (q (q (q (w 0x9aa424c4251091 0x11ec27748f38422 0x641e548fd8aba 0x8c247fc12705ee) (w 0xb0c31842318a2a 0x18b41bb83328587 0x1232482c457071a 0xf1a486c457071a)) (q (w 0x2ca248fc0ad12ce 0x25ea04ac41b012a 0x40454d49258b9e 0x2a4c04d800e9257) (w 0x66c262409b9552 0x2e600680b8926f 0x24ac49dc19705a5 0x250e08082ad0be6))) (q (q (w 0x37a3dec0ff0f79 0xc0c353494f91b6 0x65c2f9495b8b82 0x2c2c0e988468be7) (w 0x283a4b0c5f50c72 0xedc2028a6f0136 0x25a62de89608137 0x5de257851902ed)) (q (w 0x9e0138367060d 0x1fba15ec0ab0579 0xd9e47180ab002a 0x2a0a471c5c3149d) (w 0xef4435496d80c6 0x170c099854690d7 0x260637a8c868a8f 0x261e3bb80730f05)))) (q (q (q (w 0x6ec1bc8413107d 0xd6416786310c5e 0xa1441585e7145a 0x6e41a987f69337) (w 0x274c16a82d10c26 0x98c64f499f94ca 0xa6c35549a38c1e 0x2db435146ab8216)) (q (w 0x20f24d8c537191e 0x20ac30686e106b2 0x179c30784130bce 0x1b864a287ab06f2) (w 0x2bb2276c51709d9 0x344168483d8b1e 0x1cfe2e7873e93ab 0x27961258c490499))) (q (q (w 0x8643a583ad1781 0x15402e866f0cea 0x247e48f83cc8ceb 0x227a4dbc9b718fd) (w 0x93a44fcbb710e6 0x66430649ed818e 0x2c9a4f7c287059e 0xd461a888a506a6)) (q (w 0x280e3d581c50cc1 0x2a7a506c5b31595 0x12c1924a3d8b66 0xc9626c84ec8097) (w 0x1ff2276c2530ff5 0x165c57b47fb8b8a 0x176605b85d88ffb 0x11923a9c3bd0ea5))))))))) (q (q (q (q (q (q (q (q (w 0x143411944658b6a 0x16862ce85a08467 0x1f123d8c30d0f61 0x170c421450b8a16) (w 0x83e052820e8f8b 0xda0d3c5c1034d 0x2bc26440378a02 0x210e283879c8993)) (q (w 0x15f427a81c907c9 0x1bf62fd86fc87cb 0x290613d852b1811 0x169444e81c909e9) (w 0x33ec44341c98b9a 0x293627f85570dfa 0xc1c00480251381 0x2bac0958583073e))) (q (q (w 0x292c3f681f70a76 0x270627f818b149a 0xf1c07d84250941 0xcbc194844d01ba) (w 0xea418280c71642 0xf8c1e0840d007a 0x67c428432f8baa 0x183a1e3c2891812)) (q (w 0xd2a206c5e90826 0x1cc3b945e98736 0x29ca526c77f1497 0x17402a81f9143e) (w 0x40435e83431306 0x109e2168427085e 0x15432780931841 0x130250fc98300ba)))) (q (q (q (w 0xcbc3b04a4f832a 0x5aa529c7690ebe 0x99435849dd93ba 0x1ac64a6892284cb) (w 0xf924a6c5bb0a6e 0x174409a812f0842 0x14546478a51095e 0x148455743e58b86)) (q (w 0x11b43a189108843 0x1cc00587748e87 0x296e23489529223 0x16741a28abd15cd) (w 0xdd462e4a5f8b4e 0xdcc1b8866094d7 0x6f40e284ea86e7 0x119e233874494db))) (q (q (w 0x1d16250835f0949 0x237a073c0e70481 0x51c4f64a2b9456 0x2a3e54587969507) (w 0x11543f3c4e30fcd 0x18e254ec0c70712 0x2472551c5fb08f2 0xf341e483ab075a)) (q (w 0x16602c81e4923b 0x2eda554c367169d 0x1a7c0a786810e06 0xa3c1338b751872) (w 0x9fc34f889e8d03 0x65c15685e7128a 0x30c55481970d02 0x263c41688731286))))) (q (q (q (q (w 0x1a06080892b055a 0xc6244fc501142d 0x191c3ab43198126 0xdac2a4405380a6) (w 0x2fc4604436b8362 0x115450145498a5e 0x250e15f89fa8eaf 0xce2501cc3b0e05)) (q (w 0x1bec34488db1a02 0x30f22aac5550df2 0x162c48446898a5a 0xbc4465833a942f) (w 0x232e2f38c7085e3 0x18d203bc1fd00ed 0x11b424f41fd8b2a 0x10862da84209553))) (q (q (w 0x1a2a073c59901cd 0xe9c42a4ab18e96 0x2b1e2178c0e956b 0x2b2e2da85211081) (w 0xd0a4c0c68d1301 0x114c5144acd943e 0xd0c2998bfc9453 0x1fa46044ad18dea)) (q (w 0x179c4d188a495af 0x2ba62e08a509347 0x6ca036c51300d9 0x10944304aeb804e) (w 0x267e4cf849295db 0x25a64b488fd1339 0x269e21889a70919 0x13a2577c68d15a1)))) (q (q (q (w 0xe9c2c5824d03ba 0xaac32541dd8b1e 0x2bc654b88de89d3 0x103c5b580a3140d) (w 0xd8454e8afa95e7 0x2a7629c857c86c3 0x24b24b4c5cf12d1 0x10c0ac41b18362)) (q (w 0x2bd66168ad0925b 0x2bde4a2865917d1 0x247457dc0c319a9 0x31c5e78b8a9607) (w 0x2c2e4b383ca9613 0x25aa023c387008d 0x5044ee43878fe2 0x1bb6376861a92d7))) (q (q (w 0x14a2467c8cf0e49 0x29a42c0838309fa 0x32341a581d30736 0x16742fb81ef10de) (w 0x5843dd84cb0a7a 0x110c53088010fe2 0x1e020b0cac10536 0xa6c39241d3964a)) (q (w 0xa6e1aa88b483df 0xab40a38a250c5d 0x1eee05f8a008997 0x238a45ac5ed0585) (w 0x246a4eec4af0a2a 0xac4135491b8ab6 0x32a512c5ef0422 0xf4c11b40cb907a)))))) (q (q (q (q (q (w 0x292a1e9c5c5124e 0x4fc5c5483d8016 0x23462e088d09497 0x27c2109c2131135) (w 0x29c43ba405f80be 0x23c45ba805e9137 0x2f345be816d0332 0x51c08b85051096)) (q (w 0x1416545879280bf 0x2d12425c47f1699 0xb6415b82bb0a76 0xc962ab832493e3) (w 0x82c61780c71135 0x226e10e873d0ede 0x29c639580730e51 0xbbc3f780d302d9))) (q (q (w 0x1f6415880bf0186 0x71a586c14710b2 0x6fc2a7814b16ee 0xd9c0fc41bf8566) (w 0x271614089c4838f 0x92c13281bd19f9 0xf6431f4b15849a 0x9340de8cec87b3)) (q (w 0x15b20dec20b0f86 0x336c1e4456d9352 0x26a605d87288c7f 0x2c5e3c3832f0ef5) (w 0x1ca256fc2ed15bd 0x1dd2593c72b065e 0x1c92594c781065e 0x10bc39449fd93fa)))) (q (q (q (w 0x244648887809657 0x1dfa315c62b0ef9 0x26c451a483d907a 0x119259ac1770b42) (w 0x1342c044659362 0x160a24ec49d009b 0x68c016830706ba 0x11920d1c5b510e2)) (q (w 0x9f45cf44658b6a 0x894052868490e3 0x2cfe20380e28d0b 0x1d7a5a0c2870d19) (w 0x1cba5a2c7651516 0x1c3924b4d9516 0x2d7e545877096ab 0x2f525b6ca8b0f31))) (q (q (w 0x2dfe55985570b4a 0x13de2ac831b09ed 0x1c525c0cad916a9 0xc4c65e427984f2) (w 0x191c63f8b5a9713 0x2b4053830d0626 0x22325adcb6b060a 0x22f43cc488d880e)) (q (w 0x85c05a823e971b 0x2e7e1428828972b 0x2052227c44f0e9d 0x11fc1df474f8556) (w 0x13424b81ca877f 0x22dc28b84af0b92 0x84c127404d8c0e 0x158c53f41cb8496))))) (q (q (q (q (w 0x2056142815c892f 0x29fe39285b9153d 0x88e11182891009 0x1d82402c2ad1029) (w 0x2c7240ac5e718e2 0xa64d280b70052 0x1c9a4d2c3790d9d 0x1cdc2f3854b18e2)) (q (w 0x13254fc4af1566 0x145c25785c9093a 0x9542328735153e 0x102c39285b911f6) (w 0x1cc3b0404d94fe 0x101c396449d8ebe 0x13602688fb94fe 0x263c01c89d11099))) (q (q (w 0x213615685f11542 0xea463389b710a9 0x2bf2186c313061a 0xc341f649b7827e) (w 0xc3639583a9018e 0xfb639a80730e55 0x23ec026872f061a 0xab45bf8736861b)) (q (w 0x16341254a9f854a 0x14bc0e54afd953e 0x44c0e54b1d953e 0x2bf44848b1d0982) (w 0x31c54f87730a22 0x130453887348983 0x9cc39e44c18ede 0x23ec186875f0982)))) (q (q (q (w 0x13639285b9009a 0x9ce3b184070ec1 0x2c4453f8bdf0099 0x2c44392404d8e4a) (w 0x31c0268b67061b 0x20543c244c18e46 0x152c5158a370e6e 0x102c260868f14b2)) (q (w 0x1342418a7f0e4a 0x232c39a44c1861a 0x1a3c19287368d1f 0x11940268a590a96) (w 0xf8c0038a7f080a 0x1c9c02687250982 0x1c92003c723061a 0x1c28f85c91022))) (q (q (w 0x27440498c34800f 0x30bc395404d8072 0x1192186c007043a 0xc3420285b3166a) (w 0xc342028728864b 0x1196192872e861b 0xc342328a8b0e45 0x1682232ca0d000e)) (q (w 0x9ec30e861f0a7e 0x82c3f98225084a 0x96418685b3015e 0x23e4003821d08ca) (w 0x18ca186c3250e5e 0x70c06e43258aa2 0x1306623886888cb 0x1d0a28fca090045))))))) (q (q (q (q (q (q (w 0xc3451e45518216 0x82c111824c861b 0x168618687348447 0xa140808a9f05a1) (w 0x1a3e2d08727000e 0x1ca43978b2b0fe5 0x16844ed821d1352 0x68c2674743800e)) (q (w 0x12bc2da8007043a 0x276c39441a38a2e 0x1cdc43081a28a2f 0x145c55981a3885e) (w 0x12bc4ed85a102b6 0x68c39e45178e86 0x172428b8ab3175a 0x1d0c25789db0b42))) (q (q (w 0x2d3439141a38d1e 0x22343964517800e 0x101c30345178a2e 0x1dc228bc5170e5a) (w 0x1ca22d0c51713b6 0x145c2d084070f4e 0x168620387a68a2f 0x1684303c7b30e51)) (q (w 0x1cd40038727050a 0x68c3968517061a 0xa1454d41a38e56 0x3622d0c1010a2f) (w 0xdf45b5468f814a 0x31c12681410d0e 0x31d40d1437d8416 0x22dc0b986148e87)))) (q (q (q (w 0x9c1b580750642 0x160c047808d0ab2 0x70c10183a30b02 0x68c1f1830d0e7a) (w 0x67402885c90fbe 0x2dac06d80d901f6 0x8744d481a3018e 0x2362e487df000e)) (q (w 0x5ce105858506f9 0x1cdc3a1808d0e59 0x2eec5bf408d8a36 0x1e0d1808d000e) (w 0x165412086db01cd 0x954392408d88d6 0x67615384e881cf 0x2a520d1c5cb1201))) (q (q (w 0x1c9212ac3bd08ee 0x2340af430d93e6 0xc862e38007080e 0x1c921b5c25311ed) (w 0x198c1a5425384a6 0xf5a1bec4670fca 0xf7c39243d78602 0x119e32a872487bf)) (q (w 0x13a602e80ab01b5 0x2ac228dc5951679 0xb922acc14b029a 0x2192172c2e918ca) (w 0x2bc2c6858b0972 0xaa656b82a885d3 0x18da25cc39f1035 0x28822e4c55f1592))))) (q (q (q (q (w 0xa1441a461588fe 0xd2423a822c8cab 0x85e10b8724845b 0xe22331c429091d) (w 0x32721c4c3110a0e 0x1fa416a8a2d032a 0x4a439246db8506 0x86e10e821a8253)) (q (w 0x1c9211cc2390e49 0xa64392423d847a 0x8fe11f87248533 0x1c9211bc2370e49) (w 0x2dc39240b5816a 0x16e62dc8724816f 0x1c922dfc5bf0e49 0x170c39245c58b8a))) (q (q (w 0x94612887248b87 0x1c92096c12d0e49 0xa5c3924215842a 0x4be0978724852f) (w 0x1c92099c1330e49 0x87412c4135826a 0x96e10e825a84b3 0x1c9209bc21d026d)) (q (w 0x2094392422f845e 0x1d0e42787248e7b 0x1c923d3c9270e49 0x282c392470b8e16) (w 0x20604087248fcb 0x1c923f4ca3f0e49 0x23dc39240f381e6 0x200640087249023)))) (q (q (q (w 0x2ec240acbff0e49 0x874195481b843a 0x1f763ee87248657 0x1c9205dc21d0175) (w 0x168c39248259582 0x213e4a887248b47 0x1c92430c9570e49 0x1f14392488d9532)) (q (w 0x22de65887248f8b 0x1c920d3c21d034d 0xa4c39245d98bb2 0xf8610e83e08527) (w 0x1c92276c4ed0e49 0x1aac39247fb8ff6 0x151e2a387248d57 0x2e2465c8e30e49))) (q (q (w 0xf9439240b9843a 0xf9656d8724843b 0x1c921e9c3d30e49 0xe1c39248e3972a) (w 0x5860b08724870f 0x1c9247bc9dd0e49 0x208c39240298052 0xdae1b587249047)) (q (w 0x5e00b80150455 0x8ae3bb80070ee9 0x179c31789a50f55 0xa4e08582928e4b) (w 0x23e61b98a6b0671 0x1b3a47dc1f901b5 0x23c460e490194ce 0xbba484c20b049a)))))) (q (q (q (q (q (w 0xd7426842ef8562 0x2c7a493c5390b06 0xac448449518156 0x45608a811110b2) (w 0x242611580730f01 0x16c62fe82150b61 0x100c1db85c107ad 0x9b416f81d687af)) (q (w 0x25da0c7c18f0546 0x9fc5a041d78b9e 0xc2402b864c84db 0x19340d685328547) (w 0x192c3458c410dd6 0x53410883511216 0x153c127824b09c6 0x141c3d5898f128a))) (q (q (w 0xb7e0f1882c835b 0x255e0a38b091751 0x25de3b784710455 0x22da0ccc199149d) (w 0x2bfc4a248b78b7e 0x17ec23a8634934b 0x2f6c11f46358b9e 0x248c4a683630b52)) (q (w 0x25362e181ef0fe2 0x29845f68ab71725 0x276e03987349353 0x1da428688d10ec9) (w 0x2c9c39948d1800e 0x4460888c7893bb 0x8419e8283188d 0xcf61ac85328043)))) (q (q (q (w 0xb961728b39121d 0x2162487c2090479 0xcf20e2c1c1038a 0x6146118c43022e) (w 0x259e4b38c18867b 0x27ce29d813309a1 0x2e2c44287e70d29 0x1a560558455018e)) (q (w 0x1f9e063850912ad 0x13424abc59f12e9 0x6c404448ef91de 0x6c65b987428113) (w 0x20fa154c2a905a1 0x114433142438486 0x7160e2862e92eb 0x2de2505c5c712c1))) (q (q (w 0x2bc3ad4a0d84fa 0x28ae1b88ad09443 0x101c0d187530645 0x24ec16841a38b96) (w 0x127c52f84f08ea7 0x313a278c5a707ee 0x68a49dc9cf036e 0x25120d1c0070692)) (q (w 0x5244d9454f8a9e 0x5260618265049e 0x28de42c803b0f85 0xce1e6834f0065) (w 0x2c1a1a7c651047d 0x10bc1428a750e92 0x1d2618582328ca3 0x24da51ec9050d79))))) (q (q (q (q (w 0x1d2c61449378342 0x33143ad8653015a 0xcec1b782328ca7 0x48e33a812286df) (w 0x15a33ac6090799 0x4cc35840578a26 0x7bc15b85bf0a8a 0x15160f7856505ce)) (q (w 0x2c9a358c4451019 0x9ec303480d8782 0x28fe050872a8c0f 0x293e08584431955) (w 0x29662e8831b0801 0x1c8a275c9bb09d5 0x26ee3958317078a 0x1cac12b83170e45))) (q (q (w 0x26ee52789871376 0xdec2128c170e8d 0x11a408587410942 0x1bb2250c0af080e) (w 0x218c1cd853715c2 0x1f5417246ed8842 0x120c4dd86ed1746 0x1e52376c85d058a)) (q (w 0x1bb452687730942 0x12843c046ed949e 0x29e2250c073000e 0x31bc14e8941056e) (w 0x1d0623484010b4e 0x218c3a080bd12c5 0x225c58047418e46 0x13cc27c82b70ace)))) (q (q (q (w 0xf1455f851902ee 0x174418d87d50e82 0x261c3ca879b095e 0x120c376822b0942) (w 0x29a20bbca4f058a 0x147427b44a1884a 0xb9c1528249027e 0x120c3ea820b1282)) (q (w 0x2a2c3918201058a 0x5dc52789870eee 0x54c15d81fe89f3 0x1c8c10084f90ace) (w 0x5dc52787771516 0x3d406680e483ff 0xa544a0807b14f2 0x804234834905ce))) (q (q (w 0xb1424187d5130e 0x293c3bb8a8b0e46 0x109448e407b82ee 0x9240a6836d14d2) (w 0x7fc3cd807b054a 0x82c16284830faa 0x1ddc057898708d2 0x2e8c395407b949e)) (q (w 0x1cc545872304ae 0x2f4152838081eb 0x226c3ec8bc3080e 0x95c1e2414d8e46) (w 0x8ac085814d03ff 0x293c0bb807b01ea 0x3d6527872880f7 0x48462989e312cd)))))))) (q (q (q (q (q (q (q (w 0x2c0a090c2f505d2 0x42c23480af0942 0x1ec07a880d06da 0x1cc18b822a80f7) (w 0x17dc18081a681eb 0x1fc451a85a50b4e 0x333c07a801f0a6e 0x3d603d872b0e46)) (q (w 0x3d40ff8a3f130d 0x53603d834a81eb 0x111429e83f1094d 0x2e8c59f8cfb029a) (w 0x3d607a8733080e 0x111429e86070c3d 0x5de075834a829b 0x27aa0d3c43d0695))) (q (q (w 0x6bc30f84a30aee 0x9ec085846d034e 0x5dc406807b0f66 0x53607a807b029a) (w 0x38c2a185510541 0x2c39583b70806 0x1ee03d80f5029a 0x3d62228cad0c3d)) (q (w 0x25dc18b88b70e45 0x23d20a6c07b0ede 0x144c39184ff10c2 0x3d4655834a82ef) (w 0x11b456980eb03de 0x1c8c03180dd01f6 0x11920d3c4ed0eee 0x69c41280fb021a)))) (q (q (q (w 0xc1a0d3c07b029a 0x4d64a68545026a 0xb9c41187cd056d 0x300428581d90eea) (w 0xe6c412872302ee 0x42c23680f50696 0x13b43bb80eb03de 0x14a20ffc07b029a)) (q (w 0x14fc2c1857f1046 0x209435582b705b2 0xc240b742a18216 0xb9c64681d904c2) (w 0x7fc08c81130542 0x5dc1cd81350ee6 0x18c075834b017e 0x11b407a88250e46))) (q (q (w 0x1ddc0d3810b03de 0x3ae03d814d09da 0x20941c3825302c1 0x110c03d81ef0216) (w 0x1f8c27840eb81d6 0x2742d3859d08d2 0x1ec0f788010c3e 0x244c1a540f581c6)) (q (w 0x3d422280e30216 0x1ec085882481eb 0x1ec27687328233 0x53621283cc826b) (w 0x217c4bc89e10675 0xadc0c9872f05ea 0x1094391860300c6 0x4d408c880306da))))) (q (q (q (q (w 0x2154397416181d6 0x51c52c873082ef 0xe9c1258249017a 0x1a2a0d3c1770b1e) (w 0x44c62841ff8546 0xacc15881ff0e5e 0xeb458187370d6a 0xb9c0ec8177034e)) (q (w 0x7bc40181611636 0x4d408c872300f6 0x125424c842501d6 0x15940b0c36d01ea) (w 0x7bc07a849913d6 0x15a0bbc19300f6 0x10945814057828a 0x7644f541a781d6))) (q (q (w 0x1ec0f780f50932 0x29c48e41ff8326 0x15c10c4005800a 0x5dc60081270cde) (w 0x144c00281610966 0x10941b681190e46 0x15e075807b026a 0x82411f810f1431)) (q (w 0x16420bbc5bf0492 0xc6c2e886cb04ba 0x84c398864f0bde 0x5dc0a381450612) (w 0x2f425980a30e6e 0xb9c15281a70396 0x126402b81d903fe 0x58442b80f5092a)))) (q (q (q (w 0x1c8c289800503de 0x4d4212836d0232 0x2472002c0eb00f6 0x10940028001015a) (w 0x10f41a580eb06da 0x17dc04e4001888a 0x40f7861f1002 0x42c534400580f6)) (q (w 0x6002800108d2 0x20344c382530d55 0x1ec07583c10002 0xab4481877a8003) (w 0x1cc1888be9054a 0x15e0058a70800b 0x1ccc53880e706c9 0x1da204ec72b00ae))) (q (q (w 0x1cca075c49d0bae 0xbd426440f58bae 0xbd4057814d0a06 0x1c48480050ede) (w 0x3ac07a8a4d130e 0x482002c09d0002 0xbd440e88bf0dbe 0x27610584ab11d6)) (q (w 0x1402bc0570e55 0x1cac00f8a70800b 0x173c30a4005800a 0x3ae15981c4803f) (w 0x266a07ac42f118d 0x30c10c4119855a 0xd44f24121817e 0x19e40908889178e)))))) (q (q (q (q (q (w 0x26d201accb90cde 0x1cd209ac2b3078e 0x82c01a414d9656 0x14dc2908b60806b) (w 0x32ec1178b6e82c3 0xd141a4844882ef 0x7160f68894834f 0x1fc413d810904f1)) (q (w 0x28cc00241ed8886 0x113453b41ff8886 0xb4407e87150fd6 0x1c8c2f2827b03da) (w 0x1417c8a350fe2 0x110c0ff8787055a 0x195a0f6c0010ec2 0xd0c154826d139e))) (q (q (w 0x40c0b289750d76 0x60439141038bce 0x6065c38aee82cb 0x1c8a0ffc2010e45) (w 0x85c11e412f825e 0x1a64230848e8403 0x85e56389da8427 0x24a210cc5270e45)) (q (w 0x8be23d81f30b4a 0x2bc412ec47f1285 0x2854567834a84f3 0x18dc2fd8a391126) (w 0xa862ab85cd057e 0xf43b88a9715e5 0x169c2ca872317de 0x173415f86370bf6)))) (q (q (q (w 0x9743be82790aae 0xa8428e80070f1a 0xa8618589b684f3 0x255c1528be9049e) (w 0x17342ab80c71142 0x17d42e788788547 0x6ce0fd81b28553 0x31c416cc37917b1)) (q (w 0x27e2c4809f05f3 0xd1620f83690695 0x1c921a4c0070f01 0x1cb21b2c42b0866) (w 0xcfc22e43698202 0x14b414d889e867f 0xe062368c9686db 0x1f7a1c3c2ed1855))) (q (q (w 0x198a1d6c5210b8e 0x9ec1a743c5881a 0xf2a1f8c42f160e 0x131429a82d10442) (w 0x1aec4ef86f31922 0xbd44c586990d6e 0x107220fc20b1766 0x21d4391443d93b2)) (q (w 0x11762d98734888b 0x1ca2232c5c511c5 0x17fc12a447b8102 0x1256488890884ab) (w 0x8b224cc0071791 0x1714014422d8b9e 0x12762d98a0a8053 0x26c20b8c51102e1))))) (q (q (q (q (w 0x14344f444a18b76 0x131666989da894f 0x24ea046c5cf0119 0x14043df44c98376) (w 0x6c630b81b089e3 0xdba0c7c18b031d 0x1434178436f8a1a 0x5e056801685e3)) (q (w 0x1c8a01bc4ab006d 0x7dc39141f583ea 0x4a6094872283ef 0x1c8a27cc5250e45) (w 0x146439145018a46 0x147628e87228a33 0x1c8a12bc2570e45 0x80c391425184a2))) (q (q (w 0x7ae0f587228407 0x1c8a0bac1750e45 0x194391406780ce 0x4b6096872280cb) (w 0x1c8a0a8c1510e45 0x554391415382a6 0x4ae095872282ab 0x1c8a098c1310e45)) (q (w 0x5ec39140e781ce 0x5e60bc872282f7 0x55a0bec17d0e45 0x56c09d415782b6) (w 0x4de0ad81368277 0x97a103c15b040d 0x56c12c425f82b6 0x96605f868e82b7)))) (q (q (q (w 0x148e16985f305a1 0x44614481111811 0x134a292c47f03ad 0x55a269c5c3025e) (w 0x14042694527839a 0x2c1c11087f289a7 0x88617a842f18a2 0xbd41f986751039)) (q (w 0xec1344529815e 0x23a40b883dd1846 0xba01dc063022e 0x70404f402f939e) (w 0x27e125824f0422 0x124c1b8840d133d 0x1974323856a822f 0x45c2474037806e))) (q (q (w 0x269c1bb8242822f 0x11543ab8b33110a 0x315404f41718bce 0x27e2f382ad18e2) (w 0xfc18884e90cfd 0x7dc095817c8487 0x10360908b1484d3 0x1bc0fa8067011d)) (q (w 0x1be2e2823e80cf 0x13cc27e81570a39 0x23e49485570b4a 0x7d63a586f70c99) (w 0xb8a11fc5010af9 0x7ac0c844f384a2 0x10bc53a452d83ee 0x145c07d87388a6b))))))) (q (q (q (q (q (q (w 0x27e42268aa70482 0x2abc2cc85b908ba 0x101c2e580070432 0x244c0d1834a8483) (w 0x296a22ec4070e8a 0x11b43b74517880e 0xc1427088888a87 0x131a270c58b018e)) (q (w 0x1252263c4830f9e 0x4f61f1813d0016 0x308c11280190249 0x19c43418281041a) (w 0x1256542805e841b 0x59a2a2c2790ec5 0x290c1fe4551854a 0x12bc09888a88acf))) (q (q (w 0x94c40f41318a32 0x15de181888a8ad7 0x8622ccc1c1188d 0x2aac523859d82b6) (w 0x159e1db85668baf 0x106020804507f9 0x1e3c13d810f02c1 0x82c5cf8225044e)) (q (w 0xab437040458b6a 0x17ce289816e82c3 0x6e00e801b0fdd 0x28c22ffc6ad05fd) (w 0x181e0ef86051922 0x203a30ac35912e1 0xabc2a746378432 0x198427386e8855f)))) (q (q (q (w 0x12ac485862f0fa2 0x9743c544e78bce 0x108a12ec7910ec6 0x173c15c437b86f6) (w 0x108e15f84f28573 0x18643a1835f0b91 0x16fc2fa853d1632 0xd2c2af86348a9f)) (q (w 0x23f42e7854f0e86 0x1b9415c87268b93 0x261436f8a5c8caf 0x2e0a331c4ab07e6) (w 0x155c15446718646 0x19e617b89c68ceb 0x5e233fca131285 0x27f40a883d10082))) (q (q (w 0x16a410a800f0c3a 0x205411b8239016e 0x16f40f7825108ca 0x54c653404183fe) (w 0x7bc30d41798a3a 0x51c46243d18b7e 0x23645a48b4688cb 0x9c42d2852d099a)) (q (w 0x16ec29b87f1146a 0x12a451d42718a02 0x14742ad817903d6 0x694103857e8c37) (w 0x162c16341a58ad2 0xb1e000875e840f 0x286a26ac0af09a9 0xf341d586df126e))))) (q (q (q (q (w 0x241c255881d07e6 0x2bc26a87650fae 0x236226ac5070c06 0x140409781b109ae) (w 0xf24103891c8363 0x81e283806301b6 0x872016c02d026d 0x7dc2c141378a6e)) (q (w 0x3a226bc5010a76 0x1c7c1de806101fa 0xe2c1cf83a30696 0x48c19d43bd8736) (w 0x67c33184fb12be 0x314442f82fd12f2 0x1342091c7970c7a 0x2b9a30ec501025e))) (q (q (w 0x1a3e2e7846b1266 0x13c20fec59303f9 0x13c649a87d11406 0x145411887070695) (w 0x285444381c88b27 0xd8c25141c98aae 0x1ab654787788d57 0x6a431d83850d1d)) (q (w 0xe1623583b70806 0x152c05e87b9171d 0x20e4232824f0616 0x1a2347c46b028e) (w 0x224c2f446b782a2 0x1bf428e81ff142a 0x1245c745e98aae 0x1ee42e6808f09fa)))) (q (q (q (w 0x11ac49485a50aae 0xe7c2a0857e811f 0x23c18d834b0d97 0x100c085843a8dd3) (w 0x4ac29d8ae88877 0x940aa80688ddb 0x4bc269816502f6 0x1d7a034c51d095e)) (q (w 0x103433746118c22 0x28bc1fb440d9972 0x18e431d85a7157a 0x262c33143f78b9e) (w 0xa1421781168cc7 0xf3e28083ce822f 0x1cba331c2f50cc5 0x40430183cf083e))) (q (q (w 0x8b42a7834a883f 0x20f2379c5cf11fa 0x4041e786990cc6 0x180c20f86f30f02) (w 0xf3e01e85d50822 0x2764114c2290f75 0x2bc43887a906ce 0x45e10581170f3a)) (q (w 0xf450f8af50425 0x123c1b88a6503ce 0x7a109c42f0926 0x84a20fc50113e6) (w 0xf3c31287350202 0x105462d4213888e 0xb440cc8c90879f 0xd0c35d826d05aa)))))) (q (q (q (q (q (w 0x1c9c10987288333 0x156412742138e5a 0x1b8c4b0426d81a2 0x210c3718270882b) (w 0x15662e782130fda 0x23f429f8ccf0c3d 0x64413a88188c3f 0x1ac430f855f0696)) (q (w 0x9d658d86d111fa 0x84c3d9827b0dfe 0x187e109832f0e56 0x1c7a331caa30695) (w 0x10944c286d30ca6 0x135c09187970c7a 0x64c2e7846b077a 0x1564186879d003e))) (q (q (w 0x2b92091c61f0426 0x4bc493834b0736 0x2bac20f430d8a02 0xef609481f70a76) (w 0x18242788315123d 0x1ebc25583f30dbe 0x3842f588f2862b 0x79434886650d06)) (q (w 0x2614329870e87e7 0x1cbc21282f50da6 0x2a8c2f2830d0c1e 0x2ddc1f944d78c72) (w 0x263c16882cf01fa 0x7dc39884d7054a 0x187c242801f0326 0x48c2e7821308d6)))) (q (q (q (w 0x1cbc17a831481fb 0x9fc00f83bd0e62 0x189407e827b050e 0x7a07ec1230c3e) (w 0x277410980fd1382 0x105207ec2130baa 0x1ca2091c5cf08d6 0xf3207ec72701fa)) (q (w 0x11fc1fb42138036 0x17542088315857e 0x82c20643bd81fa 0x2d2a1f9c8bf0f66) (w 0x103613d860f057e 0x33aa15cc2b904e9 0x9ec58244158a76 0xa6421144858f66))) (q (q (w 0x121407e81ff09af 0xef423581ff124a 0x1c121dec72901fa 0x1cac01e80af03c2) (w 0x141c1dc41e1877a 0x7843ba876f0622 0x7861de8b27077a 0x59407d80511575)) (q (w 0x13fc3f6812f1022 0xef40ff872b007a 0x3f607e81e104a2 0x113c1f783790aa9) (w 0x23840a5889916e2 0x1dc41888507018e 0x189407e87750ede 0x3f61de8b27077a))))) (q (q (q (w 0x333a0e3c1c701b1 0x16b41a741e191fa 0x170c26884cf05da 0xbb4477434f8a56) (w 0x9ec1a743b991aa 0x2f441448bfa869f 0x29f21dec8290fde 0x193c20b87c9074e)) (q (w 0x9642b680bd0186 0x2bc312810114e6 0xe9e00883be84b3 0xd4080801501bd) (w 0x56057878f0fde 0x28ca1dfc1c70d0d 0x22b400a44178942 0x3f426c84b3082e))) (q (q (w 0x1e3c5098258802b 0xe9c01a82e90552 0x155c26c86250f66 0x3f42ea8411115a) (w 0x4ac29d8a5084b3 0x25944e58595113a 0x4fc1058249054a 0x18942578bbd02f2)) (w 0xaa607e85570b9a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16980385985),(2,139103523578070),(3,2040039),(5,139102516093015),(9,2147663877),(10,5172581493176836525161228028780584),(11,46732801024005),(13,4630945797),(15,17114521772),(16,138851822372200349363810093619856988585990),(17,8523595835),(19,14228693133),(20,8117540287062052216884),(21,73753035317191154599231637),(22,887303695665373225),(23,38387896039554180803002384),(25,3394583760066339667988),(26,3763586197732286857220),(27,20771641863224014104114126605875560452),(28,2751725575),(29,309516445619136065294435500036),(30,66527433515093),(32,76472491149949824915636264),(34,75264081888655522551734292),(35,15436669071),(37,126458401448087),(38,1842190506357235744),(39,7305658333200229924999),(41,240188176125290674740726480900),(43,16980295801),(44,91880170278820815613009925),(45,29139809861637),(47,4685936921013477875753),(50,79723788034088),(51,7674624745369370665000),(52,69823915520289691937439784),(53,468396903785209861),(54,66525822763049),(55,7859159749997756579892),(56,1121514519011033236),(57,16979255381),(59,12483698833),(61,139103321989173),(64,117107988676660),(65,722988418703555085364703068164),(66,563017030140862524),(67,9076811516241478590614),(68,71636529450414700315607172),(69,139100905013300),(70,9408942985959515554007),(71,9408879932815282061486),(73,224855832305670),(74,28715161434176124608938005),(75,155037179535383),(76,572024229395554336),(77,1121518367771648213),(78,468430992874053685),(79,4686036000757518966806),(80,139104865656919),(88,46732801286149),(89,3099287204209620992004),(90,117107988783156),(91,117107988668468),(92,10000326709),(93,5704687637),(96,567510734566326359),(98,4685932413567103057924),(100,1324114371378741267),(101,5838807047),(113,1139534415481471191),(115,136901613223976),(116,609133602644441471966393925640),(117,69827176079407),(121,106115221299252),(122,563009333559468052),(126,1148544363044741160),(129,4686035998007196393489),(136,38388006927186405009727496),(138,571986292485963813),(139,76170812574891441861861408),(140,572025878998425653),(143,3984965149814423920645),(144,26105536516),(145,1148557009576796375),(148,95118829191208),(149,125905692565544),(150,90718635196456),(151,125905154768936),(152,1040457422299242536),(153,125905692565556),(154,1819524076835168309),(155,76473339781261803480842292),(156,1837521980321570894),(157,1026915284114505769),(158,1139477233024032821),(164,2361462498150314246151),(166,138552692973661),(168,96218475716648),(169,127005338427432),(170,127004801294376),(171,95668719894569),(173,105565531840553),(174,292768064666509353),(175,9408961008055076266199),(176,572025878998425660),(177,68725651152941),(178,8560118009300698333224),(179,1148555359436914878),(184,572025878998687831),(185,562997786069868585),(186,101716705206312),(187,9335174023512558182452),(188,1108012517094187048),(189,8560118009300832780328),(190,8560081975006121230376),(191,436895897461628969),(192,2535603288052326241976796079046700),(196,220455974060076),(199,631425591143681117470288257166),(204,20771297054831600226838705599876022304),(206,213859374194732),(209,136904298946775),(210,345768926414258358594878222341092171448361),(211,123160135106767),(212,9076811516241478590662),(214,38388007003775087606595606),(215,139102986444973),(216,76473007694820935024934952),(217,8707732500884695056524),(222,31131979916104222539661316),(223,572014334193319983),(225,116557896908809),(226,869299194170900625),(227,218256615145492),(228,1148555909259911376),(229,279247368904425476),(231,9076798001593969721415),(232,468412845562855429),(233,9408979005958091751510),(235,9408839394920943370390),(238,74357129228999522687541286),(240,1148557008301695191),(243,563003285440143392),(244,12684009508),(245,11879702568),(246,1139534415145902166),(247,139101174472756),(249,9408884439714182652111),(250,1824008432324231172),(251,11879686184),(252,26642407428),(254,140204176163038),(255,12953460776),(256,9002839860471584153652),(257,11879456808),(258,106115624304785),(259,36573806486999616899588116),(262,118781573913544846685339688),(263,3557064723),(265,414377898519199749),(266,12550823988),(267,53332153114692),(268,16712015912),(269,102266595065909),(270,71939794170730649237487668),(271,459414994304696340),(272,4612154448320481894453),(273,37780887402496352330072068),(276,17115128945972093891309668744850210820),(277,116556286443604),(278,1148544363515281623),(279,1148545463832207567),(280,127008962699471),(281,544991085953859592),(282,8781713125361339580448),(283,846777896022474804),(284,9002857885867223318580),(285,56630687809558),(286,9002839868169239298100),(287,8781713154505847472168),(288,9187491976829538410536),(289,215423027224516386889220145170),(296,106115287646248),(297,136902151184436),(298,120960977658043),(299,136902151184424),(300,5172569111056360577225563394449448),(301,136352328261685),(302,8265109688217842221120),(303,136352328261673),(306,4094124054),(308,8560320669634796781608),(310,31132976080824297559695381),(311,1026926276277772352),(312,9335083949321524772904),(313,9187455935386055524416),(314,1148557008301646012),(315,9076897086833086128283),(316,1148544913606451296),(327,4575067281746565644332),(328,4021840617514677665836),(329,123708011642932),(331,139100906020916),(332,106115557072948),(333,68727664648261),(335,414377898989232148),(336,1148545463831027751),(337,1148545463832264791),(340,5172581490456753750803677071188008),(343,572025879065534511),(347,12953575596),(348,1148557008301646017),(350,216057591799814),(352,9003056068993060839629),(353,13503588686185123004494),(355,1139534415010627648),(364,4095636603756207259692),(365,626472924070994128540360417464),(367,571992889555681297),(368,7121298999747529801873),(370,139101174431904),(372,55531981676597),(375,38385719301231086422605830),(376,563016480653418504),(377,74357719601440902302318798),(380,314473645979548504753575411756),(381,851230912812589076),(382,55531511914501),(384,1031444175731146949),(386,5839142982),(388,2140020493476518051844),(390,77077470622648143599534120),(394,1148544363313946817),(395,6912925737),(396,30830781623002576042762246),(398,74357129229057803783684231),(400,1148554809748234455),(402,572008835024666671),(403,13503588675189469765710),(405,1008859098793811989),(407,123703179010133),(414,13429792686745225437225),(415,12913153249393488019533),(417,224306412503116),(418,130307094978766),(419,4058752127208035762239),(420,136903559790678),(423,574473395282612384192801513524),(424,572025879132741702),(429,37782953708079925550268453),(432,4685936918816468164630),(434,38388006891179600975142974),(435,3557031941),(436,15032918049),(437,1148554807130456116),(438,4612235524109293625421),(439,4464566976134622248968),(441,69827377635407),(445,129756265242800),(446,123709555384480),(448,123709823836305),(450,77078097834468498770403518),(451,108310284689493),(452,69827109380183),(466,12885696545),(470,1148554809546907861),(472,869299194036617249),(474,14351972260597132320786),(476,70126146885093315647807548),(478,37782621450487975322484740),(479,2140061028622279114772),(481,1144040757646008425),(482,563003285842657312),(483,69827377405997),(487,53882311630898),(488,1139548160517480500),(489,574473397238435683150463270964),(491,69219305198682468769243342),(492,631423777755140872551546732710),(493,623995532539951399431013286036),(494,454892702644117512),(495,7859258839083149664308),(496,83023128199221),(498,1121531562716307508),(499,4685941425714160476201),(500,140194712707159),(502,14362312789),(504,604168542421333484611220045876),(505,37480390139709402581893124),(506,562985690569449504),(507,9408875427566454497470),(508,999917878962077846),(510,9076770979996407218326),(511,17114456236),(518,77078097798422107819843676),(522,70126147101309533907353732),(523,1148557008704413908),(524,3542193743102302847003),(526,1819489987679658030),(527,9408870920117192917032),(528,136904567431383),(529,9408708775685858426920),(531,436900296850522177),(538,3542193746401240399948),(539,37480242588286357860892692),(541,123709488275649),(542,14905433118057158844466),(546,1139547611432755240),(547,15436030057),(549,138553499295951),(551,53332421566486),(558,1121520017173307552),(559,1044962115666501697),(560,4649007398023202455628),(562,495453140528119849),(563,9002857885867223064628),(567,1035951066040688711),(568,16979533911),(573,81922609545268),(579,562985691710447648),(580,69825297129494),(586,572013784303312937),(587,1148544913673674942),(588,1121518367436087502),(590,1148557009912316124),(592,1139537714687484116),(595,544994935318478933),(598,213861857525859),(602,418881500093194260),(603,57181114761233),(604,1139534415682797773),(605,1026943868463816800),(607,224853684822022),(608,2576118579078960991183726702821382),(609,69823350874134),(610,572004987136761921),(611,76170628661464936785870912),(612,572014334193311791),(613,572017632728326185),(616,1062977070777794724),(617,1031448572635545640),(618,626464157882575940193498955829),(619,9408708769088587333672),(621,1139538262832316561),(622,1035933473250476073),(624,56631493320757),(627,2576175536109455283082613892792364),(628,3556950021),(629,549710667369563436866280407063),(630,1121520016703365172),(631,1148557009174118615),(632,2555883222985489329609869976092716),(633,7121298999746991915048),(635,1044962121573064870),(636,136904835899432),(637,468429892288651341),(640,15638241320),(642,8486529150702231920681),(645,6912548900),(651,1121520017039089871),(652,128108608659496),(653,1130524467044843668),(654,15638257704),(655,1783495277937262651),(657,35738288914454),(658,1148536116775272598),(659,105014568730665),(660,563006585048834101),(662,12483698728),(666,4612172460519162650677),(673,1013432525932642388),(674,1148544913605656640),(675,8449626711987856973876),(676,4686036001857030864941),(679,1148557009710850100),(680,1148555359436914751),(682,311994441428738269417878962194),(690,139103590424753),(691,74357424381469331945603206),(693,9408961008054002262068),(696,1148553160547639473),(698,74357129229057803178983462),(699,73752924578173869939130501),(700,140203236565127),(706,562979093835259945),(713,8781690636508851814615),(716,33551454891329966674599942),(717,139104060145843),(718,1121524413206306869),(720,572025878662881333),(721,74659729681894428019818548),(728,77078097897519442973646900),(732,16712114228),(735,16980549684),(737,16443547700),(738,16443416628),(740,1148557007630344244),(745,1139547610292166869),(747,9335174016365934149685),(748,8560320691626237272116),(751,1121523864994226360),(752,136904768684216),(753,3837197513300155637798),(756,1148544913673560104),(760,572025876515348512),(761,544961945942671368),(767,14647165200672710238212),(768,55530035380265),(770,1819489987478298665),(771,1819489986874253350),(776,7896161332229927927872),(778,4021840619162602684460),(781,74357461090248864230309928),(782,1062975419294580776),(785,46733271146546),(788,1148557008771539137),(789,1139533865389334624),(794,140203706245335),(795,1148554810553204776),(797,140203706269886),(799,309510702520629220342969499668),(800,5839167558),(801,1148553160883396798),(802,216055242866692),(803,218254266122244),(804,10133946406),(805,213858904293420),(806,222652312633348),(808,4612140935321771057205),(810,563000535318700052),(811,1148557008570081344),(812,499956188252192790),(813,70126220933327874010955926),(814,3837386693622905561120),(815,563003285440168001),(816,69827377872990),(817,1148553158735790270),(820,3350811),(821,311980235037594164794558038020),(822,3318049),(824,77077507489113046001041542),(825,3252517),(826,140204712976599),(827,3350821),(828,247613700076591728398025506822),(830,3252519),(831,77078319199895483877146748),(832,572013234279161896),(834,30225359338372845508296710),(835,217707194990636),(836,563017030409297997),(837,222105241501740),(838,224854020571180),(839,77077323003596880587767849),(841,140204712829133),(842,4685909891718393954325),(844,53332018831392),(847,572024229395554366),(848,4575080794195117850668),(849,139103724937380),(850,4575080794195117875246),(851,9003002018100078477460),(853,8302034746649542697120),(854,9298185950421208965161),(855,2662693),(856,139103322087612),(857,8523726907),(858,468400752277233669),(859,6457112606110146134056),(860,220458121805900),(861,222657145061452),(862,217709342736460),(863,14647120165776485146642),(864,14757823148216879308818),(865,27204004159657834113449988),(866,3542180230654153293840),(867,3318097),(868,218259904036963),(869,1071980420131061933),(870,216060880781411),(871,3542202753600629358668),(872,1148557009174143191),(874,292768063391268881),(876,69826370871318),(877,562985691106353184),(878,3318111),(880,4686036000755103023164),(882,140204712960188),(883,3285359),(884,5172603778213643898598333277913261),(886,1040457422299570216),(888,103908211408928),(894,140203236532443),(898,1035951067718557792),(900,14905261979071758606377),(901,140204712501300),(902,50583239565331),(910,136349106503689),(914,38388006891177951707627582),(925,860256254814593077),(926,9002839868169843277876),(927,1148541614467752086),(929,139100905914420),(931,9187491980683735875782),(932,896282853078900744),(933,222656809050118),(934,9408961008054606405816),(935,2398360483299754049552),(936,74357940935341591244529842),(937,35738289020960),(938,9372080965826292457557),(940,1144040757645729833),(941,4362240017),(942,68725986926624),(979,1022420481855488052),(980,46732801212438),(981,69827377741886),(982,1148557009912398040),(983,68726255427661),(984,53332153065494),(985,5704745013),(986,56631157776406),(987,5838733332),(988,140203706269907),(990,6509740049),(992,51682885484566),(993,4161183766),(994,4787215711312250152694669764755508),(995,436899747228983361),(997,1067469668241670228),(999,1134995625105686592),(1001,2617507847),(1002,1116981226327769152),(1003,1026926273861558336),(1004,56628405936150),(1005,609133602644441471966393999392),(1006,1148557008100360244),(1008,17114325164),(1010,106115556671540),(1011,572023680042459177),(1012,9408979023550479794228),(1014,126459139006569),(1015,3557064724),(1016,139103590645948),(1017,55531511914516),(1018,69825095983126),(1019,3320765255823988736044),(1020,262151),(1021,959370087072161844),(1022,1139535515060002990),(1023,17114579119),(1026,572025876515299369),(1027,468429890140667909),(1028,136903627808952),(1029,105015844151461),(1030,123709420413013),(1032,1148524020200898612),(1033,76471494534826903252738116),(1035,69825498669118),(1037,105565801275445),(1040,1148555359436914863),(1043,1026853703946412052),(1044,4026966036),(1045,69827377725500),(1046,69823350833184),(1047,69823350849574),(1048,572025878327337013),(1049,66523675041828),(1050,563000534983155732),(1051,8449613206687674122437),(1052,9408839333890665005097),(1053,15301812329),(1055,4095636601008770613294),(1056,1148554810553598168),(1058,53332622712849),(1059,1148557009711120606),(1060,122610378350624),(1061,1148555360644817089),(1062,38388006841624609092345888),(1063,9408979025202163466292),(1064,4026966052),(1065,103912372674652),(1068,4161183782),(1069,604184865318429912086009036892),(1074,46732801359908),(1075,3837377660034230853670),(1076,69823350874150),(1077,76473634987712128990503090),(1078,136904567349461),(1079,869298093920936096),(1081,8523227183),(1083,563000536660975669),(1085,118207634522244),(1086,12818227238),(1087,463926291654320166),(1088,8781695134059420057773),(1089,123709488275616),(1092,3557081110),(1094,140204712976436),(1095,136904768676053),(1096,1013431975908450337),(1097,130857454641328),(1100,4058752127208035762198),(1102,140204578291884),(1104,9076870068535266394199),(1105,571991791386394668),(1106,69827377856604),(1107,10133700616),(1109,563005485268770869),(1111,53332153114677),(1112,604184865318429912086008791125),(1113,136905708314840),(1114,13503588675189469831246),(1116,57177826205734),(1117,1099005318041018564),(1118,55531511914549),(1119,5704687652),(1120,137997098778716),(1121,4538191810746502094868),(1124,68726725247027),(1125,1044961022799355956),(1126,5838807072),(1127,106115557081140),(1128,69823509822540955417124928),(1129,68725651431484),(1131,15435751509),(1132,1139538264443338916),(1133,26642366473),(1134,2751725590),(1135,1148544913942167758),(1138,6510329873),(1139,2751725588),(1141,468430992672440327),(1142,1148553160883421371),(1144,69822545518633),(1147,127008962355252),(1148,572025879132758024),(1149,218254400356356),(1150,140204712845519),(1151,88255274563533723457126437),(1152,29017724939481407440912404),(1154,4686022491057880162372),(1158,69825498677327),(1159,9002839860471583375411),(1160,1139537163924217958),(1161,1013428677844263072),(1162,9076870067985173766183),(1163,563007134804754509),(1164,106115490054289),(1165,8523251542751781896337),(1168,896273507364388902),(1169,139105000005820),(1170,1148539965200146604),(1171,1044961021390094500),(1172,140204511650014),(1173,69825498456124),(1174,126455515504777),(1175,1040457422433992870),(1176,1004420928631717972),(1180,9335151509363249086587),(1182,1013416031379914924),(1183,1139534415213011092),(1184,139101174472878),(1185,140203236507841),(1186,69827377872958),(1187,1148553159809417388),(1188,9664208929),(1189,140203236507820),(1190,9335083942172886859828),(1191,218255205761042),(1192,29140413915141),(1193,1013431976714764495),(1194,1148541614803321039),(1196,1135032458745421929),(1197,8449599695888791535749),(1198,626471413061198966357920571454),(1199,57179973910569),(1202,1004420927289540672),(1203,30528513243084473218678788),(1204,1148557008100319445),(1205,468401852191678500),(1206,66525151658025),(1207,130307430326404),(1208,4021840609816753848364),(1209,60480052568105),(1212,50583642480708),(1213,1148553159809441964),(1214,73752887684684622807072900),(1215,34088216174613),(1216,4021840605968463151148),(1217,224855832395784),(1220,109406776229896),(1222,9408974510600371904551),(1223,507923),(1224,572010485097603104),(1225,140204712845502),(1226,1148557008100319422),(1227,3837386691975785865248),(1228,1148540514956067020),(1230,139103053717710),(1232,140204712845505),(1233,38388006873149258003284014),(1234,38388006954228345953943596),(1236,1139534415213011132),(1237,9335151500565344125088),(1238,1035933475532513344),(1239,1148524020469465248),(1241,2361457992901419450412),(1244,9408974506756511072358),(1246,4648867771589467684908),(1247,4648867771589669011500),(1249,68726054076475),(1250,68725651234869),(1252,53332488618049),(1254,14429642884),(1255,69827176046639),(1256,46731995906053),(1257,68725651284027),(1258,292768064666263573),(1259,116561924366471),(1260,56629211316271),(1261,8322211925),(1262,136354543091924),(1267,139103590383803),(1270,5838979110),(1271,563017027993190445),(1272,76775349870732975155962041),(1273,1044961020786090036),(1274,38385756176707584581222416),(1275,468430990793490473),(1276,69827377741889),(1277,140203236507838),(1279,55531042111529),(1280,31131979902594524645572612),(1282,468430992672809039),(1283,73752518749803148616515732),(1284,1783495277937418316),(1286,35738087759892),(1287,1121517267924459668),(1288,77078097870501145153880262),(1289,1135029716073300092),(1290,1148545463832150192),(1291,55530907574277),(1294,468429892825489444),(1295,27448221728),(1296,46733606690833),(1297,1824027674583752780),(1298,69823015378970),(1299,257511175171498902040569094152),(1300,53332153065504),(1301,1010196854678509964920586076204),(1302,563017030878896181),(1305,140204712960220),(1306,139105000005852),(1307,4161183751),(1310,980486899010267923875134799940),(1312,130304812507261),(1314,136904567357624),(1316,53329065574417),(1317,11207950423),(1318,1139536064413335652),(1320,1099008066954502308),(1321,9150598488138068787264),(1322,136905708314808),(1323,140204444524728),(1325,1013430876934693071),(1326,4575283472122610548773),(1329,563003285842878496),(1330,563000535318634528),(1331,52232909922324),(1333,69827377619015),(1334,468430990793498671),(1335,9187469459386929922181),(1337,53330676203540),(1341,53881573187643),(1344,140202833731774),(1345,56630687809577),(1347,140203706294462),(1348,17114456254),(1349,55531041890345),(1350,140204713124047),(1352,2147647505),(1353,1121518367436087446),(1355,17114456257),(1357,69823350931488),(1358,8781695140107338227888),(1360,571992889958408224),(1361,140204243116222),(1362,1148541614534819985),(1364,1013430876934693072),(1365,1139547610493419735),(1366,9076838537839242788999),(1367,1121530463204942039),(1370,116005255479381),(1372,5838979125),(1377,136351857418281),(1378,9408852908468806017232),(1381,140204444524760),(1382,405370700942639136),(1386,69823350849558),(1388,563003285440045109),(1390,81922005409845),(1391,1062977070776754213),(1393,1117020816129425449),(1396,1062976521022120100),(1397,71334445664062866655125668),(1398,130306959990909),(1400,1148544913942167745),(1403,4686036001306335232022),(1404,562985691710398496),(1405,163847),(1407,4685878361574743728172),(1411,563003285440069692),(1413,25692551701197325070286852),(1414,572014334193344553),(1415,69825498636373),(1417,53330676359190),(1418,4575080794194580906006),(1419,9371959417022582866041),(1421,1148557008301646014),(1424,6308946005),(1425,140204712845375),(1426,140204712976574),(1427,123709421158521),(1428,8486515701484524347494),(1430,125358352932996),(1431,9261373532570748764310),(1432,631423777755100336306609701014),(1435,563003285440184340),(1437,69825901371479),(1439,1139547610023682263),(1441,53330676514864),(1442,8412670166289969750057),(1446,125350030254121),(1447,19647295310230786880356356),(1448,55528894308372),(1449,1837521980522930254),(1450,1026874047126208553),(1451,56631627259945),(1452,454892702778163205),(1453,4612140929824213057577),(1454,1139538263033618577),(1455,8265096163674661756969),(1457,35736879546385),(1458,56631627538473),(1460,6912925781),(1461,5838807060),(1462,9371972879434429931561),(1463,1139547610292060344),(1464,6912925715),(1466,4094124070),(1467,57181517258799),(1469,5838635016),(1470,55529364168745),(1472,68913383840948738905874473),(1474,468425493705162760),(1475,563017029335531597),(1476,27204041057646836273700885),(1477,6308945958),(1478,9371972879434899955765),(1480,53332421533776),(1481,1139534415213011140),(1483,1040455223477985427),(1484,69826370846742),(1485,47834460594229),(1486,544991085618315332),(1487,68723839246356),(1491,1819489987612450848),(1492,495453140527923222),(1493,69825901010991),(1495,14227513365),(1497,454899300049502253),(1499,1648378493358686257),(1502,140203236565158),(1503,9076870068535266394247),(1505,56629010014249),(1506,544992182982221832),(1512,68723436593172),(1516,4095636594410358423596),(1518,76473561146694288359989301),(1520,69825498636353),(1521,53330676531248),(1522,69825297104934),(1523,47833453936662),(1524,5839044670),(1526,1139534415213011077),(1529,562985691710398512),(1530,66527366086697),(1531,4685941425713019625513),(1534,68726725238869),(1538,126457663250599),(1540,69827377856572),(1542,68723839246372),(1544,46733808074805),(1546,69823350775825),(1549,31131979916107522685370389),(1554,572024229798355023),(1555,3099363781346339233798),(1558,68726255476821),(1560,468427692728123400),(1561,3837377684776531107872),(1563,14811038588914363713847305),(1568,68726725271643),(1569,68726724976693),(1570,563003284097843253),(1571,30829748429675369062522886),(1573,8523409194030192042134),(1575,554003234286264358),(1576,468429892758446116),(1579,468412297619251205),(1580,131398552559657),(1583,572025877991931983),(1584,68726725025851),(1585,10773348932546904498180),(1590,222104771739692),(1592,69827176546369),(1595,292763115857453076),(1598,140203236565190),(1602,140204511649982),(1604,110016861721360227189096492),(1607,1099008066954502340),(1608,222105711403052),(1609,69827377356839),(1610,29017724957491957525372972),(1613,10805051408),(1616,12953329760),(1617,9150620954450769625110),(1623,1062963875161702575),(1629,1139547610292060348),(1632,1013416031379914917),(1635,1008928926910283980),(1637,53330676359188),(1639,139103322218702),(1645,37782363340203724858834988),(1646,4648867771589668995111),(1648,12684271669),(1649,69824827367477),(1651,9187523506980572004536),(1658,53330676531260),(1659,10804707336),(1660,123709689569486),(1661,15101280465),(1662,4575080794195117850661),(1663,4575080795294830805029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755182 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8841d3c6750ed5 0x1d8c15487650a1a 0xbca110c0fd04b2 0x15ec1ce83450ffa) (w 0x211438a82030b02 0x1dfc17a850d0c36 0x2c944238417089a 0x17344ed87350efa)) (q (w 0x2b6407e851d0aae 0xf400a84ba84b3 0x5611082590efa 0x543b188af0ec1) (w 0x7cc67c40158442 0x11ac49485a50392 0x5440681c98dfa 0xd2a00ac0fd0a3a))) (q (q (w 0x7ce2ab8635045e 0x12342f2844d1251 0x14ac39a842f0c16 0x28542bd86290716) (w 0x7fc2ab851d04f2 0x542f4801501fa 0x170c458401581fa 0xd2a110c4af025e)) (q (w 0x8be47e854f0c6a 0xac0c882150479 0x23dc09785c302f2 0xb4a12cc51d095e) (w 0x1aec4c18c9100fa 0xe54080838f0686 0x88628c822080fb 0x1cd2154c5cd1421)))) (q (q (q (w 0xbce2e68557045e 0x17340bc85a51041 0x2f8c44e8550868b 0x15f40ec81f703d6) (w 0xdc42308bfd0a56 0x123c0f3838b089a 0x155c31281010cbe 0xf8c1b8c42f0a3a)) (q (w 0x3f400a872705e6 0x223439a42f38e5a 0x19021c7c0fd002a 0xdc410b803d0652) (w 0x9ba194c38f01fa 0x10bc19486110442 0xbcc00a80fd071e 0xca625788a08443))) (q (q (w 0x1df4590844d0545 0x3f4179851d0442 0x147444981f28443 0x108a0f9c1ff0aae) (w 0x14ac217861304f6 0x9e43f4857b0e6a 0x9440ff85570a3a 0x5407e85cd0442)) (q (w 0x194067804e802b 0x962027c31f02aa 0x17345de830d02ea 0x72459340658dfa) (w 0x5600a80fd0a3a 0x32633e80c90c8d 0x252c154852d1101 0x155c2e6847311da))))) (q (q (q (q (w 0x1ca207ec6fd0a3a 0x1c241684015802a 0x2cbc31c415585a6 0x20e415280bd0616) (w 0x5d62e78bc30fb2 0x8861138adf0799 0xa0412cc5eb0109 0xaa62d8819084f3)) (q (w 0x1d42179cbf50f39 0x1d2c4734215842a 0x336c103430d8072 0x93c1bb821101a2) (w 0xb2c23289f70492 0x76c0ef8607061a 0x81e28481471172 0x484069866f0105))) (q (q (w 0x74c39a406b80d6 0xc7e289801483a7 0xc221b8c2c11539 0x2d444338bb30152) (w 0xefa054c20b0162 0x54057810118ee 0x26621bbc2ab054e 0x173c4ca88fd0a9e)) (q (w 0x26342f1828e871f 0xddc1c78b551686 0xa9c00a82a5063e 0x26021bbc3e30556) (w 0x194429a8b070b0a 0x2c1a1c7c2850416 0x124a1cac42f1912 0x79e0f3848f1456)))) (q (q (q (w 0x1a3437583950592 0x10bc15582a7033a 0x2d0c2598287033b 0xddc1c783e316aa) (w 0xb2600a82a70556 0x143c0ce82871685 0xdde16483ec833b 0x1caa1dfc4b316a9)) (q (w 0x6741648411807a 0x1cd20cec01506ee 0xa944ed872b1326 0xc2403185f28593) (w 0x82c13c870d0b0a 0x25aa1bbc42f0162 0x1bd4325867711fe 0x234c2c485eb0dd6))) (q (q (w 0x105e217860f072a 0x49c339869d0515 0x105c1318cdd02d6 0x315c35a83cc824f) (w 0xddc1df812684c7 0x1aa2093c42f04c6 0x5ac0a282b503ea 0x10bc1318613033e)) (q (w 0x19aa0c1c183030a 0x5ac07a8145014e 0x98c0c1819b0342 0x144c1bb8127085e) (w 0x67400a862507c6 0x144c01e40f58592 0x1cb400a80f50e56 0xb54448860e81eb)))))) (q (q (q (q (q (w 0x5ae01381b2824f 0x2b8c2c181fb0e4d 0x1cba0c1c541073e 0x175412f82390266) (w 0x6144b98730830b 0xb14093827b050a 0x17ec1a582f3073e 0x155c2ca85a90bca)) (q (w 0x251c31d86390a96 0x2a042e78b1b08d6 0x49e152872b002a 0x1320c2c2f30029) (w 0x128c37a86ef01f6 0x183c30684250a66 0x8e2026c39f069a 0x1d9412f81750266))) (q (q (w 0x4cc0b5419d8ece 0x5ae2a08ae30a8e 0x7ec2c182e31586 0x1754026827b033a) (w 0x16a42d28595002a 0xe7c31d85570bca 0x18e42fd834b0a82 0x11ac2e789471502)) (q (w 0x60a026c32f0e56 0x251c00a85d50966 0x17ec1a5863b0aae 0x1cac23585cf0c72) (w 0x1360268a81065e 0x11ac31d8557030a 0xcbc093872b1636 0x251a093c2a501ea)))) (q (q (q (w 0x2c9c0c1c5cf08d6 0x3d418f81270326 0x2f8c39640f5854a 0x2f4598412781ea) (w 0x27dc127854b0616 0x6162e7814708ca 0x676087825f0471 0x67e4ca81851371)) (q (w 0xc220fac01508fe 0x10bc42c82790e1a 0xd2c0b588ca8517 0x15742d285fb16aa) (w 0x2494206863b0c72 0x173c00a85d50ece 0x98c14589fb02d7 0x18940c2825d085e))) (q (q (w 0x49c0fa8015007a 0xa2c12e418581ea 0x61215ac0b11786 0x15e4293418588fe) (w 0x26843b34377977a 0x103600a8bc30f3a 0x155c423867f074d 0xe9e31285cf081a)) (q (w 0x2d5432b82bf0ed5 0xddc5aa440d802a 0xf41d3840c882f 0xafc3b343a788fe) (w 0x34c0ee8b36881b 0x1032069cbc5028e 0x173c01e80d3082e 0x34e00a80f5074e))))) (q (q (q (q (w 0x72c06982bf12c9 0xe9c21782b504c6 0x540c280f50c4a 0x2a2069c72d024e) (w 0x34c39540a984fa 0xe9c0fa40d3807a 0x16120c2c03d0e56 0x68430541cb8416)) (q (w 0x59c0b541a18c1e 0x1cac23f816b8e56 0x9240a387e1085e 0x72c0d085890bca) (w 0x64c07a8185085e 0x5401e812701a6 0x17ec1a540d38e5a 0x11ac2e78a810c72))) (q (q (w 0x2a40ce8832824f 0x24a40fe87970b52 0x1e742ab86fd0b26 0x1a3c23582c50baa) (w 0x54167827b04ea 0x1cc2054c0d301ea 0x676235863b0aae 0x6ac047837b0695)) (q (w 0x202c09d818b0d96 0x17f412f84670472 0xddc49481fd0b52 0x1cc423585570dfa) (w 0x1a3c0548bf3033a 0xb3c13d82c50baa 0x2c9c07a801501a6 0x2d142e4408f81a6)))) (q (q (q (w 0xae40f082751466 0x67c0c9804c8153 0xf4395846b0306 0x24540b74183802a) (w 0x1f5c3b280630c02 0x16942ab83770b9e 0x1a3c0c1840d1252 0x1cac23580f5002a)) (q (w 0xafc069803d011e 0x3d4069808f0306 0x23245c38970811f 0x23e18f808e81a7) (w 0x3d64ca88491465 0x1bac1ca82cd03cd 0x10bc4e9864b0d1a 0x60c2598b808307))) (q (q (w 0xb2c07a81168307 0x540478bc3054a 0x157c3a140f58e62 0x45e2e786e5045e) (w 0x19343a580bf14e5 0x6744c68606833b 0x45c080803913a2 0x3d600a808f01ea)) (q (w 0x54282847f02e9 0x5407a8b55033f 0x3d63968411007a 0x1cb407a82c90309) (w 0x6e41c789bc81eb 0x58c05882790516 0x76c0c140b1885e 0x60e2178163007a))))))) (q (q (q (q (q (q (w 0x34a0d5c015011e 0x34e2c4858f0422 0x9244de89bf04b1 0x58c0a38b7701a6) (w 0x6ac39883bf085e 0x5404786250162 0x34e07a872d007a 0x1e0437281e9022d)) (q (w 0x34a07ac9db0f3a 0x16541b840d3863e 0x284c32181670696 0x12bc1bb8231164a) (w 0x76400a86250a2a 0x34c2ab85cd011e 0x14f4166823482c7 0xa94226834b02ba))) (q (q (w 0x2c9411784ef0c6a 0x155c2e681d911fa 0x1e5c5458b548357 0x34c04781630356) (w 0x22320b1c015007a 0x1cd41bb8a4d1516 0x34c26c816303a6 0x18ea0b1c015007a)) (q (w 0x1cac1528b251426 0x155c3128163030a 0x58e396803d01a6 0x12341a5838b1539) (w 0x5aa0c2c44d08ea 0x8740c2852b1182 0x76428a823106ee 0x10bc069855709b2)))) (q (q (q (w 0x189405881830e56 0xf400a808f02c6 0x5431280b116aa 0x1cb40b1803d011e) (w 0x34e47d86868163 0x2c600a85130161 0x48c519819f0b7d 0xc32091c0b103c2)) (q (w 0x51c34786070596 0x2c404781230f3a 0x1b4439a4123802a 0x48e05881230aae) (w 0x5a40e480f50f25 0x48c27f85090a1e 0x1cac04780150162 0xb9a07ac0b1065e))) (q (q (w 0x5d415282990f9e 0x120c04781d90d1e 0x11ac054876b124a 0x2c419780f50e56) (w 0x1bf43744123802a 0x48a0b1c18b0aae 0x24940b1879d0a12 0x1cac23580a90ed6)) (q (w 0x23c0ec801501ea 0x1cc2054c0b1065e 0x3d600a80a9040e 0x97c11c84670275) (w 0x14ac516860d04f6 0xc6c1a5839f0afe 0x179444e81cd09fa 0x18ec28a85a50b52))))) (q (q (q (q (w 0x1bf4494816303fa 0x175407a85570392 0x5416280a903b2 0x2c423585cf011e) (w 0x13207ac0b1164e 0x1a3c28582a5032a 0x3d439580a9011e 0x48e00a80b1065e)) (q (w 0x24940c9840d0099 0x11ac05481230ece 0x2c419780f50e56 0x11ac0b18924809b) (w 0x13f4185896c8153 0x1f5c0b1889d039a 0x18ec28a85a50152 0x7642ab81c91252))) (q (q (w 0x11ac2e78015011e 0x2c419780f50e56 0x23c289804c811f 0x2a1a00ac729002a) (w 0x8a4539404d857e 0x23e080820b13b2 0x75a054c0cf0639 0x2c6185832d114e)) (q (w 0x23a07ac061186d 0x4041b3882904fa 0x21440ca8c90811f 0x193420e8cf505aa) (w 0xd9c4ec808f014a 0x4043ce87f90416 0x2943fc864c8247 0x1b6c5cf83671922)))) (q (q (q (w 0x1cb40808123188a 0x52091c01512d2 0xc0c20f416392d2 0x5ae0b1873482d3) (w 0x12660280490801 0x60e097850102f9 0x124c53280b109e1 0x265c0cc842913a6)) (q (w 0x54312865d0956 0x61628381010eba 0x3a405980b103a1 0x173c1e080dd01be) (w 0x1492059c015076e 0x60c602804910f6 0x1c3c397820302d2 0x8fa024c3b70b9e))) (q (q (w 0x256c1ce80790112 0x14b4225870f0e5e 0x157405488ed0102 0x14403081850092) (w 0x173c28387f90166 0x4040b18015076e 0x1cb4091816b0e62 0x2be406887c28093)) (q (w 0xa9409f83d880f3 0x100405e87c31112 0xedc2e785630636 0x1243934089802a) (w 0x3e400680e48093 0x11e023804b0646 0x1c3c64d83a100cd 0x33c06687bd001e)))))) (q (q (q (q (q (w 0xd2c0238401017a 0xafc54b83151546 0x6341628015076e 0x12439685cf12f6) (w 0x3a415580f48097 0x4046228b43014a 0xedc2e78285173e 0x15f41c58727002a)) (q (w 0x23b4296834b0a82 0x1c9a033c1930b9e 0x59a054c6430e76 0x33e05182a50a36) (w 0x5ac04480a900cd 0x23b40c881f30a3a 0x12c1a285570b9e 0x3e60fc888880cf))) (q (q (w 0xaac153813f0d0e 0x43c00c807902f6 0x9741428c0d1052 0x6440c980670f1e) (w 0xd14476825b0a5a 0x13642ab851d03e6 0x173c31285d50096 0x25ea033c01512d2)) (q (w 0x173c02481ff09ae 0x1544124404980ce 0x2d0a03cc2090b52 0x1bc13d8cf50e9e) (w 0x1840be813f00f2 0x2043fc80b300a2 0x14b41db8aad0202 0x23b40c881290326)))) (q (q (q (w 0x14741a285570b9e 0x1240f98727002a 0x3112024c72d00ce 0xd744688b9f019e) (w 0xd2c2a0857d06be 0x7cc27f80890152 0x1bb44b489590a5a 0x155c2e788ed0322)) (q (w 0x540258049068a 0x23b40c886ed0976 0x155c02485cf068a 0xaa2033c0150096) (w 0x2ef425788f702a6 0x19c2e2883b00f3 0xedc2e780490096 0x3b41c24049802a))) (q (q (w 0x12c28e81c88097 0x173c024873f1106 0x17042bb4049802a 0x18c51388e68097) (w 0x1934648815480cf 0x237401c81df017e 0x2544289810100ce 0xec2ff40678416)) (q (w 0x2941c6896d0d7a 0x1f6c058875d078a 0x40446e88e700b6 0xedc1e085cf050a) (w 0x1c9c0248513002a 0x1240ba87308077 0xec4a180490a26 0x2ca01dc72d02d6))))) (q (q (q (q (w 0x16e02480630072 0x2260248513074a 0xa6402d80fb135d 0x144c044897b03f6) (w 0x1cb401d80490b9e 0x3ec1c584a48077 0x12403180dd00da 0xc2c39f80bd0806)) (q (w 0x542e7803b0352 0x318c107403b88fe 0x28244b3867311b6 0x5e02a801708ae) (w 0x12441c683311615 0x1fbc67e88288093 0x17c4081802e80b7 0x1a6400b882880db))) (q (q (w 0x1cdc02480af01be 0x37c02e80550d32 0x5e394803b175e 0xfca024c39d0695) (w 0x35419d82f705ea 0x404245842f162a 0x22645f87b30416 0x1c341e687f30cf1)) (q (w 0x18b446186328153 0x2bec0cd80a88163 0x2ebc3d988650112 0x5e39480170416) (w 0x4ac0d9802709a1 0x53410940278a76 0x20ec25986a3006a 0x13645d78865021e)))) (q (q (q (w 0x1ca400b820b088e 0x57451b8b4e802f 0x89a044c8f1055a 0x2d4a059c22519fe) (w 0x253c34340cf943e 0xc92091c2830202 0x188c09180cf08ae 0x2fc0578a0d0416)) (q (w 0x33e08082ad0f52 0x48e22b854d0c65 0x15840aac2c10695 0x5762c1857b0b4a) (w 0x8fa0b1c1bb17b1 0x11fc24e41678a6e 0x5a4067873682d3 0x33e3998729084a))) (q (q (w 0x159a0b5c2191555 0x5aa05cc3e10172 0x33e39980cf080a 0x176a0bac519099d) (w 0x283a0c2c5b509f2 0x70c19c419995ba 0xc3c2a085830742 0x2a8c3fb834b071a)) (q (w 0xa9415582a71512 0xb043b9419f8326 0x15040cf85830a06 0x18e41a585950b4a) (w 0x2be41528a891546 0x172c498801f03ee 0x40421484310432 0x10bc21281990ef6)))))))) (q (q (q (q (q (q (q (w 0x1ccc21281990456 0x13420ccc5a1085e 0x7dc29d812b15d6 0x6a61a6834a833f) (w 0x33e06781990e69 0x2f720ccc47d106d 0x13320d5c4af0a2a 0x28d42d288d9005a)) (q (w 0x6ce2908aaa805b 0x10145078a6f0171 0x2e62e58007076e 0x1ccc0dcc4250e52) (w 0x148429b802c8377 0x5fc0dd402d8b66 0x68c67c40cf819e 0x6ee545878882ff))) (q (q (w 0x127a0e1c15b14ad 0x68c1a5839f0a86 0x1dc420383e30a2e 0x1dc36541c98172) (w 0x6942fc81910ad2 0xe7c35886191036 0x1c28b834b0a7a 0x1de59f81690b66)) (q (w 0x1cb416284250e6a 0xa142108826834b 0x127c4a9817e8397 0x6920bfc40708d6) (w 0x2ee39680bb0396 0x10940bf82410e6d 0x10940e4872d0176 0xe7c55440bb819e)))) (q (q (q (w 0x33e28b81a30696 0x12e40718a5b0695 0x2ee05d873281c7 0x8b20d2c46d01c5) (w 0x25541cf834b0dfa 0x2d340dc41c9958a 0x6e6555852102d6 0x1dc20e5c0ff1521)) (q (w 0x6e421280b9029a 0x1d8c217876a8173 0x86412b85e0839b 0x1ab421781ba83a3) (w 0xf040e688b303a2 0x172c05d81b90172 0x6e65e1822a8173 0x10140168b4d0e51))) (q (q (w 0x1c9c2228425035e 0x2ee05c85cb0176 0x101405d814d0e59 0x14dc0ae40b98172) (w 0x2ebc06f40bb946a 0x51c08a886482bb 0x1d543bd41158416 0x73615d82e68377)) (q (w 0x1cca05dc5f70175 0x4c400740b98172 0x74e1db85d1155a 0xf5a0ebc5d11559) (w 0x33a0eec46308d2 0x109405c8733080e 0xa0414486868173 0x124c1c88a08819f))))) (q (q (q (q (w 0x77e3fc8647091e 0x38a0f0c1f9019d 0x776201844303ba 0x100c0d2c4430349) (w 0x287c40b834283cf 0x5ba0f4c101055a 0x7820a1c1430992 0x20a45d587d912a2)) (q (w 0x1c18a41e18416 0x1dc419587f283e7 0x7f612b8a5483eb 0x81e65d80af05f5) (w 0x1c9a107c1991525 0x1d7a0fec5cb03fa 0x5ac3b28405117a 0x7f439a85cb088a))) (q (q (w 0x1ccc12b87268427 0x177c45587288453 0x84c39782190452 0x84e39980b903fa) (w 0xf8c222827302d5 0x7d43c442298b96 0x177c117c407045b 0x8d610c825703a2)) (q (w 0x1d9444785290ebd 0x86400382350ece 0x84c114873503fa 0x5920fec7330172) (w 0x67a109c17b125a 0x1c398422999c2 0x8d45ab872e846b 0x8fe0fe87330a42)))) (q (q (q (w 0x1c3c98a8b0ee9 0x1e6408a87728483 0x2a2c24a877a84b3 0x1dd212cc24104b2) (w 0x1c6a103c007040e 0x20d407f827b040a 0x27c4103879d11ce 0x81e0038775015e)) (q (w 0x7541af8cc701ed 0xa744a082dd005a 0x159465d85830af6 0x1c3e5877913e2) (w 0x172c52a84b3111e 0xb408a8736805b 0x82c12680bd0906 0x172c52a8207028e))) (q (q (w 0x7843bd402d911e 0x814524872081ef 0x4544f8829f04f6 0x81c003802d01ee) (w 0xb644785cb14aa 0x1dec0ef80d10fb1 0xb405780ab014a 0x172c52a888f040e)) (q (w 0x2e411f888f04b2 0x1e42016c73303fa 0x10ec3c5878900be 0x2d7c3c4405f800e) (w 0x148402f825881ef 0x1e4408a877080bf 0x96400384210f16 0x1ccc016805f111e)))))) (q (q (q (q (q (w 0x7ca016c72703fa 0x17e399802d080a 0x16942fd81550b05 0x2a5c42581fb0a76) (w 0x4562da8521003e 0x169c2fd80470801 0x7cc42582bf031a 0x1c00f847f152e)) (q (w 0x51c12680bd0b96 0x17c08a82410416 0x11e399802d03fa 0x70c5a2815b1011) (w 0x1ccc0fe802d008e 0x1e7c418879c805b 0x24ac326843c808f 0x36406f80bf00ba))) (q (q (w 0x82c08087f90f4a 0x2734107405d8caa 0x174051804b00e2 0x12e0038047080a) (w 0x1e4402fc8310e69 0x10140b5804b00e3 0x9ec65d404b8842 0x1e7c4188a9b0f3a)) (q (w 0x24ac3bd40d9800e 0x287c09c41158f66 0xab44e488170246 0xa1408087790f4a) (w 0x36408a827b1976 0x11206cc04b0202 0x21dc39a40458842 0x1dc41958044822b)))) (q (q (q (w 0x116210804b01b2 0x1484162815b0bbd 0x4040ae404b808a 0x116025804500c6) (w 0x10843b882fb1975 0x1143b8832b022a 0x21a2022c4210096 0x24ac326841d0296)) (q (w 0x1fe402e8367014a 0x1cdc00380470202 0x1dd2023c40502d6 0x7a2025c793117a) (w 0x48c39489c90722 0x11c00382ad0096 0x2e343bd404b808a 0x114023804b00bb))) (q (q (w 0x2bc3f98796808f 0x2abc038404b95b2 0x86420285b702d6 0x114117816a80e3) (w 0x17206cc04700e2 0x1c406c87351062 0x175a023c045008e 0xb43998405058a)) (q (w 0x17405c805e80bb 0x6e202ec737005a 0x11c1568ccb015e 0x1ccc016805d0172) (w 0x3665b6877a80e3 0x11c022805d00e2 0x1c605c8733005a 0x78c48981090e25))))) (q (q (q (q (w 0x2a2c03b83dd199e 0x18c07b84070e5e 0x17c0238045058a 0x114038805d01b2) (w 0xb405c8733008e 0x223c2ce8808808b 0x9ec3424047858a 0x82c2598193033e)) (q (w 0x11c08087f9003e 0x334338405d8432 0x1124435821b001a 0x7dc29f858306be) (w 0x5a447e801f031a 0x86424185cb0b66 0x3112006c0070962 0x2e7c052864d1922))) (q (q (w 0x4043fc877906ce 0x17c0c9801e80bf 0x174006804b8096 0xb140e1400d808e) (w 0x2c8c0dc405d801a 0x1740068047169a 0x1ccc05c802d008a 0x114023805d0096)) (q (w 0x3605c8733005a 0x1dc42908229003d 0xb1452b815b0842 0xc84116404b808e) (w 0x17602580470432 0x101c046815b0bb9 0x34025805d01ee 0x172c00380b9008e)))) (q (q (q (w 0x1ccc022802d058a 0x12bc2e08174801b 0x11608e8850805b 0x1342023c83f0cc1) (w 0x4ac29d815913ae 0x1052025c50104d2 0x34395405d924e 0x24f40c5821280bf)) (q (w 0x8d439940719982 0x1d7c20581d080ef 0x2e631b8736811b 0x11541b040d984ae) (w 0xec208ac76d01ef 0x47655c87b7054a 0x17c03b8b3b0e59 0x36606c873280ef))) (q (q (w 0x1ec4531875d0685 0x364393412b818e 0x1ccc006808d0b6e 0x2ebc08e407780ee) (w 0x1ccc02f825703fe 0x1c9c39981d10812 0x1c038407780ee 0xf040e8840b0432)) (q (w 0x7fc3998257001a 0x338c038c0770e4e 0x169446c407780be 0x2a34331408d946a) (w 0x1ccc02f8ab9054a 0x1dc39b87350d26 0x1dec20587ac81b3 0x171c39b411d8ef2))))))) (q (q (q (q (q (q (w 0x864006811d01b2 0x4aa006c73300ee 0x17c08087f9097e 0x1c45cf872d00e2) (w 0x2ec51a400d801a 0x2104671873680ef 0x1ccc10c85b70812 0x34394807100be)) (q (w 0x3602f80711736 0x17c038c3170e61 0x360068733000e 0x42402fc40906f9) (w 0x167c16d85e08177 0x1afc51e40d994aa 0x10c4214835b097a 0x82c4158c090bce))) (q (q (w 0x1a5410f411d90a2 0x61c0a78b748257 0x1a6c322828d0cf6 0x66c58a8121017e) (w 0x3e662380f88243 0x179c14080eb019e 0x89c5ac819b0242 0x1a1a09cc20b15f6)) (q (w 0x275411240f981f2 0x3840fc86668297 0xac413584510f86 0x214400c85ef0046) (w 0x661058225014a 0x12b42c88b910769 0x3a2092c1250cde 0x712074c8e5089a)))) (q (q (q (w 0x246414a829d056e 0x10e41c688b4829f 0x1c0c504848f0922 0x2bc25f81f90dae) (w 0x239c46e87f91862 0x82c4a880630a26 0x24443ce4155801a 0x1cd4005872a82b3)) (q (w 0x576229855482b7 0xff20b4c0010ec1 0x36c4b680bd0616 0x24fc5c980a305da) (w 0x5ae2e880630806 0x22626180bf0111 0x20a457d828901f1 0x34e5e880d282eb))) (q (q (w 0x92c111814505dd 0x34c05280d11112 0x1de20a2c20b12a2 0x5a43c24187858e) (w 0x62e0eb800e82d3 0xcd20a2c8f10289 0x63614d81050726 0x12fc4e286f50679)) (q (w 0x32e5b580cb02e6 0x2d643c786a30f11 0x18406f812101fe 0x43c57d88290416) (w 0x1245ae41218fde 0x8144d582b7087e 0x136c024c5bd020e 0x1cd413d81ff0a3a))))) (q (q (q (q (w 0xb1441481210e1e 0x3fc1cb80e882e7 0x1cac39683b70ba2 0x54c48d40e980c2) (w 0x1240a7894105ae 0x12628e81ff09b6 0x1cc4074870f0e6a 0x4863ad812081d3)) (q (w 0x53e38886810e2d 0x21645ba82b30d41 0x80c0bd813f105e 0x66c0878121029e) (w 0x147410588290fde 0x1c9c340872c829f 0x5c3c040e981d2 0x1dba0a9c00d0f16))) (q (q (w 0x64e0068771002e 0x3438b80170e29 0x1e14351877e8373 0x70e00680170272) (w 0xadc0fa8425035d 0x1e3c35182050f12 0x2bc0a982c50386 0x53a0d7c27b0326)) (q (w 0x43c0dc81af04b6 0x2bc3d988bf0242 0x175407481530326 0x10ec39540e9801a) (w 0x53e4d487348243 0xab4261827b0295 0x82c0908727029e 0x1d220a7c0e90e56)))) (q (q (q (w 0x1e5c0be865b00a2 0x216401380bd027e 0xb9c15282b70496 0x22fc236827b021e) (w 0x1ec0c387cf0f66 0x120c00682c503fe 0x204a013c51d0416 0x1f5c3b283cd05d2)) (q (w 0x9542964153830e 0x13dc0bd8ccf0696 0x1a8c0a9882f027e 0x9c28e820b0d62) (w 0x1fbc087882904f6 0x4fc101817a82fb 0x1dac510882f0e3e 0x1fbc087817d0ef2))) (q (q (w 0x2ebc013851d0416 0x53c398802704b6 0x3a400685d50e56 0x1e7c01d8780804f) (w 0x53e01d873681d3 0x1caa0bec72b001a 0x9c0be41af829e 0x304413d8152804f)) (q (w 0x54e0c387d7015e 0x263c51b81b70041 0x82c1568869105a 0x10041aa89888043) (w 0x2f40fc844d1412 0xe5c3de88e50926 0x1c3c396806101fe 0x2ac1db85d10092)))))) (q (q (q (q (q (w 0x126393873102e6 0x143402483690041 0x1cac39a8027001a 0x1262dd81aa8043) (w 0x1dfa030c78f0f12 0x18400b87850092 0x3428680210326 0x14b2010c0270e62)) (q (w 0x2cb430c85830bf2 0x110c5f681dd12de 0x13fc39585bd1726 0x11b45cb81d28093) (w 0x1243c289590806 0x12841384049801a 0x186006850d0e5e 0x3ac13084c10d41))) (q (q (w 0xf2c0cf85870322 0x2bec00d811b04f6 0x13fc01a87b3117e 0x5e4057800d0a1a) (w 0x1de44ac85d1095e 0x8402480610f0a 0x86013800d0e62 0x24a446f838318f9)) (q (w 0x1cdc01d85f50efe 0x1e9401d8784806b 0x3428680350093 0x9c010800d01d2) (w 0x9e09e87348043 0x24ba010c00d0042 0x5b44b6813f0616 0x1a8c647810f05da)))) (q (q (q (w 0x18c28985bb0a6e 0x34413286a4806b 0x1d945a88b7d07ba 0x55403380fb05ca) (w 0x1cb400688f100c6 0x8400685d51586 0x1cc40068021006a 0x2240a940618e56)) (q (w 0xd4105807b12a2 0x1cac006851302d6 0x1cd4010873100c2 0x86395800d029e) (w 0x82030c4e90189 0x2692010c00d004e 0x264161855308a2 0x492013c5e70eba))) (q (q (w 0x20ac05580a50916 0x82c2f3882910a2 0xd041934067878e 0x5d2044c6bf0d82) (w 0x16440448003014a 0xa0406781890d92 0x83437c802700ce 0x179c07583c70416)) (q (w 0x1bec15e81c68007 0xf1c01387f90df2 0x472013c5e701d6 0x143405f80d10272) (w 0xdcc1614067801a 0xfc1a883391446 0x5d407c870301ae 0x222415881350d1a))))) (q (q (q (q (w 0x9c03384e90f86 0xe1e0800280cf 0xf04001850d00cd 0x340758119078e) (w 0x2bec05440038bce 0x64c05788bf085e 0x8439683c70006 0x4440a280268007)) (q (w 0x84006851300c6 0x5ba001c72d0006 0x9e2f389cf1926 0x19e1738c4710f9) (w 0x120c3938ca11105 0x2bec13d80668113 0x1ecc0ff8ca117a2 0x120c3948727175e))) (q (q (w 0x842f380eb078e 0x8400181190112 0x2ebc06940678e56 0x444044820b12a2) (w 0xc010872b004e 0x19c031800d0a26 0xe0108067100a 0x325433680550319)) (q (w 0x19343e9824308b6 0x1fd44448061026a 0x2ae407580ab014a 0x4ac10f83c7018e) (w 0x32c00180210bce 0xc67180030042 0x1db401d87608007 0x186001817c804f)))) (q (q (q (w 0x19e3be803b0f21 0x11e42cb85ab140d 0xa8c45080a30902 0x14740068015043e) (w 0x103c39885570b9a 0x1841f1800d0baa 0x2a607e87308113 0xe00187370112)) (q (w 0x18400180cb0041 0x267403b85688007 0x14dc2bd858306fe 0x147a010c5bd0a02) (w 0x123a030c05b038e 0x191c1a18a09079e 0x30cc03080a5097e 0x23ac0df8367132e))) (q (q (w 0x34283820b0956 0x205c3618a7a80c3 0x2cc1128807131e 0x11202dc20b00b6) (w 0xac41738a0104f6 0x29406887c3054a 0x18407d805b0156 0x8439784ab11d6)) (q (w 0x6fc31284d90e6a 0xf04006820b0a0e 0xc00b872703fe 0x5e396872b001a) (w 0x140417389f105d5 0x2743d9879704f6 0x1ec09087cf0ef2 0x1894006850709b2))))))))) (q (q (q (q (q (q (q (q (w 0x5c00181ff0906 0x100c22180e28043 0x14dc2128220808b 0x54c05784d50a02) (w 0x82c2368045030e 0x1cac010876b001a 0x340018507002e 0x6200bc00d035e)) (q (w 0x82c60d40198502 0x16441d984e68043 0x6f41de84ab122e 0xf1c2f3802109d2) (w 0x341058507037e 0x122c4b888a4808b 0x6c5ac833b0722 0x71c02281f901aa))) (q (q (w 0x141c0df86870042 0x3400c83c70416 0x198426f83ce8033 0x1aec4b88c41114a) (w 0xcdc19d830f0726 0x354082801b16b2 0x11433681c703f2 0x6fc5e8868b0d0e)) (q (w 0x341e3820b0a0e 0xd642a68418808b 0x310c4e286b3144a 0x11405780210502) (w 0x82c0df83c70032 0x5c001800d0a0e 0xcfc058401782fa 0xcdc18784e30732)))) (q (q (q (w 0x71c46d801b0676 0x1a1c50086c70dba 0x66c13e841d011e 0x1fbc4148869131e) (w 0x141c10581bf055a 0x252200cc00d0eb6 0x6400b401b8702 0x2d3c0a540198006)) (q (w 0x6fc1568ad5146e 0x141c05280ab0416 0xc00b8019001a 0x3200bc00d035e) (w 0x28142aa40198712 0x1ed444c8a6d075e 0x31c55c84e1060a 0x345b883110a0e))) (q (q (w 0x5e00180170032 0x5f400685071619 0x1642006c0170006 0xc5c00640198d82) (w 0x125a001c003002e 0x1df2006c8df06ee 0x61c3b8401782d2 0xec00087908043)) (q (w 0x61a022c049002e 0x18ac00b832f0016 0x9e0228026802f 0x1cda022c0150ef5) (w 0xdcc5ce40498152 0x2ba43cf405b94d6 0xc10a40618f32 0x134c180819100ef))))) (q (q (q (q (w 0x12bc47b823102f2 0x1ee00185c30ba2 0xd1c5b8844f0aa9 0x141c1888be90556) (w 0x3a044c0c70f62 0x170c09880790776 0x1e600185790b9a 0x2060408201001d)) (q (w 0x17640bd81650086 0x4bc2e1850103fe 0x18841ea806e8087 0xda4168408f8006) (w 0x9ec0ee808b055a 0x23642d285ad011e 0x4bc29b861d0a02 0x59a04ec0030b86))) (q (q (w 0xccc272838b0a96 0x6644e684010616 0x7ac04e80610786 0xbb4181808f0e86) (w 0x167c2d285ad0952 0x140403d88d90c3a 0x4bc2e184b30a6e 0x1cd4001803b076e)) (q (w 0x18639a800b0e56 0xedc18181990315 0x11dc13b80e4811f 0x51c398409d81e2) (w 0x40447388dd00d6 0x1cc2052c0030a26 0x16943e2810f0a16 0x7bc3f889230b36)))) (q (q (q (w 0x14dc25980a50e4e 0x18439a80350006 0x1d603a809c80c3 0x1cd403081dd0e59) (w 0x25b406681ce80c3 0xedc1768199011e 0x1d40eb408f8ba2 0x2dc06d800f017a)) (q (w 0x17441db80a3016a 0x1840ad40758006 0x106001804080c3 0x276030886d0f41) (w 0x6ca030c0610e65 0x27604e8061080a 0xc09785010119 0x13e407380d8814b))) (q (q (w 0x2a639a80610006 0x2ae001829713cd 0x94c39383691199 0xc2e9852101b2) (w 0x18404e872b0152 0x39c0c240618e6a 0x43435b409d8006 0x17640bd821302ca)) (q (w 0x1ec28081ff1106 0x2a60018251025e 0x93a057c0030525 0x1e6a058cbe7122a) (w 0x50463640b3801a 0xba05ac24f0496 0x4044f78103090e 0x1c9c2f382ad17c6)))))) (q (q (q (q (q (w 0x544040402f80c2 0x7fc2ec817b0426 0x170c280802f04a2 0x179c6128003025e) (w 0xbe39684d900c2 0x1cac017807b0e61 0x1a7c0368be2805f 0x179c156810113de)) (q (w 0xbe01781ae80db 0x12dc3de8c270395 0x3dc0b840818006 0xb8403440b7818e) (w 0x302412881ff04f6 0x1bb42958763056e 0xe243c5802d08be 0x18409780b70a02))) (q (q (w 0x32435e402d8006 0x28a406e801300aa 0x113c04481010eba 0x29b40ae4013818e) (w 0x2dc411d87b5068e 0x1e44d687670622 0x4c063844f0eda 0x243a009c061005a)) (q (w 0x4fc5bd824d0146 0x7fc0b2817b00a2 0x31c09785c30a02 0x4c02ac00304a2) (w 0x3043c54013805e 0x4c3c880790e0a 0x1c92009c02f005a 0x133c1a8852b1882)))) (q (q (q (w 0x21c1fc859f0616 0x6b405e872b0806 0xab44fc89ef089a 0x120c09785c30bce) (w 0xb6001850100c2 0x1cac398804f1291 0x924104806f08f6 0x2f640b181c1105a)) (q (w 0xb4370827b04fe 0xab44f7812f0782 0x27e42f38c7106f2 0xb60018061035e) (w 0xb4395807b088d 0x1caa016c0130e4e 0xb6009802d0152 0x93c10883130b31))) (q (q (w 0x31c456a8be713de 0x31c2f38389055a 0x13e28380c0805f 0x18401784830092) (w 0x4c01680550e4e 0x23e45ec40138e66 0x91c0748945090e 0x37403581470282)) (q (w 0x144c1fa806311ce 0xbe44fc402d8006 0xbe2f38aa10be2 0x1ac09f8bbd0e6d) (w 0x144c03188e701ba 0xb426c83f5005e 0xb600180610966 0x84430786150c19))))) (q (q (q (q (w 0xb2c16682490b12 0x142c5e2819503b6 0xbe3988063028e 0xb345ec81411171) (w 0x31c447c89ef04fe 0x6bc2f382ad02c2 0xbc26c851300c6 0x4c01680610966)) (q (w 0x17342ab8328805b 0x1cda017c5150f22 0x145422f802f001a 0x233408083e300e2) (w 0xa42006c013005a 0x1b3400c402d86a6 0x1eac2a986f90dce 0x662f388f9128a))) (q (q (w 0x9140a3814101d2 0x374048806b048e 0xc031851311ce 0x50c0ca89f4805f) (w 0x144c0a3850b178a 0x1abc17f404980c6 0x257c00e829b0106 0x142c5e2804900fe)) (q (w 0x179c0318513028e 0xbc398801d8006 0x6bc25983c100c2 0x2ef400c87368093) (w 0x4fc0a08247048a 0x239c06e809100d6 0x144c03083c10966 0xc02484d900c6)))) (q (q (q (w 0x323c57686a68033 0x1c3c15b808f00ea 0x18c03085c3074a 0x3fc07d88f7095e) (w 0x1cb202ac72b0006 0x3ec02a872b1106 0x660248019035e 0x4a00ec01d005d)) (q (w 0x2e1200cc00d0032 0x257a017c4350536 0x68414883530536 0xbc28985e7114a) (w 0x144c03188f9016e 0x1fd42f383c10966 0x640098061018e 0x1c9c5788736805f))) (q (q (w 0xbc18b873107c6 0x1ccc00c8013001a 0x20ac30a8c08801b 0x6600180428027) (w 0x3407384f90bc1 0x21b4006402f8006 0x15ac3b140438e56 0x2f9a024c0030f22)) (q (w 0x31c156892b08de 0x39c2e180b880ab 0x1c02a8003001a 0xf4c204827b0086) (w 0x39c27c802f025e 0x1cc202ac003001a 0x15400380431506 0x152030c00d055a))))))) (q (q (q (q (q (q (w 0x1e2a034c043062e 0x1d641d680691626 0x18402a800d000e 0x1d9a02ac043018e) (w 0x39c00c8637022a 0x31c02a80070b86 0x186001800d0086 0x94c3de80f30e35)) (q (w 0x1c03083170ece 0x10c0638055001a 0x10243b140618006 0x340738019005e) (w 0x102452240198006 0xc5c3b3878b04a6 0xc00680070032 0x3602a804300c2))) (q (q (w 0xee400cc34f1149 0x64042402f8006 0x313c31382488033 0x3439440438b12) (w 0x124c4c18b5280ab 0x16040c1838b00a2 0x2dd404c854b027e 0x1b414782670d66)) (q (w 0xb440ec8873032e 0x140408082ad105a 0x1460d7800300aa 0x18600a8be10ef5) (w 0x1cc3e38b0f0375 0x2eda030c01500c2 0x99c35981470132 0x20b416886050c0e)))) (q (q (q (w 0x6bc3808101055a 0x15401c89d1033a 0x3403080510202 0x1a5c02c898280a3) (w 0x28245118b530c8e 0xa3c13380230132 0xc0cb842f085a 0x1d2c34b81e480b3)) (q (w 0x124c22b803300fa 0x65c0618059091e 0x148c168898f10e6 0x404156882d1322) (w 0x186006814c80b3 0x123c24984510059 0x2534393402d8132 0x15421780698e6a))) (q (q (w 0xc097800d00a2 0xc2f3801880df 0x4bc280806f00d2 0xc006805100aa) (w 0x18404587f08033 0x1860018051084a 0x2e1c1e6858f12fd 0x205c34f829106ae)) (q (w 0x68445288a3005a 0x12cc39a85e7010a 0xb6001806100aa 0xd0a028c0510e4d) (w 0x15fc04985610352 0xe404c838b0066 0x732019c9910926 0xcc00181ef01f6))))) (q (q (q (q (w 0xf440c885e50bee 0x25342b281330156 0x184016853700a2 0xc00680550032) (w 0x6600680150e6e 0x216a016c9911599 0xa1c42640338f4e 0xca01cc1011056)) (q (w 0xb2019c0030b86 0xb6080890d0d32 0x276c3d081170f05 0x146001800d0eee) (w 0xca00cc0190e65 0xab42ba403390a6 0x213c004877b0646 0xd8c663876f060e))) (q (q (w 0xc5c2cf85ab034e 0x234268875f028e 0x5dc0f780e711b2 0x1f2c3bc8cbb16de) (w 0x1c24184b30456 0xc00685210baa 0x48c213802c8013 0x32ea016c2ad0f3a)) (q (w 0x1c156802d0de2 0x1cd2016c101001a 0x1cac0168737022e 0x1c9c001800913b6) (w 0x276c39585cb07ca 0x6400185210012 0xb621780388013 0x18dc39b85e70065)))) (q (q (q (w 0x14842e1812f01ce 0xce0018055085e 0xfc2016c02d0e6d 0x27cc46582ed0b5a) (w 0x2b2c205801f0266 0x170c02a8033005a 0xc00685210906 0xf942e58ce6805b)) (q (w 0x1c9a019c00304a6 0x14840198009005a 0x2600684830032 0x8e200cc0e11449) (w 0xc11e402d8006 0xe600182528067 0x8da030c0030531 0xc2dc40698006))) (q (q (w 0x1ce00185be80df 0x170a03ac0030b89 0xc0f740798006 0x1f600188ce80f7) (w 0x1d0a03fc0030e79 0xc38540838006 0x22e001828e810f 0x2d52046c0030fc9)) (q (w 0xc408408f8006 0x26600187dc8127 0x168a054c0031365 0xc45140ab8006) (w 0x2fe00183de8173 0x1fea060c00309d9 0xc10e40c38006 0x32e00189a28193)))))) (q (q (q (q (q (w 0x11ea066c00307c9 0xc47b40cf8006 0x356001836a81a7 0xa206bc00301e5) (w 0xc0a440298006 0x36e00180e681b3 0x942070c003025d 0xc09640e38006)) (q (w 0x39e001812881cb 0x4da074c0030ad5 0xc27940eb8006 0x3ce001841e81e3) (w 0x1aa07cc0030361 0xc032406b8006 0x163c10881808007 0x20bc1578a6b13de))) (q (q (w 0x179c0a38bf7055a 0xe405740658a12 0x18bc041893881fb 0x3ac250854b0ab6) (w 0x3ae00680790a6e 0x3fe03b81b50321 0x251413f828705b1 0x1fda081c6e10f56)) (q (w 0x31841a5843301fe 0x14e41bc88a517fa 0x3244f789f90a56 0x1e415689450a96) (w 0x179c06984af001a 0x55a07fc5d10462 0x41627a8bbf10de 0x43648084b50791)))) (q (q (q (w 0x4a088c0090e59 0x18fa009c2b10172 0x93c2c7821100d6 0x66c05441158492) (w 0x30240b681b516ea 0x13d4295813f02ae 0x12bc00680c9177e 0x3e2054c5d10a2a)) (q (w 0x2960528ccf0736 0x3e62f684130c61 0x29608880a50e69 0x343948365005d) (w 0x294017c2ad0012 0x45e1f180e10a02 0x12a076c0ed024d 0x7dc02e8927004a))) (q (q (w 0x3400f80f30ffe 0x1e8c235850101c2 0x108426c8117029e 0x1dc1a540258222) (w 0x5e452881910a72 0x12bc06982310ba2 0x12e07080790f36 0x94025802f035d)) (q (w 0xf8c0708501014a 0x1ca2012c1110842 0x20bc035858f021a 0x14242a68be5049e) (w 0x2400684b30996 0x1ccc0a382ad07c6 0x3ac39a404b8842 0x12e02582ad0e62))))) (q (q (q (q (w 0x12c0d780510f45 0x1cc2025c42107c6 0x12cc39480ff00ca 0x444012804b001a) (w 0x9608884210e66 0x1ac184827f174d 0x1fe44e880a70e96 0x18c1fa80df01ba)) (q (w 0x824019404b8a26 0xb2c08782490056 0x3403c88b902da 0x940a7402b80c6) (w 0x9608884210e66 0x163c0688b871201 0xba028c82f049e 0xaa017c0e10a02))) (q (q (w 0x40c25785150282 0x12c03285131652 0x1ca4197802f04be 0x2c5c15680570e6a) (w 0x3425985d5002a 0xae01282c50222 0x3406d80ab0139 0x1ccc017c50101c2)) (q (w 0xac399404b8056 0x51c4f6872a80af 0x15c0038731055a 0x1dba025c04b004a) (w 0xc6514057862e 0x1e0c3d180c70752 0xe006802f0eee 0x1e0c3d183170165)))) (q (q (q (w 0x1c038872a80bb 0xac025800300ba 0x2ba001c111004a 0xc393802581c6) (w 0x299c21b402b8222 0x9242a6806b0b1e 0xa94317824f17ca 0xbcc0ec808d05ce)) (q (w 0x10c39380010216 0x12cc26c81470a12 0x3400180210222 0xd43b540438012) (w 0x439a40358ece 0x240138043006a 0xac1f180030222 0x1364259801c804f))) (q (q (w 0x6540098114803b 0x142c47c8bc50286 0x740a3850900c6 0xac1f180030966) (w 0xe1c3674013804e 0x1dc1a5834d1176 0x152c2ad86610322 0x18c28988f90152)) (q (w 0x12bc06982310ba2 0xf8c00480790ece 0x32452081048013 0x174428a84af001a) (w 0xd2c3558c8e803b 0xb9c03b856f0ae6 0x742ad807d0322 0x1744236810b056e)))))))) (q (q (q (q (q (q (w 0x1cc425780d30462 0x1e400980550012 0xac01380030222 0x108439983e3035e) (w 0x3459340098222 0x1d8418b802e8027 0x1e0a00ec00d14a6 0x9407e8027862e)) (q (w 0xc0048013003a 0x1c52940138222 0x344ee401d8ece 0x34009801d01fa) (w 0xe08880030012 0x10cc21586cf008d 0x19a404b8ad48013 0xd0c108827f144a))) (q (q (w 0x13ac5d4400d8fee 0x1d7c06087768027 0xbe1a487828057 0x29ea01ac0670f19) (w 0x12ac4cb8023012a 0x1a0404580df1862 0x1b43cb895901ea 0xb444c78873032e)) (q (w 0xab4080808f17c6 0x1ae436040438006 0x30cc091802314f6 0x1a04397808b0956) (w 0x1d4c4c78873102e 0x404047892b105a 0x180c41d8003055a 0x1c9c39980030086)))) (q (q (q (w 0x1ebc39240238e5a 0x23c02c4043985a 0x8e011872d0006 0x2dd435984e30631) (w 0x22c11980df06de 0x1d4c3fc887301ea 0xab44c7882d05a2 0x364323404785ea)) (q (w 0x1ebc0d080b91412 0x12e17e85e71056 0x68402580b9131d 0x1c9a025c5e71056) (w 0x7fc07840238046 0x39c15b405580f6 0x1a2020c04100aa 0x1cd2007c00f01ca))) (q (q (w 0x10639480230082 0xc404080d70e1d 0x30c007403181c6 0x19a44c78018801f) (w 0x24141a18aff0fee 0x10c405f852f05da 0x183c60481b50852 0x33c007827b00fa)) (q (w 0x38c397883b0062 0x1ca400183b70bce 0x23c39680230082 0x1eaa007c72d0006) (w 0x21402581a10172 0x1cd439785e7085e 0xb200cc003058a 0xadc073853f0b36))))) (q (q (q (q (w 0x1ec03980e300aa 0x8c0078019005b 0xc047400f8e5a 0x1cac007872d0033) (w 0x172c2ed400f8e66 0x3c037821901b6 0x112c24c400f8e56 0x19241fd40238136)) (q (w 0x23c0074031828e 0x1782007c72d0006 0x1c9a020c0db0432 0x3c06384550912) (w 0x15603f813a8097 0x1e72016c02d0e69 0x1e6a02cc7a10fce 0x31c02c800b01ee))) (q (q (w 0xfac50b80c480b3 0xc06384550f2e 0xb402c84d90142 0x25f2016c00f0096) (w 0x2dc007404b8b5e 0x11c439a402d805a 0xb400789db0eee 0x1cc2016c00f016e)) (q (w 0x31c00384550f6a 0x27a007c00f005a 0xab436c8be70cb2 0x3c396402d818e) (w 0x16657f80b4801f 0xb4a02ec0030e5d 0x120c43981c100a2 0x27e41bc82ad001e)))) (q (q (q (w 0xf9a028c5e718e2 0x79c0f640658a12 0x1ae039895c80d3 0x333c30b839b195d) (w 0x1b604181f10106 0x1a600780690e69 0x80c253852b00d5 0x2524212806d0746)) (q (w 0x1ca439a80470036 0xab402e800f00d2 0x3c0f387348037 0x1b1407c8978808f) (w 0x27fc17a836f09f6 0x11c3948c1500c6 0x3c241801b0a1e 0xda00dc2ad00ba))) (q (q (w 0x12ac05689c304da 0x40c48083ab01f2 0x120c02887af001a 0x25143d58379001e) (w 0x1744c785e713de 0x9144904037855a 0x106c05e859107f2 0xabc1b6800d035a)) (q (w 0x1eac1bc844d0956 0xab42f389ef128a 0xdc394840300ba 0x2f4625400d801e) (w 0x1ca4006809f0e62 0x3c3d5844d006e 0x6c28682ad00ba 0x6943e7400d80ba)))))) (q (q (w 0x120c01084031106 0x25e452e401b801e 0x131c21284a718a2 0x27fc1b7838b09f6) (w 0x1c9c000802500c6 0x34007801b05ea 0xac4273400180ba 0xdb400784830e4a)) (w 0x6e25585490bce 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7932671977025625194582),(1,229),(2,139103523578070),(3,2040039),(4,2576175535504734082827271933640750),(5,139102516093015),(6,968343746993897537),(7,1835135),(9,67103352950386161726840870),(10,17114497145),(11,9335016339795132284992),(12,6510264361),(13,314474553374930043816672706646),(14,8301998720050673795136),(15,17114521772),(17,9298280532617031508181),(18,15101075496),(19,1117010363385962537),(20,990910679573004421),(21,8302003223645469179968),(22,572025878931497025),(23,117655798071382),(24,609133602681357536387609903145),(25,1098979476094877844),(26,1117015861346697302),(28,16711688377),(29,17114521721),(30,66527433515093),(32,16711876648),(33,38388006913699248379437118),(34,116556689252436),(36,75264635291043708629942336),(37,73752887684684620726698116),(38,140203706294465),(39,567520080415162455),(41,240188176125290674740726480900),(42,604183654732187158592160301097),(43,963886875402731561),(44,1000293938458125282417838465046),(45,4686036011202879545412),(46,100),(47,136904298897568),(48,12953559213),(50,4686017986907825774633),(51,1008875593884500054),(55,2040053),(58,2007253),(62,12953559214),(67,17114833069),(68,4649124498761077940289),(71,125350835830825),(73,140200686059680),(76,140204712902876),(87,15101075640),(88,74357719596934544566501398),(93,136904298897553),(96,136904298913985),(101,4686035995257477783598),(102,136905708339393),(106,140204444229792),(107,12953518225),(109,16711622696),(113,12953526312),(116,1148554810553467073),(118,9408852905719221198999),(120,869299194305052712),(126,16711950529),(143,3984965149814423920645),(172,1035945570361876582),(175,9408961008055076266199),(191,1148554809278431447),(199,631425591143681117470288257166),(208,68727664771117),(209,136904298946775),(215,8456708182),(228,1148541614803321047),(255,12953460776),(267,53332153114692),(277,116556286443604),(282,2039910),(303,136352328261673),(311,1026926276277772352),(336,1148545463831027751),(337,1148545463832264791),(367,571992889555681297),(376,563016480653418504),(395,6912925737),(407,123703179010133),(436,15032918049),(493,623995532539951399431013286036),(500,140194712707159),(502,14362312789),(507,9408875427566454497470),(511,17114456236),(538,3542193746401240399948),(541,123709488275649),(558,1121520017173307552),(559,1044962115666501697),(610,572004987136761921),(622,1035933473250476073),(654,15638257704),(674,1148544913605656640),(676,4686036001857030864941),(696,1148553160547639473),(795,1148554810553204776),(797,140203706269886),(800,5839167558),(802,216055242866692),(836,563017030409297997),(841,140204712829133),(861,222657145061452),(874,292768063391268881),(876,69826370871318),(910,136349106503689),(927,1148541614467752086),(931,9187491980683735875782),(934,9408961008054606405816),(988,140203706269907),(990,6509740049),(992,51682885484566),(1002,1116981226327769152),(1014,126459139006569),(1018,69825095983126),(1023,17114579119),(1055,4095636601008770613294),(1087,463926291654320166),(1089,123709488275616),(1116,57177826205734),(1126,5838807072),(1131,15435751509),(1148,572025879132758024),(1172,140204511650014),(1223,507923),(1230,139103053717710),(1276,69827377741889),(1294,468429892825489444),(1317,11207950423),(1361,140204243116222),(1362,1148541614534819985),(1370,116005255479381),(1386,69823350849558),(1403,4686036001306335232022),(1453,4612140929824213057577),(1457,35736879546385),(1458,56631627538473),(1460,6912925781),(1461,5838807060),(1476,27204041057646836273700885),(1477,6308945958),(1484,69826370846742),(1516,4095636594410358423596),(1524,5839044670),(1558,68726255476821),(1560,468427692728123400),(1580,131398552559657),(1583,572025877991931983),(1602,140204511649982),(1659,10804707336),(1661,15101280465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755182 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x34393843b0e51 0x240654021801e 0x30b4159805b0036 0x3c241804305ea) (w 0x34000802100ba 0x6395805d0a1a 0x1c4c004c1e31171 0x8ac22e81470212)) (q (w 0x1cca006c46d0eee 0xb7c38740018002 0x117407d81090e4e 0x304203804108da) (w 0x6395800f0002 0x138c0ac851d08bd 0xab45cc824f17d2 0x200dc3e3018e))) (q (q (w 0x400d805d005a 0x86071801b8e4e 0xf8c24180170e69 0x3c057801a802f) (w 0xc002401b8042 0xab40638af68043 0x160028734805b 0x191200dc01b0e65)) (q (w 0x2f6437c8531023e 0x1634108883f0aa6 0x93c1ba803f0382 0x1b643e08ad50fea) (w 0x194156898f17d2 0x402e850f018e 0x5c00740378036 0x16200bc0370002)))) (q (q (q (w 0x18c17888f90d76 0x17428780c70fea 0x162c62f40378002 0x6842a48a1d086a) (w 0xcbc24180370226 0x31c3fa85e7001e 0x5c000805d0a1e 0xca00bc7330036)) (q (w 0x1200dc00300aa 0x8aa002c00307c6 0x235a016c001005a 0x17540168001000e) (w 0x5c00280410812 0x1d7a002c00f0002 0x94002801d16d2 0x41f180410812))) (q (q (w 0x8aa002c00f002e 0x7602e800116ca 0xc5c5b180bb0e35 0x40078007018e) (w 0x1cd2016c005002e 0x1a245c440218042 0x27e45b584590c82 0x175402e801d098a)) (q (w 0xb401085e7000a 0x3c00083e3002e 0xc5c07e8766803b 0x5c0008007001e) (w 0x6bc000c01d000a 0xd2c23c8098800b 0x1a4c04383ff133a 0x5e044804e801f))))) (q (q (q (q (w 0x5a00ec0050e65 0x5e399801d0002 0xfba00ec0010e6d 0xa8c2268b8b0542) (w 0x1cc4010c0c70a3a 0x1ccc002801d002e 0xb6037874c802f 0x36c03786370039)) (q (w 0x1c9c00bc0170067 0xfa406b871a806f 0x31c3de80e30042 0x1cac01b805d0a1a) (w 0x3c201bc01d0076 0x7fc15f801f00c2 0x7e00b8769003a 0x41c063871d01b9))) (q (q (w 0x24c00f878301f6 0x5c01b876901c6 0x843b3401f803a 0xc00b826f07d2) (w 0x8600e803b0e56 0x151428683e90f15 0x1e4a01bc0030f12 0xfe00187ed07d2)) (q (w 0xec3958025006d 0x7c010801d002e 0x38c3ea80928043 0x7400b80210ed2) (w 0x6400bc033003e 0x7e23f80228033 0xc03a804b0035 0x30c4029401b802e)))) (q (q (q (w 0x144c06f8091011e 0xc00b806301ba 0x8406380668043 0x6c0088029084a) (w 0xda406f80dd0146 0x175401d840f04be 0x5c0008063058a 0x5c466808e8023)) (q (w 0xc5c3be401b8006 0x1e34003801f0f16 0x441b4800f0036 0xf6a008c017003a) (w 0x17346428aa30b4e 0xc5c5b587310146 0x103c03a8727057e 0x5c005803b0baa))) (q (q (w 0x5a005c03b0e56 0x292c0c7401b89ba 0x157c3ff844d01de 0xafc2b882e300fa) (w 0x6c06a80cd0072 0x3c39980070b8e 0x1caa007c00b0032 0x1243c58405062e)) (q (w 0x2c007878d0a8a 0x4008801d00ea 0xc5c047400b802e 0x8ac007c003002e) (w 0x23a008c001008a 0x443b8401987c6 0x1104076400b8016 0x2c2008c1c91106)))))) (q (q (q (q (q (w 0x24a431d85a5054a 0xb200fc5570b9a 0x7c39840218072 0x5c063831708e6) (w 0x100c0084005800a 0x2438a40118e7e 0x140c0a3805f0212 0x443c1802f0efe)) (q (w 0x17a004c003002e 0x18c063873319ee 0x160028009002e 0x1dcc02b85030019) (w 0x7400280450456 0x400180170016 0x5c5b28730800b 0x31c00f4009807e))) (q (q (w 0x1e6a004c00908e6 0x5c00d8021004e 0x155c0268768801b 0x1cac004800d000e) (w 0xac02b40098022 0x7400480450456 0x400b80050016 0x1e44007879e800b)) (q (w 0x23c01a40098002 0x2e00b80030002 0x6ba006c3c10009 0x5c3cc850f007a) (w 0x1e8c0018001000a 0x85c005400f8002 0x54399400b85ea 0x5a007c00d001e)))) (q (q (q (w 0x2ad2008c0030032 0x101c24f8747084a 0x11b400281a319f6 0x1e440a3887f0616) (w 0x1c3cf87990022 0x3c00180170002 0xf8c047872c8023 0x6e00180170033)) (q (w 0x18ec3dc82a50061 0x2a9438c401d802e 0x7e00b80030daa 0x5c2358c590039) (w 0x3ec2e5801f046a 0xa940bf845d0936 0x101c235800707ee 0x7e00780110036))) (q (q (w 0x172c00e854b0025 0x51c0af84ff08d6 0x7c3b3801100de 0x3c00d8407000e) (w 0x4e3958011802e 0x3c00383170f25 0x6e00b80030026 0x441d48b5b07d9)) (q (w 0x1400b80130036 0x1e6400a87948023 0x4e0008003001a 0x23c003803d0f45) (w 0x1e643c880090a22 0xc00b80050002 0x4c005878c8003 0x340028001002a))))) (q (w 0x3a400c840a800b 0xc000800500de 0x60068011002e 0x4400080fd001d) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h36 h44 h58 h59 h64 h76 h78 h79 h91 h120 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755182 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z1226 120),Z2222,(R Z3155 u117 117)⟩,⟨(R Z375 u136 136),Z1507,(R u79 Z2428 79),Z3506⟩,⟨(R u12 Z796 12),Z1755,Z2649,Z3824⟩,⟨Z1041,(R u101 Z1988 101),(R (R u120 Z2910 120) u128 128),Z4126⟩⟩,⟨⟨(R u65 Z62 65),Z1305,(R u101 Z2322 101),Z3209⟩,⟨Z455,(R Z1547 u78 78),(R Z2484 u128 128),Z3603⟩,⟨Z903,(R (R Z1813 u97 97) u100 100),(R u120 Z2684 120),Z3917⟩,⟨(R u21 Z1085 21),(R u120 Z2053 120),(R u121 Z2937 121),Z4165⟩⟩,⟨⟨(R u65 Z116 65),Z1340,Z2366,Z3317⟩,⟨(R u12 Z516 12),(R u79 Z1595 79),(R (R Z2563 u58 58) u178 178),Z3668⟩,⟨(R u27 Z941 27),(R u37 Z1879 37),(R u120 Z2795 120),Z4025⟩,⟨(R u21 Z1142 21),Z2117,(R u121 Z2980 121),(R u21 Z1142 21)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1447,(R Z2408 u15 15),Z3417⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1653,Z2610,Z3757⟩,⟨Z993,(R u101 Z1934 101),(R u120 Z2842 120),Z4069⟩,⟨Z1194,Z2169,(R Z3103 u128 128),Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1235,Z2261,Z3178⟩,⟨Z402,Z1518,Z2444,Z3522⟩,⟨(R u79 Z812 79),(R (R Z1761 u97 97) u100 100),Z2656,Z3868⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1998 101),(R u57 Z2925 57),Z4133⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2332,Z3227⟩,⟨Z469,Z1557,Z2488,Z3611⟩,⟨Z920,(R u36 Z1821 36),(R Z2697 u100 100),(R (R Z3950 u14 14) u78 78)⟩,⟨(R u85 Z1107 85),(R u57 Z2067 57),(R u121 Z2941 121),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z2377 u78 78),Z3322⟩,⟨(R u27 Z528 27),Z1609,Z2580,Z3697⟩,⟨(R u27 Z953 27),(R u101 Z1895 101),(R Z2804 u117 117),Z4032⟩,⟨(R u85 Z1156 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3027 121),(R u85 Z1156 85)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u21 Z1458 21),Z2413,Z3449⟩,⟨(R u79 Z752 79),(R Z1657 u128 128),(R (R Z2618 u59 59) u179 179),Z3774⟩,⟨Z1002,(R u101 Z1939 101),(R Z2858 u117 117),Z4076⟩,⟨Z1213,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3111 57),Z1213⟩⟩⟩,⟨⟨⟨Z35,(R u57 (R u27 Z1248 27) 57),(R (R Z2275 u76 76) u100 100),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u1 Z408 1),(R Z1526 u14 14),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3546⟩,⟨Z894,(R u36 Z1773 36),(R u36 Z2663 36),Z3903⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u36 Z2022 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4140⟩⟩,⟨⟨Z88,Z1326,Z2343,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z479,(R u27 Z1566 27),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3642⟩,⟨Z925,(R u36 Z1831 36),Z2772,(R (R Z3954 u14 14) u78 78)⟩,⟨(R u85 Z1112 85),(R u57 Z2080 57),(R u121 Z2945 121),(R u85 Z1112 85)⟩⟩,⟨⟨Z141,Z1431,Z2385,Z3328⟩,⟨(R u12 Z566 12),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2590,Z3742⟩,⟨Z968,(R u37 Z1907 37),Z2826,Z4040⟩,⟨(R u85 Z1168 85),Z2156,(R u121 Z3039 121),(R u85 Z1168 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u85 Z1482 85),(R u79 Z2417 79),Z3489⟩,⟨(R u79 Z771 79),(R u36 Z1724 36),Z2639,Z3814⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1960 37),(R u120 Z2892 120),Z4115⟩,⟨(R u120 Z1218 120),Z2198,(R u57 Z3124 57),(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1280 121),(R u37 Z2285 37),(R Z3205 u128 128)⟩,⟨(R u1 Z421 1),Z1537,Z2474,Z3551⟩,⟨Z899,(R Z1791 u33 33),Z2677,Z3910⟩,⟨(R u21 Z1080 21),(R Z2035 u56 56),(R u121 Z2933 121),Z4147⟩⟩,⟨⟨(R u1 Z99 1),Z1336,(R Z2354 u14 14),(R Z3260 u128 128)⟩,⟨(R (R Z506 u76 76) u78 78),Z1583,Z2551,Z3661⟩,⟨(R Z931 u81 81),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u120 Z2791 120),Z4017⟩,⟨(R u21 Z1131 21),(R u121 Z2096 121),(R u121 Z2976 121),(R u21 Z1131 21)⟩⟩,⟨⟨(R u12 Z152 12),(R (R Z1441 u76 76) u91 91),Z2394,Z3384⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1637,Z2594,Z3752⟩,⟨(R (R Z988 u81 81) u91 91),(R u37 Z1913 37),(R u120 Z2838 120),Z4047⟩,⟨Z1182,Z2165,(R Z3099 u128 128),Z1182⟩⟩,⟨⟨(R u79 Z335 79),(R u85 Z1493 85),(R u79 Z2424 79),Z3498⟩,⟨(R u79 Z776 79),(R u36 Z1728 36),Z2644,Z3820⟩,⟨Z1036,(R u37 Z1972 37),(R (R u120 Z2906 120) u128 128),Z4122⟩,⟨Z1222,Z2218,(R u121 Z3138 121),Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z1227 120),Z2250,Z3158⟩,⟨(R Z376 u136 136),Z1511,Z2435,Z3517⟩,⟨Z797,Z1758,(R u36 Z2650 36),Z3825⟩,⟨(R u21 Z1044 21),(R u101 Z1995 101),(R (R u120 Z2911 120) u128 128),Z4130⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2325,(R Z3210 u128 128)⟩,⟨Z459,(R Z1550 u78 78),(R Z2485 u128 128),Z3604⟩,⟨(R Z904 u17 17),(R (R Z1814 u97 97) u100 100),(R u120 Z2686 120),(R (R Z3943 u14 14) u78 78)⟩,⟨(R u85 Z1103 85),(R u120 Z2057 120),(R u121 Z2938 121),Z4166⟩⟩,⟨⟨(R u65 Z117 65),(R u27 Z1353 27),Z2367,Z3318⟩,⟨(R u27 (R u12 Z520 12) 27),(R u79 Z1599 79),(R (R Z2565 u58 58) u178 178),Z3670⟩,⟨Z943,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2796,Z4026⟩,⟨(R u21 Z1143 21),Z2124,(R u121 Z2981 121),(R u21 Z1143 21)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u21 Z1449 21),Z2409,Z3418⟩,⟨(R u79 Z660 79),(R Z1654 u128 128),Z2613,Z3765⟩,⟨Z995,(R u101 Z1936 101),Z2849,Z4070⟩,⟨Z1199,Z2170,(R Z3104 u128 128),Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 (R u27 Z1239 27) 57),(R (R Z2271 u76 76) u100 100),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z403,(R Z1521 u14 14),Z2450,Z3524⟩,⟨(R u79 Z813 79),Z1765,(R u36 Z2657 36),Z3871⟩,⟨(R u85 Z1060 85),Z2011,(R u57 Z2926 57),Z4134⟩⟩,⟨⟨(R u65 Z70 65),Z1316,Z2335,Z3231⟩,⟨(R u12 Z473 12),(R u27 Z1558 27),(R u57 Z2490 57),Z3613⟩,⟨Z922,(R u36 Z1822 36),Z2753,(R (R Z3951 u14 14) u78 78)⟩,⟨(R u85 Z1109 85),(R u57 Z2070 57),(R u121 Z2942 121),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R Z2379 u78 78),Z3323⟩,⟨(R u27 Z532 27),Z1614,Z2583,Z3701⟩,⟨(R u27 Z954 27),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2806,Z4033⟩,⟨(R u85 Z1157 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3028 121),(R u85 Z1157 85)⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),(R Z1470 u157 157),Z2414,Z3470⟩,⟨(R u79 Z753 79),(R Z1658 u128 128),(R (R Z2619 u59 59) u179 179),Z3810⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1941 101),(R u120 Z2886 120),Z4077⟩,⟨(R u120 Z1215 120),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3112 57),(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 (R u27 Z1251 27) 57),(R u37 Z2278 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z414 1),Z1527,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3547⟩,⟨Z896,(R u36 Z1774 36),(R u36 Z2667 36),Z3907⟩,⟨Z1076,(R u36 Z2024 36),(R u121 Z2930 121),Z4141⟩⟩,⟨⟨(R u1 Z90 1),Z1328,Z2346,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z484 u14 14),(R u27 Z1571 27),Z2541,Z3644⟩,⟨Z927,(R (R (R u36 Z1839 36) u44 44) u164 164),(R (R Z2776 u53 53) u56 56),(R (R Z3958 u14 14) u78 78)⟩,⟨Z1128,(R u57 Z2083 57),(R u121 Z2973 121),Z1128⟩⟩,⟨⟨(R u12 Z149 12),Z1433,Z2387,Z3372⟩,⟨(R u12 Z567 12),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2591,Z3746⟩,⟨Z969,(R u37 Z1908 37),(R (R Z2829 u53 53) u56 56),Z4041⟩,⟨(R u85 Z1170 85),Z2158,(R Z3050 u91 91),(R u85 Z1170 85)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u85 Z1484 85),(R u79 Z2418 79),Z3491⟩,⟨(R u79 Z773 79),(R u36 Z1725 36),Z2641,Z3816⟩,⟨Z1017,(R u37 Z1961 37),(R u120 Z2895 120),Z4116⟩,⟨Z1219,Z2201,(R Z3129 u53 53),Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1282 u81 81) u91 91),(R u37 Z2287 37),(R Z3206 u128 128)⟩,⟨(R u65 Z434 65),Z1539,Z2476,Z3598⟩,⟨Z900,Z1808,(R u120 Z2678 120),Z3911⟩,⟨(R u21 Z1081 21),(R u120 Z2045 120),(R u121 Z2934 121),Z4151⟩⟩,⟨⟨(R u1 Z102 1),Z1337,Z2356,(R Z3261 u128 128)⟩,⟨(R (R Z508 u76 76) u78 78),(R u79 Z1587 79),Z2557,Z3663⟩,⟨(R Z932 u81 81),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u120 Z2792 120),Z4019⟩,⟨(R u21 Z1133 21),(R u121 Z2100 121),(R u121 Z2977 121),(R u21 Z1133 21)⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z1443 u76 76) u91 91),Z2399,Z3412⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1643,Z2598,Z3753⟩,⟨Z989,(R u37 Z1914 37),(R u120 Z2839 120),Z4048⟩,⟨Z1187,Z2166,(R Z3100 u128 128),Z1187⟩⟩,⟨⟨(R u79 Z346 79),Z1500,Z2425,Z3500⟩,⟨Z777,Z1729,Z2645,Z3821⟩,⟨Z1037,(R u101 Z1985 101),(R (R u120 Z2907 120) u128 128),Z4123⟩,⟨(R u120 Z1223 120),Z2219,(R u121 Z3143 121),(R u120 Z1223 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z1228 120),Z2252,Z3166⟩,⟨Z381,Z1513,Z2437,Z3519⟩,⟨(R (R Z801 u14 14) u15 15),(R (R Z1759 u97 97) u100 100),Z2651,Z3854⟩,⟨(R u21 Z1046 21),(R u101 Z1996 101),(R u57 Z2923 57),Z4131⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2329,Z3211⟩,⟨(R u12 Z462 12),Z1553,(R Z2486 u128 128),Z3608⟩,⟨(R Z906 u17 17),(R (R Z1815 u97 97) u100 100),Z2688,(R (R Z3944 u14 14) u78 78)⟩,⟨(R u85 Z1104 85),(R Z2059 u100 100),(R u121 Z2939 121),Z4167⟩⟩,⟨⟨(R u65 Z118 65),(R u27 Z1355 27),Z2369,Z3319⟩,⟨(R u12 Z521 12),Z1606,(R (R Z2567 u58 58) u178 178),Z3689⟩,⟨(R u27 Z944 27),(R u101 Z1889 101),Z2797,Z4027⟩,⟨(R u21 Z1144 21),Z2135,(R u121 Z2982 121),(R u21 Z1144 21)⟩⟩,⟨⟨Z173,(R u21 Z1452 21),Z2411,Z3443⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1655 u128 128),(R (R Z2615 u59 59) u179 179),Z3767⟩,⟨Z996,(R u101 Z1937 101),Z2850,Z4071⟩,⟨(R Z1205 u56 56),Z2181,Z3105,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1242 57),(R (R Z2273 u76 76) u100 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z404,(R Z1524 u14 14),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3525⟩,⟨Z823,(R u36 Z1770 36),(R u36 Z2661 36),Z3872⟩,⟨(R u85 Z1062 85),(R u36 Z2016 36),(R u57 Z2927 57),Z4138⟩⟩,⟨⟨(R u65 Z71 65),Z1317,Z2340,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z474 12),(R u27 Z1560 27),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3635⟩,⟨Z923,(R u36 Z1825 36),Z2770,(R (R Z3952 u14 14) u78 78)⟩,⟨(R u85 Z1110 85),(R u57 Z2074 57),(R u121 Z2943 121),(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2382,Z3325⟩,⟨(R u79 Z551 79),Z1620,Z2588,Z3703⟩,⟨(R u27 Z956 27),Z1905,Z2823,Z4035⟩,⟨(R u85 Z1166 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3036 121),(R u85 Z1166 85)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u85 Z1475 85),(R u79 Z2415 79),Z3473⟩,⟨(R u79 Z756 79),Z1712,Z2630,Z3811⟩,⟨(R (R Z1013 u28 28) u148 148),Z1958,(R u120 Z2888 120),Z4078⟩,⟨Z1216,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3117 57),Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1268 121),(R u37 Z2281 37),Z3194⟩,⟨(R u1 Z415 1),Z1530,Z2462,Z3548⟩,⟨Z897,(R u36 Z1775 36),(R u120 Z2674 120),Z3908⟩,⟨(R u21 Z1077 21),Z2026,(R u121 Z2931 121),Z4145⟩⟩,⟨⟨(R u1 Z91 1),Z1331,(R Z2351 u14 14),(R Z3258 u128 128)⟩,⟨Z495,(R Z1577 u15 15),Z2547,Z3649⟩,⟨Z929,(R (R (R u36 Z1840 36) u44 44) u164 164),(R (R Z2777 u53 53) u56 56),(R (R Z3959 u14 14) u78 78)⟩,⟨Z1129,(R Z2086 u33 33),(R u121 Z2974 121),Z1129⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1435,Z2388,Z3373⟩,⟨(R u12 Z570 12),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2592,Z3747⟩,⟨Z972,(R u37 Z1910 37),(R (R Z2830 u53 53) u56 56),Z4042⟩,⟨(R u85 Z1171 85),Z2161,Z3052,(R u85 Z1171 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u85 Z1487 85),Z2420,Z3495⟩,⟨(R u79 Z774 79),(R u36 Z1726 36),Z2642,Z3817⟩,⟨Z1020,(R u37 Z1969 37),(R u120 Z2897 120),Z4117⟩,⟨Z1220,Z2205,(R u121 Z3132 121),Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1288,(R u37 Z2290 37),(R Z3207 u128 128)⟩,⟨(R u65 Z440 65),Z1541,Z2479,Z3601⟩,⟨Z901,Z1809,(R u120 Z2680 120),Z3915⟩,⟨(R u21 Z1082 21),(R u120 Z2047 120),(R u121 Z2935 121),Z4152⟩⟩,⟨⟨(R u1 Z103 1),Z1338,Z2358,(R Z3262 u128 128)⟩,⟨Z512,Z1588,Z2560,Z3665⟩,⟨(R Z934 u81 81),(R u37 Z1873 37),(R u120 Z2793 120),Z4023⟩,⟨(R u21 Z1140 21),(R u121 Z2102 121),(R u121 Z2978 121),(R u21 Z1140 21)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R Z1444 u76 76) u91 91),(R Z2404 u15 15),Z3413⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1644,Z2604,Z3755⟩,⟨Z990,(R u101 Z1932 101),(R u120 Z2840 120),Z4049⟩,⟨Z1188,Z2167,(R Z3101 u128 128),Z1188⟩⟩,⟨⟨Z372,Z1501,(R u79 Z2426 79),Z3501⟩,⟨(R u12 Z794 12),Z1732,Z2646,Z3822⟩,⟨Z1038,(R u101 Z1986 101),(R u120 Z2908 120),Z4124⟩,⟨(R u120 Z1224 120),Z2220,(R u121 Z3144 121),(R u120 Z1224 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1229,Z2255,Z3168⟩,⟨Z397,Z1515,Z2439,Z3521⟩,⟨(R u79 Z811 79),(R (R Z1760 u97 97) u100 100),(R u36 Z2655 36),Z3866⟩,⟨(R u21 Z1050 21),(R u101 Z1997 101),(R u57 Z2924 57),Z4132⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2330,Z3226⟩,⟨(R u12 Z463 12),(R u27 Z1554 27),(R Z2487 u128 128),Z3610⟩,⟨(R Z908 u17 17),(R u36 Z1819 36),(R u120 Z2691 120),(R (R Z3946 u14 14) u78 78)⟩,⟨(R u85 Z1106 85),Z2064,(R u121 Z2940 121),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u27 Z1358 27),Z2372,Z3321⟩,⟨(R u27 (R u12 Z522 12) 27),Z1608,Z2579,Z3694⟩,⟨(R u27 Z945 27),(R u101 Z1891 101),Z2798,Z4031⟩,⟨(R Z1154 u151 151),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3026 121),(R Z1154 u151 151)⟩⟩,⟨⟨Z179,(R u21 Z1456 21),(R u79 Z2412 79),Z3445⟩,⟨(R u79 Z751 79),(R Z1656 u128 128),(R (R Z2616 u59 59) u179 179),Z3769⟩,⟨Z1001,(R u101 Z1938 101),Z2851,Z4072⟩,⟨(R Z1206 u56 56),Z2188,(R u57 Z3106 57),(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u57 Z1245 57),(R (R Z2274 u76 76) u100 100),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z405,(R Z1525 u14 14),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3545⟩,⟨Z883,(R u36 Z1771 36),Z2662,(R (R Z3896 u14 14) u78 78)⟩,⟨(R u85 Z1066 85),Z2020,(R u57 Z2928 57),Z4139⟩⟩,⟨⟨Z87,Z1325,Z2341,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z475 12),Z1562,(R u121 Z2516 121),Z3639⟩,⟨Z924,(R u36 Z1828 36),Z2771,(R (R Z3953 u14 14) u78 78)⟩,⟨(R u85 Z1111 85),(R u57 Z2076 57),(R u121 Z2944 121),(R u85 Z1111 85)⟩⟩,⟨⟨Z139,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2383,Z3327⟩,⟨(R u79 Z556 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2589,Z3706⟩,⟨(R Z959 u17 17),(R u37 Z1906 37),Z2824,Z4039⟩,⟨(R u85 Z1167 85),Z2154,(R u121 Z3037 121),(R u85 Z1167 85)⟩⟩,⟨⟨Z285,(R u85 Z1481 85),Z2416,Z3488⟩,⟨(R u79 Z759 79),(R u36 Z1723 36),Z2636,Z3813⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1959 37),(R u120 Z2889 120),Z4114⟩,⟨(R u120 Z1217 120),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3118 57),(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1271 121),(R u37 Z2284 37),Z3204⟩,⟨(R u1 Z417 1),Z1533,Z2472,Z3550⟩,⟨Z898,Z1785,Z2675,Z3909⟩,⟨(R u21 Z1078 21),(R u36 Z2029 36),(R u121 Z2932 121),Z4146⟩⟩,⟨⟨(R u1 Z92 1),Z1335,(R Z2353 u14 14),(R Z3259 u128 128)⟩,⟨Z505,(R u79 Z1582 79),Z2548,Z3651⟩,⟨(R Z930 u81 81),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u120 Z2790 120),(R (R Z3960 u14 14) u78 78)⟩,⟨(R u21 Z1130 21),(R u121 Z2093 121),(R u121 Z2975 121),(R u21 Z1130 21)⟩⟩,⟨⟨(R u36 Z151 36),Z1438,Z2390,Z3376⟩,⟨(R u12 Z576 12),Z1633,Z2593,Z3749⟩,⟨(R (R Z983 u81 81) u91 91),(R u37 Z1911 37),(R u120 Z2837 120),Z4043⟩,⟨Z1180,Z2164,Z3088,Z1180⟩⟩,⟨⟨(R u79 Z334 79),(R u85 Z1490 85),(R u79 Z2421 79),Z3496⟩,⟨(R u79 Z775 79),(R u36 Z1727 36),Z2643,Z3818⟩,⟨Z1023,(R u37 Z1970 37),(R u120 Z2901 120),Z4121⟩,⟨(R u120 Z1221 120),Z2217,(R u121 Z3137 121),(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),Z1296,(R u101 Z2304 101),(R Z3208 u128 128)⟩,⟨(R u65 Z449 65),Z1544,(R Z2482 u128 128),Z3602⟩,⟨Z902,Z1811,Z2682,Z3916⟩,⟨(R u21 Z1083 21),(R u120 Z2051 120),(R u121 Z2936 121),Z4153⟩⟩,⟨⟨(R u1 Z104 1),Z1339,Z2361,Z3263⟩,⟨(R u27 (R u12 Z515 12) 27),(R u79 Z1589 79),(R (R Z2562 u58 58) u178 178),Z3666⟩,⟨Z936,(R u37 Z1875 37),(R u120 Z2794 120),Z4024⟩,⟨(R u21 Z1141 21),(R u121 Z2106 121),(R u121 Z2979 121),(R u21 Z1141 21)⟩⟩,⟨⟨(R u12 Z158 12),(R (R Z1445 u76 76) u91 91),(R Z2406 u15 15),Z3415⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1646,Z2606,Z3756⟩,⟨Z992,(R u101 Z1933 101),(R u120 Z2841 120),Z4068⟩,⟨Z1193,Z2168,Z3102,Z1193⟩⟩,⟨⟨Z373,Z1504,(R u79 Z2427 79),Z3505⟩,⟨(R u12 Z795 12),(R Z1737 u33 33),Z2647,Z3823⟩,⟨Z1040,(R u101 Z1987 101),(R (R u120 Z2909 120) u128 128),Z4125⟩,⟨Z1225,Z2221,(R u121 Z3150 121),Z1225⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
