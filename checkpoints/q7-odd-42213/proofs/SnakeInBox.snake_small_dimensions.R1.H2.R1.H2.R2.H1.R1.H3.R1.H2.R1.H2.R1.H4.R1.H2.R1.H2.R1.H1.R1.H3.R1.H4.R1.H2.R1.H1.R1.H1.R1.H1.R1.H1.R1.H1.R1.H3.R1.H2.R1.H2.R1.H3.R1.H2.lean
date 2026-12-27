import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s2695783 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126453501706256) (lf 57349) (lf 57349)) (lf 55528088969221) (lf 127007486173319) (lf 7449927759)) (node (node (lf 92919001391241) (lf 11275165736) (lf 92919001391241) (lf 92919001391241)) (lf 385069) (lf 7583965261) (lf 3187075)) (node (node (lf 12147957909) (lf 131956428636256) (lf 12147957909) (lf 12147957909)) (lf 132503030833321) (lf 6241869907) (lf 3391797)) (node (lf 12550660251) (lf 499771) (lf 1876069) (lf 3539297))) (node (node (node (lf 2483200005) (lf 126454038577176) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 12175328519692063703106) (lf 141303419363537)) (node (node (lf 113809185431687) (lf 12214362166) (lf 113809185431687) (lf 113809185431687)) (lf 7315234853) (lf 1008921229322190992) (lf 3244303)) (node (lf 47832446984199) (lf 1387141674136125460) (lf 123709890978005) (lf 3440961)) (node (lf 990895282450497676) (lf 4228309039) (lf 13208364209366475784230) (lf 3244397))) (node (node (node (lf 4764803079) (lf 1294443) (lf 4764803079) (lf 4764803079)) (lf 127005875314855) (lf 14027432133) (lf 2040037)) (node (node (lf 114910844559503) (lf 15033983072) (lf 114910844559503) (lf 114910844559503)) (lf 7449485359) (lf 1761367) (lf 3195163)) (node (lf 100615985488007) (lf 105015777091735) (lf 12913153249393756520526) (lf 3162443)) (node (lf 8191075032088930599054) (lf 581699) (lf 136904835899561) (lf 3506547))) (node (node (node (lf 22541666164743) (lf 15302156388) (lf 22541666164743) (lf 22541666164743)) (lf 1333091880732491784) (lf 14027448519) (lf 25502253148)) (node (node (lf 1220629) (lf 126458065109076) (lf 1220629) (lf 1220629)) (lf 3288719401) (lf 136903762043093) (lf 3457321)) (node (lf 1261025489527668744) (lf 136901614280857) (lf 1585320401457348640) (lf 3424599)) (node (lf 123705863954577) (lf 125907840311429) (lf 7315693645) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 16644177936) (lf 1335429) (lf 1335429)) (lf 88255274378863047984037892) (lf 1035945575395639430) (lf 132507192058031)) (node (node (lf 9731940485) (lf 100067638165556) (lf 9731940485) (lf 9731940485)) (lf 1925293) (lf 6510223377) (lf 3260675)) (node (node (lf 12147925125) (lf 15772450916) (lf 12147925125) (lf 12147925125)) (lf 1080961229026328744) (lf 14832853147) (lf 3522869)) (node (lf 14698373275) (lf 499757) (lf 1603340847750594596) (lf 3391845))) (node (node (node (lf 9463472261) (lf 16644243480) (lf 9463472261) (lf 9463472261)) (lf 30239321546759) (lf 1695939) (lf 132506789224625)) (node (node (lf 113810124955783) (lf 123157516910646) (lf 113810124955783) (lf 113810124955783)) (lf 12685025453) (lf 5704933395) (lf 3227925)) (node (lf 87421443301523) (lf 12685058213) (lf 15101305045) (lf 3547567)) (node (lf 122606352326807) (lf 105015844126878) (lf 130857454854310) (lf 3244399))) (node (node (node (lf 4765048839) (lf 11275624488) (lf 4765048839) (lf 4765048839)) (lf 127005875298439) (lf 13758931085) (lf 1876149)) (node (node (lf 7674638247921714299016) (lf 15436636262) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7449600047) (lf 1540282755446358038) (lf 3244321)) (node (lf 6715326495144419672198) (lf 104465954168998) (lf 123710025162911) (lf 3342667)) (node (lf 8191210140077751713934) (lf 1630403) (lf 1925227) (lf 3187075))) (node (node (node (lf 1677795333) (lf 16107462768) (lf 1677795333) (lf 1677795333)) (lf 97318121824393) (lf 16040714439) (lf 208914457788476)) (node (node (lf 29138736029701) (lf 16644735060) (lf 29138736029701) (lf 29138736029701)) (lf 62125695672361) (lf 136903762043033) (lf 3195179)) (node (lf 119309428007061) (lf 1116994424628641944) (lf 141302345490653) (lf 3391835)) (node (lf 123705863905425) (lf 1630279) (lf 132507057823949) (lf 83572547584016)))) (node (node (node (node (lf 1597575) (lf 98966247473176) (lf 1597575) (lf 1597575)) (lf 125905692598437) (lf 5436383241) (lf 62129856946257)) (node (node (lf 13758505101) (lf 117659824472116) (lf 13758505101) (lf 13758505101)) (lf 1532067) (lf 132506252353743) (lf 3416479)) (node (node (lf 7822230218758660702340) (lf 15772467302) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3959873587) (lf 53332555817045) (lf 3473719)) (node (lf 12684845197) (lf 103916332548268) (lf 1062977070777794724) (lf 3539301))) (node (node (node (lf 10000375941) (lf 12215107638) (lf 10000375941) (lf 10000375941)) (lf 56628540203047) (lf 1053962173398220994) (lf 8892402629997261095088)) (node (node (lf 1187857) (lf 15772074038) (lf 1187857) (lf 1187857)) (lf 11611185293) (lf 51132995624981) (lf 3277079)) (node (lf 100615985504407) (lf 34638307680279) (lf 1826911) (lf 3342661)) (node (lf 122606218076311) (lf 4094042145) (lf 132506789404901) (lf 3408241))) (node (node (node (lf 13355786375) (lf 548899) (lf 13355786375) (lf 13355786375)) (lf 8486322024707295297670) (lf 5436465223) (lf 17249018041)) (node (node (lf 1204243) (lf 1925315) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 119311441649815) (lf 3309861)) (node (lf 18143619768341) (lf 101717107974313) (lf 1008928926708973774) (lf 3375445)) (node (lf 6509830169) (lf 6778691653) (lf 1941739) (lf 3416479))) (node (node (node (lf 2751602697) (lf 100066832859176) (lf 2751602697) (lf 2751602697)) (lf 101716168319113) (lf 16040714383) (lf 25636487230)) (node (node (lf 10182836929063844724740) (lf 14362173526) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 7583703081) (lf 136904298930329) (lf 3522861)) (node (lf 7969714099905612644488) (lf 4228341811) (lf 9445746397716005191888) (lf 3211615)) (node (lf 811043) (lf 5839052807) (lf 1080994218402152620) (lf 98965710602256)))) (node (node (node (node (lf 1089541) (lf 116558433779736) (lf 1089541) (lf 1089541)) (lf 99517413499013) (lf 180324605132808) (lf 1657386792662171696)) (node (node (lf 1171471) (lf 12080472116) (lf 1171471) (lf 1171471)) (lf 3288703013) (lf 123709085556881) (lf 3547567)) (node (node (lf 30238247673863) (lf 16108052592) (lf 30238247673863) (lf 30238247673863)) (lf 33538661834773) (lf 6510321749) (lf 3391803)) (node (lf 846764701211852940) (lf 4228309039) (lf 1612349146651181126) (lf 3457383))) (node (node (node (lf 7231862348606289805445) (lf 14362591318) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88859811120685952352403462) (lf 5436448781) (lf 811091)) (node (node (lf 82209907429036952849055752) (lf 14228676692) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15906218125) (lf 1531270608053633044) (lf 3424537)) (node (lf 118209782161559) (lf 1396149973036711958) (lf 6510338135) (lf 3424585)) (node (lf 105014031999119) (lf 175926021586976) (lf 132506789404841) (lf 3506545))) (node (node (node (lf 13355901063) (lf 14228414548) (lf 13355901063) (lf 13355901063)) (lf 10920688686960707141640) (lf 7449731143) (lf 141303956185273)) (node (node (lf 10134659219) (lf 2031811) (lf 10134659219) (lf 10134659219)) (lf 12819226767) (lf 122060287959190) (lf 3326247)) (node (lf 10330320810210796666888) (lf 136901614297257) (lf 53332690051153) (lf 3490133)) (node (lf 10805829777) (lf 55531042021381) (lf 62129722662989) (lf 3539325))) (node (node (node (lf 92919001325703) (lf 117659019165736) (lf 92919001325703) (lf 92919001325703)) (lf 8560081976655523119240) (lf 7583965263) (lf 17249009904)) (node (node (lf 12147925139) (lf 125359358771296) (lf 12147925139) (lf 12147925139)) (lf 97318524493969) (lf 1117015867454570648) (lf 3309873)) (node (lf 7969822190145161560200) (lf 12819325083) (lf 9445746397715736690848) (lf 3440993)) (node (lf 29140078370853) (lf 56630687883271) (lf 62129856897103) (lf 116557896908816))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9664552976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894341157) (lf 127008023044231) (lf 7449927727)) (node (node (lf 756688309476966532) (lf 15771959336) (lf 756688309476966532) (lf 756688309476966532)) (lf 876603) (lf 5436448785) (lf 3195139)) (node (node (lf 14295441557) (lf 16644833376) (lf 14295441557) (lf 14295441557)) (lf 132503030833297) (lf 6376087579) (lf 3424565)) (node (lf 14698143899) (lf 4094124085) (lf 59930162520101) (lf 3228003))) (node (node (node (lf 4630683653) (lf 10201423896) (lf 4630683653) (lf 4630683653)) (lf 30239724216359) (lf 1695949) (lf 141303419363505)) (node (node (lf 96217938927759) (lf 13087719478) (lf 96217938927759) (lf 96217938927759)) (lf 7315365933) (lf 1080978823360118928) (lf 3457297)) (node (lf 10256632912558071889926) (lf 1387137825643986964) (lf 15101305051) (lf 3473729)) (node (lf 990895282853150860) (lf 105015911309471) (lf 128108608413863) (lf 3309933))) (node (node (node (lf 1543626759) (lf 1925278) (lf 1543626759) (lf 1543626759)) (lf 127004935774343) (lf 14832771277) (lf 2040021)) (node (node (lf 114908697043081) (lf 15301640259) (lf 114908697043081) (lf 114908697043081)) (lf 4228243495) (lf 52232641470535) (lf 3293467)) (node (lf 118208171532423) (lf 101717107859607) (lf 123710025195735) (lf 3195211)) (node (lf 8191210140627843104918) (lf 680003) (lf 136905372803241) (lf 3539315))) (node (node (node (lf 1677795335) (lf 15436374118) (lf 1677795335) (lf 1677795335)) (lf 97318121824421) (lf 14966989007) (lf 25502253116)) (node (node (lf 29138736029715) (lf 14227955796) (lf 29138736029715) (lf 29138736029715)) (lf 62125695688745) (lf 119311441764505) (lf 3506473)) (node (lf 101715631349911) (lf 136901614182553) (lf 12986944728738600452128) (lf 3473751)) (node (lf 10805780625) (lf 125908377182341) (lf 7315693613) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 10604445720) (lf 1597573) (lf 1597573)) (lf 88255274414894044026257412) (lf 5436399685) (lf 1080995317913600174)) (node (node (lf 95117487743109) (lf 12080144436) (lf 95117487743109) (lf 95117487743109)) (lf 1433763) (lf 7583965201) (lf 3293443)) (node (node (lf 14295408773) (lf 131956697071716) (lf 14295408773) (lf 14295408773)) (lf 3691421747) (lf 14967070875) (lf 3359031)) (node (lf 981886983952621714) (lf 4094074925) (lf 1603336999258325028) (lf 3424613))) (node (node (node (lf 10000343173) (lf 1335454) (lf 10000343173) (lf 10000343173)) (lf 56628540153895) (lf 1794255) (lf 141303419117745)) (node (node (lf 113811198828687) (lf 125356540198966) (lf 113811198828687) (lf 113811198828687)) (lf 11879686285) (lf 6107619411) (lf 3326229)) (node (lf 100615582834835) (lf 846777897163456660) (lf 15101305037) (lf 3178821)) (node (lf 122608365609119) (lf 4228358193) (lf 1071984270166769830) (lf 3285391))) (node (node (node (lf 9597689991) (lf 12080021539) (lf 9597689991) (lf 9597689991)) (lf 6715398561535624495238) (lf 15906480269) (lf 1745077)) (node (node (lf 7674638256168252850316) (lf 876611) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879702695) (lf 1540278906820018198) (lf 3293473)) (node (lf 7895918115861830975622) (lf 104465954168982) (lf 123710025097375) (lf 3359055)) (node (lf 1318945) (lf 1613893) (lf 893035) (lf 3219847))) (node (node (node (lf 2751537157) (lf 2031651) (lf 2751537157) (lf 2751537157)) (lf 128104984289447) (lf 13893165199) (lf 208914457788476)) (node (node (lf 46730922074117) (lf 123159664394326) (lf 46730922074117) (lf 46730922074117)) (lf 3288702993) (lf 136904298930389) (lf 3244331)) (node (lf 119309428072601) (lf 1116994424494424216) (lf 141302345490649) (lf 3440987)) (node (lf 303139) (lf 5839118407) (lf 132507057823917) (lf 10604380176)))) (node (node (node (node (lf 1335443) (lf 100065759117336) (lf 1335443) (lf 1335443)) (lf 99517145063557) (lf 180325276237892) (lf 62129856946225)) (node (node (lf 11610988677) (lf 123157382692916) (lf 11610988677) (lf 11610988677)) (lf 1925307) (lf 123709085573265) (lf 3449251)) (node (node (lf 1237015) (lf 131956831289446) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 6510321755) (lf 3506487)) (node (lf 14832279693) (lf 1564735) (lf 1892455) (lf 3359079))) (node (node (node (lf 13221601413) (lf 1294403) (lf 13221601413) (lf 13221601413)) (lf 56628540137479) (lf 1679437) (lf 9445818464107209818288)) (node (node (lf 26940249612297) (lf 131953610063926) (lf 26940249612297) (lf 26940249612297)) (lf 15906218149) (lf 51132995510293) (lf 3326231)) (node (lf 118208171548823) (lf 30239992635415) (lf 53332690034775) (lf 3342663)) (node (lf 105014032031887) (lf 175926021685296) (lf 136904835916005) (lf 3441009))) (node (node (node (lf 11208351879) (lf 1335363) (lf 11208351879) (lf 11208351879)) (lf 1384489) (lf 6376005711) (lf 16712016089)) (node (node (lf 1543675923) (lf 16107044931) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 122609976533143) (lf 3211559)) (node (lf 13745439023113) (lf 101717107974297) (lf 1008928926708908190) (lf 3391829)) (node (lf 6509830161) (lf 5704818693) (lf 1958123) (lf 3441021))) (node (node (node (lf 2751668233) (lf 11274838056) (lf 2751668233) (lf 2751668233)) (lf 128105521225897) (lf 8781650092566125265038) (lf 25636356158)) (node (node (lf 10182981044251920580612) (lf 15772336214) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 62125695639569) (lf 1117015867454570708) (lf 3178801)) (node (lf 7969822190145161576596) (lf 11584834534455804051482) (lf 8302034753247350751392) (lf 3318163)) (node (lf 1351843) (lf 6912794631) (lf 1067481769849749676) (lf 100065222246416)))) (node (node (node (node (lf 1409359877) (lf 117657945423896) (lf 1409359877) (lf 1409359877)) (lf 125905692565637) (lf 180325276237832) (lf 1657386792661942320)) (node (node (lf 1216014783430647814) (lf 15772057652) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 4094042157) (lf 132505178579089) (lf 3383707)) (node (node (lf 47830433718279) (lf 2031723) (lf 47830433718279) (lf 47830433718279)) (lf 29140480991253) (lf 6510321741) (lf 3350935)) (node (lf 990879889287708812) (lf 516151) (lf 1612349146651181094) (lf 3506535))) (node (node (node (lf 1105927) (lf 15033679968) (lf 1105927) (lf 1105927)) (lf 100617059377319) (lf 6241755205) (lf 811059)) (node (node (lf 114908697059469) (lf 14362001475) (lf 114908697059469) (lf 114908697059469)) (lf 1433647) (lf 12544200348022960848916) (lf 3473689)) (node (lf 100615985488019) (lf 1396146124410372118) (lf 6510338127) (lf 3457353)) (node (lf 122608365592727) (lf 175925887369248) (lf 136904835915945) (lf 3539313))) (node (node (node (lf 13356032135) (lf 14362632278) (lf 13356032135) (lf 13356032135)) (lf 1333091880732508196) (lf 7449862223) (lf 141303956054201)) (node (node (lf 10403094675) (lf 117661971955796) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 118761685827734) (lf 3375401)) (node (lf 1261025489527685140) (lf 136901614297241) (lf 53332690051105) (lf 3539285)) (node (lf 15100813471) (lf 97926681115943859833552900) (lf 62129722662957) (lf 3359103))) (node (node (node (lf 84122371432581) (lf 123156577386536) (lf 84122371432581) (lf 84122371432581)) (lf 8560118005452542083208) (lf 5436465169) (lf 17249009888)) (node (node (lf 14295408787) (lf 126458870415456) (lf 14295408787) (lf 14295408787)) (lf 132503030849705) (lf 1117015867454554264) (lf 3227955)) (node (lf 155035032051730) (lf 104466222637210) (lf 9445746396616225063072) (lf 3473761)) (node (lf 55528357437477) (lf 98531217821735768159698950) (lf 62129856897071) (lf 117657408552976))))) (node (node (node (node (node (lf 1106053) (lf 15771762704) (lf 1106053) (lf 1106053)) (lf 55528894275589) (lf 963883583311200390) (lf 110620845065368920025317422)) (node (node (lf 1155085) (lf 131952670539816) (lf 1155085) (lf 1155085)) (lf 10994736881380318609442) (lf 62128917192781) (lf 3227907)) (node (node (lf 99516071190661) (lf 126459138850916) (lf 99516071190661) (lf 99516071190661)) (lf 132503030800529) (lf 12765570287955625000986) (lf 3473717)) (node (lf 12550627475) (lf 4094074925) (lf 59930162274341) (lf 3342691))) (node (node (node (lf 4630814725) (lf 15771828248) (lf 4630814725) (lf 4630814725)) (lf 25841275035655) (lf 1679555) (lf 141303419314385)) (node (node (lf 113810124972175) (lf 116560447045686) (lf 113810124972175) (lf 113810124972175)) (lf 90673421238059478307602444) (lf 5839167571) (lf 3522833)) (node (lf 10256777027746147745798) (lf 11363464594523139899412) (lf 14832853205) (lf 3506497)) (node (lf 122606352326811) (lf 105015642808479) (lf 131407143297191) (lf 3342701))) (node (node (node (lf 2617434119) (lf 16107421808) (lf 2617434119) (lf 2617434119)) (lf 100617059360903) (lf 15906513101) (lf 2039989)) (node (node (lf 6493974569610265067656) (lf 15302418532) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7449468967) (lf 52232641372183) (lf 3326235)) (node (lf 118209782210711) (lf 105015642742935) (lf 123710025195679) (lf 3244363)) (node (lf 8191210140627843104910) (lf 811075) (lf 1080992019110461608) (lf 3252619))) (node (node (node (lf 2751537159) (lf 1335403) (lf 2751537159) (lf 2751537159)) (lf 92919941079177) (lf 14027448463) (lf 25502122044)) (node (node (lf 46730922074131) (lf 15772319828) (lf 46730922074131) (lf 46730922074131)) (lf 7583703087) (lf 136904298930391) (lf 3522857)) (node (lf 119307280507017) (lf 833265998702641304) (lf 1585320401457250336) (lf 3490135)) (node (lf 15100813465) (lf 1026932878448541828) (lf 7315497005) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 10939990040) (lf 1204359) (lf 1204359)) (lf 99517413531813) (lf 4765294601) (lf 1076488969238724782)) (node (node (lf 112709673787525) (lf 13087703092) (lf 112709673787525) (lf 112709673787525)) (lf 1532079) (lf 62128917192721) (lf 3326211)) (node (node (lf 14295670933) (lf 16644866148) (lf 14295670933) (lf 14295670933)) (lf 3959857203) (lf 122060556427418) (lf 3408183)) (node (lf 14832378011) (lf 12685107381) (lf 1603340847750348836) (lf 3457381))) (node (node (node (lf 11074084997) (lf 11275583528) (lf 11074084997) (lf 11074084997)) (lf 56627600613383) (lf 1925327) (lf 9445818464107210014928)) (node (node (lf 927837190414786694) (lf 126456051843126) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906250925) (lf 5839151123) (lf 3211543)) (node (lf 118207768879251) (lf 1499191) (lf 14832804045) (lf 3227973)) (node (lf 87421577519247) (lf 4228358177) (lf 127558852591782) (lf 3342703))) (node (node (node (lf 10134560903) (lf 12080930868) (lf 10134560903) (lf 10134560903)) (lf 8486322024707362447522) (lf 8707854109071898083468) (lf 17249018089)) (node (node (lf 7674638256168252850312) (lf 1925187) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819243183) (lf 1540282755446259734) (lf 3326241)) (node (lf 7896026202252887867526) (lf 101167352037526) (lf 122610245099679) (lf 3457359)) (node (lf 2214797329) (lf 5704884293) (lf 909419) (lf 3375485))) (node (node (node (lf 22541666230281) (lf 2031779) (lf 22541666230281) (lf 22541666230281)) (lf 101716168335497) (lf 16040845519) (lf 7449862207)) (node (node (lf 46732801155093) (lf 125358687682646) (lf 46732801155093) (lf 46732801155093)) (lf 7583703085) (lf 123709622493337) (lf 3309867)) (node (lf 119309428007049) (lf 1531963) (lf 123709890961617) (lf 3178845)) (node (lf 319523) (lf 6912860231) (lf 132507057627309) (lf 10939924496)))) (node (node (node (node (lf 1597587) (lf 10201096216) (lf 1597587) (lf 1597587)) (lf 125906229469349) (lf 1477224662940811272) (lf 62129722499121)) (node (node (lf 13758472325) (lf 125356405981236) (lf 13758472325) (lf 13758472325)) (lf 1053944579064430754) (lf 132505178595473) (lf 3457285)) (node (node (lf 30238247673875) (lf 16644882534) (lf 30238247673875) (lf 30238247673875)) (lf 92484965266054652776169490) (lf 6241869909) (lf 3522871)) (node (lf 14832607381) (lf 4228341815) (lf 61029808365639) (lf 3408231))) (node (node (node (lf 11074183301) (lf 1597598) (lf 11074183301) (lf 11074183301)) (lf 88858040197222780681601030) (lf 5436448837) (lf 9445818464106941382832)) (node (node (lf 82208726765350394861289480) (lf 16644489270) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12684992653) (lf 1531274456545771588) (lf 3375385)) (node (lf 100615582834823) (lf 34638307581975) (lf 6510338139) (lf 3375433)) (node (lf 122606218076303) (lf 175926021685280) (lf 128108608659625) (lf 3457393))) (node (node (node (lf 13355835527) (lf 1597603) (lf 13355835527) (lf 13355835527)) (lf 26940786663461) (lf 7449747535) (lf 16712016057)) (node (node (lf 1812111379) (lf 16107724912) (lf 1812111379) (lf 1812111379)) (lf 11745419407) (lf 122060287959238) (lf 3227943)) (node (lf 18143619768329) (lf 136901614297269) (lf 1004422578034032798) (lf 3424597)) (node (lf 1297089471455625232) (lf 6778560517) (lf 1941613) (lf 3473789))) (node (node (node (lf 84122371432583) (lf 13087604776) (lf 84122371432583) (lf 84122371432583)) (lf 6789194545579406164104) (lf 1712209) (lf 210014103650366)) (node (node (lf 10268876947) (lf 131955757547606) (lf 10268876947) (lf 10268876947)) (lf 7583703057) (lf 1008925627905638552) (lf 3211569)) (node (lf 7969822186296669536392) (lf 12819341499) (lf 9445746397716005191840) (lf 3375457)) (node (lf 1368227) (lf 56630687948871) (lf 1957999) (lf 9664225296)))) (node (node (node (node (lf 2483101701) (lf 123155503644696) (lf 2483101701) (lf 2483101701)) (lf 6641602578041397330052) (lf 180325276221448) (lf 1657386792527724592)) (node (node (lf 87420906365063) (lf 131953475846196) (lf 87420906365063) (lf 87420906365063)) (lf 7315267629) (lf 132506252353681) (lf 3178765)) (node (node (lf 47832447000599) (lf 2031851) (lf 47832447000599) (lf 47832447000599)) (lf 33538661720085) (lf 6241820749) (lf 3375425)) (node (lf 990895282853200020) (lf 516143) (lf 1612345298024710182) (lf 3539303))) (node (node (node (lf 1543577607) (lf 15302115428) (lf 1543577607) (lf 1543577607)) (lf 127005338443943) (lf 7315497029) (lf 679987)) (node (node (lf 114908697059465) (lf 14362894422) (lf 114908697059465) (lf 114908697059465)) (lf 3288719399) (lf 1531274456545656852) (lf 3490073)) (node (lf 118208171532435) (lf 1396149973036613654) (lf 6376087639) (lf 3490121)) (node (lf 122608365592719) (lf 1597507) (lf 136905372803301) (lf 3359091))) (node (node (node (lf 7305658333200028598407) (lf 15033720928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1333088032240467976) (lf 7449731087) (lf 1153058409375531192)) (node (node (lf 10403111059) (lf 123159530176596) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715618958) (lf 122060220711062) (lf 3408169)) (node (lf 1261021641035644936) (lf 101716973658265) (lf 53332689952801) (lf 3359063)) (node (lf 88521357598865) (lf 125908377247941) (lf 7584194637) (lf 3383707))) (node (node (node (lf 92918464454789) (lf 125355600674856) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034123400) (lf 62128917192783) (lf 17248944352)) (node (node (lf 117110136283283) (lf 15033262176) (lf 117110136283283) (lf 117110136283283)) (lf 132503030849681) (lf 1794139) (lf 3309875)) (node (lf 155037179535378) (lf 1548349) (lf 6913040483) (lf 3490145)) (node (lf 29139809902597) (lf 127008023109831) (lf 7584211023) (lf 123154966773776))))) (node (node (node (node (node (lf 1204357) (lf 131951059927056) (lf 1204357) (lf 1204357)) (lf 88253503491431971867082756) (lf 1035941177349128326) (lf 132507192058063)) (node (node (lf 1207006482650996740) (lf 16644374568) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1433773) (lf 7584096337) (lf 3252619)) (node (node (lf 117108257235077) (lf 15301697636) (lf 117108257235077) (lf 117108257235077)) (lf 797232803100295312) (lf 14967087323) (lf 3506485)) (node (lf 14698111123) (lf 499765) (lf 1603340847750594628) (lf 3375461))) (node (node (node (lf 78582687194285503361908741) (lf 131951596797976) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56628003282983) (lf 1794253) (lf 141303419314353)) (node (node (lf 96217938911367) (lf 117659958689846) (lf 96217938911367) (lf 96217938911367)) (lf 11879686309) (lf 6107603027) (lf 3178773)) (node (lf 10256777044238822162438) (lf 1387141674136010772) (lf 123709890928845) (lf 3522881)) (node (lf 105014166282391) (lf 105015844192430) (lf 130857454854342) (lf 3211631))) (node (node (node (lf 4764917767) (lf 2031774) (lf 4764917767) (lf 4764917767)) (lf 127005875364007) (lf 15906480325) (lf 1876181)) (node (node (lf 7674566190327676371080) (lf 15435874371) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4228243471) (lf 1540282755446358086) (lf 3211553)) (node (lf 118209782145159) (lf 855785096552431766) (lf 123710025162959) (lf 3293515)) (node (lf 8191210140627843072142) (lf 1614019) (lf 1117024664621449384) (lf 3449251))) (node (node (node (lf 22541666164741) (lf 1925283) (lf 22541666164741) (lf 22541666164741)) (lf 101716705222823) (lf 14966972615) (lf 208914457788476)) (node (node (lf 46732801122323) (lf 131955623329876) (lf 46732801122323) (lf 46732801122323)) (lf 3288703017) (lf 123709622509721) (lf 3162411)) (node (lf 119307280490633) (lf 1116994424628740264) (lf 1585320401323032608) (lf 3539287)) (node (lf 15100813457) (lf 1026937276495052932) (lf 110016382146554406048989228) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 92369177608216) (lf 1335431) (lf 1335431)) (lf 95119098552453) (lf 5436399625) (lf 1974385)) (node (node (lf 11611021453) (lf 116560312827956) (lf 11611021453) (lf 11611021453)) (lf 1925295) (lf 101553901350691461298487312) (lf 3350935)) (node (node (lf 117110136283269) (lf 15435915366) (lf 117110136283269) (lf 117110136283269)) (lf 3557187603) (lf 1810525) (lf 3424567)) (node (lf 10403094669) (lf 12685058221) (lf 15638241477) (lf 3506533))) (node (node (node (lf 13221568645) (lf 12080889908) (lf 13221568645) (lf 13221568645)) (lf 30239724199943) (lf 1794243) (lf 9445818464107210014896)) (node (node (lf 927837191354310790) (lf 12214689846) (lf 927837191354310790) (lf 927837191354310790)) (lf 12684992677) (lf 1744981) (lf 3227927)) (node (lf 87421443301511) (lf 34638307680295) (lf 1008927827197329612) (lf 3293509)) (node (lf 105014032031895) (lf 4228259873) (lf 130857387475110) (lf 3375473))) (node (node (node (lf 11208302727) (lf 12215148598) (lf 11208302727) (lf 11208302727)) (lf 8486285992611741450374) (lf 1695823) (lf 17249018073)) (node (node (lf 7674638256168252833928) (lf 1597547) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702671) (lf 12617996332616565440534) (lf 3227941)) (node (lf 1253401) (lf 104465886920854) (lf 122609976598687) (lf 3178833)) (node (lf 53328528744465) (lf 6778626117) (lf 876643) (lf 3391869))) (node (node (node (lf 1677860873) (lf 98967321215016) (lf 1677860873) (lf 1677860873)) (lf 128105521160359) (lf 14966972559) (lf 25636487262)) (node (node (lf 46732801122309) (lf 126458199326806) (lf 46732801122309) (lf 46732801122309)) (lf 3288670225) (lf 136903762026649) (lf 3326251)) (node (lf 6789122479188201341064) (lf 4228358203) (lf 141302345474265) (lf 3342685)) (node (lf 417827) (lf 6912925767) (lf 130307497500845) (lf 92368640737296)))) (node (node (node (node (lf 873787397950718084) (lf 13087473688) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905424130181) (lf 1477224662940811272) (lf 1657386792662171728)) (node (node (lf 13758734477) (lf 126455917625396) (lf 13758734477) (lf 13758734477)) (lf 1417261) (lf 132506252353741) (lf 3514795)) (node (node (lf 47830433718291) (lf 16107044971) (lf 47830433718291) (lf 47830433718291)) (lf 1482805) (lf 53332555767885) (lf 3359035)) (node (lf 14832607373) (lf 516155) (lf 61029808136231) (lf 3424615))) (node (node (node (lf 13221666949) (lf 14228373588) (lf 13221666949) (lf 13221666949)) (lf 88859811084653856798556166) (lf 6241787981) (lf 9445818463007429755056)) (node (node (lf 82209907429036952849072136) (lf 14227767363) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906349229) (lf 1531274456545771540) (lf 3408153)) (node (lf 118207768879239) (lf 1396149973036711974) (lf 53332690001999) (lf 3408201)) (node (lf 122608365592731) (lf 1441185969645944864) (lf 136905372803303) (lf 3482023))) (node (node (node (lf 11208417415) (lf 14227767331) (lf 11208417415) (lf 11208417415)) (lf 22542605918217) (lf 6375989319) (lf 16711884985)) (node (node (lf 1812127763) (lf 2031683) (lf 1812127763) (lf 1812127763)) (lf 16040452263) (lf 999917878962077846) (lf 3309863)) (node (lf 18143619751945) (lf 101717107875993) (lf 1843297) (lf 3473749)) (node (lf 10805829785) (lf 55531042086981) (lf 7584194661) (lf 3506557))) (node (node (node (lf 92918464454791) (lf 116559507521576) (lf 92918464454791) (lf 92918464454791)) (lf 8560118009301034123428) (lf 6510223439) (lf 141303956250849)) (node (node (lf 99516071190675) (lf 16644751446) (lf 99516071190675) (lf 99516071190675)) (lf 91882494582086001678942224) (lf 1117012018962530456) (lf 3244337)) (node (lf 7969822190145161576584) (lf 12685107355) (lf 9445746397716005126304) (lf 3408225)) (node (lf 1351717) (lf 47834057990151) (lf 7584211047) (lf 13087408144)))) (node (node (node (node (lf 4630585349) (lf 125354526933016) (lf 4630585349) (lf 4630585349)) (lf 8412526040113556504708) (lf 745551) (lf 132507192107185)) (node (node (lf 96216999387271) (lf 16644472884) (lf 96216999387271) (lf 96216999387271)) (lf 3020201997) (lf 1080987069898670284) (lf 3211535)) (node (node (lf 47832446984211) (lf 16644964464) (lf 47832446984211) (lf 47832446984211)) (lf 1387141674136125476) (lf 12839366271999406669900) (lf 3408193)) (node (lf 990895282853200012) (lf 4228341815) (lf 1612349146650951718) (lf 3178861))) (node (node (node (lf 2617319431) (lf 15436333158) (lf 2617319431) (lf 2617319431)) (lf 100616656707719) (lf 7315628109) (lf 203416228479026)) (node (node (lf 114909770817679) (lf 15033172035) (lf 114909770817679) (lf 114909770817679)) (lf 4228259887) (lf 990910679573102740) (lf 3522841)) (node (lf 118209782145171) (lf 11437260579116744491030) (lf 6376054863) (lf 3539273)) (node (lf 7010483411371519295630) (lf 565315) (lf 132506789388457) (lf 3391859))) (node (node (node (lf 1122313) (lf 15301640227) (lf 1122313) (lf 1122313)) (lf 1333091880732508168) (lf 100949364644900102929432590) (lf 7315628093)) (node (node (lf 84672462880915) (lf 125358553464916) (lf 84672462880915) (lf 84672462880915)) (lf 1450033) (lf 123709622509781) (lf 3424553)) (node (lf 1261025489527685128) (lf 136901614280873) (lf 1585320401457348688) (lf 3408215)) (node (lf 123705863954585) (lf 117111747289221) (lf 7584194605) (lf 3408255))) (node (node (node (lf 92919001325701) (lf 126455112319016) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034107016) (lf 6510223437) (lf 3162371)) (node (node (lf 10268876933) (lf 15772418144) (lf 10268876933) (lf 10268876933)) (lf 97318390276241) (lf 6376104027) (lf 3375413)) (node (lf 10671579283) (lf 4094124085) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 55528894308389) (lf 118211393151111) (lf 7584210991) (lf 125353990062096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x131a490c3ef098d 0xa491c3f50a6e 0x1de2492c11f0242 0x24a635c89278f8e) (w 0xe3c195492b8ac2 0xcaa10cc1090432 0x1322496c1090426 0xac40cc492f894a)) (q (w 0x1f4c3304931855e 0xf442c6878b0d26 0x16423949338bae 0xb440c5854b038e) (w 0x1e220c5c28d059a 0x24de3d889358fa2 0x1ad434d875d0999 0x3b4190493982be))) (q (q (w 0x1d7249ec30b1277 0x250639a893f8fba 0x250e1f78419099a 0x1ad44a2c7dd0e15) (w 0xc2c0ad8339128f 0x1f443e7494981da 0x19844a6c7771297 0x146c4a8c561129f)) (q (w 0x17dc33849538bc2 0x255e49f86b492ab 0x256634987e10ce5 0x1514218495b8ec2) (w 0x18f4264495d8a96 0x258625284b692bf 0x1f344b1c7dd0fb5 0x5fc07c819892cb)))) (q (q (q (w 0x4a4097801692cf 0x1ec24b5c08912d3 0x185c330896d9296 0x25c60ef817692df) (w 0x1d424b9c57d0b31 0x1c7a4bac75d0fba 0x1f2c3a149778fa2 0x25e63ee87748e87)) (q (w 0x25f62b2897b8fb6 0x18fa4bfc9750971 0x221a3dec69b0f7a 0x19ca1aec35d06c2) (w 0x1c744c0c69b0fb6 0x26163e387029307 0x261e3cc87b70ec5 0x162a4c4c9450dfd))) (q (q (w 0x1f443a9498b8c72 0x1d724c7c777131b 0x2646263897992f2 0x1df24c9c69b0dfd) (w 0x2656392877d8efe 0x25dc38049978aca 0x266e00d83229333 0xc8a4cec7c70ea9)) (q (w 0x267e3ac86970e0e 0x1f924d0c54909b1 0x1ddc2b349a38d2e 0x227a4d2c7530d22) (w 0xd761ae886f06c6 0x19ca4d3c9970775 0x90c02e49a98736 0x26b63ee871c9357))))) (q (q (q (q (w 0xee2360c7cb0d81 0x26be3ed869b0e3a 0x1f743e649b18ce2 0x48e35681229367) (w 0x6fa356c9450e39 0x261419349b583ae 0xe6c1dc49b78e42 0x26ee0eb81c09373)) (q (w 0x1eba4dec70b066d 0x27063c989bf8fba 0x1d1a4e1c6ad0771 0xa1421086ed0ee6) (w 0x271e11f834c938b 0xd2a22ec45d0cdd 0x1a3c37749c98726 0x8fc1a346ef850a))) (q (q (w 0x273631d858a9397 0x1aba4e7c1d71059 0x40c44746af8f8a 0x17dc33a49d18202) (w 0x27560eb884693a7 0x1c02359c68f0d65 0x236400b49d78fa2 0xd8c45a48d990da)) (q (w 0x1dfc38349d986ae 0x12e24eec75913b7 0x277e185899f933e 0x27863c687b70ead) (w 0x1f6a4f1c58b0972 0x26bc33a49ad935a 0x279e4d7867293cb 0x1d624d2c9a50979)))) (q (q (q (w 0x75c41d49e98efe 0x7d413d49eb83ca 0x7940b849ed83e6 0x27c62a484d693df) (w 0x1e1c4f9c7dd0f25 0x27de07a801693eb 0xa124fcc63d0971 0x26fc3ed46ed8dda)) (q (w 0x15d24fdc61b137f 0x26fc33849fd8a12 0x28060c181c093ff 0x1432501c4690c19) (w 0x26bc4aa4187830e 0x20ac41a8016935f 0x4cc09b812d1057 0x22f44b48838906b))) (q (q (w 0x213a4b4c83510b6 0xed2502c1f5069a 0x26143e94a078d5a 0x1f4a504c321130b) (w 0x26143324a0b8f8e 0xed2507c327141b 0x1a4438f8a118736 0x284e18583210e02)) (q (w 0xc7a4fbc0ff13ed 0xc2c50ac387141a 0xd6c43c88a703fe 0x23b4322889106c6) (w 0x190c46d85190c82 0x286609981c6942f 0x1f3250dc9650cc5 0x199419b8a1d928a)))))) (q (q (q (q (q (w 0x28861c38a1f8736 0x288e40c8361111d 0x289640883551025 0x28941ad83611111) (w 0x289e29889a8944b 0x1a6c385839b066d 0x28ae38e83b49453 0x28b61cd8a07066d)) (q (w 0x25dc3e74a2f8616 0x2882518c3b512ef 0x1f4436e4a338616 0x5e251bc701146b) (w 0x1f1c3904a3981fe 0x142c2a84a3b8dbe 0x71c0df84670aa3 0x28a6514871c947b))) (q (q (w 0x131a51fc6990fb1 0x1a6c3ae8a418a72 0x10843a187a69487 0x25643874a458c0a) (w 0x14e4523c33712b3 0x1f1c3b04a498736 0x131c526c7e11497 0x18f4528c9a9149f)) (q (w 0x1ce2524c5391492 0x29563bc8a538f8e 0x29662b28a578836 0x28fe38a8a3f0cc5) (w 0x1f84387c7c70e1d 0x1a4c39c841a94b7 0x297e03887e894bb 0x1bac530c7c50d09)))) (q (q (q (w 0x1f1c36f4a638006 0xc530874494cb 0x253c2af4a618842 0x1992533c51b129f) (w 0x1992534c6910f9e 0x29b62b38a6b929a 0x1d12537c30b063d 0x290c3a84a718f8a)) (q (w 0x1cda539c4b51487 0x26f253ac7530fa2 0x60c28649bd8d36 0x29e631d833694ef) (w 0x162a53dc30b066d 0x25ec3394a7d83fe 0x7041bc83a694ff 0x1a3c3464a81838e))) (q (q (w 0x12d431e83368d1b 0x2a0e31c85868d1f 0x1a443a98789096a 0x1f943be855e8f13) (w 0x2a1e0a2880a950b 0x1d92544c93f0f99 0x2a363898a8b8efe 0x96a547c13b1015)) (q (w 0xeb43394a9183fe 0x1f343f085610cca 0x1d8434d86930eea 0x146425284c70eba) (w 0x2a4e06a817a875b 0x291a54ac39b14f5 0x18e425c4a978736 0x2a6e24385649533))))) (q (q (q (q (w 0x203a54ec94d0acd 0x287c0ff88130482 0x1a4c3818221063e 0x18f41c386650fa6) (w 0x1f4c3498755096a 0x14641e883870cca 0x19143208811103e 0x1992381c6431032)) (q (w 0x26442b04a9f8f9a 0x2a8625284c69323 0xc84551c9990769 0x2a9e2438566954b) (w 0x1a443bb8aa983a2 0x17b42184aab8f9e 0xf2431a862f08c2 0x2abe5358560955b))) (q (q (w 0xab631a82ad0c59 0x198a558c62d0be6 0xe1c1dd8ab392ee 0x7441c38a2c956b) (w 0xbc412f4ab78616 0x106c39e86970dc6 0x2aee0398ab9890e 0x22ca55eca8d0675)) (q (w 0x177c3314abf9492 0x1cf2561c3871583 0x2b1e3718ac58efe 0x184c3314ac98836) (w 0x1afe34c86be9597 0x2ad2566c54d09b1 0x2972567c2f10bae 0x11d41dd872100e6)))) (q (q (q (w 0xfa4317862d05be 0x2b4e039841a95a3 0x18d434884750e6e 0x2ad433182df0f9e) (w 0x2b3c4738ad10baa 0x2292567c38707d2 0x2b3c43b8241145e 0x168c11081d1070e)) (q (w 0x12342b24a2f8b4a 0x2b26564825c959f 0x223c3208a2f11bd 0x28be38186430c8a) (w 0x26e2568c3d10979 0x1a4438f8ad583a2 0x105256bc2df0f9e 0x11d43f8806f07a2))) (q (q (w 0x175c44e862d060a 0xfa456b86610baa 0x18bc44e4ad78a32 0x227256cc5d50bae) (w 0x159c55584750c6a 0x1f3c348877703a2 0x168c56b8ad90cc2 0x90444485190b4a)) (q (w 0xf4425a4aab8c8a 0x2aaa56dc63d15af 0xb7c56a4aab8e72 0x1c843e9866115b2) (w 0x2b543498aaa95ab 0x16942d186451112 0x159a555c2410a32 0x190444a4ad588ea))))))) (q (q (q (q (q (q (w 0x1f4a555caab15bb 0x1d545684adf933a 0x199445587d30d26 0x3b428c8387156e) (w 0x1a1c342800295c3 0x9041108ae08d0f 0x2aae3228aab0c82 0x2b863498755096d)) (q (w 0x199419087d30c7a 0x19044764ae3941a 0x12da573c1ff15cb 0x1d4a521c4a51486) (w 0x24ac0b04a35946a 0x2ba61c38ae29257 0x1c0c575c0ed0a32 0xe1c3324aed945e))) (q (q (w 0x2bc60768ae895df 0x18bc31a84450be5 0x2bd60c081c295e7 0x198456c82df04bd) (w 0x1a4434b87cf0dc6 0xf4420c87370e7a 0x1904437889500e6 0x168c11083e90c8a)) (q (w 0x28bc55585190b4a 0x20e234bcaed0e06 0x1d54347473d8a72 0x1f4c34d86930e16) (w 0x14c426c468f8f9a 0x57c2b08113145f 0x1f3c34886b70eee 0x2b6603984189557)))) (q (q (q (w 0x2b52576c3d11129 0x175434986310ef2 0x2aac20c86610e72 0x2aae28c83e900e6) (w 0x18c256ac6ef0f59 0x159c33084750baa 0x1a4c3bb87d315ef 0x14643a987550d22)) (q (w 0x1dd43e68af68eab 0xf444554af78a32 0x2bee21e866095f3 0xee257ec64515d9) (w 0x2bde38e8af705be 0x1464578864115f9 0x2bfe07084bc95fb 0x1b92493c9270dbd))) (q (q (w 0x1cfc12f86e58d32 0x1cc555841905be 0x2aae0e883e910de 0x2aaa38ac6990e29) (w 0x16942d182210c9e 0x2bc457e85570cfa 0x1c7c1dc4aab8a32 0x1d4c3aa869105be)) (q (w 0x1c2c19b863d096a 0x22241cd8af70d36 0x168c1108aab0482 0x155c33e81d10b4a) (w 0x191428c8af115fa 0x106a3aac6970e06 0x2bde0398aab890e 0xa1234cc6990e11))))) (q (q (q (q (w 0x1cdc2094a6394c6 0x2c0652a856695fb 0xa12581caf110dd 0x2b7c25b46eb8dd6) (w 0x1d142104b058cc2 0xe3c1c68294960f 0x2c264bb866a871b 0x1dec3dac7b70f69)) (q (w 0x2c2e1e884128ef7 0x1c0638087d10d6d 0x2a42586c9350e6d 0x24d436e4b0f85e2) (w 0x2c4e01680829623 0x1cea58ac0ed0645 0x2c5e35d873b8f6e 0x29d425c4b1982c2))) (q (q (w 0x2c7604481a29637 0x1fba58fc7210771 0x2aaa590c07300de 0x159a58cc0731632) (w 0xd541a54b239252 0xcf44a3815e964b 0x2c9e4c686b6928f 0x145c25a4b298972)) (q (w 0x1a0433f80029657 0x1a443a984b68cff 0x1b82340c1610d6e 0x2cbe35d8b2d8f6e) (w 0x132a598c07302c1 0x268c3374b3392ae 0x129452049a38eca 0x2af655e84ca966b)))) (q (q (q (w 0x13321d6c5390759 0xfa41d64b378226 0x2c5634c8b149673 0x146459c8af11121) (w 0x2c9c0ad4b3b8c8a 0x29a438f4b3d896e 0x4640af4b3f9422 0x1d5459d87029683)) (q (w 0x2cee0c184308eab 0x1c8435cc7c70d71 0x2aea5a2c15b1687 0x14e44c84abb87d2) (w 0x2d1e1e484049323 0xb24302839715a9 0x10125a4c66f0ce6 0x2d2e1e4863508c2))) (q (q (w 0x26a2564c1ff1591 0x2d363b086930fc2 0x57a5a7c63d0995 0x1cc0af4b519686) (w 0x1a443e7866096a7 0x2d5e32088de96ab 0xd2a5acc06d1271 0x3a40b04b5b8ca2)) (q (w 0x2d7e1c98b5a96bb 0x190423a8ac911bd 0x972564c3e90c62 0x44c5af4b6183fe) (w 0x1adc38f815f076a 0x175433187cf0d22 0x2d5a348c38700e6 0x1c8434986df16c2)))))) (q (q (q (q (q (w 0x1a4456482df0776 0x7441c38ab7114a 0x8840398abb11ce 0x223c38185a50b46) (w 0x1a463aa86970c8a 0x1a4e1208ab71149 0x1a5e34d870b0675 0x21da34dca0714f5)) (q (w 0x88444786910d26 0x1a4632287550e06 0x672349c05b168d 0x190c34846df82fe) (w 0x1c0e04780ca8d23 0x1d5635e89db0641 0x13343e7c9790ac9 0x281e58b815e93b7))) (q (q (w 0x12fa55bc3030195 0x6340e34abb87c6 0x1cc5b04ac98392 0x2d7e29c8878962f) (w 0x2d8e28984ab1321 0x3ec5b2c17f01bd 0x334048849e96cf 0x26542b34b69818a)) (q (w 0x2db63ee873496d7 0x22cc59a84870f9d 0x5ca3e7c539114a 0x1e3c2c64b6f83c6) (w 0x1c455c4b718efe 0x2dce43c88f50ff6 0x2dd60bf81850751 0x2dde5858ac7161d)))) (q (q (q (w 0x2dda54bc30b152d 0x2a5c4598b77890e 0x1c45b487fe952f 0x155c4858ab900be) (w 0x2da65bb88449573 0xbc44e14b7783ae 0x22ac485839b152a 0x1b6a4e1c1cb16ee)) (q (w 0x2afc47a4b778fba 0x2044b580c6957f 0x20c43f9896b9502 0x29243e781cb03a6) (w 0xf241f481f50442 0x20e44b587fa8f9f 0x204066496b83a6 0xee416f82f50ff6))) (q (q (w 0x78c3fd496b92d6 0x25ac0e583b905ea 0x2a5438587dd0e3a 0x7d43e788a70736) (w 0x1014235846108ce 0xfa455f805b0792 0xd8c32e47cf8442 0x2afe0eb817292d7)) (q (w 0x72c0b94b7993ee 0x290c4c88b7b81c2 0xfa41108abd0226 0x194425285190616) (w 0x1b6c5b04b7d8c9e 0x1fc38588790fba 0x44c4b4805f0676 0x27dc0eb8b7902f2))))) (q (q (q (q (w 0x8845be88ed1072 0x1a4402d83c903ea 0xc2c32786510c82 0xfa41108a488e17) (w 0x7024fbc64311b6 0x1c2c4fb40db81b6 0x27de0998b788e17 0x16c1e481f5106e)) (q (w 0x2df632786510c86 0x2de6328864f16f1 0x1c2c5be85191441 0x1c2e34882210616) (w 0x20c41d689f7114d 0xfa40fa870b114a 0x190c348805b0792 0x2de2385c64f0ca2))) (q (q (w 0xc7a510c1310792 0x175c3304aa39546 0x4e41d6883896f3 0x2abc5bd8ae296fb) (w 0x20e25bdc519070e 0x2dec298853909b2 0x1c2c510883716fa 0x7d432186510c9e)) (q (w 0x1c2e348805b07d2 0x1012510c1d7038d 0x7c456a4b7b88ce 0x1154164863f0c0a) (w 0xa8c30883830632 0x157c33786730b96 0x1f843e086610cca 0x1f1c3bf87cd0eea)))) (q (q (q (w 0x1d743b087650fba 0x14642528b351486 0x134c5bd47658a72 0x25e42af4a438792) (w 0x44c02f816e92f3 0x25842668aab01c2 0x1f1c3a9875d0e72 0x1dd43bc87d10fba)) (q (w 0x2b56243855f0eee 0x1d0e21087430ee1 0x2b21bbc3770721 0xbbc1dd477185aa) (w 0x2a3654684ca966b 0x1edc3ea433f867e 0xe1c58786e10cc6 0x27dc41746e18bae))) (q (q (w 0x16c1e481f50ca2 0x1c2c34884e90c8a 0x190c59c888e93ef 0x1c2e38589f71122) (w 0x27de47a893311d9 0x2242385c6450e15 0x92c1f483ad0f9e 0x223a587c05b03ea)) (q (w 0x7d41258b0f0f9e 0x108c2308ab100b6 0x19042748405085a 0xd8c32286430cba) (w 0x16c1e481f50496 0x1c2c34885a50b46 0x22740e58ad48f9f 0x129429c87651322)))))))) (q (q (q (q (q (q (q (w 0x2b9c43c49918a32 0x164c4c8889113ee 0x264628c84e907d2 0x27de33789bf0c31) (w 0x2902171c5ff05c6 0x1e1c3b085890c72 0x1f6c3f087dd0f8e 0x2b9e098883695ab)) (q (w 0x2b5433983930696 0x21dc29c85d703fe 0x223c46d88df11ce 0x108c2308ab11322) (w 0x19142748405085a 0xd6c321865d0c82 0x16c1e483e90482 0x1c2c34885a50b46))) (q (q (w 0x2ce629c89a8961f 0x8043b089250999 0x2ce43f08ad50f8e 0x10843a287c50d0a) (w 0x238c45b8857114a 0x253c28d85130a72 0x239c24385390bae 0xfa4202844f16ae)) (q (w 0x13045a584c10792 0x239a342c64300b6 0x190457988df0dc2 0x236c274865d1446) (w 0x190c0a782210d0a 0x2dca342c64310ee 0x5ac0b680cd075a 0x19144c8416b89d2)))) (q (q (q (w 0x118431a816b0c82 0xf241f484e9080a 0x2da42988a1882d7 0x10164e18ab9152e) (w 0xe6c2eb868f0cc1 0x222444e889515da 0x21c2202c519080a 0xff4202886f1466)) (q (w 0x190457983ad142e 0x8840b5865d0c8a 0x1a1428c82d507d2 0xb2c11e805b05a6) (w 0x2c3c3e78287051e 0x168c2d286910e16 0x10164c4832082d7 0x71c0e1846b1675))) (q (q (w 0x12fa2d1c3c912ba 0x2b7c25a46858796 0xeea347c3d10cd6 0x1f743c34691968a) (w 0xd6c098834a8e17 0x1d8631d85888e8b 0x1f1c384878b0646 0x1c263ec87d30e52)) (q (w 0x18ba3e7cadf0cc9 0x97a222c635088a 0x27fc30c492580e6 0x270e26a88909323) (w 0x132c4ffc6390b31 0x28662878576942f 0x3323e7c7cf096d 0x17dc3374a238146))))) (q (q (q (q (w 0x2a5e38587da9467 0x1f824fdc9fb0cdd 0x16cc2d64ab98f8e 0x1c002814a95ab) (w 0x19141a48888961f 0x2d1653a841c9677 0x198c505ca0b0f15 0x13525abc58d1697)) (q (w 0x150c26a4b698a8e 0x2dee09f84da96e7 0x2df64978975096d 0x198c4d9c9b30f25) (w 0x2dfe2be85d70b36 0x16625c0c7d10f29 0x16c1a649b39366 0x7dc1954b8380b2))) (q (q (w 0x2e1e234860a970b 0x27125c4cb0d0831 0x16725c5c6010c06 0x250420c4b8d8c72) (w 0x2e463e387b2971f 0x93a5c9c7970c32 0x1ebc30d4b9585a6 0x175c5c9859a972f)) (q (w 0x2e6602781769727 0xd341a58b831729 0x2dfa5cac13909b6 0x17dc5c94b7f8bee) (w 0x24dc30c4b938afa 0x2e6e2fb8598926f 0x19a25cec5f70c31 0x178425dc4bb15be)))) (q (q (q (w 0x1f1c3c54b9f87ae 0x19a450585888f17 0x161a5d0c5e303f6 0x264c3ed49e193c2) (w 0x264e55c87968fb7 0x2ae623a85310af1 0x223444d895d105d 0x1e663db879892bb)) (q (w 0x12e23a9cb810ea5 0x15e25c0c4a515da 0x4e45024ba38a92 0x151c2bc4b95972a) (w 0x14ac2bd4ba58922 0x150c2918574974f 0x2dde5bb87929753 0x16ba5d5c5d70cc5))) (q (q (w 0x2ebe2fa8bad87d2 0x175c5ab4bb18442 0x2dc43ac4b5787a2 0x282c33447598bae) (w 0x44c1a64b718b1a 0x1e325dac2211767 0xac0b9478d8f6e 0x16dc32e4bb782ee)) (q (w 0x2e4439c4bb98cee 0x122c20e861d0e73 0x44c1a54b9180e2 0xf2c2264bbb8726) (w 0x6041bd4bbd8baa 0x2efe26f84d886f7 0x2f06015802d0655 0x23825c2c0e11709)))))) (q (q (q (q (q (w 0x23ba5e1c8e70bee 0x23d25e2c8e1094a 0x1c2c3ae4bc787de 0xf44265858b0e17) (w 0x16b23aec57d07de 0x25b430e4bc980a2 0x1a340014bcb8cc2 0x2f362458bca8d1b)) (q (w 0x210a5e7c0710839 0x13c1a64bd18262 0x2f56124834c97a7 0x71a5ebc3ef0b3d) (w 0xb5c1a44bd98146 0xd2c169834c97b7 0x186c39c841a97bb 0x166a5efc48b0bee))) (q (q (w 0xe4c1a34be18afa 0xbbc4034be38442 0x1ca43934be585e2 0x2f9e3f383b70e4f) (w 0x71a5f4c3930691 0xb561d2834705aa 0x33a5f5c48b0c39 0x15f42ce4bed893a)) (q (w 0x4c44234bef87de 0x2fce052847297e3 0xf443c98b6d0831 0x1d6425c479397de) (w 0x1e5e3e387968eb3 0x2df23e3c5310ae9 0x286c3394b6d894a 0x2df609881729437)))) (q (q (q (w 0x1cb62108a710e59 0x932029c0530ee1 0x174c306424d83ea 0x101e1e484068c1b) (w 0xf9a1f2c3c707c9 0x7d412543e7878e 0x9460fa82508497 0x1022127c1f5049d)) (q (w 0x174c30544098792 0x17c62e885f08c17 0x8722f9c5d10be5 0x7cc10f421d83e6) (w 0x1dc62e98a02843f 0x179a501c5d3170d 0x7b411a45e78b96 0x8e60f68238846b))) (q (q (w 0xc5211bc1ed046d 0xefc1ed431583de 0xfee1e083fa87b7 0x1812103c1eb040d) (w 0x173c2bf46058b9a 0x8260f582088aff 0x2ab2105c1eb0415 0x76c2d14a718512)) (q (w 0x2ab628e8b9e8b47 0x2e4222ec53f08b9 0x17345c54b8785e6 0x62e167818a9717) (w 0xa167c32d1729 0x1a0c001468b8d16 0xe34480028d07 0xa12013c695004d))))) (q (q (q (q (w 0x1ba414246898dce 0xa9637882a4850b 0xc5234ac6fb0629 0x1c5c1b943158dfa) (w 0xdce38c83728dcf 0x1082374c7410841 0x1d2421046f18e8e 0x1bee3a5845e8843)) (q (w 0x141222fc74d08bd 0x1dac28246fd8ed2 0x1c5e3c1857e8a0b 0x18fa2bfc7850afd) (w 0x1f0c31f47198f7e 0x18fe3e0863e8e83 0x1bea373c7dd0dcd 0x1f441b946fb8fba))) (q (q (w 0x1bf63e886fc86e7 0x1a8a38cc7d10e31 0x1edc01346a38f6e 0x117e3db845e804f) (w 0x1a9235ec77f0d79 0x1ca415246a58e52 0x1a263e48688854b 0x1a0a374c7c90dd1)) (q (w 0x1f2c14246838f96 0x1aa63e286a8850b 0x1b52367c7c50d9d 0x1f1434a46d58f8a) (w 0x1c5e3e287168d2b 0x1b0a001c7ab0005 0x1dcc36546c38ee6 0x1ca63b9872e8d97)))) (q (q (q (w 0x1bc2345c7730d15 0x1c6c36246f18ee6 0x1b6638d86d88d8b 0x1b32355c71b0d55) (w 0x234400b46cd8e36 0x10a621480168e37 0x5a1e3c3c7002d 0xef400b472f919e)) (q (w 0xf261e48016877b 0x5a212c425002d 0x21d400b442f885e 0x1d2646280168e8f) (w 0x5a3a5c8b9002d 0x22f400b474d91aa 0x1dae45180168ed3 0x5a3b9c8c9002d))) (q (q (w 0x230400b477f902e 0x1e1644680168f07 0x10c200bc7f7002d 0x21542184015802a) (w 0x2e00584308f57 0x1eaa008c0110861 0x219c38d443190ce 0x1cbe432872e8e37)) (q (w 0x15fa1dec8530779 0x7c438b457f83e2 0x1d1e42487468e2f 0x1d2a3a4c8610e91) (w 0x21a43a6474b90b2 0x1da642d87688e9b 0x1dca3b5c84f0ed5 0x20343bf477390c6))))))) (q (q (q (q (q (q (w 0x1e0e42e87828eff 0x5a3c2c84d0f09 0x340c540178fda 0x7fc4e6831e8317) (w 0xc3c1868a628f57 0xc9c19081fd0f6f 0x275c49a87aa8f7f 0x4400a88d88f57)) (q (w 0x23623e0c91d0016 0xc7a3e1c1350256 0x1a643c587c58ec2 0x175c33187d90fa6) (w 0x9042d647c983fe 0x1f4638a83388f97 0x125c31647dd8fce 0xa9c10f47ed8bd2))) (q (q (w 0x175c5f547f784f6 0x10f44e2481785ea 0x16242c585cb053a 0x21961f7889690ab) (w 0x133425683f10d0d 0x17dc44b48678992 0x4ac3a34875913a 0x256c497488d826a)) (q (w 0x4d409587849147 0x22f612085a89173 0x2982460c5f50ce1 0x1072462c4a9094e) (w 0x2c9c25e48c9890e 0x1072468c161119f 0x7dc2c548d59602 0x12d407086390656)))) (q (q (q (w 0x263449a89cd897a 0x26344fc832094c3 0x8b453149f993ae 0x5141a54b01844e) (w 0x2e5608a86869723 0x10825cfc5350ce5 0x5f2242c47d090a 0x8ac5f040d781ae)) (q (w 0x57c19a825e97d7 0x186c3368564866b 0x2fde17883ba97eb 0x2fe62e585cd0c31) (w 0x7b60f681eb04b5 0x37a5fdc6bf0f75 0x2ffe0bf8bfd827a 0x1afc19a4c0181f2))) (q (q (w 0x1eec5fa43358dca 0xc3584bf58f02 0x1843464c03824e 0x25ec2b04c0580ce) (w 0x144429a8b9f180f 0xc4408a83389813 0x8a411186ef0d1a 0x98412f820103f6)) (q (w 0x303618983389817 0x30146054c0f822a 0x144425a4c05981e 0x144429a85609817) (w 0x29fe53f85609823 0x982609c22b0b39 0x1ce420e4c1580e6 0x153c2a687c0982f))))) (q (q (q (q (w 0x306e2be8b9a9833 0x307613085850c39 0x107260fc089019d 0xcea610c07307a2) (w 0x13ec26c4c238452 0x309623880ae89f7 0x1ad25cac1191729 0x175c2c34c2792c6)) (q (w 0xefc1e288c31853 0x30b628c85669857 0x237a617c5cb0cc5 0xcc1f24c319756) (w 0x153c26b44498892 0x146432588e89867 0xafc1608670986b 0xf0c1df84b4986f))) (q (q (w 0x1bce34486f29873 0x1d3a61dc0230b19 0xefc56c474f8dd2 0x1acc2104c3d8782) (w 0x30fe2e785888d67 0xdc61b886950dd5 0xcf234ac63b0b39 0x1982620c2bf057a)) (q (w 0xa6c3354c438b96 0x17841eb8788988b 0x31261c08664988f 0x2f82625c0470b39) (w 0x582626c2c1057a 0x312a627c06701d6 0x1a1c37b4c4b808a 0x31462be85868def)))) (q (q (q (w 0x19ba61dc2011875 0xe5c3394c538b9a 0x315e31d858698ab 0x312a62cc43f0b0d) (w 0x172c61f4c5b8afa 0x31761cb83b4987f 0x163262fc4770835 0x1845a04c618cbe)) (q (w 0x318e0898b529683 0x1d22632c02104b9 0x319e00580150022 0x982622c29d1889) (w 0x56a634c20100ce 0x2cbc1304c6b8d7a 0xd3a637c16118db 0x26c05a4c71828a))) (q (q (w 0x31d63d4860498e7 0xb0c37586af024d 0x1c9c1dc8c49066a 0x97c0228c4303da) (w 0x57c0b080d30dca 0x173c2c341ed8d7e 0x125406543358b96 0x8841a746af814a)) (q (w 0x1bc43d185e698ef 0x31ee3d6860498f3 0x317263ec38914c5 0xb9c3764c5d8702) (w 0x91c2d44c7f85c2 0x443b44c818c12 0x320e47980150016 0x29562b28a550839)))))) (q (q (q (q (q (w 0x3172642c72718b9 0x97a643cc4912ee 0x13ea644c3b91476 0x14c442381450c96) (w 0x22d447b8557029e 0x322e1d5867289f7 0x258c645807303d9 0x1ddc3ba83891296)) (q (w 0x13ec2b08aaf0f02 0x30ec01341ed986a 0x10d421c820100ce 0x303c5a085670d0e) (w 0x1c5435f878b0efa 0x1f643e987d50fae 0x1bac4e285e10cc2 0x1082013c2e105ce))) (q (q (w 0x29943308c050bc2 0x1c7c39089451296 0x14d401383b90e3a 0x9e643839b0a76) (w 0x30d40138c071351 0x235c48d886b03da 0x295c2b34027921a 0x10e64c183b483db)) (q (w 0x12d227dcc551389 0x1c841da4a57894e 0x2d0c0b04c058d72 0x30d65bb825e980f) (w 0x97262ac3d50831 0x15f4115858b1622 0x282e50585869917 0x135a646c3a10dd9)))) (q (q (q (w 0xe4c3394c8f87d2 0x324e04480ca9923 0x31a013c1d1004d 0x3256052849503b2) (w 0xee2518ca310cc9 0x178c5b84c97980e 0x12d25b8c1fb0712 0x19140134c999316)) (q (w 0x326e38a879c804f 0x1bc2559cab30769 0x2c1a64ec53b0a6a 0x302a64fc53b0a6a) (w 0x26f436d4c0b894e 0x32864b18670937b 0x15f41158c350b39 0x97c597815e986b))) (q (q (w 0x328e110834c965f 0x1582652c461093d 0xfa426e4ca78a32 0x58449485649953) (w 0x32b620184da9957 0x32be530837d14d1 0x32c628c85d70f11 0x32a659c9350b0d)) (q (w 0x251419c4cb585fa 0x2c241dd4cb78e3a 0x32e61c485df1613 0x92a65dc9770775) (w 0x92e2d685a705ae 0x279a58fc6b9163d 0x251419e4cbd8736 0x15844c784b6997f))))) (q (q (q (q (w 0x2f8412a86189983 0x19ba661c7b50b12 0x68a662c56112f6 0x28c0654cc78122) (w 0x2740624cc985fa 0x33363cb87209997 0x1592667c5191265 0x334623b841308ae)) (q (w 0x334e1e785e10b0d 0x135266acc39116d 0x1bcc17b4cd787d2 0xe6411883368de7) (w 0x336e119833a99b3 0x1bb4375868b172a 0x1154228859899bb 0xf041df841299bf))) (q (q (w 0x338e22087c099c3 0xd22672c2eb0775 0xe1c3314ce78476 0x290e02c8a4299d3) (w 0xd1a675c4890ac9 0x17dc4b74ced8226 0x70416c80ac99df 0x33c621585450386)) (q (w 0x27da679c7190fbd 0x252c5d549f78bee 0x26462eb899099eb 0x205a67bc7e50ce9) (w 0x12ea60bc48b182e 0x178433444bb8c72 0x2f7e1f78bde8cd3 0x268267cc051080d)))) (q (q (q (w 0x164267dc4e70266 0x13c5e44cfd8baa 0x1dd449f84c89793 0x175c505866a99ff) (w 0x33fc2b04d01870e 0x340e09c84d899ff 0x5e2682ca690fbd 0x4e426d4d0780f6)) (q (w 0x1236246861c9a13 0x136c26c8467080d 0x343609781769a17 0x1662687c07503ba) (w 0x159a688c5f907da 0x5e23bdc61b0ef6 0x5ca689c173009a 0x2a743354d158266))) (q (q (w 0x2e365c68920953b 0x345e07a80ff0e8d 0x34662d3816b0b51 0x17dc67bca8b19ed) (w 0xe943a24d1b9242 0x347e1f783ac9a3b 0x1ec0b74d2190fe 0xb6c5ed4d2381fe)) (q (w 0x4ec0a0874697b7 0x349e07c87469a4b 0x3f608780fd0e8d 0x43e2ea84750c65) (w 0xd1a694c057049d 0x16cc68c4d2b8442 0x34be2fe866e9a5b 0x219c08b811b0d19))))))))) (q (q (q (q (q (q (q (q (w 0x1bea698cb070842 0x258c2fe83eb08ba 0x197432184f488bb 0x13344c385988df7) (w 0x30a62be8c289a67 0x34d610386cf160d 0x185a69bc9870b39 0x17dc51989bf937e)) (q (w 0x15f41e889e29a73 0x34f665087cc9a77 0x285e49f89f3142d 0x34fe20e8a530fc1) (w 0x12e26a0c9930ce1 0x2a0c25c4d4393c2 0x35162be85889507 0x66a693c1091a4d))) (q (q (w 0x19aa0d4c1a90362 0x146c2ee8aa7129a 0x253662283ba8363 0x1fd2622c11d0995) (w 0x79c6a3c15f00de 0xc2c1904d498396 0x35361cd83389a97 0x1c1a6a7c1831065)) (q (w 0x35461908c6b98d6 0x16726a9c3870f91 0x56a6aac7110f32 0x1fc51c48cf919e) (w 0x30e628c8c389473 0x355e1df83c10831 0xefc6ab81570971 0x1d8c39d875f131a)))) (q (q (q (w 0x355e1e083c3188a 0x15d26acc5391699 0x2b2c3384d5b83ca 0x1f7c3e68acb8766) (w 0xe1c38c87bd0e3e 0xe6c1e283c30616 0x357e2fa8d2c9abb 0x35861e183c11889)) (q (w 0x15ca6b1c9dd0641 0x1ef45154d6583ce 0xf0c2b981cb0736 0x359e1c3830b078a) (w 0x2a7a055c0ab038d 0xf0c18583870f7a 0x17c20c4a9f878a 0xf0c1e084ca9ad3))) (q (q (w 0x35b623a84129ad7 0x35be00a800b0779 0x14a445b4d718922 0x35d623281c69ae7) (w 0x29f26bbc48911a9 0x304a6bcc3c5077e 0x35c26bdc3c50782 0x152c0554d71892e)) (q (w 0x35f639383ba8157 0x1e426bfc4930af1 0x119c26d4d818d32 0x138426c4d8389b2) (w 0x32ce659875e9b0b 0x361e3de86ff0641 0x18da54bca970b0d 0x13944d04d898936))))) (q (q (q (q (w 0x362e040816e9343 0x190c46b4d8d83ba 0x36463ec86649b1f 0xed26c9c30b0f79) (w 0x19144454d95996e 0xf0c3de830b1b2f 0x22fc61c8751078a 0xee26cdc8b71b33)) (q (w 0x366c4504d9d85de 0x35c26c7cd8f11ae 0x294445d4d71919a 0xf0429888330a92) (w 0x35c46b34a518786 0x357454f88d30a1e 0x294652884f11b2e 0x16643cd8ac519c1))) (q (q (w 0x14c467989a899c3 0x359e18583c50786 0x25546cdc9930b31 0x367e1e283c10bee) (w 0x30ac4458d930f0d 0xf141e186450c82 0x17dc6cd8a329b27 0x22826cdc3c50782)) (q (w 0x363c46b8d4f14a2 0x1e6c5628ad894a3 0x368e18587189b43 0x359e3228d671115) (w 0x33542878d490aed 0x1d9c3af86bf131a 0x13ac45d811d188a 0x35261e183c109ca)))) (q (q (q (w 0x19dc2bc818d0ae1 0x19dc6b88d671a92 0x11d42878572831b 0x36966c988d29a93) (w 0x363c5288815031a 0x63645088d71a9e 0x152445d811d099d 0x26a43f08a4b1066)) (q (w 0x18fa267c3c30782 0x29461e283c30616 0x25fa6a7c527097d 0x22ec45b8d6101da) (w 0xefc1e184e509d6 0x135402c84d89b1f 0x36a629585749b4f 0x135a6cdcd9b11a5))) (q (q (w 0x13846d34dab87fe 0x369c2728d989b5b 0x359e6b38dad116e 0x22826ccc39b1b3d) (w 0x13726b3c18d1ace 0x139426d4d9f8286 0x36b620185ad00ae 0x22dc55089751871)) (q (w 0x30e629c83c10c86 0x10646d7c9411889 0x369633b8da49b63 0x15d26d9cc39117e) (w 0x14c44198db583b6 0x2a2c25a8aa10a1e 0x1d9452888bf13d2 0x1914321888b116e)))))) (q (q (q (q (q (w 0xefc1e183c11b66 0x164c6b388bb1142 0x13c46c7881494a3 0x222c45b8765117e) (w 0x1d961e086450c86 0x1d926c7c30b1a99 0x12e23b2c8bb0b26 0x36ce1df83c301da)) (q (w 0xf042098b0d1855 0x359c3b24db7877e 0x234a3b2ca511142 0x2e6a528c6771b32) (w 0x365a5cdc3c50782 0x35843af898d1b66 0x13c440a84eb116e 0x125c0084d97917e))) (q (q (w 0x15d42bd850b08c6 0x36e60f281789b33 0x21cc1b1807912e1 0x35ec40a88330226) (w 0x24fc4f98d611ad6 0x22fc2578cd50ea2 0x1bc0af4d619b2e 0x72c0f08d469ad7)) (q (w 0x143c6b08d729a8f 0x35b42bd4d61917e 0x1d8c35f873b1a8e 0xf0408e8c450ece) (w 0x366a6a3c3bf0786 0x77c2ba8d990a62 0x20cc4668d47102a 0x365c45f8a511ac2)))) (q (q (q (w 0x359c3b288bb118e 0x29220c6c8a1031a 0xf0452047658456 0x35645204a498786) (w 0x22ec0c683c30782 0x15ca0c6c8a11ace 0x63446b4a51892e 0x142e28589fc831b)) (q (w 0x27f6287852919a9 0x56a66ac1db1065 0x351e1df83c31652 0x15ea6b0c0111ae1) (w 0x3dc06f4d6783ca 0x446b74d6d825a 0x12444668d609adf 0x35c62a588329ac3))) (q (q (w 0x36aa6b7c8cd1add 0x15144194d73826e 0x358e6b184b89af7 0x365e3e9878b1855) (w 0x359c33b8d5d11a5 0x366629586451116 0x366440a8531099d 0x2b061c48ac0899f)) (q (w 0x20cc29581db0ae5 0x133e45088d7099e 0x186a6ccc11d1b1d 0x35ba6cdc2f50916) (w 0x15e26b7cd7b1ae2 0x133e2678d6f19aa 0x133a6b7c5230a19 0x133e46b88a11b4a))))) (q (q (q (q (w 0x35ba6b8c5c311a5 0x36da6bdcd7b031a 0x35ec6b088d30c82 0x3586267847511ae) (w 0x17dc1e283c119c1 0x364c4504ce1918e 0x358424b88d311ae 0x294c39044cf899e)) (q (w 0x1c9c6ab8a109ac3 0xf041e18c450ece 0x13ac45b84e51176 0x6741be84f1102a) (w 0x12e44fe80e119aa 0x1d7c4c6818d077e 0x22ec1e083c3188a 0x13c440a88a109ca))) (q (q (w 0x235c26784eb116e 0x133e178861a831b 0xc7a4fec387063d 0x19d2508c1f713ae) (w 0x4cc26c4cd592fa 0x146432188b69aaf 0x2284322888b153e 0x33a0c6c18d117e)) (q (w 0x572450c49b0122 0x21443794a9f964e 0x2240cc46f39196 0x232e110827690a3) (w 0x9ea593c40709a9 0x63446b4d7b8486 0x364e1c9834e831b 0x235a6d2c24104f5)))) (q (q (q (w 0x7940b94dab8c82 0x36ee23a85769b6f 0x235a6dec31b0e31 0xd6c46b4c399872) (w 0x16c2034dbf831a 0x370e09c834a9b83 0x119c5c1816b080d 0x13a409c84d909b6)) (q (w 0x22ec6df88d7031a 0x63409c834d1872 0x30e661c88bb1b7e 0x36fe1df83c30971) (w 0x35e46158d7110e5 0x3846db4c2b9186 0x13c40c6835b1b7e 0x7946b481789ae3))) (q (q (w 0xef407f83bf0782 0x27a46b881350256 0x13c4615878f158a 0x6341ad8c39117e) (w 0x22dc322888b1b56 0x365c5d54c2b8c86 0x197433b88d3070e 0x13c4322888b1856)) (q (w 0x36ac461818d06b6 0x30ae46b8c39117e 0x342261cc2410699 0x14c42b94d6980a2) (w 0x365e0e581769ae3 0xed26d5c1e502dd 0x2744d54dbf870e 0x3fc3a549ab8806))))))) (q (q (q (q (q (q (w 0x2440cd4dc581ea 0x34c5314dc78a56 0xcdc66c833b072a 0x287c2ad8a469b93) (w 0x182a2adc39b145a 0x95c20c4dcb85a2 0x108212bcbef07de 0x27126e6c43f09fe)) (q (w 0x25426e7c39f0742 0xb1411a4dd18a32 0x33126e9c5990b3a 0x74c3f54dd58a32) (w 0x37660e8880a9baf 0x376e07380ef0d19 0x1dfa6eec51914d1 0x20940058011002a))) (q (q (w 0x36e06c80da9bbf 0x251408e895f0671 0xdd414a4de1927e 0x843468dcc9bc7) (w 0xc7c33283210cc6 0xd401582749bcb 0x1ede3db83209bcf 0x2b41fe846f09b9)) (q (w 0x37a62798172815b 0x1f410782ff04f1 0x4e427384d69bd7 0x37be2da87ca9bdb) (w 0x37c6143828d0721 0x27f26f9c5390ce5 0xeca0f7c1eb03de 0x12943ae49fd8e3a)))) (q (q (q (w 0x2fbc4c384cc8ebb 0x30140ad4df587de 0x1b41778c96980b 0x32be657875e992f) (w 0x162a6fbc64510d5 0x51c4e34df987a2 0x7c40f58df8938f 0x7c6036816083d7)) (q (w 0x19c24d5c0771355 0x28ca6fdc39b14b6 0x14e43374dfd8a62 0x38062f386629bff) (w 0x159a701c51912c1 0x11a45a34e058912 0x1e40b74e078b52 0x7bc4254e09826a))) (q (q (w 0x13c432e41ef9bee 0x37de29c855e9097 0x15ea342c0e10d09 0x36040f74e0b88c6) (w 0x217c321885703d6 0x4cc55f41eb8c82 0x7ae0f5886a83df 0xd3242bc49d1745)) (q (w 0x15e242fc24106ae 0x1122435c1e9093a 0x11260d184bf0c8e 0x1c5a40acc2b1029) (w 0xf142bf4717878a 0x30ae6d988148aff 0x26aa61ecc3d1029 0x79c6e349ab8286))))) (q (q (q (q (w 0x371e2e58dcc9b67 0x311a6e6c3571c11 0x346854c478a3a 0x62e215818a9a17) (w 0x325a6a3cd471029 0xbb465c4c97839a 0x117629f845c9973 0x117268dc5391a35)) (q (w 0x145c210445d88f2 0x15f453e4e098a22 0x297e0398a5e9c1b 0x298a707cdbd0971) (w 0xafc1b780d31896 0xcec12d8323063e 0x1c54372869914f6 0x298e0f5822b0616))) (q (q (w 0x298c12d829b063d 0x8ac18586e50d32 0xb244de825a94c7 0x26f65f5822b189a) (w 0x8c62580d30d15 0x2514191858b0676 0x1b7436d89d7126a 0x15f4196818d0616)) (q (w 0x31360f5822b03fe 0xc2c34c899b14c5 0x162a4cdc32d031a 0x266e4cd8791081a) (w 0x16743768c4d04ba 0xc2c4de857d0456 0x7ac5f585cd03fe 0x2fac2e6899a937b)))) (q (q (q (w 0x15f4115859d04ba 0x1bac5c587169337 0x19bc15182c906de 0x1f9462186610ce6) (w 0x2a2c4a587190dfa 0x47c06a892f0ebe 0x1294196818d0626 0xdbc37540d583d6)) (q (w 0x19cc33782a30592 0x252c3f28c430cc2 0x484265875f1516 0x1a9c354867f07e2) (w 0x1aa60f5832d031a 0x19cc151836f1919 0x252c3f28c430cc2 0x31360f5875f1516))) (q (q (w 0x314c33082a30dd5 0x1c643de87df0f9a 0x7ac198836f0742 0x1c6418c80f0991b) (w 0x15fc64686730fbe 0x1a3462684c707de 0x48408e86870d16 0x7ac354832d031a)) (q (w 0x1bc40bd85048633 0x1a243cf85e70bfa 0x19bc151836f0742 0x1b0c62186610ce6) (w 0x292c626894b0fca 0xc64497875f1516 0x1294196818d01aa 0x7ac1e683d307a2)))))) (q (q (q (q (q (w 0x1a342bf87bc81ab 0xfc41f7811f0662 0x258c26384c90ce6 0x7ac196818d127e) (w 0x199406a84b682f7 0xf4c0bd87cd0ea2 0x181206ac4a507a2 0x1bbc3d6857f0bae)) (q (w 0xdbc1d082a30c7e 0x19941f583ef0662 0x19cc3378c530cc2 0x258c3eb84c70992) (w 0x12d43a889e9127e 0x3560f584a501aa 0x12d20bdc2050645 0xc6625283d1168a))) (q (q (w 0xcc6116806104b9 0x2fba282c9dd064d 0x95c2c546a98ea6 0x1d5c4f9873b0f1a) (w 0x15f42528ad70ea2 0x277623a841a8ea7 0x2d1625681170995 0xb7c0874c4387de)) (q (w 0x1e34130841b0b12 0x162a087cb2d0e76 0x15d2626c3231b02 0x255c4974c8d89ee) (w 0x9da709c15b1c23 0x1bcc37b4e158b82 0x166a379c1eb05ee 0x175c54e46f794f2)))) (q (q (q (w 0xfbc2cc4a79890e 0x319a70cc57d1c2f 0xfc11a4c679212 0x387608b84c89c37) (w 0x387e03c823f04f5 0x161a710c3ef0995 0x388e31c83cf0bb2 0x263428e8afb0969)) (q (w 0x8c63e4e259296 0x263425b84b50cca 0x3c263ec1eb1296 0x3c60f5867f0d4e) (w 0x5ca683c1051a0d 0x23da713c12d01ee 0x4a43c14e298a72 0xe1c2ad4e2b825e))) (q (q (w 0x5400b455b8616 0x38b640280110016 0x3c2705ce0b0ae9 0x38be08e811f0242) (w 0x38c624b852b0aed 0x38ce15e82c50c35 0x199271ac97d1465 0x7346724e378712)) (q (w 0xc2c65b83b299cb 0xad46f14cb78736 0x26ec0cd819d05b2 0x11409242b58386) (w 0x135a092c339066e 0x19ba16cc04d00a2 0x14fc4e24de38a7a 0xeca71cc1eb0a7a))))) (q (q (q (q (w 0x24ea71dc7d90e4e 0x124c005493b861a 0x10dc2b04e3d8932 0x7ac5a44e3f8aca) (w 0x2e2e0f58b8a9693 0x2c023dfc1eb0f7d 0x7ac42a4b0183d6 0x19fe0f5867e90ab)) (q (w 0x1a0a001c1eb0005 0x7ac462468383d6 0x1a360f5868c918b 0x1a2a343c1eb0d0d) (w 0x7ac376468b83d6 0x1bbe0f586ee8ddb 0x1a22375c1eb0dd5 0x7ac142468983d6))) (q (q (w 0x219e0f58866850b 0x13ea601c1eb1805 0x7ac4e244fb83d6 0xdc60f58370938b) (w 0x2e5263fc1eb18fd 0x7ac66e4b9583d6 0x34c60f58d3099bb 0x373a6e4c1eb1b91)) (q (w 0x7ac3db4dcf83d6 0x37960f58de48f6f 0x18da0f5c1eb1bb5 0x11dc4e24ddb88ea) (w 0x20a427188f69c83 0x1384277881a9c87 0x17044824e439c86 0x13a440c4e458b76)))) (q (q (q (w 0x18044894e4791b6 0x3fc46c4e498bfa 0x1b5c11b4e4b81ea 0x1a2c3764e4d8d16) (w 0x39461f9859c9c9f 0xfc430286870f51 0x1ea64908a4108b2 0x2a92723ce431c8d)) (q (w 0x16d42d44e5381da 0x7fc43c4e558482 0x18343184e5791da 0xacc15386309cb3) (w 0x82434586d08567 0x397604081769cb7 0x8d637586d50469 0x29fa72fc4870c35))) (q (q (w 0x14446604e618a72 0x1e40bb45118a66 0x398e51c87c311b2 0x5400580110f05) (w 0x1a342104e6591fe 0x39a609f84d89ccf 0x6860d081a50345 0xf443ab878d1c19)) (q (w 0xb413b41a595a2 0xadc0d14e6b84fa 0x2e242c34e6d8572 0x39be1a98bdc9713) (w 0xb6609b82d902e1 0x1db6374876d0a3d 0xc7c19080211cb5 0x39c610d85909cb7)))))))) (q (q (q (q (q (q (q (w 0x16b2091c6830245 0x3c2739c2430806 0x14cc5834e7581a6 0xd641a54e778a6e) (w 0x39ee1e68e669cf3 0x2eb2667c1ff199d 0x47419c4bad8442 0x18ec53e4e7d8616)) (q (w 0x39fe09c885e94fb 0x982740c5911211 0x16c2d34e8383fe 0x16ba02dc5d30b52) (w 0x3a162e982491706 0xd326cfc4031b3d 0x14e406a4e878272 0x5dc06c817881ab))) (q (q (w 0x3a2e1158a7a9d13 0x2552746c5f71cbd 0x17dc4c84e8f92c6 0x3a4e0a288429d23) (w 0x167a74ac0ed02b9 0x177c4e24c8f991e 0x3a6631d8e169d2f 0xc7c1cf82a31379)) (q (w 0x25144eb830b1d16 0x24d42c486db13e6 0x26f62be81ff0dba 0x34a61a48d290695) (w 0x3a6e4588e93068d 0x96a74ec3d10ea5 0xfbc20949bd937a 0xd3c1f48b369d3f)))) (q (q (q (w 0x3a862eb8618966f 0x5ba751c0ff0e35 0x47c2644ea581fe 0x2e6602b8b989d4f) (w 0x29ec1c38cf50e19 0x242432289191136 0x19dc24e862c9d53 0x174c68c8eab91fe)) (q (w 0x4e40bb4ead8ba2 0x16402a8a809d5f 0xc24756891c9d63 0x3ab61478289060e) (w 0x17441e583d11d01 0x14e40e88cbc9d03 0x14e46ac84cc9d67 0x3fc07a83c89d6b))) (q (q (w 0x37a75bc1e302e2 0x14a42bb4b7596ea 0x3ab42db891c9d73 0x3ab614782890612) (w 0x3aee75685bb1239 0x174c75d8d191239 0x174c45e4ebb91fe 0x3af62728b46917b)) (q (w 0x3af45dc86411d51 0x16c2d3822104ce 0xe6c48e85bb0b52 0x3aec756842d0ba6) (w 0x16c74988b080b7 0x22c445e82731872 0x2d1a749cead00b6 0x16bc1398e931d0a))))) (q (q (q (q (w 0x16c4588241117a 0x16e756842d0ba6 0x1e520dbc1b70339 0x1904484442d93f2) (w 0xdfc1c286ee9d0b 0x67c018819c9d27 0x6bc578871b0a1e 0xea409d8141034e)) (q (w 0xd341c8889b11ca 0xd6432286430692 0x69e149828f0512 0x24f438dc9990765) (w 0xb7c322889b070e 0x3aa632188e49333 0x69c458839b1332 0x7ac6e341a7923a))) (q (q (w 0x198c33282330c02 0x29ec33889a90642 0x25144b189d71296 0xc2c1d9871d0e3e) (w 0xea24ccc3870736 0xa3c1a4834d0262 0x226a756c3630526 0xb7c46686451332)) (q (w 0x3ab4458805b1222 0x69c412864311ca 0xd641a441a7923a 0x3ab61c9839b1162) (w 0x26f611581ff1379 0x26f475dc6451135 0x244416f89091d7f 0x3b06320888300b6)))) (q (q (q (w 0x3b0e186830f1601 0x2394762caeb11fd 0x18b4321849d1d8f 0xd54412889b0ca2) (w 0xc1c2e885d306b6 0x22c414782890612 0x2bc44124ec99d82 0x23941d485190262)) (q (w 0x23fc694834d1136 0x197433b86450c86 0xc2402d82931d92 0x3b04458828f0512) (w 0x347c4794d29834e 0x244427784e911ca 0x2bc444d4ec180b6 0x190447280270a32))) (q (q (w 0x279a764c8f309c2 0x14e445883490726 0x195c16f8ec91d66 0x3b0441281d11106) (w 0x174c75581a71a52 0x69c18483070ba2 0x2c9a0d3c28f0512 0xe244e249e79b4e)) (q (w 0x3832694c381164f 0x69c48e4eab87a2 0x2e361f78b8c834f 0x3632759c1d10771) (w 0xcda764c0f50252 0x1c544f986958d2a 0x131c3858eaa9d97 0x239432284a51136)))))) (q (q (q (q (q (w 0x1c2e47983ef0c86 0xf541e786011a61 0x131c2c58e190956 0x1b6c3b1893513e6) (w 0x7fc130810f0dba 0xd54412889b00e6 0x23342e485d306b6 0x15f4313888305be)) (q (w 0xc241f785bd1212 0x24440d3828f0512 0x28643a9410f80b6 0x239442183d103c2) (w 0x130438586430a62 0x18a431383071106 0xa2418485bd1212 0x16c48881a7051e))) (q (q (w 0x1d941a688b08c53 0x1c2e02d891107de 0x4c441281d116a5 0x13343b386bf1086) (w 0x22c429c870b0226 0x16c48883ef0eca 0x43c441862911fe 0x23fc29c87651162)) (q (w 0x16c48883ef0c52 0xe1c1dd410f9106 0x7fc1308b2d0e46 0x209444d81d100e6) (w 0x18a616f835b06aa 0x1cc44d80ed11a1 0x24241e881d1004e 0x1c2c74388248e17)))) (q (q (q (w 0x18a432188e50a32 0xc242de89091106 0x23cc0d3828f0512 0x3afc4584629821e) (w 0x16c48882df0c52 0xc242de89091106 0x18a60d3828f0512 0x22c41ad8139068d)) (q (w 0x226c2a489bd0752 0xb7c149864510d6 0xc1c441805b1222 0x23fc27285bd1212) (w 0xa2418486270c52 0x43c47981a7051e 0x24d47558ea8821f 0xb7c0ff82610dba))) (q (q (w 0x16f4484805b1222 0x220c087882500e6 0x69c14782890612 0xb7c748410f9d76) (w 0x170c48c85c11212 0x16c48881a7021e 0xe4c1cd8e9a8c53 0x43c13986290ecb)) (q (w 0x129456b4629834e 0x27cc3d78ea090d7 0x24242be82df1c2e 0x170c48c85f70b82) (w 0x16c48881a7021e 0x69e0a284dc821f 0x43e087862911e5 0x18a626d8cf902e1))))) (q (q (q (q (w 0x2482087c10f1239 0x39c09149bd8a62 0x33b61c98cec9433 0x9a60278269049d) (w 0x2e3649f89f31719 0x26e267cc6451239 0x8845144e9b85be 0x33e444d830b021e)) (q (w 0x72c3278b989453 0xcb41288a291d36 0x99c48e805b051e 0x193c48e4a29821e) (w 0x5e47448ea29d37 0xa3c02d82691d36 0x99c51488b1047e 0xea274dc1cb021e))) (q (q (w 0x5dc5ad84d90356 0x9a4149813909d2 0x43c133828f00b6 0x9a648e8a291162) (w 0xe4c1db8ccd17dd 0x88448882df16b6 0x16c13488f31d36 0x43c1c386411212)) (q (w 0x226c48e8a291162 0x28a44588bd119f2 0xa4e18e83ba84d3 0x12941f78e8114e5) (w 0x23fc47288f30a32 0x197427884ef09d2 0x247402d891104d2 0x43c131826704d6)))) (q (q (q (w 0x3a042168bee84d3 0x9ac110805b1222 0x1904484810f04c6 0x190c47280ed070e) (w 0x209467c889b123a 0x1394763426384d2 0x197413188f30c86 0x43c133826b123a)) (q (w 0x33e444d8269104a 0x9ae320891c84c7 0x23fc33b8b931231 0x242432188e515d6) (w 0x9a4412826304d6 0x244416f8cf91136 0x2474087822100b6 0x3aac5888a9084c7))) (q (q (w 0x244416f85bd1212 0x2474087822100b6 0xa3c14483091106 0x3a044d2426984c6) (w 0x127447f81d10a32 0x17442e9862d08ea 0xc5c10e8309060e 0x43c147824f000a)) (q (w 0x9a4144826300b6 0x19dc762426b81da 0x98c184891d04d6 0x210a135c28f0512) (w 0x19dc47f8ec11a1e 0xc241ad824f060e 0xa3c131824d0512 0xc7648e805b021e))))))) (q (q (q (q (q (q (w 0x242428c8e810ea5 0x13a432088ff11e6 0xc74316865d093a 0x9a4135882506b6) (w 0x17442e98317043a 0xc2418388831222 0x93412780050512 0x16c087828f04c6)) (q (w 0x3aa448e8ebb123a 0x1b84484405b923a 0x191444d82210c82 0x18bc48c83591106) (w 0x43e2e885d300b6 0x383460d840b0c35 0x1b9449a89f30f76 0x17dc17886dd0db6))) (q (q (w 0x174c02d862f1232 0x24641788c150ba2 0x17442e9805b0c5e 0x2094322889b03fe) (w 0x24441ac888306b6 0x3a142e9810f0b52 0x1a643ec8662821f 0x220c1b18825127a)) (q (w 0x23941c385d70f92 0x1904321889b1212 0x246408788b10c8a 0x17442e9805b0c5e) (w 0x129468d8910821f 0x23fc47288f31a32 0x246427884ef09d2 0x17442e9805b0c5e)))) (q (q (q (w 0x239210ec10f0cba 0x1914321889b15d6 0x9361cd821d104a 0x39f41e889f90e19) (w 0x226c484838701da 0x239447986450c82 0x93447f84eb09ca 0x43c32e821d104a)) (q (w 0xf44680421d8736 0x12946a1424d8a32 0x209447980ed07a2 0x93447f84f109ca) (w 0x220c45e89110afa 0x226c32e83870f92 0x175c32188e50c8a 0x18bc48c86411212))) (q (q (w 0x22c42e885d300b6 0x19d2087c10f043a 0xe6c6ac895f0fba 0x23ca10ec539023a) (w 0x14e407081cb1a2a 0x14642af8ae30ace 0x146433287d70efa 0x11d4321864f11ca)) (q (w 0x43c2ab867d0c62 0x210c2e885d300b6 0x936322889b070e 0x226c131c22b0ab5) (w 0xd8c1b088b11106 0x3464488824d06b6 0x34c72d424d8ba6 0xc2c74583210672))))) (q (q (q (q (w 0x2a545608bab0466 0x1f9c34c8715070e 0xe6c4aa87df1296 0x22c41108a9484d3) (w 0x9ae2e988bd0b52 0x2dfc4aa82211d59 0x1f6438a826b1222 0xe1c5d587cd12c6)) (q (w 0x19dc48c86451136 0xa26087824d11fe 0x246414487c91105 0x226c1c3810f0cee) (w 0x3a1412688ff0c8a 0x374c34586d6849b 0x257c2cb8a468513 0x87429c8d591d6a))) (q (q (w 0x2dfa10ec11d0736 0xc9c48881f71196 0x1f6438a869904d6 0x175c3e486631106) (w 0x3b447f86771232 0x2424472838715d6 0x191432086431136 0x934412810f00b6)) (q (w 0x9ae2898b8a849b 0x43e08786510499 0x33ba126c1f7064d 0x166a147c5d7090e) (w 0x24d43cb8d4504aa 0x27cc3c58cc2860f 0x15f43e687d30faa 0x298c16788b08613)))) (q (q (q (w 0x3b407789f3104a 0x6943c8878711e6 0x220c70681ff0ea6 0x172448c85c307a2) (w 0x24442be810f119a 0x209468488f2834b 0x30841f483ef1162 0x1c456284171916)) (q (w 0x38340ff88050f1e 0xf444418475093a 0x174c48c85c30c66 0xb3e087805b0ba2) (w 0x1e1a18ec3ef1835 0x18e470b44179d1e 0x1f8452587971242 0x37da216c5391bfe))) (q (q (w 0xeac4aa45c9890e 0x1ebc3f18bab0c32 0x1e544f987991296 0x27e2370c5f70bae) (w 0xf4454b475381da 0x190c3b288e512aa 0x38645f088f30442 0x24642eb85f70dc2)) (q (w 0x1704484857d0b86 0x1d9608785bb1222 0x104a3e4c9c11c2d 0x220a402c587161a) (w 0x18f449047658eca 0x24d47558eba9087 0x23941e884130e6e 0x1d9447983ef0c86)))))) (q (q (q (q (q (w 0x16f448485b71222 0x174c3198475021e 0x16e02d85d11232 0x191427481a51135) (w 0x16dc28c870b104a 0x190c47287650982 0x24642de890900b6 0xb3c44d41a5821e)) (q (w 0x69447f84e50c8a 0x244402d864311ca 0x24642de89090b6e 0x16e087864d021e) (w 0x6962ed85d91389 0x1f72167cc070775 0x4744d4895b12be 0x2b7c56b45d18736))) (q (q (w 0x28ca2ecc6610ba7 0x1ce4569464d949e 0x24246a98eba8e17 0x385a02dc76500b6) (w 0x1f8431c87658f2e 0xfbc2fb8a330c9a 0x16e320805a8fbb 0x982412c1ff063d)) (q (w 0x2eaa441c3bb1476 0x1c9c5fa489b9c76 0x74424383bb135e 0x25544d683b29163) (w 0x232e02a8406917b 0x16e087865500b5 0x3372087c3d10971 0x4540ad465581c6)))) (q (q (q (w 0x2396186831e919b 0x19ba479c311066d 0x27e247fc53b0c02 0x15ca484c0ed07a2) (w 0x34d2488c54909be 0x14a448849198bc6 0xf4428a8a569223 0x12ac29e84c692b7)) (q (w 0x1a243cf49af87de 0x293e3458c7e9453 0x295e0fd82e704c1 0x36fa247c74f091d) (w 0x4ec5b3474f8726 0x8041ec858a94c7 0x107421d856694e7 0xe5c3384a9788fe))) (q (q (w 0x2c4628e8660961b 0x2d9e22985fd0c35 0x1a1a5e8c0730839 0x2c9a645c6eb0452) (w 0xbc430e436f86de 0x333617883b29987 0x198266ec4ad0d0d 0x144c2424cf989fe)) (q (w 0x1a3268ac5610aca 0x198a68dc1170236 0x1645a34d358706 0x3a0661c84069bef) (w 0x1a1a6dfc1d11b7d 0x101c26e4e8587e2 0x3a8e28b85669d37 0x104a754c2070b19))))) (q (q (q (q (w 0x2472756c45308ae 0xe5c376405b80b6 0x3ad664e891d873a 0x3aee09883530695) (w 0x2aea75fc4a51c49 0xb1471c4abb8216 0x1c420d4ec18ce2 0x3a9603f8ea49d8b)) (q (w 0x166a763c1210d0d 0x31da766c2c30592 0x95418f4c778272 0x1c5434c83b314f6) (w 0xc3584ecf8e4e 0xf444c54003824a 0x74c6ce412595ae 0x262e02a81c08d63))) (q (q (w 0x5726cec0ef0d0d 0x1a32768c0610236 0xfe42654ed38242 0x12d276acd1b0d1a) (w 0x19ba62cc3d718b2 0x3b5e29f84c708b2 0x108276cc4a5021d 0x256c2104edb8a7a)) (q (w 0x178c3314edd8d1a 0x98415e82389dbf 0x1840ae4ee184ba 0x3b96024825c9dc7) (w 0x245a700c79f1c01 0xe6c3384ee78c2e 0x132c206815c9dd3 0x3bae252840d8972)))) (q (q (q (w 0x3bb621083f10d19 0xc52777c5cb19d1 0x3afc21043158d16 0x1082778c53d0a7e) (w 0x3bce1e08d1b07d6 0x3bd61c28203064d 0x198a76fc3891dbd 0xfac7334ef78702)) (q (w 0x9242d64e6787a6 0x319600d8c649df3 0x3bee00d802104c1 0x3b8277ec5cf0f79) (w 0x116430b4ee18da6 0xe141934eff88a2 0x3bc50c4f0183f2 0xa741304a19902a))) (q (q (w 0x39d640a8e749e07 0x17fc33a4f05808e 0x1a3476e857e9e0f 0x3c2e04e805c9e13) (w 0x3c3628e8515160d 0x8e2472c38311c9 0xfac1f784210db2 0x26e163809a9e1f)) (q (w 0x399a163c4751d89 0x3b92733c3cd07e2 0xf412e4ec58082 0x3b1676284cb008a) (w 0xd22772c1db1919 0x4c46f44f1183ea 0xfc403284189e27 0x3c5e17787e89e2b)))))))))) (q (q (q (q (q (w 0xa52606c11f1819 0x16c579429580b6 0xe3602d838c95e7 0x2ac22d1c05b0b45) (w 0x16c0054ab180b6 0x4602d80108017 0x38f200ac05b0029 0x16c15a4e3d80b6)) (q (w 0xad621b841280b7 0x48a078c81501e1 0x132a091c81501a6 0x1e1278cc12107e2) (w 0x5041a34f1b8016 0x3c7e1cc86ec9e3b 0x1daa19ac3d10669 0x132a790c00b002a))) (q (q (w 0x25d47104f2387d2 0x3c6e0088f1a9e4b 0x1ed430c4f27802a 0x2c00a87469e53) (w 0x222407688129e57 0x202c076882e9e5b 0x374e6258dd29e5f 0xeca335c3870cd5)) (q (w 0x3cc618f8e5b0532 0x3cce1bf83850dd9 0x3cd640e80ed1125 0x227279bc57d0b15) (w 0x207a79cc82701da 0x3cf644a8f3b81da 0x3cfe0eb81e30fd5 0x20aa7a0c08102f1)))) (q (q (q (w 0x37a27a1c0130012 0x175c2c64f4583ae 0xfa46f788648b1b 0x272e09a89ca9e8f) (w 0x3d2607a80ff0f05 0x3d2e17d83010529 0x3d361d283a30529 0xc7a7a7c17f00b5)) (q (w 0x3caa7a8c3850406 0x447904f2b8022 0x346c22884209e43 0x3ac2b28c111c7e) (w 0x3d4e1e0853902a2 0x3940758f190d19 0x1e4097816e9eab 0x3d3e0948f4e9eaf))) (q (q (w 0x339a73dc3d31cf5 0x24b410c838d1e9a 0x4ec0a0878299cf 0x394075868c9eb3) (w 0x3d762ff86709eb7 0x10627afc0131e9d 0x280c72a4f61807a 0x152c7934f639bde)) (q (w 0x27ac0b74f658a8a 0xa8418f4f6781c2 0x19c430983b29ed3 0xe1c3318ac3123a) (w 0x3d3457a82949ed7 0x3db661b83b295eb 0x3c327b7c5ff0c31 0x39c0778f718d0e))))) (q (q (q (q (w 0x393a7b9c4b9096a 0x131a7bac0e701de 0x87c13b4ef39de6 0x2d9446c4f779cd6) (w 0x5bc2788f7980fe 0x7946e6813102e6 0x211c322882e9b9b 0x5ca6e6cdcd1ef7)) (q (w 0x21b27bec13103be 0x224a7bfc84d0c8a 0x37347c0c9030c8a 0x50409d88d89b9b) (w 0x3e167a6834a9f07 0xb541c6832b041a 0xb5667386451f06 0x1f4c44a899d15ad))) (q (q (w 0xdf415486651c2a 0x24c0cd81990a1e 0xd247a681af1262 0x6be0a0813b0f0a) (w 0x24c6710898717dd 0x225c3208e15912a 0x6bc11082411f0f 0x76c7bf84a50226)) (q (w 0x3bc439b41af913e 0x54c68d8e7b0832 0x12941f78f870236 0x222c44f853f0a7a) (w 0x88444b80eb01ca 0x20440d78c39069a 0x76c16a85391b9a 0x37360708f7f0a62)))) (q (q (q (w 0x381e2dd8e070b59 0x10627c3ca030b51 0x37347bd4f898e6e 0x38826e6c5391f02) (w 0x21944b98987930e 0x2e0c2d64f8b912e 0x13047c585bb1c0e 0x15f46598e209f17)) (q (w 0x13c40b94cb38bae 0x76c16a4f8d83ca 0xd2c1c681b685ab 0x15143e0852b17ba) (w 0x339c16a8f830a96 0x6de7bf8f7b03b6 0x1ddc069838118f9 0x329c67f8aaf0c06))) (q (q (w 0xfe428c84a51baa 0x37a441442d5875a 0x245416a81cb03a2 0x240c6738f831872) (w 0x130425781b7108e 0x235c6e680e11efe 0x6bc7bd42d58c8a 0x3e3e1c98e7898fb)) (q (w 0x3d1c1f58edd1129 0x292c49784c70236 0x1f7c3f0898d1d7e 0x3940758f8f0ce6) (w 0x129463e8f8d1022 0x227c4458dcd01c2 0xc7d85aa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,51509329287318229683920247373133037572),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(19,8412530502476195242009),(41,113260906021007),(45,4503239674595355770090327448404116),(77,1216014784571498502),(85,68009715161149554038136982),(86,69823398966405338145874054),(106,436899747228983351),(107,155037179535383),(109,8191075032088595030158),(120,1918569481602930360324),(126,7859128219301800099880),(135,1531279404348096532),(145,1992356458997481521156),(146,13135613059886018633764),(181,1121523314164293729),(189,11363649242107861958661),(195,122060556427411),(197,557135889458790364289495687303),(198,1491011),(208,8228238752157246062732),(210,2292182188181463838263381710028846),(211,999917328065290399),(212,8228238736213790589068),(215,306284706184874337147494982190724209614900),(216,508960089374687264),(219,614086268352128016615111557172),(245,15089819494550180372486),(246,3579082725450534092808),(247,7969961814928152273044),(248,10330361346455935025169),(259,10773132750418941878276),(260,10773348923201055662084),(261,10773348927599370608644),(268,101167217877125),(270,463924093772029977),(271,1026919682631049348),(282,262460819745340580137078677510),(283,10847144907794660253702),(284,10847144912193109417990),(293,8560329690579020873862),(294,1387199398966370324),(295,1035923583082487942),(296,1035927981531652230),(299,886464203846024866999950450725),(305,463924091624529961),(308,508963387171332149),(309,274853822140296724579724247084),(322,1769972931565568044),(324,59485042142221567771490256506192969732),(327,508963389520486492),(329,11806154924345126027285),(330,102266259734690),(338,130870204740245898366582796),(342,9445818464106941382829),(345,8892402627796626940069),(346,1477231810236170308),(355,1477295581440581649),(359,2213825479221123907592),(362,3732416507836414621675186261753877),(364,67103352950413652806238343),(369,508966137829384233),(387,8539926918379562255679575762018345),(388,115154353777909426801123369),(394,163425616602537183589726994436),(396,3726656681889508229128),(398,1612350795918647383),(408,10920936384940078211079),(410,195720251220053),(415,215426352397781691466688806934),(430,101715093651496),(439,262470492037476332793527509038),(440,262462330902642123870004674578),(441,15384863813639971684378),(443,103915929829531),(445,104466222637215),(454,103915996954786),(470,53332153114694),(478,80273342496835),(483,887298196832829572),(484,896305396087570564),(493,11953940565911115702276),(498,125358017388676),(499,125358554259588),(509,12027736550504854511622),(514,1400652473018236948),(515,126457663250566),(516,126458200121478),(518,6937425968303602832920809016836116),(523,196270409703486),(528,15053020595190753755202),(530,923326993851793540),(532,932334193106534532),(534,60480052535383),(535,986377388634980484),(536,119860593524899),(540,51681207746592),(546,9445818464106941358256),(548,8117540287062320873620),(558,227056735150159),(559,128452427041132916653998094),(578,123314603042287727034376258),(582,13577312604388260708369),(583,2271892347914856037619194541916176),(605,32644649999299481734447124),(615,1657386792661942313),(637,7748142940296344128765738736795692),(642,1535760461839237140),(645,9445746396066468855963),(648,29319808824936074953621524),(680,1008928926440472731),(685,53330005368870),(703,224307217989731),(710,1603343596529418276),(721,8301953676907440758934),(740,1585329197751697495),(744,51682885427225),(745,1715926989540073554),(748,486444291267928146),(755,13429734148748914294828),(760,131957302001836),(761,130307430383788),(770,13503521126143398363182),(773,131957436039342),(774,131407076245678),(788,569517707998561897618575900820),(799,235302065684530),(806,4169428083102863474758),(810,28317776302989068642130713966038496449290116964356),(820,1711423389912637500),(821,208914457788469),(831,1751936540138848260),(832,27808430166941764950327304),(833,1769950938648330244),(834,990910679572062229),(835,1787965337157812228),(836,1751958533056086060),(837,1823994134176776196),(838,1842008532686258180),(839,3984951634066867372092),(840,2213825479221123923988),(841,117661570228391),(842,108210298300744259745538086),(843,1860016886029533206),(844,3547445),(845,2287666511357753475104),(849,3481873),(850,3547409),(852,1535784104560877606),(853,3350805),(854,2629943),(855,72845418376549429549342860),(856,1441205211233591313),(857,10293760624173689438274),(860,3449113),(862,3514649),(863,3547417),(864,3219739),(865,3318043),(866,3350811),(869,3318049),(870,3350817),(871,3252517),(874,3252519),(876,3350823),(879,8117414157133750108307),(880,197369921331301),(882,3547433),(883,15237289861050295271450),(884,14352044320389790793794),(885,1783483730447679532),(886,1819512527466643500),(887,1842030525603495980),(888,14942340130748496445506),(889,18610368442077862137924355328336510980),(891,108210298332287599078989862),(893,77380439978843247752970392),(894,15385007946422381330458),(896,2531609),(897,7674638263316085088398),(900,14056905428455328612372),(901,1661872247662780441),(903,3449143),(906,3547447),(907,218259904036963),(908,229254751731762),(909,169878707732528),(915,3547457),(916,3318085),(918,11990861078954968186946),(919,80273342496875),(924,3023177),(925,3481929),(926,117658348167263),(928,237501088940082),(929,12950091770787864870978),(930,1121500773102117017),(931,756685010740740136),(932,1026900988382969956),(933,954843394345042004),(934,1080944183911415920),(935,175934678671392),(937,15384967400829514850329),(938,1265544484197122068),(940,34155881029267216381804564),(942,3800484190580992409622),(944,1603340847750209572),(946,1896075923175522391),(948,963850593599782998),(949,819735405523927094),(950,262472305979671137239970709570),(952,131407076188334),(953,1035908187637710950),(957,34156213124709237045723168),(958,3514721),(959,684627416702812184),(961,1008886589873487968),(962,810728206269186100),(964,15385071001765033975876),(965,3449189),(966,3481957),(969,31133566489239492101455880),(971,3449191),(972,3481959),(980,465524889391372461626040760841045643771908),(981,15385039458423552778281),(986,3481969),(987,51177427936563469212387987540404125700),(990,227055728476210),(991,51177427936563469212387987541813526534),(992,136354073264332),(993,1116993323170717828),(994,107605761626495690752827428),(995,9445746396616224669791),(996,1661888742552256599),(997,1044962120432017577),(999,414377900465684500),(1000,1950092727203282966),(1005,3137845),(1006,62129319952471),(1014,77380144857964065217847501),(1019,4706083584322330999130647692378244),(1026,3984951637365066612804),(1034,548888),(1035,202317723639825),(1042,11363649245956354228265),(1045,86871217586308),(1050,118207768879236),(1057,1540287703718486067),(1061,9445854489604955504793),(1064,6936696432327499325573),(1066,59152694578462176571797440854736879652),(1067,633898146196754211053176610961),(1071,1040432130579177622),(1074,1035926876180766772),(1075,119998505593084561080893444),(1077,1531279404817899605),(1082,1080990366486618164),(1089,2213825484169664528392),(1094,6752265019837868179496),(1101,508962287391309872),(1104,8892253978219376681096),(1105,423386199433396246),(1112,4169428084750318698521),(1116,6752319063033396625460),(1118,508963386902937648),(1120,25637543998),(1122,262468981064678267941168398340),(1124,1477242806694608904),(1125,126457663250575),(1126,10330424396850718212115),(1127,27808430103891370167156756),(1128,27808430103891370167140360),(1130,3579082725450399875080),(1132,136349240836228),(1138,169328750534692),(1145,1396149973305188390),(1151,210013633912911),(1156,15385039467769401614361),(1160,8302003224201131196575),(1164,148380726297219542958095070402592029057028),(1166,222108462866476),(1168,1540287703718486098),(1169,12618036870511105556559),(1170,1333091880732508185),(1171,2892073),(1172,2892057),(1173,29319919527889374464344072),(1174,846777897163497605),(1175,1540282755446382614),(1176,3800484190580791099414),(1177,508962289404780580),(1178,3416421),(1179,1607847196761096240),(1180,28412966809682178847457288),(1181,11363577188362718978073),(1182,11363577188362450542617),(1183,3383639),(1184,2810185),(1185,3800452665382459850760),(1186,3383607),(1187,18740379517029239962648584),(1188,25691961310803128658108438),(1189,3416445),(1190,14020966698481579565088),(1191,486442092378947664),(1192,486442092378947616),(1193,454916894987231264),(1194,210014305050686),(1195,2810137),(1196,20871626814),(1197,186923755462741),(1198,1013432525396541492),(1199,1540282755446104086),(1200,1531274456680013844),(1201,3383679),(1202,3137917),(1203,6936791011218947203212),(1204,84122774044758),(1205,9445854489604351402137),(1206,3121521),(1207,508967238280904784),(1208,68010047175512486482985096),(1209,1612349146651205702),(1210,2810197),(1211,3121473),(1212,1544788004811014224),(1213,3137889),(1214,1724931989905735712),(1215,1544781406935744532),(1216,27716730942),(1217,21542715454),(1218,3121461),(1219,1616848896913981462),(1220,2548021),(1221,67102725513416617487417479),(1222,3416405),(1223,2892117),(1224,508967237810896944),(1225,3137895),(1226,2892097),(1227,1445708813008764960),(1228,3800412121440069263408),(1229,886454532439467932373360123940),(1230,3449173),(1231,25692699239112873404039188),(1232,1121520016703086742),(1233,23019241566),(1234,29319845709414273399390228),(1235,3579091732649117876256),(1236,25636356151),(1237,8523364128893101547655),(1238,3137857),(1239,188023401308247),(1240,60477300670496),(1241,1715931938080702534),(1242,7010478905023045746830),(1243,1445688469291827220),(1244,175925551824928),(1245,8191070525740457050254),(1246,1540353675020132434),(1247,1724940787072729168),(1248,3023207),(1249,8191327255110284394548),(1250,262470492037476332793191841836),(1251,968375087236718727),(1252,101167351906367),(1253,7010591510957722378375),(1254,7221379674953011468425913254453316),(1255,92369782513704),(1256,84122639433780),(1257,1720437186975481918),(1258,16644317337),(1259,3416373),(1260,101716168220726),(1261,29319919505397767626555414),(1262,180333933281288),(1263,25692699239113973116993556),(1264,1535786853340037188),(1265,30528992889958886600376340),(1266,495447640218402848),(1267,1035949974583173326),(1268,3514709),(1269,10805780576),(1270,1044936279962443912),(1271,8302007694811517321352),(1272,8302007728899599098006),(1273,3383655),(1274,2941285),(1275,508966138433749040),(1276,15384967400829514850324),(1277,508967237341282352),(1278,226503556562992),(1279,1612349146651058246),(1280,8191340745017036816526),(1281,131957435981998),(1282,101166009729078),(1283,1481701871268839432),(1284,1715904446934171668),(1285,1715930838434857028),(1286,20737392700),(1287,414364154623983636),(1288,1878091758349754418),(1289,270246217769025556),(1290,50581092057124),(1291,15237506057473788264470),(1292,25691666153874806527926278),(1293,59379936641084),(1294,3121463),(1295,414364154758316070),(1296,8191210140077684605070),(1297,62870636662092569238446216),(1298,1121498015665127448),(1299,25637412919),(1300,1643872141999194156),(1301,226503556562976),(1302,270246217567748128),(1303,118761685434463),(1304,50581696118816),(1305,210014305050718),(1306,2793769),(1307,2531625),(1308,7969822195093433688197),(1309,2629929),(1310,554661822473859659052858130574),(1311,20871741500),(1312,1540284404713799750),(1313,14966907031),(1314,2271904730338006202848682145497134),(1315,423372453524684838),(1316,188022998622275),(1317,3449175),(1318,3137879),(1319,262463237744567271133242507268),(1320,72846082666534655126773920),(1321,3449161),(1322,3579091732649654616072),(1323,1333121018059104264),(1324,3579091732649788833800),(1325,3137847),(1326,231452566929416),(1327,83572547723273),(1328,1032498819066746063026261762116),(1329,117110270582931),(1330,3449129),(1331,486442092378849357),(1332,27985150012),(1333,23690182716),(1334,436899746759016480),(1335,1387141674270367780),(1336,633898146676441616215547707565),(1337,13134536697925339521029),(1338,2793801),(1339,122060556427423),(1340,4169419077553211539488),(1341,1396149973036736550),(1342,13134536681430517702697),(1343,436900847075967008),(1344,67102098387169056237207694),(1345,107606942218116409841975316),(1346,1724931989905834064),(1347,968374535400382488),(1348,3121495),(1349,3514711),(1350,1400667318371532822),(1351,824242304827154456),(1352,10920927384338698674214),(1353,155035032051733),(1354,170427993727014),(1355,12987985061900783452168),(1356,1531278304836354068),(1357,1585329197751713824),(1358,3984933619668022165536),(1359,1535741218305245192),(1360,1540282755446382662),(1361,2287666510258040504352),(1362,2287666510258040471572),(1363,1585329197751697440),(1364,1585329197751697433),(1365,1477242806694625288),(1366,3726625153942800531476),(1367,436900847075950624),(1368,77380144857964065150599372),(1369,59377789141024),(1370,59377185062944),(1371,72845455256526777146785932),(1372,9445746394413442785361),(1373,1031445275444158597),(1374,26297162157928486757777430),(1375,7969822189595405762708),(1376,25502294061),(1377,208914793013293),(1378,3514697),(1379,2695465),(1380,8191349768708965974158),(1381,14095024016101942476860),(1382,986407080079646870),(1383,12987016787982039646225),(1384,1531279404817883156),(1385,1477224662940590105),(1386,1121523316177813670),(1387,1531279404817883218),(1388,1477219165248233497),(1389,1531279404817883187),(1390,136901278072884),(1391,3121493),(1392,1896066026362781716),(1393,414377898989232148),(1394,136903559774294),(1395,954863736585379924),(1396,50583239565332),(1397,53332018634777),(1398,1026919676791791668),(1399,25502122037),(1400,50583239565337),(1401,77380144857964065150337196),(1402,549700692219197857197966221462),(1403,12101573072442370629657),(1404,1026920776303419446),(1405,208913383923781),(1406,228703787860036),(1407,1531305793096949828),(1408,2150190453584585897409895756611588),(1409,6641584521856076283929),(1410,486439342995816468),(1411,14610298737421724516418),(1412,486439341317816352),(1413,1477236208819634246),(1414,25636487227),(1415,963857191877664901),(1416,208914457731149),(1417,756695457309204614),(1418,15975263202941212065817),(1419,10920927384338228887577),(1420,34155733387738089890455572),(1421,1481731012152557588),(1422,8117414157133011886213),(1423,154485544845344),(1424,92368640614409),(1425,1265564827779727392),(1426,1121500773102297238),(1427,262470492037476332793393266734),(1428,1265558230038773780),(1429,12544222866021097775172),(1430,3481897),(1431,14508622639543973983731720),(1432,1261030437799796756),(1433,1265559329550417942),(1434,1441184868859117585),(1435,103370500236976676494098519),(1436,210013231177783),(1437,9187334333802767368244),(1438,27808430166941764950343700),(1439,50581561860128),(1440,10330424401798990340103),(1441,2629913),(1442,1540278906014343187),(1443,117661570228358),(1444,115456548321307239027163180),(1445,23958749244),(1446,23019110455),(1447,1540278906014556182),(1448,1445673074249875464),(1449,1261030437799796758),(1450,27985281116),(1451,508962288934813732),(1452,232759024104956945363508576273),(1453,1157562006184059030),(1454,10330415389651463372805),(1455,963862685744357416),(1456,10920927384338228887560),(1457,436899197473046560),(1458,87421241950355),(1459,1657386791655301168),(1460,1013428677844263110),(1461,1445708812874547232),(1462,3468402264857574031380),(1463,7969822186296669536401),(1464,454914144463069225),(1465,1013430327178879174),(1466,860283196406923411),(1467,2941225),(1468,208914793406556),(1469,972895730301067411),(1470,65288783485255803959713940),(1471,508963389520183334),(1472,102767107193236858792738836),(1473,109413756493959),(1474,846777897162416149),(1475,508966136084504593),(1476,3984951637364395507720),(1477,33551491928950896100589612),(1478,1860043277261791270),(1479,188570942341128),(1480,968378385838825631),(1481,508963389520085030),(1482,14647012062339038109700),(1483,1855545176266244144),(1484,7969822193993922060423),(1485,196820165517379),(1486,1657386792527913008),(1487,210013231210558),(1488,3726683706234373513257),(1489,77379554463065167451390111),(1490,77380144799408473029337248),(1491,9445746394416664912032),(1492,9445746396066469306528),(1493,208914793406524),(1494,130857386434599),(1495,127004733988935),(1496,127001042673703),(1497,101167352037399),(1498,101167350997015),(1499,7969822190145161576581),(1500,9187564043226247266488),(1501,101167351193623),(1502,8117504253864033755205),(1503,1013431976379195542),(1504,846777897163235461),(1505,1080990368634101844),(1506,1035945576267300947),(1507,1080981565830127687),(1508,127558852092039),(1509,508966137695436848),(1510,508966137695174673),(1511,1477224662806372369),(1512,1477224662806372377),(1513,828762946817564807),(1514,1040432681274491015),(1515,1612349146651090982),(1516,67102393539577835217404049),(1517,131403989049519),(1518,101167352111254),(1519,4169428079251954999304),(1520,1612349146651205670),(1521,828762946816958503),(1522,131951059410985),(1523,1724912746170286112),(1524,101167352037439),(1525,13208364209366676987945),(1526,72846082459336082153635976),(1527,1612345298226176038),(1528,136351724019863),(1529,71939277558301698171330705),(1530,130568157919433757775233056),(1531,1441214007192395808),(1532,202317723689008),(1533,3023129),(1534,968361341395042451),(1535,118208171507859),(1536,118209647992979),(1537,25994340335139282386731012),(1538,2287666498711490576404),(1539,1445673074249859080),(1540,436899197338763296),(1541,1531277205727518788),(1542,1396163717401862163),(1543,1396149973036507155),(1544,1585320401255964704),(1545,13208332681418425950249),(1546,1333091880732491801),(1547,508962287793610760),(1548,1117015317564457119),(1549,1612350795918647366),(1550,7464659628802952667877398832029704),(1551,7674638256168252801157),(1552,12101519022650443505689),(1553,11437229051169969717255),(1554,1076455979057537158),(1555,3137817),(1556,1603343596663906372),(1557,186922681524277),(1558,1585320400853270560),(1559,25502244924),(1560,14020552433290116235324),(1561,7969961827575153287318),(1562,31133566412661804285370376),(1563,25635987503),(1564,1040432681274646678),(1565,13134568224769045602309),(1566,22012256297),(1567,195720251220004),(1568,1396146124343336982),(1569,1540287703248216083),(1570,12617964804669589348377),(1571,229254953082957),(1572,25502122043),(1573,1612345298024325127),(1574,30528992813381748808515604),(1575,10330559509787811454981),(1576,1603340847884836932),(1577,25636462686),(1578,1477236207812411397),(1579,1603340847750348851),(1580,107606942186589563183054925),(1581,1612345298225651719),(1582,21475319840),(1583,1477234009393643528),(1584,13134536695175419764772),(1585,1261090911543361561),(1586,1333088032240345093),(1587,1026940575633997924),(1588,10920927381589449711621),(1589,1391629878721429524),(1590,1265537886321934344),(1591,14508622630536774728974344),(1592,968378385771577503),(1593,45199228300413280565343183557747605510),(1594,14610325770565971460142),(1595,968378385771470887),(1596,2271899778577775274351287710793772),(1597,15053047628335000698926),(1598,4563997778070674589624887950082069),(1599,1819512527466668073),(1600,1085495069048758447),(1601,981902380337037398),(1602,29058621472),(1603,6174498848),(1604,2287612460464636952584),(1605,17613609726801645310645872814238875652),(1606,5192910944804581875748044407046296),(1607,886432171481282684980134993958),(1608,25637150814),(1609,7674638256168252850309),(1610,8892262976071775912072),(1611,279245718563225617),(1612,107606942186586264648056868),(1613,2941239),(1614,14942340134597927993410),(1615,14610298741271156064322),(1616,27716862014),(1617,101167351906343),(1618,1080987069898653895),(1619,1585320401457291296),(1620,122060220317767),(1621,29319919473846178935898120),(1622,1040450275608019079),(1623,103672178248980640912023620),(1624,15385093519763506372676),(1625,34155954888303854976794646),(1626,72845455265533976401526924),(1627,270246217769156630),(1628,62128581353504),(1629,209460992016416),(1630,51680737886240),(1631,1860020734655774742),(1632,29319919527918515347783700),(1633,1657386792527724585),(1634,495449291633688608),(1635,8117490733720645304465),(1636,72845455265533977341075596),(1637,53198639737299335484866695),(1638,1441214007326769193),(1639,4169419077552741720105),(1640,12987985061900917964832),(1641,195719848542285),(1642,4058720597062372016160),(1643,122060287959111),(1644,1396172513025081391),(1645,11437445226701466550279),(1646,14647106653327127003140),(1647,1612345298024800335),(1648,126451421151299),(1649,1117012568382750917),(1650,1441184869127495697),(1651,55617340025848371891921029),(1652,25502253109),(1653,1585320401456857105),(1654,828762947890700311),(1655,508966138433732688),(1656,557139212270719285252192338054),(1657,210563054059570),(1658,229255758520380),(1659,188573626908734),(1660,208914457813083),(1661,123709487833241),(1662,1044961020786016365),(1663,29319919527919614859411478),(1664,4169419078102967418933),(1665,999917878961954969),(1666,25703448636),(1667,65288783476248604302254213),(1668,972895730301067417),(1669,1035946675980648595),(1670,65288783381672462371586183),(1671,7969822189595405721735),(1672,1612350795918622799),(1673,7969822190145161560199),(1674,1010265461698437987236542169120),(1675,756688860038086696),(1676,1121527164670107745),(1677,15089828501747556081668),(1678,1121496924274548889),(1679,56631359103061),(1680,8486258931975945101352),(1681,6789122479188201316485),(1682,6752265023136403062824),(1683,815243901531111464),(1684,32039854985043497655443502),(1685,855785096552300583),(1686,1121527164602982497),(1687,210014304976975),(1688,56826646987983072070380302455355416580),(1689,33249260510085932839911446),(1690,208914457518133),(1691,1544791303614152742),(1692,508966138433749072),(1693,3800484189481279455252),(1694,25569378366),(1695,210561845985288),(1696,24092983358),(1697,32644723813297375276466196),(1698,1603340847884836900),(1699,382842804113686548),(1700,8302034751044568457297),(1701,1387141674270367764),(1702,170427993702422),(1703,8302007727800557535380),(1704,18135842874288826065534996),(1705,62129185398825),(1706,1400676115538296870),(1707,999917878961758361),(1708,188572754436151),(1709,9445746397716005191833),(1710,62126903713845),(1711,1121523316177100897),(1712,2695489),(1713,25692699239116721896177684),(1714,8302034753247350751377),(1715,9445746396616225063065),(1716,7969961814377993674887),(1717,1261025489527685137),(1718,968373436022988947),(1719,123709958086810),(1720,8302025743848535490655),(1721,8191327264457945718919),(1722,67103094659984316997820566),(1723,3579082718850914066440),(1724,1603336997177827369),(1725,70126220762165797121491079),(1726,238048294338592),(1727,77379554490087314904318097),(1728,2924853),(1729,118761685901462),(1730,1121518367436087446),(1731,3615931166605422510100),(1732,77380144848956864352092305),(1733,55616823422429918951276689),(1734,55616823417926319323906193),(1735,170427993726998),(1736,28991782972),(1737,100616455241791),(1738,2287666511357552099350),(1739,7969822186296669437985),(1740,1396163716932083737),(1741,202317723713553),(1742,119989023840511190087385094),(1743,1040453574142976135),(1744,1616830753696718873),(1745,1878054926186635317),(1746,70126220762173494038659208),(1747,122060287959175),(1748,9445746397715736666272),(1749,8301863579623441465480),(1750,9187523510829600923783),(1751,12138349458753141006361),(1752,26297162157935633918795784),(1753,1013422626436186257),(1754,9445746397716005191839),(1755,8302007711854148894868),(1756,8302007711854148878472),(1757,9445746397716004733009),(1758,15385025955320782168085),(1759,1441205211233689625),(1760,126457663250599),(1761,968378385838825625),(1762,954847243642388564),(1763,15053034108739421585474),(1764,421967749342159458715783104809592705564676),(1765,131957436039345),(1767,262470492037476332793527459884),(1768,486442092378890272),(1769,886453927976544622506294968343),(1770,495449291633631264),(1771,86871083065377),(1772,86871619936289),(1773,9445818463007429492817),(1774,229254684647484),(1775,981897982155882520),(1776,15237433991081979469849),(1777,210014103625815),(1778,517280375147834833896466210006864568139782),(1779,6789194545579406041221),(1780,5030592243528567713122289458528404),(1781,8560068465856640852101),(1782,8302034750497363517593),(1783,1040457421293019305),(1784,12685050031),(1785,210013231177790),(1786,3800484194429417340950),(1787,117661570228375),(1788,1603336999258464292),(1789,20871757879),(1790,210021687107687),(1791,210014103674967),(1792,117279824532573188153376812),(1793,1531277205459083284),(1794,1585320401322639377),(1795,9187518997880366219398),(1796,123314344747336099095494722),(1797,9445746396616225054880),(1798,13134545706772720951337),(1799,1032544755074619082245658812453),(1800,1265563178176782358),(1801,28412966877236173258014740),(1802,564555063376437201102078001174),(1803,1612349146651181143),(1804,1612349146651205719),(1805,10846928735012546469897),(1806,12617996332616565071891),(1807,70124486763719268796407943),(1808,1540287703248683030),(1809,1603343596529541197),(1810,229253879316557),(1811,65289927187903518518485139),(1812,136353803935839),(1813,8264857501485405077600),(1814,981897982155816976),(1815,26296571794562482562048004),(1816,9445818456959444689056),(1817,1657386790648406055),(1818,4169428084752600662048),(1819,25502122029),(1820,262472003526792244406432153644),(1821,209461126332464),(1822,1013429776952729733),(1823,1585320401457225760),(1824,2150175605558518084890695901233196),(1825,119311306506264),(1826,1121524411662123108),(1827,1121515609998917656),(1828,131956831281231),(1829,136349710721158),(1830,252559716987521837668862312452),(1831,262463237744553761983627837444),(1832,1612345298024448007),(1833,25691961333321128002977817),(1834,1071983720276615337),(1835,8412679160296561352741),(1836,596758434119235748101247860910),(1837,51177306242105847302383458256748167174),(1838,65288783422205408773849233),(1839,1657386792662081584),(1840,436899747228794912),(1841,614083548269033877101794762898),(1842,1008926177124515936),(1843,262470492369558261266127536146),(1844,999917878961954963),(1845,8560118009301034123397),(1846,1067474069577007252),(1847,824258249356419222),(1848,8707908163811694452869),(1849,1044962121572753543),(1850,1918569482702643314692),(1851,119687567288493311217205314),(1852,1121500773102198934),(1853,262470492295739758674184388614),(1854,11437373172956055117849),(1855,1040449723704877209),(1856,62267022343057686991650950),(1857,10920927384338698674184),(1858,14647106646730057334788),(1859,968375087236694169),(1860,7969822190145161552008),(1861,11437445230550093045801),(1862,1657386792192319536),(1863,227056735281214),(1864,508963389520199728),(1865,1842030525804879918),(1866,10330559516384411435016),(1867,2292182188181057955849465059819566),(1868,1612349146651090995),(1869,8486502191234995634310),(1870,3800484193329906098217),(1871,1477237308465479748),(1872,1657386792662114352),(1873,12986944723789992796192),(1874,6789163015433339715717),(1875,12617996332616565317651),(1876,7221260808527661011177004509495300),(1877,13134545706773861802025),(1878,180326282944580),(1879,65289927187904618030112904),(1880,67102725612504056029503623),(1881,1441205211233648665),(1882,32040113316021723254480940),(1883,534850247008244319655849689222),(1884,9445746397715535364256),(1885,855784546662342809),(1886,9187491977934352736390),(1887,229254013558861),(1888,63472786969382624413222966820417667111),(1889,2150190453584401461496005454520324),(1890,103374078441400680801665031),(1891,119989097627488584571437060),(1892,6789163014883583877265),(1893,130881457447797740938911782),(1894,1612345298024652847),(1895,130868507639794965915516969),(1896,10330568516986596392967),(1897,123615875086332472095555588),(1898,8296352310013454361379438493581316),(1899,1720563079983022159),(1900,1531279404482338836),(1901,123314344738325600836091970),(1903,25502195757),(1904,970634455073768626038872539142),(1905,10330361342607443001351),(1906,5192910944804581875748044407038104),(1907,13577884562641187070032),(1908,25636487223),(1909,846853755896435892686703214612),(1910,2150158273491163044394182490865668),(1911,25502244917),(1912,126045569715423031599996994),(1913,56826646987983072070398316851113418756),(1914,1387164214124453908),(1915,25502253115),(1916,1044962120432017543),(1917,1333091880732368901),(1918,227056332455986),(1919,1657386792527716423),(1920,1387137825308483604),(1921,10920963408737201324040),(1922,2619671858843062804484),(1923,1720437186371239983),(1924,462801633352471377838306031284028564357124),(1925,59847953106111429574983815),(1926,14610298739071461736514),(1927,17614096576439003012277370320161398790),(1928,104465954168995),(1929,41210611658986026706001381884588925076),(1930,1477228511097069575),(1931,684626311486185496),(1932,1540278906819895303),(1933,8043708269822869651508),(1934,7010591510957521100935),(1935,14905446627756328017964),(1936,981897982156128310),(1937,1540340479806816278),(1938,1535784103621312534),(1939,981897982156111924),(1940,1914091971422289968),(1941,981897982156013608),(1942,6715425574331791884309),(1943,810734804546527253),(1944,435612606965043339685143058709363996901382),(1945,1819512527668027438),(1946,8264952076524132671509),(1947,1603338098971279396),(1948,8855247886883912065045),(1949,8412399899736201928725),(1950,8412526029114077519893),(1951,10805780496),(1952,65288783422205408773832849),(1953,10940039302),(1954,5030592243528567713121739702714516),(1956,1008890439170834528),(1957,1085469776657326242),(1958,860288145685758111),(1959,549711874340253389903537275027),(1960,1387164214124494893),(1961,7139670653093377731816296682807317),(1962,8296352305177677295944628969873429),(1963,55616823422433217687486599),(1964,8264965591174996852832),(1965,15089819494548301324294),(1966,210014304714799),(1967,67103500276667713221460115),(1968,1477219165248086023),(1969,8855477612800871088297),(1970,8302039248048468779060),(1971,6789090952340602355733),(1972,11363685274753373192237),(1973,122115602805093648588161077),(1974,1720550983677214767),(1975,1657386792527462447),(1976,262471398990104467993576652804),(1977,6896281734222595728917461140414470),(1978,2150145887743171664255145149112326),(1979,574473093789347045242760929446),(1980,614069342468181083088527368326),(1981,1294388),(1982,68010047175525681025196180),(1983,1335348),(1984,15033172020),(1985,1116993323573371012),(1986,6789226072425796722838),(1987,8855482117501083828390),(1988,228703116754952),(1989,2776693255448858047612821620717835437421789206),(1990,9187491959788853706900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695783,get4 s2695783 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695783 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2a6e6c8650759 0xeb41f48dcd0b76 0x3b76098882e9b9b 0x131a7a3c2db1405) (w 0x2a2c3be892f1ea6 0x37344494f53894a 0xb5616a889f18fa 0x2b5c56fcadf16f1)) (q (w 0x37a26e6c91f18fb 0x12bc5f881b713aa 0xe741b749d58982 0x14447308aaf12a6) (w 0x74428c891507ea 0x240c61c8539075a 0x211c0db8ce71f06 0x192448689d51052))) (q (q (w 0x21b446b82d5094a 0xdbe7c18846836f 0x42446c823f069a 0x305a0dbc1b701f2) (w 0x6da288c3d100de 0x264c2cf41b78c8a 0x2e224eac5f712aa 0x2bb443285d70afa)) (q (w 0x170c2dd889d112e 0xaa413a827700be 0xd141ba8391055e 0xabe44f8641112a) (w 0x224c29c851916d9 0x225c25289308723 0xabc59d82210482 0x227c1968641112a)))) (q (q (q (w 0xe42157c1b70226 0x38520d7c82f035e 0x44c0d743918b82 0x3e2a0d7c1b705aa) (w 0x379c7a58e0710ea 0x4c40a083a30222 0x190459d8895105e 0x44c426832d0982)) (q (w 0x227c25284af01b2 0x3d2a59dc1af036e 0x22545c9889d06f6 0x225c16f884d0c82) (w 0x2c3c1c8827f113e 0x225c01580ff006a 0x8fc12083450f0a 0x6bc06c8b3b0442))) (q (q (w 0x12942608113055e 0x6be1a681b7113e 0x190444a86a91701 0x88416a8897113e) (w 0x6be0db81af0482 0x28cc3378d5f112d 0xd641a8889e836f 0x2eaa0d7c1af055f)) (q (w 0x247c40b82d592da 0xd1617c82fb1012 0x88411e89311229 0xdf41c6834504ea) (w 0x2364109892d00fe 0x44c4368129025e 0x38842878cae8723 0x16e431289150ae6))))) (q (q (q (q (w 0x1aa61e884a50cf2 0x124c496c06f1011 0x14ac23a87c10632 0x15d42bc850f0a46) (w 0x13dc2e885310d52 0x12bc0ed83911052 0x44c42384a50982 0x174e2e986649263)) (q (w 0xca41c6834504ed 0x532194c86d06fa 0xcac13d80d9009a 0x16a43038df69677) (w 0x7dc3ae89150b5a 0x44c26083291676 0x2a2c7aa84b896db 0x1c34389898d1de2))) (q (q (w 0x143c4994b93894a 0x247c33c81f70aea 0x8841948b6d1676 0x17442988b93067a) (w 0xe44498882909ee 0x129425783d103b6 0x44c42384c1031a 0x2362194c8b50736)) (q (w 0x24ba1c8c129025e 0x240a498c539169a 0x22d408989310652 0x3de40b74329835e) (w 0x1f02499c1011eae 0x38c42488b3b8a46 0x16aa5a6c5790aea 0x1e1c304893f1e46)))) (q (q (q (w 0x7dc3ae858b122a 0x12945a686a904ee 0x143c3474b6d87a2 0x247c33c85d70aea) (w 0xdf41c6834516da 0x12e21a2c86d094a 0x9ec070805f153e 0x24fc7914a9f8656)) (q (w 0x162c48a87870b5a 0x129454f81f70eba 0x143c6e64a9f87a2 0x2a7c3548575169a) (w 0xcf431d8221068a 0x17442988b930672 0x24cc41484f7023a 0x129426084af07a2))) (q (q (w 0x63442381db0736 0x4047a24345916a 0x240c498811d1052 0x211c26084af068a) (w 0xca619481af116a 0xd1624984990f81 0x38120c2c1850529 0x34dc62246a983a6)) (q (w 0x2a7e07c8b649267 0x1f025b6c2311389 0x4744984caf8a96 0x12947928ad699cf) (w 0x357e5458eea9a6f 0x1c34389898d0d7a 0x379e324890c9b9b 0x3d5c0b7807f11b1)))))) (q (q (q (q (q (w 0xca61948de69c0b 0x1daa6f3c2cd038d 0x19dc32e4e158252 0xca2775c5c31cc3) (w 0x25944d443298c8a 0x35628c80d49de3 0x162c71080211c5d 0x263449a893f0972)) (q (w 0xfbc20987370e6a 0x20f2791c4a50afa 0x5cc792c7490252 0xcaa7a2c83d1eae) (w 0x39da7aac101071a 0x1c9c3dd4f798d0e 0x3e3e3d78d9a9f17 0x1f463ad863b0fa1))) (q (q (w 0x3e467108a4d12a9 0x3a5a7c9c5191679 0x7a43f84e978bba 0x17c070848b02f2) (w 0x15f45c48d43100a 0x2254252889710ca 0x3e5644f84f115da 0x3d5c7cbc1290f09)) (q (w 0x3e662788a391f1a 0x1e140fb80791af5 0x3e6407080f50eb2 0x16ec41789eb1472) (w 0x3bac44e85d71f2a 0x227c252889309e2 0x204406a8aed112a 0x1d6619481af1112)))) (q (q (q (w 0x16ec44e8cb3112d 0x2e4c19e4cb38b86 0x35ee08e839b0ba2 0x3ac27cac27b0442) (w 0x16b42d4827d05a2 0x88429881db1c0e 0x6342608d7b0ba2 0x87a168c889105e)) (q (w 0x87e1538e07000a 0x7dc3ae82d1112d 0x2bb444a818d1f2a 0x38e2153c889023a) (w 0x8c45c4851d0bc6 0xb4644b88651a6e 0xc441688bc91c0d 0x8845c983390c76))) (q (q (w 0x13041cd8d7b0ba2 0x222408e8cb3031a 0x17c252889f035e 0x1d6408e8cb3054e) (w 0x225457681af1112 0xa9e2528329113e 0x87e13d821f04f9 0xb46291852b0029)) (q (w 0x35419482a71125 0x190419481af1112 0x12d2153c329113e 0x1fdc13e432993c2) (w 0x1fde56f84b48eb3 0x3c8a4f0cf8b0771 0x13dc1e88d371a92 0x20a408e84c1095e))))) (q (q (q (q (w 0x228c298884703b6 0x634414839b023a 0x6bc45a825306ba 0x262a659c2a706be) (w 0x16ac0c18b4700b2 0x124431084970f82 0x258c760498b83b6 0xca43a883890bc2)) (q (w 0x15cc2878ad70ba6 0xce431d83111316 0x2d346bd8b930442 0x12bc27b83d103b6) (w 0x14c442384a50982 0x20a408e839b1146 0xe2432f8ea88653 0x2e4e1178cbe969b))) (q (q (w 0x38dc16285e11c71 0xcf433886611892 0x27a438a89630fae 0x32fe1cd875b0ea2) (w 0x32cc48a85b90651 0x22d4129835d031a 0xca6153835f035e 0x130425786791dc9)) (q (w 0x228c29883290a1e 0x2434481839b108e 0x94c1ae8829023a 0xa9c1af81af116a) (w 0x129465f8ad68653 0x20a408e839b1146 0x94c1ae818d0652 0xd7c48681af116a)))) (q (q (q (w 0x25d478c4329854e 0x162a4bac4a515ae 0xca23e8c4b50fa2 0xd74414811d1262) (w 0xa9c1af88b504a6 0x36bc7564329835e 0x2c7c0af4cb387d6 0x32fe03782f5163f)) (q (w 0x2e3a194c6490651 0x36c25c7cf1907e2 0x2e3c7ad842107d6 0x2d341da4b8f894a) (w 0x32cc6f0871d0f0e 0x3d6c34584210da2 0x12945c7815700c6 0x3ac07285150a3a))) (q (q (w 0x76c4174b4d8966 0x20440c68b4c971f 0x6bc444825306ba 0x3dc25a6c329054e) (w 0x57478c8cb300d2 0x1afc49f8de1181e 0x2e043ad87510e2a 0x225408e84a507a2)) (q (w 0xd74408818d169a 0xa9c0d7888904a6 0x81a5a6c329112a 0xcf43e882370502) (w 0x1c543c686d10dae 0x25d43ad87570d16 0x12941e88d3715ae 0x47407280eb0daf))))))) (q (q (q (q (q (q (w 0xa9c444835d1022 0xca412981af031a 0x57403486d68fa3 0x1d6c38a86bf181e) (w 0x12945a687d1096e 0xd74408811d031a 0xa9c0d7888904a6 0x22241cd8329112a)) (q (w 0x227c3208329035e 0x1cec20d41af8652 0xca60e68cbe854f 0x14fc3008cf7098d) (w 0x13c477546d787ea 0x25d64f48ad68fa3 0x3c6a59dc52b1675 0xce25a6c52305a2))) (q (q (w 0x1d8c38a87991d32 0x383a659ce210ece 0x38843ae875f131a 0x32fe2be83d1094a) (w 0x1c6425c831b0b15 0x34ea18dc98d126a 0x33de21081f703d6 0x17c66f822104ea)) (q (w 0x10642098bef1896 0x32fc18d87370f2a 0x174c2be851d0a2a 0x189c48a83d107de) (w 0x235c0d784a50b72 0x88467b827a8c4f 0x2fbc625805f19be 0x1cdc3ca84190826)))) (q (q (q (w 0x15f465f83ef0636 0xc6e1e881af094a 0x15ca67bc1311871 0x1d7c49785311316) (w 0x20a427b87531317 0x1304257824119ee 0x3c647b94cf783b6 0x1c4c29f898d1516)) (q (w 0xe6c19c88a30e1a 0x33dc45a8d378616 0xe1c46b84a5108e 0x7ac10289de99ef) (w 0x147478684210d0e 0x293455049df8a2a 0x14fc1f58a4d9352 0x47c09089df1a93))) (q (q (w 0x44c61c88b513bf 0x145418d891519ee 0xf442e9850f0a3a 0xe1c31388d7094a) (w 0x34da313c90d035e 0x24244c54cf7894a 0x2764120882909ee 0x76c2dc8cf7116a)) (q (w 0x12bc65f8847122a 0x143c1e888d70982 0x262e25283870ba6 0x277e1e884a513bd) (w 0x1edc69bc39d1ed9 0x1a641938ef5040a 0x35ee38f87df0eb6 0x3b408d89090972))))) (q (q (q (q (w 0x262c4ef89d91052 0x235c25283d10ba6 0x27e46bd498b870e 0x262c0d749d98972) (w 0x3c22313c90d0c4e 0x161c77f83f101ce 0x1e2c3da84cb0972 0x1f4c3ea893f133a)) (q (w 0x2eac65f82050f9a 0x1a3c28e83d116ae 0x362a347c4a50bae 0x205c25c880901c2) (w 0x267425281e507a2 0x262e3ea87b50fa6 0x1d32313c6270cf1 0x13c47c68d130252))) (q (q (w 0x1d3403c8d0c9af7 0x27ac51c8d7b01ea 0x13c4686c557108a 0x5cc089868e9af7) (w 0x13c42ab81af13d6 0x6bc1c3814f102a 0x36be1728f6e9b17 0x38e44e283f7098d)) (q (w 0xc841868daf0f6e 0x3bd428a820507ef 0x1c265718aad0e12 0x24fc3da8d8b01c2) (w 0x1f643e687d50d32 0x12946bd85d71756 0x53c40a81af070e 0x46c031815c9af7)))) (q (q (q (w 0x24244ec86b71b17 0x209c4ecc4a507a2 0x19dc18b8f3911a6 0x3d826d8c1af070e) (w 0x174c4ef8a1907e2 0x294c25283d10d1e 0x3b43e9899d1856 0x1a3e0d783871756)) (q (w 0x3bd428a83d907ed 0x1a3c5828aad0972 0x24fc4ce87b51856 0x1f343e987d50d32) (w 0xe1c2528bab0fb2 0x36c41fbc1af0bae 0x39f2556c6771af6 0x30ae1cd893d1312))) (q (q (w 0x37864138db19166 0x24fc3da868f0e11 0x1f643e687d50d32 0x6bc1c384a51756) (w 0x3784347c5d7031a 0xe1c556835906c6 0x16aa384c677035e 0xfd46994aad8bea)) (q (w 0x346c2104de18a7e 0x1c2638486269c1f 0x3d44b880790e91 0x28e441e8f450262) (w 0x381a4b8c4f103ca 0x3a661208c390282 0x14fc4a58e9719d1 0x1f743af839d072e)))))) (q (q (q (q (q (w 0x2412754ce211f22 0x230c2608ea91d32 0x271434c893a9d53 0x1b5c14b82e50fce) (w 0xe4c7a688bd12aa 0x145428e8387094a 0x3aa448546d795e2 0x20f457885150cee)) (q (w 0x12940d78971103e 0x230c36b834a9d83 0x241441e81af10c2 0x207c76081131872) (w 0x1b5e33b890b12e2 0x3d5c2788a391e49 0x76c0708f3d1f1a 0x184c6744ec1907a))) (q (q (w 0x1f6433883b31dcb 0x275c34c89630e3e 0xe6c76083210dfe 0xc5c36b88ab0616) (w 0x6bc1c386771216 0x3b066e68e7c8daf 0x3cf440f839b023a 0x1b5c1ac83631156)) (q (w 0x189c0d783170e12 0x21b47a78e048c4f 0x387c1088f4c8daf 0x3d407f88d91396) (w 0x15ac43681310dae 0x3df22b7c1e50ade 0x211c2b78e6301ea 0x33f22b7c5bf03ca)))) (q (q (q (w 0x252c3a98ce90796 0x369448a46d7870e 0x1d7c0ae8e2100be 0x3e0c10b86d70d6e) (w 0x1c2607684a50226 0x1d7c34c824d0dad 0x93607683870ece 0x39ec23a875315f9)) (q (w 0x46c298853f0ae6 0x1b5e7108c43098e 0x30e448a83ef049a 0x130425784f70e12) (w 0x143c2df838711ae 0x6bc0ed8af10a2a 0x15bc2528829108e 0x1b5a2b7c6270cf2))) (q (q (w 0x131a36bc4a507de 0x39541f486211ae2 0x76c36b89151bde 0x19e42df824d108e) (w 0xe1c46b8627094a 0x20a457885150a1e 0xd5c26084f7035e 0x2362126c4af0ade)) (q (w 0x388438b456f82fe 0x14f438c8a8b160e 0x1c3438983cd0a7e 0x129419c8cf71146) (w 0x3cc236bc39b0616 0x39ea384c7270d32 0x1f647b986650a2a 0x47c6a487090eb6))))) (q (q (q (q (w 0x12941cd86d70242 0x94c389c30b070e 0x6bc45a88d70b02 0x381a126c627049a) (w 0x1d943f04afd8482 0x33de7a68e788ecb 0x3e2267ec3931941 0x39ec343875300d2)) (q (w 0xfbc3ee853f1e1a 0x35c65788515070e 0x1c240f5857f0e81 0xc2c1cd82690242) (w 0xc5c25280e71e5a 0x2b2a2bfc18d070e 0x275c3ec87e70e3e 0x48408f83210e12))) (q (q (w 0x2b2e1c3830b0736 0x93612686410c4d 0x3772313c12f1c29 0x93433d4da5870e) (w 0x1994544892e9bdf 0x20ec28c873d1513 0x284413f473d8982 0x32dc19c82df0e1a)) (q (w 0x1e0c185839b00fe 0x174c4554a119152 0x14641c384a501aa 0x146429c8a889c0b) (w 0x4a450883871513 0x170c39e8131025e 0x44c1b181af070e 0x1cf66f7824d0cfa)))) (q (q (q (w 0x23e461c8cbf11f5 0x28461c38a8906c6 0x32fe28e85150635 0x174c0a7881506c6) (w 0x129447c8c3911f6 0x38561b181af070e 0x11c3e98a1915c1 0xe1c25283ad0cca)) (q (w 0x284470a8ae18a32 0x170c0a781af065a 0xc7c2c186629423 0x38564eb894b0e32) (w 0xce44efc9df0ba5 0xc2c1cd8e150e1a 0xe1c25288a911f2 0x39560a78e1f902a))) (q (q (w 0x2a243328ef115c1 0x6bc731c3870a72 0x284472a8519029e 0x37bc12681af0cfa) (w 0x1cdc585473d8e7a 0x22fc1c389d89423 0x2f8272ac1af049a 0x395440e4e799a82)) (q (w 0x93418b8f3511f2 0x2a22126c73d035e 0xcb4570c38715c2 0x2ce272ac1af15d6) (w 0x39544098da50fbe 0x1cf412681af15d6 0x3a92126cdef0c82 0xb2c128473d83ae)))))))) (q (q (q (q (q (q (q (w 0x11438487e69bdf 0x156c498839b1672 0xe1c57180e70616 0x28e2384cae10a32) (w 0x14544e24e5583ca 0x28a42f34ef18a3a 0x121c4bc89209453 0x243469d891492f3)) (q (w 0x9d42df85b903ee 0x8fc1d18f4b04fa 0x3d9c07a88d91396 0x794752886d02de) (w 0x16fe42383571206 0x1e446c80f516c9 0x240c0f28ea50b7e 0x2eaa2dfc84706ae))) (q (q (w 0xd5c5f883871316 0x20243da8d9a9317 0x17dc4aa82ff0fc6 0x3d8c108891504ea) (w 0x8fc1c98f4d074a 0x5bc07a88d91396 0x247c1ab8ea510da 0x30e45ef89149397)) (q (w 0x17c040880905ea 0x247c4c5890d1396 0x2fc40f288470b7e 0x6bc1ab8903094a) (w 0xce470a870c8b7f 0xc2c1c384a50dae 0x277c38946d78736 0x262e36b8387094a)))) (q (q (q (w 0x235c12985bf116a 0x12443e045bf835e 0x16fe2df88289397 0x16fc4efc5191cc5) (w 0xbd416745bf835e 0x38560e6806f059f 0x125c24c891f1012 0x15d470585450f82)) (q (w 0x398e0a784f70af6 0x398a77fc3a5069d 0x2bc4423850f03b6 0x3b41c384c1095e) (w 0x16fc1268903035e 0x16fe0d785bf15d6 0x2082731c4970af5 0x147428a831b1d32))) (q (q (w 0x205440f83870ba6 0xd640d784a50982 0x1fd44ec87fe8637 0x1f2c30647f581da) (w 0x18d42a58a4317b6 0x3a6624e83050aee 0xe5c1ce82eb1c71 0x351c60286911c26)) (q (w 0xe1c07687f5039a 0xc6c0d781131d32 0x19041ac8eeb09e2 0x143c2df85c3049a) (w 0x301c1da46918a3a 0x32a603c1cd00de 0x23c2bb8d47837a 0xe1c60387f5093a))))) (q (q (q (q (w 0xc6c0768cf70602 0x170c3208eeb09e2 0xd2c1c9850f035e 0x16fc12683590d22) (w 0xd64348834d03ea 0xc6c0d78af10b7e 0x19041ac8eeb09e2 0x204a18dc5bf0b86)) (q (w 0x6340d782531316 0x1f461b187d08d23 0x1c4c3fac6411155 0x634129838713b2) (w 0x1a440d785bf01da 0xc6e18d85bf0fa2 0x20f2348c11d0dad 0x3b41c3883313b2))) (q (q (w 0x19040d7880b1317 0xc6c603c5bf0fa2 0x3a663ca8bee8637 0xc6e60381db0635) (w 0x209a603c39b1d81 0x207a760cd7b07ee 0xc6c1ac8ec112e2 0x39124b8c5bf0c82)) (q (w 0x35ec48588ab04d2 0xd8c278865d0b82 0x35ee2df824d035e 0x204c36b868f0afd) (w 0x20540d78253104e 0x35ee40a8d7a8aff 0x15fc36b868f1595 0x94c6bd88271026)))) (q (q (q (w 0xc6c4b88815035e 0x234c4ec890a8aff 0x241236bc38701da 0x45c08d8c391ae2) (w 0x230c4c58ea90226 0x2bc428a86d707ee 0xfde0d78359094a 0xf446a1863b1ac5)) (q (w 0xc6c1fb49718bae 0xfde2bf85bf0c82 0x90457e8bc9043d 0x36c210fc5bb06b2) (w 0x1a3e0d783870d1e 0x1fd24c5c1830335 0xe1c2df868f1856 0x15fc18d83f7035e))) (q (q (w 0x87e320821e8637 0x2b842e98cbf11f5 0x6bc1c38815094a 0xcb418b84c1043e) (w 0x16fc2e181af06b2 0x15fe57088f887ef 0x190419681af07ee 0x1b8418e43f78b7e)) (q (w 0x2b8447d89010d1f 0x130410f832d035e 0xfdc2df81af062e 0x190419681af0afe) (w 0x1b5a1fbc31b0b7e 0x13044b886fb0b86 0x16fc3208359094a 0xe1c076814f049a)))))) (q (q (q (q (q (w 0x6bc57588f9035e 0xc6c1fb85bf0c82 0x160470f81ae849b 0x160470281ae87ef) (w 0x1c4c45443f787ee 0x94c384818d04a6 0xfde1fb81af031a 0xfdc57586911151)) (q (w 0x9340c6831b035e 0xc6e28c8c7c849b 0x9da1fbc5d51bb5 0x2ab20f9c1f303ea) (w 0x7420c457f87d2 0x1a4639c86168b7f 0x1b5e11983f91579 0x1c261ca83991c9d))) (q (q (w 0x3c7a246c2f50919 0x3d341a74713872a 0x25c66be87ba8feb 0x2b3a556c4af1919) (w 0xd6461c4acb83a6 0x2b8638a8d8e959f 0x2f7a5e4c4f10af1 0x19044854bdf85ea)) (q (w 0x1b5e09086d6997f 0x2af2493c92704c1 0x15da6a1c22907e2 0x2d1a6b1c46708c2) (w 0x12245e74d7180aa 0x16dc2de89049af7 0x36c631d89e29afb 0x39ea636cc6d02b9)))) (q (q (q (w 0x17d468c4ddb877e 0x387e34c83269c0b 0xa52722c70102b9 0x15c2d640a7814e) (w 0x39ee3bb855e80af 0x1c4459687991335 0x258c5194ea983fe 0x3c262c8890c9d83)) (q (w 0xc9a78dcf870b59 0xbf45114f1f8e02 0x60c04b87c09447 0x3a2a791c19d0346) (w 0x3a2a754c39b1d52 0x3d3469549899312 0x8842bf4d2b84b6 0x19bc1cb8b8a8aff))) (q (q (w 0x3d343a24f318ce6 0x14fc7ad8dc69e8b 0x3d340e34f4b8236 0x24de49b8d449e9f) (w 0x3d5e1ad813102ed 0x3d8603681cd18dd 0x2df27b1c68b1e65 0x1d7c7624b7d86b6)) (q (w 0x1c7c1d94ec58dba 0x3dbe5be88a89edb 0x57a794c5f71e51 0x1cc6554f7180c2) (w 0x74458c4f7383a2 0x359e2788d669633 0x3bfa7c5c39b1061 0x1f244874eff848e))))) (q (q (q (q (w 0x1f262e685cf17f2 0x2e5a5fcc0651555 0x2e5e23c845d0bfa 0x23227c8c2e51e65) (w 0x6c77d8f95958e 0x3e6e0fc831e9f33 0xc8258ec0ff1639 0x3e76185839b0e36)) (q (w 0x350a7cfc07511b1 0x40c6e24d438242 0x189e09886269b8b 0x2312488c1db1221) (w 0x3b450c48c58786 0x399e1e08e669433 0x69274bc5cb1d2d 0x75c02d41a58b96))) (q (q (w 0x266e0ff899a80b7 0x2d22787c3f11e1d 0x3d47af4b4998a6 0x3c3e1e08f0e9ebf) (w 0x9323e3c1cb0f8d 0x208c1264fa191fa 0xd8c1ac88129f47 0x73403781609f4b)) (q (w 0x3ea6098883c9f4f 0x212a7d5c53d1bb5 0x2cb44cd484b86c6 0x1514657499b93e6) (w 0x3d345ec8af4995f 0x3eb62408e3897b3 0x3b2e3ad8ecb0ea1 0x70a34bc6970d69)))) (q (q (q (w 0x18ec55e4faf8306 0x2c7a499c11d1266 0x1b7258fc06d039a 0x143c18c4fb18f56) (w 0x96663f82589f67 0x5c27cacf9504c1 0x76c2bb4fb580f6 0x3ee624985769f6f)) (q (w 0x15da6f3cde71501 0x1a527ddc1db195e 0x1d9c3b187150f32 0x173c67986708d2b) (w 0x33ce1cd824d0b9a 0xbb47dec2e50ddd 0x3e5e0978f969f7f 0xc8a7e0c1131b1d))) (q (q (w 0x31ae187811718d6 0x3bd419382050f6d 0x3f1648e83b49f87 0x56a7e3c2e11389) (w 0x121c6554fc99252 0x7d41a64fcb80e6 0xed47c883b89f9b 0x328c12f4f91923a)) (q (w 0x3f467e68f849f9f 0x60c0d68e3d018d 0x152c05281c6835b 0x71c23180cc9fa7) (w 0x1643e54fd5814a 0x131a57ec5bb15fa 0xb3414a4fd79346 0x3f6e4d68f5c9fb3))))))) (q (q (q (q (q (q (w 0x2292153c2a70d75 0xbb448e4fdd8c86 0x17d459b85aa9fbf 0x14e4339866f0726) (w 0x1f2a59bc963127e 0x76c0d64fe18792 0xc3c19041ad8112 0xed47ef83ba9fc7)) (q (w 0x3f9622083e49fbf 0x3e447ef82811e65 0x3f7e18683209f23 0x258c2668baf0cdd) (w 0x3ec36f4baf927e 0x2b567c38ad48dbf 0xe1419382990775 0x3e1e321888e8533))) (q (q (w 0x9823e2c1ff0f89 0x541e34fe785de 0xf8c1ee84310022 0xf8e1248346878f) (w 0x107420d83cf1dd9 0xf041e184c69ddb 0x219c22c8c748787 0x24e222cc4cd0cde)) (q (w 0x1ea2433c06307e2 0x12ac6f18b9f073a 0x1ea629c84771a62 0x107263ac6831dc1) (w 0x46c7b8415782ae 0x219e08d88669dc3 0x3dc633782c90ce5 0xa4c130445988b2)))) (q (q (q (w 0x1af459687250527 0x3fa6178815f0d76 0x14e41cd89591b1d 0x11627f5c11d12b3) (w 0x35aa22cc93f12c6 0xe5c63f4d6b839a 0x527f6c3bb076a 0x1cc7f44fef830e)) (q (w 0x3fc62fa8d9a9fd3 0xa4e39386e50525 0x1e0457b84c50ac9 0xbc47f482930e7e) (w 0x3fa6039848703a2 0x3fce019802f018d 0x69430c4ff587ca 0xe741cb83af0cda))) (q (q (w 0x19fc35380f2834b 0x8418f46a7902a 0x12b47534ff78d4e 0x3fe631e831e9d4f) (w 0x13227fdcafd159d 0x3ff63538123095a 0x1a9a7ccc0231f31 0xbc44d34fff81a6)) (q (w 0xbd43f749a7890e 0x274063500185e2 0x308e0908c22a007 0x1a163d58685064d) (w 0x352a63dc6ef18f5 0x28dc1934ff79fee 0x1c6c4124a3784c2 0x401618588248e37))))) (q (q (q (q (w 0x401e0ad87011a95 0x275c49f895f0641 0x40260ad86b70d6a 0x3f540df8551038d) (w 0x18f452045518146 0x1a6449f88251483 0x37d27eac7910f0e 0xd241a582210226)) (q (w 0xa9e15381609beb 0x402e5f78b7716c1 0x106a78fcf1f02c1 0x18e46aa4a07940e) (w 0x18f419dcabd0676 0x360419349339266 0x35561158bee957b 0x403610083d50b15))) (q (q (w 0x27cc2668bb517dd 0x393a5dac3ef127e 0x474499500f8622 0x39f2499c22b07de) (w 0x373c19c4405880a 0x25ae277896a9b9f 0x71a808c30504f9 0xb841dc405580aa)) (q (w 0x3f9e0388fe6a027 0xa52809c39d2025 0x3a9c353501585fa 0x406603a816ea02f) (w 0x3b4a80dc0671a35 0x2d721e1c3c31d4e 0xfd44b94ed380ce 0xc3c079501d8bf2)))) (q (q (q (w 0x19bc164860481e7 0x19fe33f872a8593 0x378a17ec2fd0aa1 0x47c763501f8bee) (w 0x173470c890e9d8f 0x172c2e68ee6a043 0x104c00f83da9dcf 0x38c34650238836)) (q (w 0x130c2cc502581d2 0x183431744c38c72 0x40a61f78ad8a04f 0x15da815c3971601) (w 0x5041a7502d83c2 0x31560348c54a05f 0x40c608d83f90999 0xa2270ec4ad1c39))) (q (q (w 0x285a144c3ef1886 0x16a2819c11b07f2 0x40ba349c5a70d26 0x326c54a502f8492) (w 0x1f7281ac22b1aaa 0x27cc14450378a72 0x3fa458c4289927e 0xc745bb82609633)) (q (w 0xe4c5154fe985e2 0x1ea2515cdf5176a 0x1ea649f8963201a 0x18f42618c9b0671) (w 0x1c449385648987 0x249e0e982ef0912 0x31fc48e830d1545 0x258c5a44df585ce)))))) (q (q (q (q (q (w 0x159452c877507d6 0x307446450398a72 0x1cec596848705e2 0xe6c4384c1d8f6a) (w 0x40f61ad8172a077 0x814142837f063d 0x3d4411b8e4d0da6 0x29ec60683390242)) (q (w 0x8de18587150d32 0x14ba658c3d11961 0x664221856d0a12 0xa522b6c0cf0346) (w 0x79c2bb4a7194e2 0x245c2438ee6a07f 0x410627484da9dcf 0xf44626863d13c5))) (q (q (w 0x137c26a49e383fe 0x410e6748898989b 0x13641c985310ce9 0xd6c6e15045868e) (w 0x252c32290429b87 0x17342e586750fbe 0x4e45178dc30726 0x28be457891b09d2)) (q (w 0x169a6e1c1451081 0x5144d050438c0e 0x23c448d8841208f 0x2e444205049915e) (w 0x264c2e686710726 0xd34487822117c2 0xd446e185cd1872 0x23c448380271102)))) (q (q (q (w 0xd4641188fd0c92 0x241a4c9c4a91805 0x37444714b918c82 0x238a6e1c5cb0c86) (w 0x21040a28d8515d6 0x7446e188990a62 0x27d461f4dc39236 0x30fe2e681ff12e6)) (q (w 0x412447e83511b85 0x22bc4788a2f1046 0x28be1118c8a86a3 0x20543438f0d0d4d) (w 0x1f6477286708d4f 0x3e7437f869912c6 0x3932645c30b0642 0x35d42b94dc3808a))) (q (q (w 0x10f42f34d758a96 0x3b960eb8f56887b 0x26043ba81d30ac9 0x3b9404087f90912) (w 0x342c3a550498a72 0x101a825c07f00f2 0x413626c84db0a9e 0x412446d904b1dc9)) (q (w 0x1f44098885f11ba 0x237c1c38b7f11ce 0x8843228641111e 0x23843a2834d0726) (w 0x217e1ac813110be 0x181c2688b83168d 0x2dfe2d485ad069a 0xe861d082311cf1))))) (q (q (q (q (w 0x357e35e89e91abd 0x225273cc03d02c1 0x3232772caed1506 0xb6c1d3504983c2) (w 0xe9e0e687ea85b7 0x3142827c93518a1 0x414e49a905187a2 0x15da82acb0104bd)) (q (w 0x4420350578a92 0x151c6bf505988c2 0x58400f84bc9aff 0x26343c086bf01d6) (w 0x1344204505b8eee 0x57c00d815a8813 0xb9c1c4888289a3 0xe0471c488383a2))) (q (q (w 0xc1c3f0505d8712 0x28cc2fb89f70fbe 0x3e6a183c5d70afa 0x405c7fe4f9b8716) (w 0x405e020859c9ffb 0x252c5348c49164d 0xfe01f8e4e964f 0x1db282fc3c909a9)) (q (w 0x215a830c53d0a7e 0x20ac00b885783c2 0x3b448486b71f4e 0xc7c3ed8670802f) (w 0x1d1c185839b03fe 0x1dfc1ad83630ed6 0x17d43c28387002e 0x16a432287490e96)))) (q (q (q (w 0x16dc5dc86410c86 0x226a00bc4e50cee 0xe4c3a2489b8736 0xd341248dc4a0c7) (w 0x17c6cb506586b6 0x419409a8dc4a0cf 0x41a66a988dea0cb 0x223c2dd88770b66)) (q (w 0x41ae2db88e70c8a 0x1914447864120d1 0x2b9c567887720d3 0x3816702866ea0db) (w 0x41be820816b0699 0x2afa838c4f11771 0xd6c83288370262 0x5bc02f8b60957f))) (q (q (w 0x249c3f38f3f0dca 0x17d411081ff1bfe 0x190468c8b7f11be 0x391c29c906b20ca) (w 0x2afc61c8877029e 0x41b4473907111ba 0x2b9c322888f06b6 0x20945258842924f)) (q (w 0x260433986ff0fc2 0x418c322888f070e 0x3ca421c92711c2 0x3c047cd829d1df6) (w 0x10843d186ab0bce 0x33a4289851b0de2 0x1f3436d86ff0cca 0x2f8c4c040f3870e))))))))) (q (q (q (q (q (q (q (q (w 0x10b430080f3171a 0x53c47188b71086 0x183c322888f06b6 0x14e449388e115ce) (w 0x77461240f3906e 0xacc15880cf0192 0x12243fc808104fe 0x84446f42b188ea)) (q (w 0x1dd402f8bb504fe 0x23841f7856514b2 0x8ec1588539124e 0x170c573834d047e) (w 0xac61ad80f310ee 0x74c41b8ec90ff1 0x216467b88368567 0xacc752874a8d57))) (q (q (w 0xc0415842b38396 0xd3411f86ab0566 0x3cc43b835b15ce 0x93c0f28b9881e7) (w 0x1f441a5834d05a6 0x2372158c35b09e2 0x249c57382b101e6 0x5dc6b4874a81e7)) (q (w 0x342c41b81d7176e 0x236c4938ae706b6 0x3ce0a780f31c8e 0x239a159c3870765) (w 0x217c43b80f320d2 0x40dc46e46ab906e 0x53c35584f11c8e 0x3cc473892711c2)))) (q (q (q (w 0x1aae17888bc81e7 0x295c412900d1d85 0x15f436d86ff0f0e 0x217e322888e9087) (w 0x3f543d449279aa6 0x11fc81b857d1086 0x1cc49c811714b2 0x402c0e8853907de)) (q (w 0x28ac1ac887700e6 0x238c45b81d1070e 0x223c29c80f31032 0x27923d4c8df0c8a) (w 0x1bc42fa8df5123a 0x16dc28984771a32 0x254c4738aaf2072 0x74449383871106))) (q (q (w 0x87c43b807303fe 0x238c45b8645111e 0x14e407988190982 0x87e46f87a911c2) (w 0x19ba3d4c1cd1669 0x24e62fa89278a62 0x1fe424e862d0aee 0x143c41b81db0f52)) (q (w 0x1c8c3e286650baa 0x275c49a894b12c6 0xe1c36e86db165a 0x1f124f2cd5311ce) (w 0x1f643e986990f16 0x127431b85d519d2 0x98416f82ef0ff2 0x239c1c381ff13ca))))) (q (q (q (q (w 0x239c2db86771aa6 0x191440c888f1aa6 0x2374079881900e6 0x10823e2c8df043e) (w 0xf3c3468601135e 0x38348068c431c32 0x1b6c49a893f13e6 0x3d8a4f2c57d0dba)) (q (w 0x24fc4128a2b9886 0x1e443c38ec30d32 0x15f45c48d4507aa 0x89c11681ff07de) (w 0x28aa55fc0732016 0x24d45458843201a 0x38643ca879b13e6 0x2afc2ea86330bea))) (q (q (w 0xb7c17787f9093a 0x19dc4f28a5704c2 0x8b41138fe911ce 0x238c45b81ff2016) (w 0x238442f857d00e6 0x3cc40c88df0f8a 0x239a319c21f11ba 0x13323e2c8e10d1e)) (q (w 0x2a2c669866520c2 0x1e543cd89351296 0x210e1c383ef0afa 0xd2473583011e99) (w 0x1f144218bef0442 0xd6442c88e3116e 0x6940af47c591c2 0x1a3403181a592aa)))) (q (q (q (w 0x310c7108e230842 0x1e1c3d78a8b0fc6 0x1e6c3cc853d0d6a 0xc746998de1142e) (w 0x1f142e188e71786 0x238c45b8019161e 0x44c07988190982 0x217e47083ef0afa)) (q (w 0x217c3a58141106d 0x18cc43b821f11be 0x13047fd8645111e 0x69242fc63310ee) (w 0x1e643f1853d116e 0x6960798819063a 0x69403480630d19 0x310c7108e230842))) (q (q (w 0x1ad43c387af1516 0x378450b879b0a7a 0x239c5e1831d1a66 0x3cc40c88e3116e) (w 0x69647083ef0afa 0x8fc3a587c5106d 0xd640d285c3069a 0x19cc29f8dc6834b)) (q (w 0x1a343e2cce90cca 0x1e6400c894b0fc6 0x8fc5f7874b0f2a 0xd341c383930442) (w 0x46c1ac88b70696 0x2b3c47081a5022e 0x3cc40c88df10be 0x223c3198877043e)))))) (q (q (q (q (q (w 0xe1c3e241a58c8a 0x1e543cc894b0fc6 0xd341c9822117de 0xd6445b813b0696) (w 0x18cc43b88df106e 0x1f160d28645111e 0x2b3c42fc13b106d 0x1e6c5628c5493cb)) (q (w 0x15f468d879b9ba6 0x210a515c6d907de 0xd32421c8e3116e 0x210c5f7822110be) (w 0x279447087c51456 0xd64322888f034a 0x22dc10f863310ee 0x237c0798819065a))) (q (q (w 0x87e2728eea834b 0x110621184411cb1 0x21ba202c30b0809 0x18ce4478aed17a2) (w 0x1f164f18639021d 0x15d4218c5230861 0x7ca421ce31174a 0x190443041f38b86)) (q (w 0x27964348d5310bf 0x1d1c515cea90e91 0x9a43a687d10c82 0x3c322878510a6) (w 0x3d0a55fc0130012 0x847264ae7801e 0xaf4587c04501a6 0x363c537832104aa)))) (q (q (q (w 0x1c9c38a86990766 0xc2c2ad88c10fce 0x9561c388530736 0x4c3b5835b1409) (w 0x2172502c00f0012 0x16a4501801704aa 0x2400988630b5a 0x5e14581f5001e)) (q (w 0x7cc82582df1331 0x21241b189ed0c86 0x1d3442e855b0456 0x5c2c98269157e) (w 0x1e145738133140a 0x2400988530c8a 0x29ba00bc4e9001e 0x281212ac39b1312))) (q (q (w 0x24009876b0272 0x7fc12a4989801e 0x170c3a4874704ab 0x4c134874d0b7a) (w 0xe1c429800f0012 0x27964f287469333 0x266443185b70b76 0x266600780090026)) (q (w 0x5c4cc86451099 0x326c6aa40179312 0xe1c4fe49899d16 0x217416f85391302) (w 0x21241b187d103e6 0xea20f9c39b1312 0xd6c7888fcd0c4e 0x3c00480130ed6))))) (q (q (q (q (w 0x7cc148c2910516 0x19143c2801710b6 0x7ce0098009001e 0x16b42d48607168d) (w 0x7d40f988630b6e 0x217c007886d002e 0x9a414841f390da 0x21b4322878510a6)) (q (w 0x21a40098009001e 0x121c4ed429183e6 0xa4440643a987de 0x7d40078e068523) (w 0x26262d98ad490b7 0xa44431885b13c9 0x5c322878503e6 0x24009880d10da))) (q (q (w 0x14ac2184017801e 0xa4621d82b483e7 0x150215ac43f0ed9 0x14e43b644318e86) (w 0x1d0e1f684128a83 0x3bc001480d99be 0x2712001c30b01ce 0x39c6ce485b88ae)) (q (w 0x26662988cd690c7 0x5e24f2c461080d 0x33b450b49ed81c2 0x27f64b185f712aa) (w 0x397a502c0491805 0x32c473d49e193c2 0x1f1250bc4870a32 0x177433047c581da)))) (q (q (q (w 0x24d43b0817a957f 0x31ba102c20513ae 0x1c123b0c1d105e2 0x3aca4cdc6ff1336) (w 0x12fa356c3390d5a 0x183c78d4ad58a52 0x1e12573c28b03ea 0x2400986451aa6)) (q (w 0x110c2ba4b8d801e 0x16ec5c687469733 0x183c4c4874915ce 0x24009828b03ea) (w 0xb5430c41f5801e 0x4142145c5d70bee 0x3c424c4c7d30f16 0x1dac3e6835919fa))) (q (q (w 0x214c2fb82691756 0x21241c381f50ee6 0x3c00480131aa6 0x2400986450f0a) (w 0x15d20fac85f001e 0x7341dd45218a42 0x7340f8485385ea 0x217e6b18b4683e3)) (q (w 0x4c00481f511b1 0x5145ec41f5801e 0x2e3627284d495cf 0xf24415854911b2) (w 0x4cc4f84bc383ea 0x13a446c49f189ce 0x7d41e484db17c7 0x39940e88ddf12d2))))))) (q (q (q (q (q (q (w 0x1094214842f1786 0x377a5e1c4c103ea 0x14543324be397c6 0xc2c1c38d94984b) (w 0x326e2dd8fe098df 0x1dca205c40b0b0d 0x326e0fa8c9b1d82 0x24940af80e51409)) (q (w 0x313c0398fcb15ee 0x294c64d874705e2 0x1dd43bc86bf0dca 0x1d2c24385650f02) (w 0x268429884e11cca 0x20ac0a284dd09b6 0xf2421783bd065a 0x13040fa84250852))) (q (q (w 0x318c26e4a059786 0x1c8435c8cbd0a62 0x7d41e482f10772 0x28143b5839b1786) (w 0xce4031900e95ef 0x1c3c0af84d1181e 0x19143c244d18d72 0x44c270874b1292)) (q (w 0xf2429884dd20be 0x1dac1cd8bc303ea 0x16ec2d3470f940a 0x19d44e985f50ee6) (w 0x13424a4c1f50792 0x2a6c73249d38226 0x1df44e984db09ca 0xb944a487e10fca)))) (q (q (q (w 0x1d1c3878cbd05da 0x28143b5839b15ee 0xf2421783bd0e5e 0x2f0c0fa84250852) (w 0x147455f470f91b2 0x10943878be29293 0x136c0fa842f0852 0x10bc3878ddf12d2)) (q (w 0x7d421284290792 0x34444e2470f8982 0x394075868a93a7 0x2bde74b8660940b) (w 0x16b42d382d70c15 0x2d8451a87c485af 0x1464147460b80e6 0x28d60398e94851f))) (q (q (w 0x1d2a5e1c5190abd 0x19046334be38c86 0x3c347638dce98c7 0x2a8264dc5150a3a) (w 0x18ec64d83eb1d5a 0x16342c3820103f6 0x1c5449f873b0f1a 0xf443ad87510eae)) (q (w 0x320c397824c9937 0x10bc21284290e1e 0x354c6314c8383ea 0x19143c28c830e8e) (w 0x7d421784250852 0x121c6588a1098c7 0x318e6318be29423 0x171a641c5f71c2d))))) (q (q (q (q (w 0x16be2d785a70482 0x2b522e3cc6311b1 0x29d474f4ad589da 0x1bb253ac4a5096a) (w 0x1da2631c91d1e0e 0x36aa65ec12b026a 0x1d43b44cd78202 0x38c3414cdf80f6)) (q (w 0x2d660e68b5899db 0x33f6333897717ed 0x2834192863d0f9d 0x1f3e0e98b34864b) (w 0x28364c689351931 0xa2603480630511 0x410a59ac51b0acd 0x11940624c9987fa))) (q (q (w 0xe1c5514d11819e 0x12245b587ce9a67 0x8ac1f7833a96d7 0x355617882b28677) (w 0x276e29b847713b5 0x18c119869702bd 0x1e6416085a08467 0xcfc38886ad0c72)) (q (w 0x4741188cd90732 0x1e343ea8baa8463 0x135219fc5d71a8a 0x57a1ccc5a708da) (w 0x92a236c063008a 0x1494005405780ae 0xff45b445a18a5a 0x1ab62938e628d2f)))) (q (q (q (w 0x37606c80dd0331 0x68a5b4c1d71ebd 0xf6a1bbc19b06ee 0x150c26c4d45886a) (w 0x124433b85709ac7 0x2b560818ad49b3b 0x28f42a882cb1e15 0x13bc0b94551813a)) (q (w 0x32743764dab86b6 0x4b426d4dcfa026 0x385e29c8aae9bbf 0x141c23184431e4d) (w 0x15944948b529c47 0xe4c3a2882e9253 0x39664d486731112 0x22f26a7c3dd1a9d))) (q (q (w 0x125c4ae4e638736 0x2d32745c5750af6 0x77c74584970922 0x34144d44e9589e2) (w 0x2f24295895c9d4b 0x77c2788e8b1d2a 0x171632085c49d17 0x225274ac899035e)) (q (w 0x227474a85b318fa 0x13c432e84a51d16 0x16ce7c38cfb1122 0x14a46a78f650ae9) (w 0x353e0ef84f10206 0x2f2c23a85291acd 0xbc46a788950bae 0x16cc1ae8e8b113a)))))) (q (q (q (q (q (w 0x2bb45c387f09a9f 0x3d947938bc90926 0x22740ef852b0a46 0x223c2d9835d1d16) (w 0x11d45e54d4f9a9e 0x22542eb8d4f1ace 0x3a2c44e835d05e2 0x124c79345b38b66)) (q (w 0x3a2c4174d4f8932 0x3a56099882e9d17 0x1b1e14286c703a9 0x3c9a5e6cbcd0fe1) (w 0x5e43288e0b0a16 0x68c0ce8029012a 0x142e07f81e509e2 0x1a5c4ce886b1121))) (q (q (w 0x148c3308f270fa6 0xdf4285850f0a56 0x175c321888f09e2 0x2222285c641112a) (w 0xbc4285889b1dba 0x5e2435c641112a 0x9fc3f8803503d2 0xd603f82df05ea)) (q (w 0x21ac437835d1ca9 0x19dc745486b89e2 0x21ac760c89d1cab 0xbc4285889a90d7) (w 0x22540a7835d144a 0x7945db450b8c82 0x227443584f10a16 0x35045f5450b9caa)))) (q (q (q (w 0x21ac72a887490d7 0x53c1ae8a250736 0x142c44b8641112a 0x22245f4899097d7) (w 0x2f84110822b05e2 0x197433b889d0dc2 0x2fa6320889509e2 0xd413d81f7126d)) (q (w 0x8845f4886f00fe 0x21d42eb86e117c2 0x2fac32e8677113a 0x225c320889509e2) (w 0x16cc41740358a16 0x190401a86590a17 0xc406745b38a1e 0x1ec24e8be982f2))) (q (q (w 0x21bc17787f103d2 0x2fae16f84f10fa2 0x21bc3f881e91471 0x2fac44e82f105ea) (w 0x1ec5e64beb89e2 0x16cc5f584f102f2 0x143c44a85d701fe 0x16ce76081e50c82)) (q (w 0x122c1be82d50c39 0xa43f881a305e6 0xa607f85d700f6 0x2c740d180950945) (w 0x226c2bd8e0b06fa 0x5e4512865905e2 0x2254278814f0052 0x183c2d980350c82))))) (q (q (q (q (w 0x1762014c0ff03ca 0x1f4c3c585870c72 0x105c82842d596f2 0x2224447839b05e7) (w 0xfa44488ded189a 0x175c3708c1b063a 0x16ec44b8641112a 0x105e014886f006a)) (q (w 0xb7c3f881e917d1 0x34e44fb84750916 0x1fc44b84170a62 0xa4437835d0b76) (w 0x190444a84f10bae 0x225a014cec1006a 0x142a01ac5b71d3a 0x105e2b4850f0c82))) (q (q (w 0x223a285c52b1e4d 0x2b5403888910632 0x3c9c1f287f10a86 0x382c23a8497093a) (w 0x1f4433b886f0af6 0xa4320889509e2 0x289a20bc1e5082e 0x2de43e6856992c6)) (q (w 0x190444a8417113a 0x35a44b088908b67 0x38407a89d10f0a 0x289445c8f8d02ee) (w 0x1f4c4ce85b31112 0x79420b889d16f2 0x225401484f1029e 0x2e1c43744178c82)))) (q (q (q (w 0x1d403c87f115da 0x5dc07a89d10f0a 0x190427881e51f1a 0x222445c814f144a) (w 0x22542eb85b38052 0xe2477846598c82 0x264444d85fd0702 0x3bc245cc39b05e2)) (q (w 0xb8c45c4a278bfa 0x1964321888f0bae 0x190444a8531082e 0x20ba171c88b1132) (w 0x6bc44884178a92 0x223c171886f1132 0xac2171cec10c86 0x13c46ad42b1a0e2))) (q (q (w 0xbd45e5465985c6 0x11d444e88950bae 0x7945e486410fe2 0x2c7632c82e30a1e) (w 0x2f2458e85231a9d 0x196632c82e303ca 0x196258ec12d0f09 0x4dc58e46599d16)) (q (w 0x3e5c4174b1d89b2 0x326c2d94b878052 0x2e040d785d910de 0x5cc07089d1094a) (w 0x2264445882f03be 0x227458e88910bae 0xa417186590cee 0x2e1c2788641112a)))))))) (q (q (q (q (q (q (q (w 0x2e1e07a8f8c8b67 0x22e444789d10891 0x222c2b984751796 0xdf40f285d71132) (w 0xe6c4c885ff1136 0x13c4171814f144a 0xd741788641112a 0x196433b889d0b66)) (q (w 0x223c25285d88893 0x175c224850f0a52 0x19dc44e8b1d1122 0x190444a802905c6) (w 0x25ba014c65909e2 0x3a3c3ba42e38bae 0x3e9a224c4870ace 0x417a2d9c4891646))) (q (q (w 0x196626c8143027a 0x1bde38a87970ded 0x25be2be8da10b39 0x274624884971e4d) (w 0x15e258ec2ef04bd 0x150c6a74b2393ca 0x142a5e6c5750af6 0x79c5e685231afe)) (q (w 0x14447c3450b8fe2 0x225428580291022 0x2d342ba450b8c82 0x15240ed8ba51c62) (w 0x142e285889d105e 0x36ea39cc7391985 0x8844fe4b4d8a1e 0x5145df459f8b3e)))) (q (q (q (w 0x232e23588ca93fb 0x27cc3c5840b12e5 0x102e2be87cd0fa6 0x6da5dfcca10ea1) (w 0x157c44a877512c6 0x2f362438519142e 0x258c5bc81b71129 0x17243bb87751296)) (q (w 0xf54034841c97d3 0x294c0db8d31112a 0x1de449f896308ba 0x121c44c888b0eea) (w 0x6de5f485130a36 0x2fa628c84a51981 0x1464535ca6b0abd 0x31361888a2e97d7))) (q (q (w 0x326e1f48aed15b1 0x19c43f386f70fc1 0x328680688c48def 0x270e29885391385) (w 0x3dda5e6cbcd111d 0x26243304cc3850e 0x34e60c181c49313 0x282a174c2e90c39)) (q (w 0x2b5c5bc8a0b8c72 0x350644a8aed0bae 0x21ba6f6c6071e4d 0x37b45584e55835e) (w 0x11d42bb8e310a46 0x1cc44a85310632 0x2f9c33943199022 0x1a4031868697cf))))) (q (q (q (q (w 0xf9632383e49bdb 0x131c49780231e09 0x263449f84b7096a 0x14e42af87770eea) (w 0x3a5426c4e8b894a 0x16404e81c09d83 0x175c5e54ec993ca 0x1fc417a8641112a)) (q (w 0x11d44e88d4f113a 0x224c291889f0a1e 0x18341208b7e9797 0x3ba4444835917b6) (w 0x170c182862f0bea 0x18bc32086328c5f 0x258c52986610baa 0x1ddc3ba87791296))) (q (q (w 0x13842b3849f0942 0x155c221850f08ea 0x227c5e581d10856 0x19c4160803e8c5f) (w 0xee4607833d02be 0x1c9c38a86bf12c6 0x223c61687810eea 0x641c483810a4a)) (q (w 0x2224217839b167e 0x44c4178145027a 0x222c3178da709b2 0x143c23a884d1132) (w 0xfe5e581d11c46 0x14e44978525111d 0x72405f84a08c5f 0xe4c31781130386)))) (q (q (q (w 0x20bc49f89630ce6 0x224429c85630eea 0x143c23a81d1007e 0x2f2c2ab84431c46) (w 0x3b0201fc5090856 0x13a46ab456389d2 0x18bc74588908c5f 0x20444178525111e)) (q (w 0x388c2878475007e 0x135201fc89f1796 0x190c2974bdb89c2 0x155c221803f1aaf) (w 0x271201fc89f1796 0x11945644edd9246 0x72405f81c288cb 0x119479384a10a12))) (q (q (w 0x20bc29c86730726 0x110c7118b530226 0x258c3c086bf0aae 0x11d428785670eea) (w 0x225205fcbcb03a2 0x190444b8539176a 0x2f2c2e186211a32 0x119644f8359007e)) (q (w 0x119424f842b1aad 0x159c3ba80bf10de 0x110c287847503a2 0x222444f8bcb0aae) (w 0x190c745888e817f 0x2f2c2878475017e 0x2a1459c40bf913e 0x2f2c23a850f0a72)))))) (q (q (q (q (q (w 0x2f6c29740bf817e 0x127c652842b08cb 0x11842324ac98886 0x1962232c4430856) (w 0x20bc07081d910a2 0x3b04089881102b6 0x1afc426865b09b2 0xee2428c5670f02)) (q (w 0xe6c77484d10582 0x18bc0a288111112 0x22644458113105e 0x258c3c087270ef2) (w 0x18ca268c5670eea 0x2f4696816b04fa 0x18ac0ec81c11d92 0x21443bc8a530c42))) (q (q (w 0x1424250866506fa 0x1364274881109ba 0x1ddc4a58e3709a2 0x2b2431285250ace) (w 0x3c9c23a850f007e 0x388c5e5855708ca 0x2fc448889f0886 0x158c408403f905e)) (q (w 0x224401f80bd83a2 0x388c44f8bcb017e 0x2fe0f48e5c807f 0x20ba232cc4b19b5) (w 0x153c79344a18a9a 0x4f43c245098a9a 0x13541f485988ac7 0x25422645998c72)))) (q (q (q (w 0x18961e68b2a8c43 0x19ca315c5b11931 0x1d480142c98592 0x107402083fa8c67) (w 0x76457343fb8826 0x14ec23b855e90a3 0x2b9e03e8c1e9593 0xfe2bc803f0ae9)) (q (w 0x3ac595c8c50969 0x2f2e09f834c976b 0x18044908cdd160d 0x14c452c4bdb8a72) (w 0x307e26d84d907d2 0x2db264cc643113d 0x334c624859d0bc6 0x24d44a589f318a2))) (q (q (w 0x2db62be87770eea 0x175c652d04f0f61 0x40c4f74cdb902e 0x162c56c820693df) (w 0x1bac49a8a530d9e 0x180c3bb87790702 0x33142b08aaf0546 0xa8e2be81d112a2)) (q (w 0x158e41781430ac5 0x29da4a8c0512005 0x2e545834a778a4a 0x262e292898a99bb) (w 0x1fd26abc08f0d5d 0x37ae12085b91bd6 0x2b6462a8cd11231 0x1cec3c08c510b16))))) (q (q (q (q (w 0x1adc35d86bf126a 0x37b458349198afa 0x1ac61cd86b098a3 0x31562fb8ca50c31) (w 0x263444a85d71dc9 0x175c5414ca5926a 0x2a0e49a898d07a2 0x14fc48e843f0de1)) (q (w 0x19bc33886630cca 0x1a644b187d91bc6 0x3a46764e238dfe 0xdd41548fd899db) (w 0xd3c02981be9c6f 0x2c840ae4e8b8302 0x12ac62d8bda9643 0x162c49084cd07aa))) (q (q (w 0x24d4525879719a6 0x15f429c87df0fc2 0x16fa216c42d07de 0x1142558bdb07aa) (w 0x248470c84cd19a6 0x14e41f7842d17de 0x294c52587df126a 0x40842be87e10f2e)) (q (w 0x1f843cb88150b26 0x2041b19010885b 0x1403c87588b17 0x16ec27486451c0e) (w 0x1d660a28c388b7f 0x374a3cbc14509b1 0x24fc26684c70c72 0x2342264bdb93e6)))) (q (q (q (w 0x171c3a6408d87be 0x30e62018ef88e9b 0x30520fac1f510d1 0x2d445fb48699476) (w 0x2d460a2882c9477 0x32605284930191 0x1bf625385150df9 0x3c6260ac12f2031)) (q (w 0x127481f4dd38c7a 0x15942898e409c0f 0x2dea720ce3f0ac2 0x3a064e3813f1d02) (w 0x38f25dacbb50979 0xa743314e3d9ac6 0x12e2760c3890766 0x2a3419e45058a0a))) (q (q (w 0x712546c4a5023a 0x1642044ec98302 0x32f609c8cbc8813 0x18ba4fec54913f9) (w 0x7847e9462f8a9a 0x3bae09c90409dcb 0x27ba77cc5b12085 0x170c2c549ef89da)) (q (w 0x9a66ae82688b17 0x31ea1ccc3fd0731 0x18046f04c7b8b9a 0x2f660ec8bd89abb) (w 0x1102421c84303e9 0xfac4ed4441888e 0x276e1e88a0c888f 0x3d82506c0091bd5))))))) (q (q (q (w 0xbbc58f4de185de 0x31ae0718c6a963f 0x18a20e7c1cf0b65 0x46411945b39b06) (w 0xa2603982888467 0xa314c1d316d5 0x76c7974003902a 0x148c2a28fb696d7)) (q (w 0x1ba482e8e009bd7 0x3392700c6030b9a 0x3bf42104ce58712 0x45c08e8d1b062a) (w 0x172c1418ce90236 0x11ca141cd1b0842 0x2c3a643158922 0x3c1e0c1817f1dfb))) (q (q (w 0x1eb4210853d0591 0xf24684876a8593 0x125c2488c668f5b 0x57c08c8f5a9a13) (w 0x10846f68f1182c2 0x3a8a78dc53b193e 0x3d6c4664ea388fe 0x3c4403480630d1a)) (w 0x119b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6287759928510736227634058669236230),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,1335320),(19,8412530502476195242009),(20,1121520014354227252),(26,41377110006454450292229714344147320873),(31,77379554490087313092378676),(41,113260906021007),(42,67102725648525156399890567),(43,8560329690579020873879),(45,549711874340248883555130851476),(70,71334740884036637108084869),(77,1216014784571498502),(83,6862963503626974257287),(85,68009715161149554038136982),(86,69823398966405338145874054),(94,75263823593752275607519265),(95,68010047175517984041123985),(100,68009715098090362155139208),(106,53332153114679),(107,155037179535383),(109,8191075032088595030158),(110,846764701010518156),(120,1918569481602930360324),(121,1121512867729973332),(126,7859128219301800099880),(135,1531279404348096532),(145,1992356458997481521156),(146,13135613059886018633764),(171,12101424437709265641493),(181,1121523314164293729),(189,11363649242107861958661),(194,783720904035360915),(195,122060556427411),(197,557135889458790364289495687303),(198,1491011),(208,8228238752157246062732),(210,9187505485982911357012),(211,999917328065290399),(212,8228238736213790589068),(214,68007944116079295816859781),(215,761166616981053492),(216,508960089374687264),(219,7160307138634435062750097428611097),(231,436899743067701265),(245,15089819494550180372486),(246,3579082725450534092808),(247,7969961814928152273044),(248,1261030437329993745),(249,123709890871459),(250,1966243),(258,15385071001762416197637),(259,10773132750418941878276),(260,10773348923201055662084),(261,10773348927599370608644),(268,101167217877125),(270,463924093772029977),(271,9187564039927041032361),(280,255044967753962742426009722905),(281,3800277004653611393031),(282,262460819745340580137078677510),(283,589386673847065438610858651662851745628200),(284,10847144912193109417990),(293,8560329690579020873862),(294,92915846799445),(295,1035923583082487942),(296,1035927981531652230),(298,3800484175735572308009),(299,886464203846024866999950450725),(300,1000345016164209719624771862536),(305,463924091624529961),(308,62129319632949),(309,274853822140296724579724247084),(321,562209610308822415826801113120983478362116),(322,1769972931565568044),(324,1022569605905532871670086443017),(325,508963389520183344),(327,508963389520486485),(328,180326148710470),(329,130868175544350745624223752),(330,102266259734690),(332,11807303344999421444116),(337,144296839433687198049925823801682605318148),(338,130870204740245898366582796),(339,2951794321361308123144),(342,9445818464106941382829),(343,101717107875892),(344,75264524615065277639630998),(345,175926021627952),(346,269902968640626434002379194434),(355,1477295581440581649),(356,8276168938333729681868740755030082),(359,34154368157531052645163016),(360,123709890871443),(362,4169450604949626593348),(363,1080991469421576390),(364,67103352950413652806238343),(365,131404458836150),(369,508967237811142736),(372,13577312604387119833129),(377,4169450606049742200894),(382,40047537162667575893057693577821429896),(387,508963389520461865),(388,115154353777909426801123369),(394,72846562295392469364818062),(396,1569455792651053513475259766314317431548045575438891122729),(397,508962289740324946),(398,1612350795918647383),(402,3394583748519789887508),(404,508940844431228945),(408,10920936384940078211079),(410,195720251220053),(413,3800421122591674408982),(415,508963389520183332),(418,1117016417277452433),(424,7181353014),(430,101715093651496),(439,136351724003460),(440,262462330902642123870004674578),(441,15384863813639971684378),(443,8117378134933868019852),(445,104466222637215),(454,103915996954786),(456,1116980129031184516),(460,1044962121640239311),(464,495452590638030895),(467,86871082541081),(468,34155954870293305093259286),(470,53332153114694),(478,80273342496835),(481,123625283051928447866822660),(483,1031444175731146949),(484,896305396087570564),(493,11953940565911115702276),(497,8523251547150365147271),(498,117111680180356),(499,125358554259588),(507,9445818460804647592017),(509,99143944944950097314693188),(514,26296424243129542303227924),(515,126457663250566),(516,126458401448087),(517,14056914439506230026321),(518,6937425968303602832920809016836116),(523,1013432526134738996),(528,15053020595190753755202),(530,923326993851793540),(532,932334193106534532),(534,14130669886754983174168),(535,986377388634980484),(536,262472306053458114634320543810),(540,51681207746592),(542,13429734148748914237484),(544,72846340956972236466946222),(546,9445818464106941358256),(547,436896997912608790),(548,4169428084752466296864),(556,1022572326136232493918474911748),(558,227056735150159),(559,128452427041132916653998094),(562,108210298300759652438523911),(566,1261029338288168967),(578,123314603042287727034376258),(582,1657386792527863825),(583,2271892347914856037619194541916176),(592,1004423127856742452),(605,32644649999299481734447124),(609,272377941987911969985345806358),(615,1657386792661942313),(616,338958127891301509864774840873287300775968),(637,7748142940296344128765738736795692),(642,25692699239116721896062996),(644,8228216242956611608628),(645,77380439947313652381941812),(648,508962288934526993),(656,77379554490088964776173728),(672,2150170654705387399023387805843522),(680,37222724788102937235504225288597864583),(685,53330005368870),(689,968372886065676340),(692,27717787703),(694,4401807827395076979691941702762632),(695,1116980129165262980),(703,1044962114592628775),(709,9187564009137426866321),(710,1603343596529418276),(716,108207052182773762571952211),(719,8377521586993607936938200231764038),(720,121510330744965),(721,8301953676907440758934),(727,74962256325246109626187959),(729,69521204589642911155667092),(735,616563963442894801631710593177),(738,1121528264248836264),(739,80273342496881),(740,1585329197751697495),(744,51682885427225),(745,454914145604223036),(748,486444291267928146),(755,13429734148748914294828),(760,131957302001836),(761,130307430383788),(770,13503521126143398363182),(773,3726625137997465829401),(774,131407076245678),(784,8707854109071898083461),(786,1531277205324841037),(787,716156463525953590),(788,436899745416683537),(789,1085494519158989007),(791,1121516718168203417),(793,62870046294220767264604295),(799,235302065684530),(806,4169428083102863474758),(810,28317776302989068642130713966038496449290116964356),(812,8191327264454925869188),(820,1711423389912637500),(821,208914457788469),(831,1463706163987136516),(832,27808430166941764950327304),(833,1769950938648330244),(834,69292256807205571728195901653097193508),(835,1787965337157812228),(836,1751958533056086060),(837,1823994134176776196),(838,1842008532686258180),(839,62129320009815),(840,1481746407194722384),(841,1071984270166900942),(842,12654930343813439741990),(843,1040455223477985487),(844,3547445),(845,2287666511357753475104),(849,3481873),(850,3547409),(851,262471398731606831842753298436),(852,193520556802065),(853,508963386902937641),(854,77380144799408472895103136),(855,72845418376549429549342860),(856,1441205210763829265),(857,10293760624173689438274),(860,3449113),(862,3514649),(863,3547417),(864,3219739),(865,3318043),(866,3350811),(867,262472304688200871703444914192),(869,3318049),(870,3350817),(871,3252517),(874,3252519),(875,3800421137435417001991),(876,3350823),(879,8117526762517664358547),(880,197369921331301),(882,3547433),(883,15237289861050295271450),(884,14352044320389790793794),(885,1783483730447679532),(886,1819512527466643500),(887,1842030525603495980),(888,14942340130748496445506),(889,18610368442077862137924355328336510980),(891,495452588020785190),(893,77380439978843247752970392),(894,1878052727767605274),(896,2531609),(897,7674638263316085088398),(900,262463237929061735117369688068),(901,1661872247662780441),(903,968354193227153521),(905,1819512527802261548),(906,3547447),(907,218259904036963),(908,229254751731762),(909,30527664611779644701933609),(915,3547457),(916,3318085),(918,11990861078954968186946),(919,80273342496875),(924,1481746407060275241),(925,3481929),(926,6789163014883583901829),(928,237501088940082),(929,1477237307995709508),(930,1121500773102117017),(931,756685010740740136),(932,1026900988382969956),(933,954843394345042004),(934,131951194325124),(935,175934678671392),(937,15384967400829514850329),(938,1265544484197122068),(940,8523364137141049565343),(942,3800484190580992409622),(944,34155733257130951447838728),(946,1724939137335443543),(948,963850593599782998),(949,819735405523927094),(950,262472305979671137239970709570),(952,131407076188334),(953,1035908187637710950),(957,34156213124709237045723168),(958,3514721),(959,684627416702812184),(961,1008886589873487968),(962,810728206269186100),(964,15385071001765033975876),(965,3449189),(966,3481957),(969,31133566489239492101455880),(971,999917878961954975),(972,3481959),(973,48851218183378343652283336667714215941),(980,1441184868859060241),(981,15385039458423552778281),(982,534855082711522775972787028022),(986,3481969),(987,51177427936563469212387987540404125700),(990,227055728476210),(991,51177427936563469212387987541813526534),(992,136354073264332),(993,1116993323170717828),(994,12544240880417660805145),(995,9445746396616224137249),(996,1035890043883544624),(997,1044962120432017577),(999,1441205211099373585),(1000,1121528813467279513),(1005,3137845),(1006,62129319952471),(1014,77380144857964065217847501),(1018,6752283041383941660822),(1019,4169419074803962888260),(1026,3984951637365066612804),(1030,13209345994085242626116),(1034,548888),(1035,202317723639825),(1042,11363649245956354228265),(1045,86871217586308),(1050,118207768879236),(1057,77379554490087315441213600),(1061,9445854489604955381913),(1064,67103315912816914985115793),(1065,1441214007192264721),(1066,59152694578462176571797440854736879652),(1067,77380144799408473028944017),(1069,2150170653798176453410861072367660),(1071,77379554481079015601078406),(1073,14647097636781151133702),(1074,1035926876180766772),(1075,423386195876323335),(1076,1445681871416754201),(1077,4058747622507218919465),(1082,1080990366486618164),(1089,3578871034825289179144),(1094,6752265019837868179496),(1101,508962287257051184),(1104,8892253978219376681096),(1105,423386199433396246),(1112,4169428084750318698521),(1116,2292174759029775681033670549159977),(1118,508963386902937648),(1120,25637543998),(1122,32039670540121858879045636),(1124,1477242806694608904),(1125,15436669071),(1126,123622995615119366364069913),(1127,27808430103891370167156756),(1128,27808430103891370167140360),(1130,3579082725450399875080),(1132,136349240836228),(1138,169328750534692),(1145,1396149973305188390),(1151,210013633912911),(1156,15385039467769401614361),(1160,1013428127954239647),(1164,25668804585332623266468731510910742423592583299097),(1166,222108462866476),(1168,1540287703718486098),(1169,12618036870511105556559),(1170,1333091880732508185),(1171,25637412974),(1172,29319919473851127208026134),(1173,29319919527889374464344072),(1174,136349105725449),(1175,1540282755446382614),(1176,436896998315450390),(1177,463918594066292761),(1178,3416421),(1179,34156213174254881670037540),(1180,25637544159),(1181,11363577188362718978073),(1182,11363577188362450542617),(1183,3383639),(1184,2810185),(1185,3800452665382459850760),(1186,3383607),(1187,18740379517029239962648584),(1188,208914793275469),(1189,3416445),(1190,14020966698481579565088),(1191,486442092378947664),(1192,62871485144765414771884167),(1193,454916894987231264),(1194,210014305050686),(1195,2810137),(1196,436896996302168086),(1197,186923755462741),(1198,1013432525396541492),(1199,1540282755446104086),(1200,1531274456680013844),(1201,3383679),(1202,3137917),(1203,6936791011218947203212),(1204,84122774044758),(1205,9445854489604150075545),(1206,3121521),(1207,31133566412668950641164313),(1208,202863922249760),(1209,1612349146651205702),(1210,1932099771653857362),(1211,3121473),(1212,34155954870293305429254226),(1213,3137889),(1214,1724931989905735712),(1215,1544781406935744532),(1216,27716730942),(1217,21542715454),(1218,3121461),(1219,1616848896913981462),(1220,486445391383593045),(1221,8080633258977015267468),(1222,3416405),(1223,2892117),(1224,508967237810896944),(1225,212951379493209001652161396740),(1226,2892097),(1227,1445708813008764960),(1228,118761684983879),(1229,11400551763843150684201),(1230,3449173),(1231,25692699239112873404039188),(1232,1121520016703086742),(1233,23019241566),(1234,29319845709414273399390228),(1235,4169401061503286976544),(1236,25636356151),(1237,8523364128893101547655),(1238,3137857),(1239,188023401308247),(1240,60477300670496),(1241,1715931938080702534),(1242,7010478905023045746830),(1243,1445688469291827220),(1244,175925551824928),(1245,8191070525740457050254),(1246,1540353675020132434),(1247,1724940787072729168),(1248,3023207),(1249,7969885251531302494260),(1250,262470492037476332793191841836),(1251,968375087236718727),(1252,101167351906367),(1253,9150670551779823460556),(1254,7221379674953011468425913254453316),(1255,92369782513704),(1256,8892344073304956895284),(1257,487303126926414804873430394193598350737452),(1258,508963387439824934),(1259,3416373),(1260,2150185508172285532135217745305620),(1261,1878056576125411364),(1262,180333933281288),(1263,436896998315434008),(1264,4169459609947844509728),(1265,3726683702385613021204),(1266,126457864577158),(1267,1035949974583173326),(1268,3514709),(1269,10805780576),(1270,7969822190145161461781),(1271,1013427024415604872),(1272,1013428126947205273),(1273,3383655),(1274,2941285),(1275,508966138433749040),(1276,15384967400829514850324),(1277,508967237341282352),(1278,1013428127954034847),(1279,1612349146651058246),(1280,8191340745017036816526),(1281,131957435981998),(1282,14942245541958624911366),(1283,2951794321361308139528),(1284,1715904446934171668),(1285,1715930838434734148),(1286,596756921153905564072180588677),(1287,414364154623983636),(1288,508962289740324934),(1289,270246217769025556),(1290,50581092057124),(1291,508962289740398677),(1292,3136189716049103593478),(1293,59379936641084),(1294,3121463),(1295,414364154758316070),(1296,8191210140077684605070),(1297,72845455265533977341075592),(1298,1121498015665127448),(1299,2292187139941325809354706210111532),(1300,277331515939669825596911108140),(1301,564544788650871282852390412329),(1302,270246217567748128),(1303,2150098843603716459575852614696964),(1304,50581696118816),(1305,210014305050718),(1306,10330559516385485201430),(1307,18135842865286575351300104),(1308,7969822195093433688197),(1309,34154368198067297917779976),(1310,554661822473859659052858130574),(1311,20871741500),(1312,1540284404713701427),(1313,14966907031),(1314,2271904730338006202848682145497134),(1315,423372453524684838),(1316,188022998622275),(1317,3449175),(1318,423386199433461815),(1319,262463237744567271133242507268),(1320,72846082666534655126773920),(1321,3449161),(1322,3579091732649654616072),(1323,1333121018059104264),(1324,3579091732649788833800),(1325,3137847),(1326,231452566929416),(1327,83572547723273),(1328,1032498819066746063026261762116),(1329,117110270582931),(1330,3449129),(1331,486442092378849357),(1332,27985150012),(1333,436900847076114492),(1334,436899746759016480),(1335,1387141674270367780),(1336,42540184515161372426549391290252247202),(1337,13134536697925339521029),(1338,3800443658184346435652),(1339,122060489269407),(1340,4169419077553211539488),(1341,1396149973036736550),(1342,13134536681430517702697),(1343,436900847075967008),(1344,67102098387169056237207694),(1345,1878063173799157780),(1346,1724931989905834064),(1347,968374535400382488),(1348,436896998315491350),(1349,3514711),(1350,26297272838396777641328665),(1351,824242304827154456),(1352,10920927384338698674214),(1353,155035032051733),(1354,170427993727014),(1355,12987985061900783452168),(1356,1531278304836354068),(1357,1585329197751713824),(1358,3984933619668022165536),(1359,99516473852051),(1360,1540282755446382662),(1361,2287666510258040504352),(1362,2287666510258040471572),(1363,1585329197751697440),(1364,1585329197751697433),(1365,1477242806694625288),(1366,5192910944804581875748040917319765),(1367,436900847075950624),(1368,77380144857964065150599372),(1369,59377789141024),(1370,59377185062944),(1371,72845455256526777146785932),(1372,9445746394413442785361),(1373,1031445275444158597),(1374,1607818055877165076),(1375,208914793332813),(1376,25502294061),(1377,208914793013293),(1378,3514697),(1379,2695465),(1380,193520556802127),(1381,1585329197751713809),(1382,986407080079646870),(1383,1121523313090568342),(1384,1531279404817883156),(1385,1477224662940590105),(1386,123709353918617),(1387,1531279404817883218),(1388,1477219165248233497),(1389,1531279404817883187),(1390,136901278072884),(1391,187474316664924),(1392,238047958835222),(1393,414377898989232148),(1394,136903559774294),(1395,7674638261117061832837),(1396,50583239565332),(1397,53332018634777),(1398,1026919676791791668),(1399,25502122037),(1400,50583239565337),(1401,77380144857964065150337196),(1402,549700692219197857197966221462),(1403,940868585405899398611923845166),(1404,1026920776303419446),(1405,208913383923781),(1406,9187518997881305768087),(1407,1531305793096949828),(1408,2150190453584585897409895756611588),(1409,6641584521856076283929),(1410,486439342995816468),(1411,14610298737421724516418),(1412,486439341317816352),(1413,1477236208819634246),(1414,25636487227),(1415,252559716987521837670137520149),(1416,208914457731149),(1417,756695457309204614),(1418,15975263202941212065817),(1419,10920927384338228887577),(1420,34155733464315227883773977),(1421,1481731012152557588),(1422,1333088032240312328),(1423,279245718563242001),(1424,10330933365181262250004),(1425,633894821650777292973083459718),(1426,1121500773102297238),(1427,1032474032692833213354074456110),(1428,1265558230038773780),(1429,6896281736338326593711902633803780),(1430,3481897),(1431,14508622639543973983731720),(1432,1261030437799796756),(1433,1265559329550417942),(1434,1585320400517701664),(1435,124830151204892793897754711),(1436,210013231177783),(1437,136354543149262),(1438,27808430166941764950343700),(1439,50581561860128),(1440,10330424401798990340103),(1441,2629913),(1442,1540278906014343187),(1443,117661570228358),(1444,14093816931553764818988),(1445,23958749244),(1446,9445746397711977652305),(1447,1540278906014556182),(1448,968374536474124328),(1449,1261030437799796758),(1450,27985281116),(1451,508962288934813732),(1452,28412966809687126649782289),(1453,1157562006184059030),(1454,10330415389651463372805),(1455,963862685744357416),(1456,10920927384338228887560),(1457,436899197473046560),(1458,87421241950355),(1459,1657386791655301168),(1460,999920074226868371),(1461,8301845569623112196117),(1462,480496316452647541418273238008299078041655),(1463,7969822186296669536401),(1464,454914144463069225),(1465,1013430327178879174),(1466,860283196406923411),(1467,2941225),(1468,208914793406556),(1469,972895730301067411),(1470,75263602088697212062343316),(1471,72846340961482432291725478),(1472,102767107193236858792738836),(1473,109413756493959),(1474,846777897162416149),(1475,9187491959788853706899),(1476,3984951637364395507720),(1477,33551491928950896100589612),(1478,1121520017173307590),(1479,123707139039284),(1480,16710983780),(1481,15237289858300710666247),(1482,14647012062339038109700),(1483,62128246087728),(1484,77379554490087315038904480),(1485,196820165517379),(1486,1657386792527913008),(1487,210013231210558),(1488,3726683706234373513257),(1489,77379554463065167451390111),(1490,77380144799408473029337248),(1491,9445746394416664912032),(1492,9445746396066469306528),(1493,208914793406524),(1494,130857386434599),(1495,15238051027663786270742),(1496,127001042673703),(1497,101167352037399),(1498,6896281736338326593711902633959430),(1499,7969822190145161576581),(1500,9187564043226247266488),(1501,101167351193623),(1502,8117504253864033755205),(1503,22885023806),(1504,846777897163235461),(1505,1585320401457291344),(1506,1035945576267300947),(1507,1080981565830127687),(1508,77380439947316950446899353),(1509,968375087236694163),(1510,75263454501207980819333172),(1511,1477224662806372369),(1512,1477224662806372377),(1513,828762946817564807),(1514,1040432681274491015),(1515,1612349146651090982),(1516,67102135271651103913197713),(1517,1022627332297918447693611843624),(1518,101167352111254),(1519,508963388580306952),(1520,1612349146651205670),(1521,1121476580557750356),(1522,131951059410985),(1523,423372453860212768),(1524,3579091736499086163988),(1525,436900846606352444),(1526,72846082459336082153635976),(1527,1612345298226176038),(1528,136351724019863),(1529,71939277558301698171330705),(1530,130568157919433757775233056),(1531,1441214007192395808),(1532,12101573072442370629639),(1533,3023129),(1534,968361341395042451),(1535,118208171507859),(1536,118209647992979),(1537,25994340335139282386731012),(1538,2287666498711490576404),(1539,26297272770837833415049236),(1540,436899197338763296),(1541,1531277205727518788),(1542,1396163717401862163),(1543,1396149973036507155),(1544,1585320401255964704),(1545,13208332681418425950249),(1546,55616491376532992417734791),(1547,508962287793610760),(1548,1117015317564457119),(1549,1612350795918647366),(1550,15680241424942858838024),(1551,65289927034734946329821192),(1552,12101519022650443505689),(1553,11437373169107428777991),(1554,208913316880444),(1555,3137817),(1556,1603343596663906372),(1557,3210116307782828728345),(1558,1585320400853270560),(1559,25502244924),(1560,14020552433290116235324),(1561,7969961827575153287318),(1562,31133566412661804285370376),(1563,25635987503),(1564,1044962121572868231),(1565,13134568224769045602309),(1566,22012256297),(1567,3948067158065498464297),(1568,1396146124343336982),(1569,1540287703248216083),(1570,12617964804669589348377),(1571,229254953082957),(1572,25502122043),(1573,1612345298024325127),(1574,2150098842696874520912291057254404),(1575,10330559509787811454981),(1576,262470492037476332790977019913),(1577,25636462686),(1578,4169450606049742061616),(1579,1603340847750348851),(1580,107606942186589563183054925),(1581,1612345298225651719),(1582,21475319840),(1583,1477234009393643528),(1584,13134536695175419764772),(1585,122115601602514899060604972),(1586,1333088032240345093),(1587,1026940575633997924),(1588,10920927381589449711621),(1589,3209972179399069605907),(1590,14508622630532926236950536),(1591,279253417023766550),(1592,968378385771577503),(1593,45199228300413280565343183557747605510),(1594,49183504813245866964854251157456994308),(1595,968378385771470887),(1596,2271899778577775274351287710793772),(1597,33854018585804027250196524),(1598,508962289404780626),(1599,1819512527466668073),(1600,1085495069048758447),(1601,1612350795918622807),(1602,29058621472),(1603,6174498848),(1604,2287612460464636952584),(1605,4169243416824295890964),(1606,5192910944804581875748044407046296),(1607,886432171481282684980134993958),(1608,25637150814),(1609,7674638256168252850309),(1610,8892262976071775912072),(1611,279245718563225617),(1612,14295662644),(1613,812157581885542330198846152729),(1614,14942340134597927993410),(1615,14610298741271156064322),(1616,59152795997940253175832060721264664582),(1617,101167351906343),(1618,126038929220832764056993812),(1619,1585320401457291296),(1620,122060220317767),(1621,29319919473846178935898120),(1622,1040450275608019079),(1623,1117016417612955807),(1624,1878063173799256149),(1625,33249260460539738191224854),(1626,72845455265533976401526924),(1627,270246217769156630),(1628,62128581353504),(1629,209460992016416),(1630,824242854582845526),(1631,136905304703076),(1632,29319919527918515347783700),(1633,574473093789347045242962256038),(1634,495449291633688608),(1635,8117490733720645304465),(1636,72845455265533977341075596),(1637,53198639737299335484866695),(1638,1441214007326769193),(1639,4169419077552741720105),(1640,12987985061900917964832),(1641,195719848542285),(1642,4058720597062372016160),(1643,8301863595016805597320),(1644,1396172513025081391),(1645,508963389520248849),(1646,2150158270771006118240176891420676),(1647,7895895594564756512854),(1648,126451421151299),(1649,1117012568382750917),(1650,175924880547857),(1651,436896998315450393),(1652,25502253109),(1653,1585320401456857105),(1654,14499438108649850052614),(1655,508966138433732688),(1656,557139212270719285252192338054),(1657,6235391356816157237298),(1658,229255758520380),(1659,75262384554053699334561942),(1660,208914457813083),(1661,123709487833241),(1662,4169450599999676424224),(1663,29319919527919614859411478),(1664,4169419078102967418933),(1665,999917878961954969),(1666,25703448636),(1667,65288783476248604302254213),(1668,8892357587952733921380),(1669,1035946675980648595),(1670,616566683415303966505468895344),(1671,7969822189595405721735),(1672,7637744768020833730696),(1673,7969822190145161560199),(1674,1010265461698437987236542169120),(1675,756688860038086696),(1676,1121527164670107745),(1677,15089828501747556081668),(1678,1121496924274548889),(1679,56631359103061),(1680,8486258931975945101352),(1681,6789122479188201316485),(1682,6752265023136403062824),(1683,815243901531111464),(1684,32039854985043497655443502),(1685,49185168260547003370952711881441484836),(1686,1121527164602982497),(1687,210014304976975),(1688,56826646987983072070380302455355416580),(1689,279252317310844960),(1690,208914457518133),(1691,210028196233263),(1692,8191340761509778415758),(1693,3800484189481279455252),(1694,25569378366),(1695,210561845985288),(1696,102767107193251152913932340),(1697,3210102794234831904775),(1698,11953940565911451246596),(1699,552184128711348520985161769100),(1700,47834460708919),(1701,1387141674270367764),(1702,170427993702422),(1703,8302016732799110881332),(1704,18135842874288826065534996),(1705,62129185398825),(1706,1441214007326711849),(1707,72845418376556576442146961),(1708,188572754436151),(1709,9445746397716005191833),(1710,463924643528040470),(1711,15827698275141298602004),(1712,2695489),(1713,1013430327178879126),(1714,8302034753247350751377),(1715,9445854485756329459865),(1716,7969961814377993674887),(1717,153933305790481),(1718,968373436022988947),(1719,123709958086810),(1720,117661570228367),(1721,8191327264457945718919),(1722,557139516568425717738950090902),(1723,3579082718850914066440),(1724,1603336997177827369),(1725,1477234008655208465),(1726,1121528814003601508),(1727,77379554463065167384281233),(1728,2924853),(1729,118761685901462),(1730,1121518367436087446),(1731,3615931166605422510100),(1732,77380144848956864352092305),(1733,1261055726097432583),(1734,55616823417926319323906193),(1735,170427993726998),(1736,28991782972),(1737,100616455241791),(1738,2287666511357552099350),(1739,7969822186296669437985),(1740,1396163716932083737),(1741,202317723713553),(1742,75264524615086170844102863),(1743,1040453574142976135),(1744,1616830753696718873),(1745,1878054926186635317),(1746,229254684647477),(1747,122060287959175),(1748,9445746397715736666272),(1749,75263491408232769402355860),(1750,9187523510829600923783),(1751,202317723697199),(1752,30528513261094473547677716),(1753,1013422626436186257),(1754,9445746397716005191839),(1755,8302007711854148894868),(1756,8302007711854148878472),(1757,9445746397716004733009),(1758,15385025955320782168085),(1759,1441205211233689625),(1760,126457663250599),(1761,252559716987521837669197955076),(1762,84122639843412),(1763,15053034108739421585474),(1764,421967749342159458715783104809592705564676),(1765,131957436039345),(1766,11474266673745844420628),(1767,53171270007003704406999210261228101664),(1768,486442092378890272),(1769,1540278905007923207),(1770,495449291633631264),(1771,86871083065377),(1772,86871619936289),(1773,32039855016569794759639046),(1774,229254684647484),(1775,972895730300821651),(1776,184667377609375761),(1777,210014103625815),(1778,517280375147834833896466210006864568139782),(1779,67102098400679855119319182),(1780,5030592243528567713122289458528404),(1781,1153045214363517087),(1782,1787965337627672585),(1783,1035927981732978822),(1784,12685050031),(1785,210013231177790),(1786,1000287590490655056357805555744),(1787,117661570228375),(1788,1603336999258464292),(1789,20871757879),(1790,210021687107687),(1791,210014103674967),(1792,4237294052666326754645025088318999390646190124),(1793,1531277205459083284),(1794,14094433996180164452446),(1795,9445818456959444811921),(1796,123314344747336099095494722),(1797,9445746396616225054880),(1798,13134545706772720951337),(1799,2150158273491163044391430960373764),(1800,1265563178176782358),(1801,28412966877236173258014740),(1802,508939744919584785),(1803,436899747228778528),(1804,1612349146651205719),(1805,10846928735012546469897),(1806,1540282755445891091),(1807,1950091627557322772),(1808,1540287703248683030),(1809,93393578326355713534165036),(1810,229253879316557),(1811,65289927187903518518485139),(1812,136353803935839),(1813,8264857501485405077600),(1814,981897982155816976),(1815,26296571794562482562048004),(1816,9445818456959444689056),(1817,1657386790648406055),(1818,4169428084752600662048),(1819,105016045478050),(1820,262472003526792244406432153644),(1821,209461126332464),(1822,68010047315151562520797317),(1823,1585320401457225760),(1824,7139670653093635900657790280368160),(1825,119311306506264),(1826,1391626030229389320),(1827,1121515609998917656),(1828,131956831281231),(1829,136349710721158),(1830,252559716987521837668862312452),(1831,262463237744553761983627837444),(1832,1612345298024448007),(1833,25691961333321128002977817),(1834,6641305295930400342056),(1835,8412679160296561352741),(1836,14094433967587627614260),(1837,51177306242105847302383458256748167174),(1838,65288783422205408773849233),(1839,1657386792662081584),(1840,9187564043776003080376),(1841,508963386768678960),(1842,1008926177124515936),(1843,32039855025580842439712786),(1844,999917878961954963),(1845,8560118009301034123397),(1846,1067474069577007252),(1847,824258249356419222),(1848,8707908163811694452869),(1849,1044962121572753543),(1850,1918569482702643314692),(1851,119687567288493311217205314),(1852,10330320810210863775751),(1853,1873550777609060432),(1854,11437373172956055117849),(1855,1040449723704877209),(1856,65289927286984361131712659),(1857,10920927384338698674184),(1858,14647106646730057334788),(1859,968375087236694169),(1860,7969822190145161552008),(1861,510088727061914898415020589200),(1862,1657386792192319536),(1863,227056735281214),(1864,508963389520199728),(1865,1842030525804879918),(1866,968372886200049716),(1867,34156176199688194714189870),(1868,1873554076613664806),(1869,8486502191234995634310),(1870,3800484193329906098217),(1871,1477237308465479748),(1872,1657386792662114352),(1873,1585320400853245984),(1874,51683221012535),(1875,1540282755446136851),(1876,463926290647785513),(1877,13134545706773861802025),(1878,180326282944580),(1879,65289927187904618030112904),(1880,67102725612504056029503623),(1881,1441205211233648665),(1882,32040113316021723254480940),(1883,534850247008244319655849689222),(1884,9445746397715535364256),(1885,855784546662342809),(1886,9187491977934352736390),(1887,229254013558861),(1888,208928684621869),(1889,2150190453584401461496005454520324),(1890,15348082927576656674823),(1891,14647106643980540108804),(1892,8191210155471317229710),(1893,12581143367518601535526),(1894,1612345298024652847),(1895,130868507639794965915516969),(1896,10330568516986596392967),(1897,10330415394599735599109),(1898,8296352310013454361379438493581316),(1899,1720563079983022159),(1900,1531279404482338836),(1901,123314344738325600836091970),(1902,3813571725788089097428966604677465285943738412),(1903,25502195757),(1904,10330568516987066195975),(1905,10330361342607443001351),(1906,8301967182756440096913),(1907,202326246514785),(1908,25636487223),(1909,1121514518004293785),(1910,446468079719961639672241948649216935002116),(1911,25502244917),(1912,262471398990104467996261335084),(1913,56826646987983072070398316851113418756),(1914,1387164214124453908),(1915,25502253115),(1916,1085494519158923462),(1917,1333091880732368901),(1918,8855419053362740609158),(1919,1040432130981879958),(1920,1387137825308483604),(1921,10920963408737201324040),(1922,2619671858843062804484),(1923,8855365009064680710278),(1924,9150648037628500541540),(1925,59847953106111429574983815),(1926,14610298739071461736514),(1927,262470492369517728868474404903),(1929,41210611658986026706001381884588925076),(1930,1477228511097069575),(1931,684626311486185496),(1932,1540278906819895303),(1933,3122248623636678218382860445890884645110882322),(1934,7010591510957521100935),(1935,18135842811238431282331656),(1936,981897982156128310),(1937,614084758006532751171349897364),(1938,8412404431376664789092),(1939,981897982156111924),(1940,1914091971288031280),(1941,981897982156013608),(1942,6715425574331791884309),(1943,810734804546527253),(1944,115456216225864118448963628),(1945,1819512527668027438),(1946,8264952076524132671509),(1947,1603338098971279396),(1948,8855247886883912065045),(1949,8412399899736201928725),(1950,8412526029114077519893),(1951,10805780496),(1952,65288783422205408773832849),(1954,9187302802008038432921),(1955,131957435982015),(1956,1008890439170834528),(1957,2211017883516231720813688885796885),(1958,860288145685758111),(1959,549700692145365843807275499662),(1960,1387164214124494893),(1961,1062184593820167800035664404501),(1962,6789217066326187851929),(1963,75263602088697212062343304),(1964,8264965591174996852832),(1965,15089819494548301324294),(1966,210014304714799),(1970,8302039248048468779060),(1971,6789090952340602355733),(1972,11363685274753373192237),(1973,122115602805093648588161077),(1974,228702579818544),(1975,5050874653734763719376046192853046),(1976,25636356143),(1977,3579091732647842619412),(1978,2150145887743171664255145149112326),(1980,2150175607069896720337864199553028),(1981,1294388),(1982,68010047175525681025196180),(1983,1335348),(1984,15033172020),(1985,1116993323573371012),(1986,6789226072425796722838),(1987,136901277941812),(1988,228703116754952),(1989,12215107647),(1990,9187491959788853706900),(1991,226506979524625),(1992,14906410425567597207584),(1993,29319587441460051418726420),(1994,34155733378734739530481672),(1996,4169401036213244305413),(1997,1387137825644060713),(1998,270246217769156628),(1999,9150274191577006022788),(2000,1008899231706701909),(2001,761191905748492312),(2002,1121498023382663192),(2003,153933305774097),(2004,1026921330623307876),(2005,262472003526832783400886222854),(2006,2292174757216165572668443964325932),(2007,8191340761509778415766),(2008,10957820880733260390441),(2009,8153915791976446951432),(2010,65287897906426778783719557),(2012,77379554490089513927573649),(2013,77380403053827703516528799),(2014,15089945617330315075628),(2015,1842034377115516977),(2016,170434436194357),(2017,6247244631740855176926266120110086),(2018,14906410421716219428896),(2019,2150158270771006118241827769647145),(2020,1589788262325731348),(2023,89467299877542882445697032),(2024,828762948294140054),(2027,495447641896403014),(2029,176479200067631),(2030,136901412159542),(2031,1387141674538803220),(2032,574474000446768720772995268740),(2033,1387141674135879699),(2034,125358352932996),(2035,162730472669201),(2037,436896996302168089),(2038,14906410421716219404320),(2039,999920077381402771),(2040,202326179454993),(2041,7674732831760427630725),(2042,68916446482411162749247630),(2043,6247190149987231109247751772323846),(2044,1387154318989631524),(2045,1121523315171057833),(2046,846779399838072836206316535812),(2047,3099161103420054618116),(2048,92368641335345),(2049,62870046294216368882516103),(2050,11363649245956488470569),(2051,18135916674775919785852948),(2052,232759023736076107084845989908),(2057,175925014896672),(2058,8892168410377017901201),(2059,13208332681416278089735),(2061,123615875086324775648419849),(2062,13208377720165559361615),(2063,1720437186975457367),(2065,99143871148965503710101574),(2066,15089733919008555704326),(2067,633898146602654646518249029806),(2068,12101528030948404568089),(2069,2150190453584770364850632852127748),(2070,77379554490089513994674321),(2071,1040435979809448071),(2072,12618036868861837647879),(2073,15237506057473787895815),(2074,3800484190578979282985),(2075,62129319977047),(2077,100066832932904),(2078,75263602088697211659665556),(2082,945851479941218434641363648622),(2083,1121520016703283359),(2084,42540326459839134726127979782456148113),(2086,8486475169634077294726),(2088,1603340847884836949),(2089,1878060425154437205),(2090,402911936794586905668454704529739794677764),(2091,77379554481079565960872095),(2092,1035947775090065607),(2093,13023815693936053395461),(2094,32040039493016631397294126),(2095,67103352950414751847989380),(2099,7969822186296668594185),(2103,616563962963130836376729337953),(2104,9187564043226247004313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695783 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c4604b85ed0899 0x3d0e0e8811d19fd 0x3a6e006813f1d35 0x3d7e09681370f05) (w 0xac26adc5231ab5 0x3ac0ae42b186b6 0x3b045174f6180ce 0xcbe1898311065e)) (q (w 0x3d8e2a48b991745 0x32d245cc8b916f1 0x10ec55f4cb5893a 0xce4197833c957f) (w 0xcbe196818d0736 0x5fc0cc8e370389 0x351420c40db81b6 0x75c7d74d458836))) (q (q (w 0x14862a285209eef 0x25fe252897f1c41 0x130e1cd84c31965 0x26e2659c1e91e81) (w 0x30827a0c1cd05ea 0x17d477447398e72 0x7944f64f978b52 0x3ede5e9817693db)) (q (w 0x28d27e5c5f710d5 0x255e2528e2112ae 0x2c6e2528b1b2051 0x3f3629e853f1bb5) (w 0x278c3ad863b1629 0x1f1607681ff0f8a 0x267a33fc67f1a89 0x60c6b7499f9b62)))) (q (q (q (w 0x704283852e962b 0x2d1c125452f833e 0x36c61778c889adf 0x2cba7e9c1fd0d19) (w 0x3f56116811b00c2 0x376a7ecc1dd1829 0x12f425b84a70952 0xfb46d089729fd3)) (q (w 0x14742474da18c02 0x191447b500b8a2a 0x3282806c7c51122 0x2b5a650c63919a6) (w 0x403e669851d0c72 0x582495c0731255 0x2c22808c15b2036 0x2c2617383890bc6))) (q (q (w 0x14cc21084851669 0x223a242cd150a6e 0x112c2f94b359932 0x14e47b842b98572) (w 0x3b7c71c866e8897 0xe5c4a58e2512c6 0x26443d887af073a 0x198a2f9c4a51d42)) (q (w 0x34561c083971c76 0x163430e841114ad 0x1f54372878b0f6a 0x2b040fd87d90fa6) (w 0xa44084e3b8bae 0x32c452988931842 0x175c30e87b10f66 0xaec0c28784a033))))) (q (q (q (q (w 0x1bbc01d8089011e 0xe24343819d0346 0x3c34210837d0702 0x38461d80e50a1e) (w 0x2a0c3c4895b0cc6 0x21344c689351296 0x6162eb888b1132 0x249456c8bb11d41)) (q (w 0xbc436e87370f62 0x1e240f381848f13 0x224c3f880291022 0x121c24084790916) (w 0xbc42c08aed2032 0x120608d8a04830b 0x225c44f81851669 0x17ec113859a830b))) (q (q (w 0x115c55f86f08b37 0xc1c184891d19f2 0x38ec60d88751d22 0x175c307888b1132) (w 0x1b8417881850b26 0xbc40c285d718aa 0x17ee28c8b34830b 0x25bc07280eb1601)) (q (w 0x2bb458d8b890bc6 0x1cc2c0888b1132 0x1ab47b247898afa 0x223c27581db007e) (w 0x19dc4328789105e 0x164c0c2889d113e 0x26347788bb490eb 0x178c39b822d044e)))) (q (q (q (w 0x2e2456c896f0bc2 0x2e324b7c57d00e6 0x36844b783e9082e 0x224464c888f15da) (w 0x1604445889910ea 0x13942854417913e 0x256c7e3450b8cee 0x1b944c6892514ae)) (q (w 0x21d603987e70fbe 0x27146af86e314ad 0x378c2628f5b073a 0x21d433782c90ce2) (w 0x169c2d685f50442 0x22641f883e900e6 0x21d644b81851116 0x17662f0851d0bb1))) (q (q (w 0x2e0426580eb0505 0x26344a5893f12b6 0x21d456c87370e6a 0x17642c08aed1116) (w 0x25042634875894a 0x21d41f5853f15b2 0x2bb42858891094a 0x225c2db8643111e)) (q (w 0x22742c0889f082e 0xfac62f4417830a 0x25be0c28adc90eb 0x143c18c4abf913a) (w 0x190c3208577111e 0x2afc2db8677093a 0x14c444987f103c2 0x174429c8b1f105e)))))) (q (q (q (q (q (w 0x47449988970736 0x174218cc14f1112 0xc446ca4abf8a72 0x2d3c19c4ad98702) (w 0x12fa5a7c945127e 0x25bc72a43df87be 0x12fe44c8643111e 0x25be44c81af1f0d)) (q (w 0xfa57bcef115ed 0x28c25c0c82f03b6 0x325c5f38ab31e96 0xe040e682ef163e) (w 0xc0c80a4b8d872e 0x17d469e86629763 0x2ec431b86350baa 0xe5c5c687f1093a))) (q (q (w 0x222c426836d0702 0x227433b80291022 0xdb64b7886f097e 0x223c1b6841715b9) (w 0xa440885b70c86 0x25bc43784bf113a 0x257404c8a00882f 0x2dc0898b6b105e)) (q (w 0x1afc3528a0703e2 0x1fc439f81cd05de 0x127424b89d115a6 0x2194408807308ea) (w 0x89c14f8c728133 0x1a94130825f0416 0x3eac49040b78dca 0x2dc39f87672052)))) (q (q (q (w 0x281434386d10d42 0x222c44c80eb01ca 0x113c7ea84a500e6 0x3c9c2878e9d0d02) (w 0x1cc0ed8deb0aee 0x2de4ae882f094a 0x1b946728c4f20a9 0x45c1b687270d7e)) (q (w 0x14c44908b590ece 0x20bc0ed80b71c62 0x219433b888b1132 0x227404c84a5112e) (w 0x1cc0e682ef097e 0xa44b7886f1022 0x3c9c1818d56816f 0x21346f58bd91c62))) (q (q (w 0x1fb444a420b83c2 0xdb466487890c1a 0x19dc7b2854b0122 0x78425f889d0132) (w 0x225c41780b70fe2 0x25bc437881110ca 0x2c4c2c842278052 0x3fcc18a80c70c3e)) (q (w 0x29444a80891926 0x4ec7938e9d0f0a 0x38c428784090282 0x89c01f85770416) (w 0x2dc3f881e11bd6 0x190c4478099105e 0xa425f889d0cee 0x105c44b896f10de))))) (q (q (q (q (w 0x24fc4de8576807f 0x40a458d873516d6 0x26401a8aed0a1e 0xa44088677094a) (w 0x105c44b896f10de 0x227401f85bd112a 0x1ab44ae4035897e 0x12fc44e8677171e)) (q (w 0x2e0401a888f09d6 0x19dc01a888f09d6 0x204418c84bf113a 0xd64b7886f0052) (w 0x224201fc1db174d 0x350204cc0350a16 0x329205bc89515be 0x2c2c0cd873701c2))) (q (q (w 0x60c32c83e90112 0x15cc23a8d4f16e6 0x2254426854903c2 0x1fc405b850f105e) (w 0x204432088950a22 0x26444e84e50052 0xd44488c99111e 0xd62988a7e8053)) (q (w 0x2b9a04cc4a10179 0x12243f8830503b2 0x28c41c484d108ea 0x29fc29884d9105e) (w 0x32641cd888f0a32 0x2f601488930132 0x223c26c85190069 0x26464c839b0ac6)))) (q (q (q (w 0xd605e80291126 0x223c28c8641016d 0x224c01a889d1932 0x4cc40840358052) (w 0x136c2a98a7f03a2 0x108c20389e71386 0x224c28c839b006a 0x2de64c888f0052)) (q (w 0x39475189191e35 0xa8c60488cf16da 0x135440883e903a2 0x22646c181130266) (w 0x223c28c882f1116 0xa4449839b1932 0x2dc7938509089e 0x225c320889515da))) (q (q (w 0x20bc00c8005006a 0x270a05bcc99111e 0x2f6014889307fa 0x1ad47ad8b93164d) (w 0x204446688cf0d6e 0x2bb426c81130266 0x108401488930a32 0x10cc320888b1132)) (q (w 0x14c429d80bd0016 0x20bc01a8c0914fe 0xe6c64c888f0a32 0xd605b80291126) (w 0x20441b181330e79 0x224c417803503a2 0x17ec44940358052 0x32c43bb40b78052))))))) (q (q (q (q (q (q (w 0x51482640bd954e 0x141ac882f0eb2 0x3a0201ac0351112 0x1e145bd8e6908ce) (w 0x31e01a8359138e 0x82e01a856309b1 0x20443f883631cb9 0x29fc0e581d103a6)) (q (w 0x224c05b84d30736 0x14c406388890052 0x158c26d40c78416 0x136a01ac035018e) (w 0x20bc0e888110266 0x26a43f2877d0ac2 0x14c405b80291126 0x20bc0a284da818f))) (q (q (w 0x326a063c0c71112 0x1de45298add0b02 0x224c40881d1194e 0x14c401a886f0052) (w 0x82e64c888f018e 0x129c37e8a931981 0xe2448e8b8b0d86 0x29fc6ea87770702)) (q (w 0x3c2113c561155e 0x80420c84a900ca 0x276c5298ad715a2 0x15843bb8779131a) (w 0x2dc014889315da 0x14c401a886f0b02 0x326444780c707d2 0x66214fc20b029e)))) (q (q (q (w 0x5fc07a8a6906fa 0x1ec20c87850e6e 0xfa44268eb700be 0x126c0488aed12a2) (w 0x74c79385530fe2 0x227414f81cb0132 0xa44498581030a 0x119c01a886f016e)) (q (w 0x326444780c709a6 0x136404ccadd0416 0x2cba063c8111d2a 0x1adc4a38a690756) (w 0x321c0af8889145e 0x44c0a280eb01ca 0x2bb458484d911a2 0x1cc0e880b7112a))) (q (q (w 0x26464c888f105e 0xa4449888b1132 0x190401a886f018e 0x1904576888e806b) (w 0x3fec43740998c86 0x12d44c78ca6818f 0x223c28c84a50a72 0xa444981d10c86)) (q (w 0x26604c80351122 0x13ec4e28c850fcd 0xb9c65d8ede830b 0x26b4809420b8712) (w 0x404c4d6844a853f 0x18f44c38c128547 0x12d218cc33b0c76 0x3c1219dc519094a))))) (q (q (q (q (w 0x12d425b892f07b2 0x12941d6898d1496 0x223c3ef87e10a32 0x26440886431cb2) (w 0x224401488930a72 0xd63208895006a 0x12d426480231ce9 0x1f844c68a4b12c2)) (q (w 0x3f4414b8b490fbe 0xfac1f7882f0262 0x2f344448a2507e2 0x53c29c80d5075a) (w 0x129401488930a32 0x13a444884ef111e 0x6dc54d4099806a 0xa4449853903a2))) (q (q (w 0x8411c8258836f 0x74480882a318ba 0x31c00086d9157e 0x1bc45838d311bda) (w 0x38742b284770842 0x1afc3728a4b0efa 0x1f94289851b0e4e 0x37fc66287e70fc2)) (q (w 0x22742db8d190bea 0x2afc29c8889036e 0x74444588991122 0x164c01488931022) (w 0x16dc4b18e048003 0x2f34653889d0eea 0x223c014889303a2 0x6de3bb8ea2818f)))) (q (q (q (w 0x2f2c1808e6b0f09 0x5141ac824119ee 0x108212cc5b7109a 0x1afc623836d919a) (w 0x222477487e70fbe 0x224c0e8888b1132 0x1c9c6e743ab8052 0x19c451887e70702)) (q (w 0x235423f8c9d123a 0x96443780731612 0x34642fa83ab1872 0x2f41e8889d0b6e) (w 0x223c0e8888b1132 0x31c41785350a76 0x204401a84e1016e 0x456e80291126))) (q (q (w 0x11dc1f58a588003 0x1c944dc40b7830a 0xeac46682c10d7a 0x224c0e8888b1112) (w 0x26400040c78052 0x1dc44f282ac8003 0x69c329864f1706 0x5141a58f4d074a)) (q (w 0x6de62381b6830b 0x222459386b71199 0x14d42108185018e 0x6dc11385310a76) (w 0x13d405e889d105e 0x226442684af0a32 0x20440e880351116 0x225401488930132)))))) (q (q (q (q (q (w 0x195c59a8001112e 0x15645034001806a 0x346c3468ded10ce 0x632080008053) (w 0x39c201ac08f156d 0x3fc7da4099805e 0x31e0e98cea817b 0x19cc760853d1c01)) (q (w 0x177c17441858c02 0xab62948d6484b3 0x2bea000c001113d 0x403446d42e98876) (w 0xc441cf83728757 0x10266e98c22873f 0x7640e281911991 0x74c1da41918146))) (q (q (w 0x112e0978f24882f 0x5fc14a85510e91 0x76443089b50302 0x22aa250c08f0896) (w 0x12fe4308f4d1672 0x319a264c6431219 0x319a268c5450a96 0x3652269c54f0a9a)) (q (w 0x7446ac853912be 0x30e061847289eb 0x62e249818b0199 0x3d0a061c0510185) (w 0x2432284c519094a 0x467f8113164a 0x22ac7a681d115d6 0x14c404788610a12)))) (q (q (q (w 0x134c4768519094a 0x237c04884d111f2 0x3d1448645098992 0x142440f808f10c2) (w 0x5fc03a87488a17 0x13440ec81bf0942 0x207c225809109a6 0x37a250c0890a12)) (q (w 0x2740da874901ea 0x224284881f0896 0x24bc1c38e2e8a13 0x230c28588ab0cca) (w 0x1f84525894b0a62 0x263425b84b50046 0x142425084bf0fbe 0x23e42528519011e))) (q (q (w 0x23b426488df09a2 0xdea250c09109a6 0xa543a48187032e 0x294051809d18ce) (w 0x224048808f10c2 0x24c447c41878942 0x13445588ed0316 0x319c3a481410286)) (q (w 0x60c0bf82950226 0x61c0e28ec9038e 0x24404781d910c2 0x128426488df0112) (w 0x207c67388ec830f 0x17447c844b0286 0x30c06684610926 0xa5416d82d3059a))))) (q (q (q (q (w 0x1764308f4d1156 0x38942108f5b1abd 0x17d433887df0fca 0x1744249853d08e6) (w 0x23b42528ce711f2 0x44c2258143103e 0x1741468eb11502 0xe4c4618907089e)) (q (w 0xec4308f4d1156 0x60c250850c80bb 0x237c67388f90a46 0x61c7a688ab0992) (w 0x2446338861011e 0xc447608af68187 0x357c19c87250fae 0x30c476418b9b9a))) (q (q (w 0x7042258143103e 0x76402e8c670306 0x132446f80890122 0x17604781870942) (w 0x241c49981af10f9 0x24343228f3c8187 0xb140c58c7a832f 0x1f5c3f28ec10ce2)) (q (w 0xc440618d5f0e4a 0x373473e8339067a 0x174429e853f032e 0x112c09e881f11da) (w 0x1d240bf81c10226 0x764461890700ba 0x128404484c911be 0x61c7a688ab0726)))) (q (q (q (w 0x143202ec861011e 0x319c3a480df0326 0x6e4052809d0366 0x224250818700ba) (w 0x2bac47c405d8122 0x3d4061c81f05a2 0x3ec46f80f90002 0x30dc22d8ef0830f)) (q (w 0x258c1d986730ce2 0x62e3ec87cd0e4e 0x116c4e28f5d18f1 0x31e20c9c6730ce2) (w 0x24ba0cbc9c505ca 0x23b40cb853f1de6 0xecc012890d1342 0x1f8439389f91496))) (q (q (w 0x33a40c987e70fbe 0x24ec190863d0316 0x2bac47c88c3120e 0x31e20c5caf10a3a) (w 0xecc674845b0c26 0x1c7c3ec86730ce2 0x1bfc4eb869912c6 0x64c0c583268327)) (q (w 0x230c4838af10a3a 0x2940c38fee8317 0xf9c2264187837a 0x67c1ba8295056e) (w 0x20cbc2d10932 0x65c0dec8f915d6 0x3e446f881f030e 0x76443080fb01ea)))))))) (q (q (q (q (q (q (q (w 0x28c052817f00ba 0x258c6f988ec830f 0xe4c33287cd17fa 0xdf428782d111f2) (w 0x2940c381990336 0x61e0bf805d03b2 0x32c221846318cd 0x6640cd8e370a0e)) (q (w 0x1344297419790c2 0xa360ec81c100ba 0x654146852b0379 0x76402e81c1032e) (w 0x744655419591be 0x23e424c84d0837b 0x32c02f8475037a 0x6540cf8e37018a))) (q (q (w 0x3ec07a80f9103e 0x704298819701c2 0x1740ec8861030e 0x124c168418782fe) (w 0x65427a88f8832b 0x66c476837d0196 0x37440f80db1156 0x6ec09d80d9027a)) (q (w 0x61c089844b0372 0x1740ec88610726 0xdf427a40db82fe 0x152c0e241878736) (w 0x61c47c82d1014a 0x207c455819b11da 0x112c09d80d9027a 0x5fc02e81d90226)))) (q (q (q (w 0x14c475240d981b6 0x22ac3a2890c830f 0x237c575881f030e 0xb4463388f90a5a) (w 0x70c1be850f0a0e 0x28c1c68001014a 0x21840ec817f037e 0x24740fc8504830f)) (q (w 0x3b5c3398e670de2 0x129449f8963098e 0x33a45de84b8832b 0x21f40ca87cd0ea2) (w 0x1454455834b06b2 0x129457885d1121a 0x134447684330932 0x207c57588f90a92))) (q (q (w 0x38407d80f511be 0xe3400081870336 0x70c0df85310146 0x230c430890701b2) (w 0x5fc068805d03b2 0x237a068c37d01b6 0x3ec07a80a50186 0x259c0cc81bf0002)) (q (w 0x36c06880dd033e 0x30e02e81d902fe 0x14c4243838717d5 0x44473685f081a3) (w 0x14ac24c8633089a 0x7641f380d111f2 0x12bc061874900ba 0x39ea068c60f062e))))) (q (q (q (q (w 0x12dc582898d0c22 0x118c24f40d98a32 0x37fc06c8f3d0c66 0x134426988f911da) (w 0x1740ec860f01a2 0xc5c29880c30e92 0x23b425f81be81b3 0x2ec418184d30302)) (q (w 0x1d431980c50936 0x1740ec88610896 0x36e0618749013a 0x36c06ecaeb103d) (w 0x61e088837681b7 0x14ac31983e71e22 0x23e40cac4d1093a 0x76406c890b01b6))) (q (q (w 0x12bc061874900ba 0x7640ca40d9862e 0x36e061874900ba 0x36c47c851915dd) (w 0x172206dc317095e 0x134c47c88ed0a32 0x36c48580d109a2 0x1f7c3f2894b0efa)) (q (w 0x34bc7f440d181b2 0x6844c6896301c2 0x157c1be87770eea 0x1464298848717d6) (w 0x3c44319818681b3 0x241c06c890b0936 0x23e418b803b00ba 0x23b426983e70a92)))) (q (q (q (w 0x1d240ec80d1094a 0x37206cc4af0186 0x23e406c84430c66 0x129447684d30a92) (w 0x1d2402e81d901a2 0x32b43a6405d8186 0x36629383de81a3 0x313206dc1371959)) (q (w 0x2e5464f40dd8626 0x65629c8be8830f 0x3ff20cbc5451629 0x11bc0df41a18042) (w 0x4fc3a641b98386 0x7fc70f41bb828e 0x13c0268346837b 0x91404f82dc809b))) (q (q (w 0x6fe07688e0813f 0x33a2122c51b04d5 0xc7a135c2b312ee 0x1f8434c8a4b1482) (w 0x3dca146cdff0fce 0x404c6e789c508ee 0xdfc49d42cd83a2 0x3c047518c11059a)) (q (w 0x1afc4eb87250f02 0x3b40b086b70d7a 0x3fb2166c07303a2 0x206216dd0131e66) (w 0x38c72d42dd81e6 0x29a43d843138642 0x146417883871cbe 0x2bac47343759032)))))) (q (q (q (q (q (w 0xf84005437b904e 0x112e2348ebc8887 0x16a2230c98519d1 0x16ec1a487cb1e8e) (w 0x29e2231c24106b2 0xa2234c38703a2 0xa607480e31d0a 0x3a410287371191)) (q (w 0x229a102c06907aa 0x13a4239c8a5049a 0x229a24fc8af0c86 0xbb427086ef090a) (w 0x2ad462e88a5073a 0x6340e88aeb1b7e 0x1df43ec8727115e 0x12860008ce90fae))) (q (q (w 0x1914250849f1025 0x22ac45985d71152 0x31f224fc64108c6 0x3e42250c519094a) (w 0x24747ae44bf993a 0x275c3a98ef51e66 0x327438e871f12c6 0x121c4d28517097e)) (q (w 0x1a2a25fc1d107a2 0x26347c8810f0952 0x1ddc03180690e4e 0x12fc2b28a550f02) (w 0x18e1e881d1090e 0x127c27584e508e5 0x285a239c463115e 0x229c24fca111332)))) (q (q (q (w 0x190445588af049a 0x118c45484731166 0x12e225fc4631fba 0x3f0a264cf2d15f2) (w 0x28e42e344d39b16 0x7a413d8e890486 0x18e43f984c90102 0x1e2c3da8587102e)) (q (w 0x7dc3e987d5133a 0xe1c5ab8af91756 0x190c00088a50bae 0x190445585bb0c8a) (w 0x2ea424c8f2083d3 0x229c0f386970af6 0x1fcc578824d0a1e 0x190c32888a50a22))) (q (q (w 0x3e9432088ab115e 0x12fc0f4835f0002 0x7a623188b308e6 0x204a231c4990af5) (w 0x31a404344738f8a 0x1f640e686e5054a 0xe24560820b03f6 0x17fc37489c50d3a)) (q (w 0xbc42f98d150bfa 0x21e28a851d0bae 0x22ac0fdcd530001 0x7a443886450c82) (w 0x315c19042a59166 0x1f643e986990f16 0x175c25fcbab07a2 0x27a43eb866289eb))))) (q (q (q (q (w 0x13d61c384f48a0f 0x1ec3f783d1182d 0x3e340bc888d00be 0xd6c27a80e103ca) (w 0xb740f48d53101e 0x227ac2a50c86 0xe2437745098c8a 0x13d627a85088a17)) (q (w 0x2f545db8b870b8d 0x207c7d481e506b6 0x13d6152864109ea 0x207c407864503f5) (w 0x7a432084f509e2 0x175c283810e83f7 0xe1c07684be89eb 0x190c43b44bf8bae))) (q (q (w 0x14366a984bf0a0f 0x271448e8fdb0565 0x261478042b38de2 0x361c18682b31582) (w 0xe1c5cb8f0d0e2e 0xbc448388c30567 0x145428e84a501da 0x20f2288c59315e2)) (q (w 0x1760dd84d900ba 0x15240a28e3d0ae5 0x1444476805d107a 0x17632188df03ce) (w 0x1b60e6806d059d 0x1ffc02e850f15e1 0x237c076838700da 0xbc4159405d8c86)))) (q (q (q (w 0x23b425285150a3a 0x3b402e84e515e2 0x241c43e864311be 0x19042c9850d1186) (w 0x14240fd82a503d2 0x1b625284f480bb 0x21120fdc2e509a5 0x3ec474142b399f6)) (q (w 0x1ec40382ef070e 0x5e4095805f0e9a 0x3840f28f8d1a26 0xacc47a84a5133e) (w 0xf44413835b09e2 0x242c00081ff0f8a 0x1a12159c8e7110a 0x29a2167c1ff13ae))) (q (q (w 0xaca27ac2cf0a1e 0x190402e86450c86 0x2da02ec2a503d2 0x385c15189530a26) (w 0x74403988830a72 0x7fc48b88d3070e 0x191400089011216 0x19040f4888500ba)) (q (w 0x19cc28c8d04816f 0x190c1c9853911ce 0x21141c389010e8a 0x191400080b7104e) (w 0x404205bc2a500ba 0x11dc58384210052 0x15842b28e3f0a26 0x3b8454b8b5d1ef2))))))) (q (q (q (q (q (q (w 0xa8e4ba87068053 0x1c143c685190249 0x342092c70713d2 0x2dbc40340d18376) (w 0x4e4192862901c2 0x239c1bd851909d2 0x221448581ff0c86 0xe1c48080b711ea)) (q (w 0xa9402e86450002 0x239a05bc64103d2 0x1f1447341bb8c86 0xd6c41380011216) (w 0x1cdc3bb80288567 0x31ac03984f50d6e 0x190c159402983fe 0x19044428645016e))) (q (q (w 0x28ea05bc2a503d2 0x2c643be8565098a 0x23b4392848700e6 0x7446a9838717ee) (w 0xd5405b82b38002 0x207a286c641054a 0x190428685119aa6 0xd54000835b016e)) (q (w 0x21d4776450d854a 0xe1c67a87368a2f 0x38c3aa81588a4f 0x149c28b8117061e) (w 0x8141c3848703a2 0x145e23485130bae 0x34d430e8fbd0909 0x1afc4a587b50f02)))) (q (q (q (w 0x149e0e886b70d76 0x54c6f68447160d 0x7ec1dd415381c6 0x12143c087270d32) (w 0xe1c0e8815b1a36 0x3bd20fdc5d7040a 0x7ec35b852713ae 0x6c4289851702a6)) (q (w 0x121c1c385d708d2 0x203c43c815383a2 0x1434440887310fa 0xd6c05b81e90c82) (w 0x6c615283550002 0xb720fdc68d0909 0x190428842058c86 0x40f4880f016e))) (q (q (w 0x11a6152835b06aa 0x40ff80730ec1 0x11a405b82a506aa 0x237c46182cc890b) (w 0xd540008641090a 0x6c42608351054a 0x18c43b448588d2 0x1214031c87310fa)) (q (w 0x405b81e90c82 0x13041a882a506aa 0x3aca0d8c4690362 0xa4c60e8bf50e46) (w 0xbc40e8848700e6 0x21dc07688df090b 0x7a432081b101da 0x2dc15283550002))))) (q (q (q (q (w 0x281a0d8c64308d2 0x307c08989291332 0x18a234c48700e6 0x21dc322800101da) (w 0x13a424f40638c86 0x18c407864305ba 0xa940f4864110fa 0x18e2608351016e)) (q (w 0x5ae6ef816b1795 0x198418d83d11415 0x3cfa24fc5d70a32 0x7fc1e88f9500e2) (w 0x1362286c83d05e2 0x1d1228bc13909d2 0x143428b81ab8356 0x5ac16e80d1176e))) (q (q (w 0x18c27481390c86 0x2dc0d886450002 0x2068c641054a 0x18c32086450a22) (w 0x582068c0d1016e 0x307400086bb090a 0x5ae039802703a2 0x11a2242c0270001)) (q (w 0x18c06880b703a2 0x13043e2848488d3 0x1436031864101a2 0x230c01382cd0001) (w 0x13041a886410a1a 0x237a166c0d100c6 0x11a427082cd02d6 0x18c26080b70c82)))) (q (q (q (w 0xc5c159806381a2 0x814068c641016e 0x1ec2e3416b854a 0xace0bc8d130256) (w 0x40c27781e31b56 0xace1598172859b 0x305469180c30b8d 0x1ffc0f1883d0262)) (q (w 0x1464571862901c2 0x20e2061c81f070e 0x333c06144698262 0x2dc0d880d102d6) (w 0x267a061c641054a 0x205a068c9e30c72 0x1fbc80081d312e2 0x203a0b5c387059a))) (q (q (w 0x2204152816b02a6 0x6c4031887910e6 0x1904061887d016e 0x128443b415383d2) (w 0x21f443c815302d7 0x2dc0f486410186 0x21ea031c50900c6 0x191400088f91aa6)) (q (w 0x17432081e9016e 0x190c46e405d80c6 0x2de3e288dc80c7 0x1b741da906704b9) (w 0xf4411087ab0e3e 0x2d6c1c9834d070e 0xd6c27481390cba 0x7fc2db87c5103a)))))) (q (q (q (q (q (w 0x22a432088f900c6 0x26dc3d440c380ba 0x1764164415381da 0x1f7c78a81eb1dae) (w 0x14143d587370ebe 0x12941e883870363 0x23f445f860f0b26 0x30c475806303fe)) (q (w 0x30e32088f900ba 0x26ac0a28a0d1fc1 0x1adc7d3883b0ffa 0x217440e8f351212) (w 0x2f2c46e8e7f062e 0xe1c12085b70c86 0x190447c8ffb06b2 0x17445480c310f6))) (q (q (w 0x124455840c38a12 0x169c0f4cebd0846 0x2ee433b85b70c82 0x2540d442a580ba) (w 0x76c0058e310a56 0x69446d4095832e 0x1f344b1866e8353 0x113429885d519d2)) (q (w 0xdc24b8e310a56 0x76c04a800b0062 0xa942fa8607032e 0x41c45dc84e50296) (w 0x19140008005000e 0x206a018c05d0cee 0x7a201bc8ed0f8a 0x1d7a04ac6770896)))) (q (q (q (w 0x132c28781e994d2 0x12942d683e910be 0x52c0d481db006e 0xd0c00280070226) (w 0x4018835b070e 0x16dc33b86430c8a 0x2a01bc64100ba 0x3c5a0a5cba91c62)) (q (w 0x1c9c35f83bb02be 0x54e0a987ea859b 0x199428789dd0ae1 0x297c166873f0fb2) (w 0x290c0a581cb03ce 0x13942d6839907d2 0x40898387006e 0x1742db86770c8a))) (q (q (w 0xc6018834306b6 0xde29585230015 0xda0a5c4730001 0x290c5e485750922) (w 0x25432e814b02c6 0x22ac45286450496 0x19dc32186410062 0x94c002805d0b6e)) (q (w 0x2d440028b468063 0xd0c2d485ad0c0e 0x17401885b706b2 0x14c401b85768297) (w 0x2c8449781cb093a 0x1d4435f893f02b6 0x21e40768ed90eb6 0x3fec0d4887d101e))))) (q (q (q (q (w 0x2ee415284e50c0e 0x1914000814b20e2 0x44c33b86430c82 0x52e02e8031000a) (w 0xe1c571850f1b69 0x52479684e50a92 0x19143e88001029a 0xc40a58871114a)) (q (w 0x1c02e86770c86 0x16404a4031800a 0x22bc1268364812b 0x190c45286450293) (w 0x25412680568297 0x1904457814b1772 0x1742db8643114a 0x20c20a5c0c3114e))) (q (q (w 0x52c6d6876b027a 0x30c02e85b70062 0x290c2488bc8827b 0x1641e4812d1ade) (w 0x1f44838816300ae 0x19dc2db884f027a 0x15e061803100ba 0x1d2c09ec7c50efd)) (q (w 0x37dc09f87490e8e 0x16b42d480590c0e 0x401886430c82 0xd6c02e85b70c8a) (w 0x1dfa02cc34306b2 0x182c416414b951e 0x1d220a6c1a9107a 0x53409d8d250c16)))) (q (q (q (w 0x92427281a90296 0x139457e85ad0442 0x1648388bb9012a 0xc402b86450002) (w 0x1742db86430c82 0x6f40c540318186 0x2bc433885150fce 0xe4c7e88297070e)) (q (w 0x8840a680ed0696 0x2f5415285f516fe 0x2ee427281a9159e 0x191400086430062) (w 0x190402e85b70186 0x19c43d587de80af 0x15c40f83d1070e 0x13940d4834b0726))) (q (q (w 0x432182b11772 0xa942fa86410c8a 0x30c02e803117aa 0x3b45df8ed880af) (w 0x15c43c880f10fa 0xd2c15283930bea 0x13940d48acf17aa 0xc415886411772)) (q (w 0x30c32280010c86 0x34dc269405780ba 0x21cc4ec887c80b3 0xe1c07688791102) (w 0x3d3414b818a812b 0x14541c380ed0726 0x3eba0a5c83d15e2 0x76c24b8d0909a2))))))))) (q (q (q (q (q (q (q (q (w 0x53432b857a829b 0x143c41e81db0296 0x15c0d4800115e2 0x19dc32186450062) (w 0x1f14061864100ba 0x190c32081a9012a 0x15c1ac86450002 0x20f43e2882c812b)) (q (w 0x190404a89a1106e 0x191400086430062 0x25602b83590186 0x30c01882b11015) (w 0x7ac164414b80ba 0x3c542ec85051dae 0x52c4d0881b094a 0x208c40a860f0b26))) (q (q (w 0x1f7c3af873703fe 0xb741e883870f56 0x203c320881f0002 0x191432180310562) (w 0x15c1ac805d0186 0x1f1442c4095812a 0x25400b884910c2 0x1914000805706b2)) (q (w 0x229a02bc6430c82 0x20c204ac8a50292 0x190c0a780951342 0x25602b80c30062) (w 0x22bc0c6838700b1 0x1afc34c89630002 0x3b643ad87510e4e 0x21c404a821f114e)))) (q (q (q (w 0x22ac0008f2d0f8a 0x15c452814f0c82 0x1914061805d0c86 0x7fc1e881b080b3) (w 0x14ac6b34095894a 0x1a5c6b18f21092e 0x41c38095114e 0x1f44278864510e2)) (q (w 0x22ac45280591026 0xc402b818d115e 0x164c06186770c86 0xc602e860f0c82) (w 0x1e3420e80651941 0xc7a02bc3d10e76 0x7fc1c38059824a 0x22ac31e86450002))) (q (q (w 0x30e1c38508812b 0x12d44f487d70cca 0xf440188519012a 0x190c32088ab114a) (w 0x5e427488a6812b 0x2040ee84a501c2 0x26743f98ad7097a 0x20c43bb87d30d52)) (q (w 0x14641c38ddd0cca 0x190c452850907a2 0x22ac01888131f4a 0x25604a88710c82) (w 0x2542848aeb1fb9 0x2b6c41240958062 0x26746ff887911da 0x1f343e9869912c6))))) (q (q (q (q (w 0xe1c28c86650fb2 0x390454b8c9c8293 0x220c16d90130297 0x23940a6c07303a2) (w 0xf440ff80d082c7 0x1c943c0816281a3 0x1af435f89d70e76 0x31d20b1c6b70d76)) (q (w 0x62e0398b6108da 0x8c20e82df07ed 0x8e00d8efb1876 0x6c630383fd0b55) (w 0x41ba0decffb0129 0x2541ad80310272 0x92e234834c843f 0x346400085f50291))) (q (q (w 0x190412582410c8a 0x2541ad805d0b6e 0x21e20a4c21f0062 0x23b440d81bd201a) (w 0x2bac24241bd8c82 0xc7c4ce8ada843f 0x7fc33281250fa6 0x191428c8001070e)) (q (w 0x1914581424b8062 0x146412582a5901e 0x1d64405424b8062 0xd64322800115d6) (w 0x207a164c0950062 0xb24125887d043e 0x19040188149037a 0x1cdc61e818a8293)))) (q (q (q (w 0x6f60ff86b70dba 0x2b143be87230299 0x58c0c586e3165a 0x275c49a88e51af2) (w 0x3c7c07180e9037a 0xe1c03981d103fe 0x53432188de829b 0x19042c980270002)) (q (w 0x141c018814906a2 0x52404a82050292 0x190432181a8804f 0x20da0c5c095029b) (w 0xd640c586430eb2 0x3ca0a4c149012a 0x524013418b8c86 0x2bac32181a4804f))) (q (q (w 0xc401380950c82 0x3bc09184588293 0x199457183f10f9a 0x190c16e8519075a) (w 0x183c2c98149102a 0x9c29c809500ba 0x9e28483870062 0x14e4018c9831b7d)) (q (w 0x2c2d083de80bb 0x252c392894c812b 0x48e1c486b70d7a 0x13320a4c39515b1) (w 0x29aa0d2c12107e2 0xaf411b41bd8a26 0x190c40c42058766 0x8844b18f96843f)))))) (q (q (q (q (q (w 0x8de3328a1f0f9a 0x1fe2125c363043d 0x226c07082f51966 0xe6c0dd867d1916) (w 0x190c32088df004e 0x6ee1258387043e 0x39cc41b8dc503dd 0x87c32188db1c8e)) (q (w 0x1fe20f7c5bb0496 0x1f9c2c58727082e 0x23742ad8b390442 0xb261cd83870cee) (w 0xb2433e84f10375 0x87c321802703de 0x2374110855a8377 0x190432e884b0b7e))) (q (q (w 0x87c32180270376 0x6ee28485bb0496 0x206c47a836320e1 0x13c48388d0c83df) (w 0x7bc0dd8fa306c6 0x7bc7d088ea83df 0x9340dd41ef8376 0x8da10fc8eb11fa)) (q (w 0xe1c013830b0b76 0x6ec2528cf28497 0x93600080270616 0xbd40708cb30ff5) (w 0x13c41cd889b1916 0xe1c013881b06c6 0x40f7821f049a 0x28e46898f24849b)))) (q (q (q (w 0xd8c0f28f8d0c82 0x190440f42c981c2 0xb32164c2c9059b 0x322a164c2c909e2) (w 0x9c16483438736 0x87c1268001070e 0x8da0f7c64503de 0x418585bb070e)) (q (w 0x146410fc0270c8a 0xa0f7c1ef0376 0x2a54191824d808a 0xe6c38a86991b1e) (w 0x296c6c742c98616 0x136c29881130cea 0x1f9a1efc39b09aa 0x14640dd42c98592))) (q (q (w 0x3bc15e8dc287ef 0xecc6c78a9501ce 0x1f7c393871513f2 0x17d477483d10fce) (w 0xcb40c685930b52 0x209a15ec39b04a6 0x252c2ba8bab0cee 0x291c38681cb0a62)) (q (w 0xaf41108a95145a 0x143c1cd8641103e 0x16ec0f784e5070e 0xc2c0dd83f7103a) (w 0x87c01386450002 0x1c541268d8e843f 0xe6c2ad86650fb2 0x1694661424d870e))))) (q (q (q (q (w 0x291215eca031b96 0x34dc774861308b6 0x1f9c6178ce90766 0x251438a894b0e3a) (w 0x88454a8a470e1a 0x147428a82bd0b52 0x164c16b83870496 0x4185832d031a)) (q (w 0x9c1cd85bb0c82 0x28e47af84d88497 0x28b452381cb0a62 0x34642d48221070e) (w 0x13a42dd83630616 0x19d215ec0270736 0x4b426c85310592 0x9dc73581f70792))) (q (q (w 0x17d431183df0b4a 0xe6c1258677057a 0x13a432e8e730732 0x1914000821f06c6) (w 0x13040dd85bb004e 0x1d320ddc01703de 0x23947ba41ef826e 0x2f3c6b083b2843f)) (q (w 0x11d424e87e905de 0xf0c0118ed88497 0x263449a8a4b14a6 0x1f7c3f084210dca) (w 0x26a445183eb0fce 0x92c2bb8531149a 0x174c287851503b6 0xf44252880b0bb2)))) (q (q (q (w 0xcb40c684e51036 0xe6c40e86771046 0x197432283648047 0x19dc2db8027065a) (w 0x9c2db80c30046 0x190c40c81bb101e 0x8e320881f103a 0x209c178889b004d)) (q (w 0x1b1a125c1bb101e 0xe6c1dc88171b5e 0xe241c087b10bae 0x208c320881f0496) (w 0x8c41382f1004e 0x92e0dd880f0e3e 0xe6c4c885ff1171 0x252c178832d031a))) (q (q (w 0x207c01188270496 0x203c41180270c82 0x8e32188190376 0x63419c80dd0679) (w 0xe6c013424b865a 0x13c45cc8bc8857b 0xb5e32088f88593 0x21ec17880c31136)) (q (w 0x3b3a1b2c0270376 0x1c6c2f343998616 0x29143d1828105c2 0x13fc21f845b0de2) (w 0xf0e33189a90ce2 0xe643ec87e70cca 0x164c32280010616 0x23f415e832d031a))))))) (q (q (q (q (q (q (w 0xd9401381bb10f6 0x30bc1e140c38186 0xe643ec87e70cca 0xe1c185832d031a) (w 0x291428186e686cb 0xd921e1c45b18f6 0xaf401383df8b26 0x105e2a2882c87ef)) (q (w 0x382c2ba84971e56 0x8dc28781e51ace 0xfdc44285b70cee 0x13c4013830b070e) (w 0xfde0dd80230186 0x14220f7c1ef09b1 0x3f040b943f787ee 0x2acc3ec81cb0e2a))) (q (q (w 0x322c07085d71756 0x8a46f2444b870e 0x26a47748a950bfa 0x34c114c94513ae) (w 0x1c7438f87d90fce 0xbc46aa8399196e 0x322c225890710fa 0x1914000830b070e)) (q (w 0x13c4196818d0c82 0xaf4061802707ee 0x8a2061c1bb0046 0x1f643f380d30b96) (w 0x32dc135871d0e3e 0x6341788d550732 0xe1c645830b065a 0x9ae320887c8453)))) (q (q (q (w 0xd8400083871756 0xc7c7ae8b0e8897 0x1a644b18d8f152a 0x112c3ec87cd0e2a) (w 0xc2c1c38c8b0452 0x164c06183610002 0xfdc013832d031a 0x8e0dd8023057a)) (q (w 0x30e1e885d705a9 0x136216ac64b0001 0x1cda0f7c1ef025a 0x30ca1fbcd7b13b6) (w 0x2734000444b8266 0x116c02b87d488b3 0x285c18d82e30cc2 0x15e24385190bae))) (q (q (w 0xb8e1cd83650a11 0x237a18dc1dd0c65 0xe6c1b2446981aa 0xe64611870888e7) (w 0xc2c196818d0e2a 0x9c321846889a3 0x20f2234c6410046 0x11a457244d38c82)) (q (w 0x6ec1ef887888d3 0xaf428480270c1e 0x15c32188da87bf 0x21e447883df11ea) (w 0x15e23480230376 0xe1c0ff81252009 0x136e081887687bf 0x239a281c1010001))))) (q (q (q (q (w 0x5aa1efc88507be 0x190c00083df1aa6 0x8c0dd80270c8a 0xce20b5c05708d2) (w 0x183c0b543df8e26 0x2204393820482d7 0x2ce42ad83650fce 0x164c1c3832d031a)) (q (w 0x11a401181bb004e 0x142415e816b00ae 0x341c689870e80af 0x13a41b08e270202) (w 0x46a984d282d7 0x21144168dd702d6 0x72c02b81bb1016 0x175c43e42058046))) (q (q (w 0x286c320822908d3 0x6ec0f785310736 0x15c2748387004e 0x13a40e580bc83df) (w 0x19043ff450580ae 0x7bc28287ef1aa6 0x74c02b81bb0266 0x17d41ba41ef8046)) (q (w 0x354c40f8d2d0c86 0x6ec00081ef101e 0x22120f7c6450046 0x164c10281ef05c6) (w 0x20f7c1bb004e 0x2214013859308e6 0x11a455942058376 0xe1c1cd86410452)))) (q (q (q (w 0x6ec3228001040a 0x37720f7c1ef004e 0x81628c8a6106fa 0x10940da80f517f9) (w 0x24426c831b0196 0x4cc79580bd0936 0x1fbc0d884e90c5e 0xd94110880f105a)) (q (w 0x15c00b85930ab6 0x74c0e585b70c1e 0x8c1d982df076a 0xaf43228001070e) (w 0x8a601381bb03de 0x3d4421982c50785 0x275c79586730ce2 0x1c7c0d8862f12c6))) (q (q (w 0x2204407882d0e3a 0x156c1b282290442 0x1914000830b070e 0x6ec196818d0b26) (w 0x183c02b8023004e 0x8e0f782bd0b6e 0x1914000836504d5 0x183c01381bb0b26)) (q (w 0x8e01181ef057a 0x202bc3d110ed 0x31a4517416b82d6 0xdc16883c88363) (w 0x1c547b0832e806f 0x1d9c38e87cd0d6a 0xe6c08e8c45169e 0x3d8412541bb894a)))))) (q (q (q (q (q (w 0x24941c081b083df 0x8a60088efc8363 0x92e29582d10a46 0x8a2135c3ab11d9) (w 0x79c2314229802a 0x2ea46bf822885c7 0x3592197c1e705c6 0xf3471c43758932)) (q (w 0x66c04484a28757 0x10c21e4c0051e0e 0x313c727446388b6 0x31748098c0f1682) (w 0x63439387150d7e 0x1fda234c39b065a 0x2e121ebc51d07ae 0x33d4541858d06fa))) (q (q (w 0x2251c3d1126a 0x144c4a7438d871a 0x17f474b45058a66 0x14364c68fe88a0f) (w 0x1a45ae870102f5 0x29ec08c8e4c8a23 0x27a408784a90672 0x242449e870d0e0e)) (q (w 0xcb40c6837f072a 0xce63e280ed0616 0x39321bfc0e90a21 0x2a8c08a80e903fe) (w 0x6341cd8d95154a 0x1bfa288c30b065a 0x640bd86590ad2 0x2bac46d417b8616)))) (q (q (q (w 0x149e6fd8d8e8a2f 0x30b2297c51b0cd1 0x2bac01145519f92 0x11b419e45538a12) (w 0x1084583868d172a 0x19942c2851319a2 0xcb40c68ab30a5e 0x38c699837f11c6)) (q (w 0xc2c0e88387154a 0x252c38e8945004e 0x1c8435c8a530e3e 0x8c6df87250efa) (w 0x190c46f82bd0a12 0x3ba21bfc5530c82 0x147469b8edf0786 0x72c2ba43c39352))) (q (q (w 0xe6c11b8c6f0a1e 0x1364089830b070e 0x26a448487de846f 0x152441e8837070e) (w 0x16dc33b82370a62 0x13942848023004e 0x46419c86f2846f 0x303c61b8edf02f6)) (q (w 0x258c3ec88451b1e 0x7344858365128a 0x3e7464586ff0d32 0x164c076893d1ca6) (w 0xe6c1c381f50616 0x1f640a88ae082f7 0x175c6458c311566 0xe6c0bd88df11ce))))) (q (q (q (q (w 0x8c0138237070e 0xd0a0bdc4e50a12 0x190c0bd4237870e 0x240425f806282f7) (w 0xf0a031c0230a12 0x2b8c38f87df0fb2 0x24f448486ff0d32 0x183c32188dd01da)) (q (w 0x6342c9839b00c6 0x8c013830b065a 0x14241c388f911fa 0x1f64760406382f6) (w 0x275c34c81930e3e 0x63449e851d0a2a 0x5ee1cd8387065a 0x18e1bf864100c5))) (q (q (w 0x9c478817b15e1 0x236c2c080230a12 0x230431a419380c6 0x19dc182849d057a) (w 0x12fc43c88f50b76 0x1fec0c988ed04d6 0x1c1c4b186bd1f4e 0x236c076893d0dfe)) (q (w 0x14241c38023004e 0x36fa0c9c64300c6 0xaf61cd8ee9135a 0x64c4758d2d0bea) (w 0x9c011850900c6 0xb1408c85108673 0xaf42ad839b1b2a 0x164c18581d1070e)))) (q (q (q (w 0x64c47580270a12 0x18c19c88ed0046 0x198c4c28d4a80c7 0x187416086ec8327) (w 0x1ed45618d350c2e 0x175c38687111296 0x149c3098a3e857b 0x4741c38cb71b32)) (q (w 0x18c01180270a12 0xe2c7b486628673 0x1d7c4f4840c8687 0x1d0438c863f0d7e) (w 0x190c47180ed094a 0x9c08e830b0b9e 0xd9601180630a12 0x2914674843f0cc9))) (q (q (w 0x14f429f82c11296 0x36642e885270e1a 0xcb40c68387196e 0x9c2848593023a) (w 0x18c1b280230672 0x9e2c984728047 0x18e08e80ed180d 0x2eaa19cc35f0001)) (q (w 0x1524476435f92ca 0xe6c6374365907a 0x252c7788b7886ff 0x176c10189368787) (w 0x171432e440d85da 0x105c6ad45118046 0x2f242488f2a882f 0x293444285310592)))))))) (q (q (q (q (q (w 0xfbc278841704d2 0xb260f2802310fe 0x132c3ae8dbd0ebd 0x15f402b811312fe) (w 0x1904288887d0562 0x13c4164887106b6 0x21fc1f784a5095e 0x3edc3a642c98046)) (q (w 0xd6c0988b87176e 0x22141348871105a 0x21fc27882c90cee 0xb2628481e50046) (w 0x348a20bc52b05c5 0x324a265c1d90262 0x2e9479545119762 0x154e5428a328a5f))) (q (q (w 0x156e2eb85dd2045 0x11f623e85370abd 0x20a2b0c54d1059 0x27922b1c0cd1926) (w 0x23c38180c500a2 0xfbc5ed40519196 0x43608680008ad3 0x151c6ce4585870e)) (q (w 0x161e3578f2a8a8f 0x24418d8d0b0e8d 0x74c3f780bd0936 0x4cc27480230396) (w 0xe4c3a2903a8b17 0x2bac407858b1462 0x20b432188770a32 0x154a2c5c509070e)))) (q (q (q (w 0x121c28c84491d6a 0x203c224c1d11972 0x21fc440887309d2 0x21dc28c88850046) (w 0x220443984488aa7 0x1464442802310fe 0x1126219858b10ee 0x21c44e780e12079)) (q (w 0x4cc1c3826915c6 0x21fc322882d0002 0x21dc28c88850046 0x203c219858b0aa6) (w 0x3142224c6430892 0x248c141458b9886 0xc9c289863d003a 0x275c4a58a690642))) (q (q (w 0xe1c38e871f127e 0xc3415f8edc8507 0x144c6df83bb0c7a 0x24fc39283210532) (w 0x1ad435e89d714d2 0xafe0e883870d6e 0x21e42c6c0231a41 0x112632188770892)) (q (w 0x1ddc0e88b5f194d 0x164643c8e03131a 0x14640808ae90001 0x349a080c4db01c2) (w 0xffc69344db8286 0x2b34795854f09ae 0x2bac000882d09b6 0xffe080880f0892))))) (q (q (w 0x36146c185611e55 0x21c41bf800089af 0x20b40a1814501fa 0x21dc0e884d70226) (w 0x404407844907fe 0xafc28d8a6881fb 0x21cc08683ff8d6e 0x21e4011887f1102)) (w 0x3842c888770b0a 0x9af 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(1,6287759928510736227634058669236230),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,1335320),(17,2040039),(19,1040393090265161769),(20,2408770419632243646563496696480671492349362201),(24,436900845062627353),(26,8892267487368991350926),(27,8302030241950000758918),(31,9445746394416664912031),(38,855785096552194183),(40,8486398587000874860689),(41,113260906021007),(42,67102725648525156399890567),(43,954855486757838888),(44,30528955996458643546849316),(45,549711874340248883555130851476),(46,436896996771930137),(49,391859900516835353),(54,4169419072055183638548),(67,2292174759029775690051315902521369),(70,71334740884036637108084869),(74,8043753310768690528389),(76,8707908163810150654085),(77,1216014784571498502),(79,71938096854073946101915783),(83,6862963503626974257287),(85,68009715161149554038136982),(86,69823398966405338145874054),(91,67707667772822829113090073),(94,7969714099905612619909),(95,68010047175517984041123985),(97,62129185718357),(99,193520556818449),(100,68009715098090362155139208),(104,454910295165706260),(106,53332153114679),(107,155037179535383),(108,8302007727800557142149),(109,1040450275608043655),(110,262463237633895815541051154436),(120,1918569481602930360324),(121,1121512867729973332),(126,75263602232816797513162792),(128,756688860037783592),(134,14295408692),(135,1531279404348096532),(145,154487558086688),(146,1391667816704942116),(158,376377902679493479970225168425),(164,32439284269078),(165,551315927096627669714037388329651129286664),(166,136903560454228),(169,391232576879903031166488576025),(171,12101424437709265641493),(177,695754342191569119181306888217),(181,75263565091622423983169588),(189,32040223987483913321095193),(194,520014601475642160964825765828743318224958),(195,2150175607069490846926199471661060),(197,136901479833684),(198,1491011),(200,596754201993243226928542113937),(201,486421748796268564),(202,436896998315261972),(203,15101288607),(208,846779399838072843353343565830),(210,1540282755446136839),(211,999917328065290399),(212,9187505487084369928276),(213,9187482952040380096665),(214,68007944116079295816859781),(215,761166616981053492),(216,402911936754022087368104000825898427424786),(219,454916894383251488),(220,7637807818416556556438),(221,32039744336100953516482585),(222,436900847009005628),(223,8486457093106046279701),(231,436899743067701265),(244,23019094076),(245,15089819494550180372486),(246,3579082725450534092808),(247,51513264173823492832552645276297535510),(248,1261030437329993745),(249,123709890871459),(250,1966243),(253,58488323989294119036182413722093928452),(258,126037305911851280979632196),(259,10773132750418941878276),(260,10773348923201055662084),(261,55528357437472),(268,101167217877125),(270,463924093772029977),(271,51177427983607004093961859931406770182),(275,2150190462955089381193552801316896),(276,131956026753228),(280,255044967753962742426009722905),(281,3800277004653611393031),(282,262460819745340580137078677510),(283,62126098391060),(284,10847144912193109417990),(290,33551491960485439341019180),(293,131956496638158),(294,240188176088437726687944441877),(295,1035923583082487942),(296,1035927981531652230),(298,3800484175735572308009),(299,886464203846024866999950450725),(300,1657386790648389673),(305,463924091624529961),(308,62129319632949),(309,8412679184485817065497),(321,436939674904539873971910101349216985186313),(322,1769972931565568044),(324,1022569605905532871670086443017),(325,508963389520183344),(326,33249039099604256472604708),(327,508963389520486485),(328,180326148710470),(329,130868175544350745624223752),(330,102266259734690),(332,11807303344999421444116),(335,210559631171616),(337,1391667816369397842),(338,9187235237013813370920),(339,2951794321361308123144),(342,8302034751048126169233),(343,101717107875892),(344,9187564039924893294742),(345,534845714311215542739106144369),(346,269902968640626434002379194434),(348,15906668685),(350,122112982164856432774217781),(351,46691283542408124866800931472272465940),(355,1477295581440581649),(356,75263934062532691300622376),(358,136899399024664),(359,1032508491654038715962998825001),(360,123709890871443),(362,1744948),(363,136904230862944),(364,67103352950413652806238343),(365,14906410421715749642272),(366,1121512867729408024),(369,9445746396616225038481),(372,25501999173),(377,4169450606049742200894),(382,40047537162667575893057693577821429896),(387,508963389520461865),(388,115154353777909426801123369),(393,51177306242105847302383458256748224518),(394,72846562295392469364818062),(396,3800421130838347161622),(397,7674561691126296838279),(398,1612350795918647383),(402,3394583748519789887508),(404,508940844431228945),(407,77380107905922524700663953),(408,10920936384940078211079),(410,195720251220053),(412,136901614182452),(413,1531277205459083332),(415,508963389520183332),(417,1711537186748645421),(418,1117016417277452433),(424,7181353014),(430,101715093651496),(431,210564060848188),(434,1026944425064693846),(438,46525130010744942251767831228198420505),(439,136351724003460),(440,262462330902642123870004674578),(441,15384863813639971684378),(442,8302034753247350726801),(443,8117378134933868019852),(445,8855392002071988019253),(447,30240126795798),(454,103915527094324),(456,1116980129031184516),(460,15975159623998408925225),(463,1878034033922203674),(464,495452590638030895),(467,86871082541081),(468,34155954870293305093259286),(469,2150170652891814121086016708526124),(470,53332153114694),(478,80273342496835),(481,69288301455047769355612546311119028268),(483,1031444175731146949),(484,4868323061667661521313334222291077),(491,508962288934993997),(493,11953940565911115702276),(495,122112945239815046994165782),(497,8523251547150365147271),(498,117111680180356),(499,125358554259588),(507,250093207781356223204140810257),(509,99143944944950097314693188),(511,46691283542408124866755892177463877652),(514,26296424243129542303227924),(515,126457663250566),(516,12618969110134265290759),(517,14056914439506230026321),(518,4169459613248996679725),(523,1153045214162165905),(528,15053020595190753755202),(530,923326993851793540),(532,932334193106534532),(534,14130669886754983174168),(535,986377388634980484),(536,262472306053458114634320543810),(540,51681207746592),(542,13429734148748914237484),(544,72846340956972236466946222),(545,1031444175261311109),(546,9445818464106941358256),(547,436896997912608790),(548,1121509018432184360),(549,7969961827575153287321),(556,7221379674953011108132994792587316),(558,227056735150159),(559,128452427041132916653998094),(560,20737523765),(561,274854728797776962301364633666),(562,108210298300759652438523911),(564,1072088113691553320437907980313),(566,1261029338288168967),(569,504459237049933865),(574,12987016787981905879119),(576,122406949352292283289100309),(578,8412152194057900466201),(582,1657386792527863825),(583,2271892347914856037619194541916176),(591,62129185759317),(592,508962289740341333),(593,15385413319318588661845),(605,32644649999299481734447124),(607,508962288934756377),(609,4058747619210361757718),(612,841868142201202195126154838070),(613,6789226065278367047813),(615,1657386792661942313),(616,71946615422696261450314445896686911492),(617,16711401572),(619,695797565606617875364645765145),(634,126038486647587183983501353),(637,7748142940296344128765738736795692),(641,10268876852),(642,486442092177580112),(643,34156250072239479542202414),(644,2039860),(645,1842030525804920878),(646,126034427818946618084982790),(648,596749969941091719748711989381),(651,7896161280000776380441),(656,77379554476576516424859807),(659,60476830949398),(663,42540184482970700091045944135030931496),(672,2150170654705387399023387805843522),(675,75264524615085071064031439),(680,29319587432452852163985428),(681,5050914268120281686995631474311208),(685,99143871207526043029733446),(689,515036255277607906321127030918),(692,124832438024648248009343016),(694,4401807827395076979691941702762632),(695,1116980129165262980),(703,1044962114592628775),(706,14295408701),(707,40047415443446921698704476161950449704),(709,56826647010265992777517147403539652617),(710,9187235206776908062760),(712,64683729892287323039801364),(716,108207052182773762571952211),(717,13208377720165357707305),(719,8377521586993607936938200231764038),(721,8301953676907440758934),(727,74962256325246109626187959),(729,69521204589642911155667092),(744,51682885427225),(745,454914145604223036),(748,55531042127949),(755,13429734148748914294828),(770,13503521126143398363182),(774,131407076245678),(784,8707854109071898083461),(786,1531277205324841037),(787,716156463525953590),(788,436899745416683537),(789,1085494519158989007),(791,1121516718168203417),(799,235302065684530),(806,4169428083102863474758),(810,28317776302989068642130713966038496449290116964356),(812,8191327264454925869188),(821,208914457788469),(831,6652877963395630028434681800736772),(833,1769950938648330244),(835,1787965337157812228),(836,1751958533056086060),(837,1823994134176776196),(838,1842008532686258180),(839,62129320009815),(840,1481746407194722384),(841,1071984270166900942),(842,12654930343813439741990),(843,1040455223477985487),(844,3547445),(845,2287666511357753475104),(849,3481873),(851,262471398731606831842753298436),(852,193520556802065),(853,508963386902937641),(854,77380144799408472895103136),(855,72845418376549429549342860),(856,1441205210763829265),(857,10293760624173689438274),(860,3449113),(862,3514649),(863,3547417),(864,3219739),(866,3350811),(869,3318049),(870,3350817),(871,3252517),(874,3252519),(875,3800421137435417001991),(876,3350823),(879,8117526762517664358547),(880,197369921331301),(882,3547433),(884,14352044320389790793794),(885,1783483730447679532),(886,1819512527466643500),(887,1842030525603495980),(888,14942340130748496445506),(891,495452588020785190),(893,77380439978843247752970392),(897,7674638263316085088398),(901,1661872247662780441),(905,1819512527802261548),(906,3547447),(907,218259904036963),(908,229254751731762),(915,3547457),(916,3318085),(918,11990861078954968186946),(919,80273342496875),(924,34156139355743492426244121),(925,3481929),(929,1477237307995709508),(930,1121500773102117017),(931,756685010740740136),(932,1026900988382969956),(933,954843394345042004),(934,131951194325124),(935,175934678671392),(937,15384967400829514850329),(946,1724939137335443543),(948,963850593599782998),(949,819735405523927094),(950,262472305979671137239970709570),(952,131407076188334),(953,1035908187637710950),(957,34156213124709237045723168),(958,3514721),(959,684627416702812184),(961,1008886589873487968),(965,3449189),(966,3481957),(969,31133566489239492101455880),(971,999917878961954975),(972,3481959),(973,48851218183378343652283336667714215941),(980,1441184868859060241),(981,15385039458423552778281),(982,534855082711522775972787028022),(986,3481969),(987,51177427936563469212387987540404125700),(990,227055728476210),(991,51177427936563469212387987541813526534),(992,136354073264332),(993,1116993323170717828),(994,454910295165706265),(995,9445746396616224137249),(996,1035890043883544624),(999,1441205211099373585),(1000,1121528813467279513),(1005,3137845),(1006,62129319952471),(1018,6752283041383941660822),(1026,3984951637365066612804),(1030,13209345994085242626116),(1034,548888),(1035,202317723639825),(1045,86871217586308),(1050,118207768879236),(1057,77379554490087315441213600),(1064,67103315912816914985115793),(1065,1441214007192264721),(1066,59152694578462176571797440854736879652),(1067,77380144799408473028944017),(1069,2150170653798176453410861072367660),(1073,14647097636781151133702),(1075,423386195876323335),(1076,1445681871416754201),(1077,4058747622507218919465),(1101,508962287257051184),(1104,8892253978219376681096),(1112,4169428084750318698521),(1118,508963386902937648),(1122,32039670540121858879045636),(1125,15436669071),(1126,123622995615119366364069913),(1127,27808430103891370167156756),(1128,27808430103891370167140360),(1132,136349240836228),(1138,169328750534692),(1145,1396149973305188390),(1151,210013633912911),(1156,15385039467769401614361),(1160,1013428127954239647),(1166,222108462866476),(1168,1540287703718486098),(1170,1333091880732508185),(1171,25637412974),(1173,29319919527894322736472084),(1174,136349105725449),(1177,463918594066292761),(1178,3416421),(1180,25637544159),(1181,11363577188362718978073),(1182,11363577188362450542617),(1183,3383639),(1184,2810185),(1185,3800452665382459850760),(1186,3383607),(1187,18740379517029239962648584),(1188,208914793275469),(1189,3416445),(1194,210014305050686),(1195,31133049971380634846961686),(1196,436896996302168086),(1197,186923755462741),(1201,3383679),(1204,84122774044758),(1205,9445854489604150075545),(1206,3121521),(1209,1612349146651205702),(1212,34155954870293305429254226),(1213,3137889),(1214,1724931989905735712),(1215,3800421139085556629524),(1216,27716730942),(1217,21542715454),(1220,486445391383593045),(1221,8080633258977015267468),(1222,3416405),(1224,508967237810896944),(1225,212951379493209001652161396740),(1226,2892097),(1227,1445708813008764960),(1229,11400551763843150684201),(1230,3449173),(1231,30528513261094473681895444),(1232,1121520016703086742),(1233,23019241566),(1234,29319845709414273399390228),(1235,4169401061503286976544),(1236,25636356151),(1238,3137857),(1239,188023401308247),(1240,60477300670496),(1241,1715931938080702534),(1242,7010478905023045746830),(1244,175925551824928),(1245,8191070525740457050254),(1247,1724940787072729168),(1248,3023207),(1250,262470492037476332793191841836),(1252,101167351906367),(1253,9150670551779823460556),(1255,92369782513704),(1257,487303126926414804873430394193598350737452),(1258,508963387439824934),(1259,3416373),(1261,1878056576125411364),(1263,436896998315434008),(1264,4169459609947844509728),(1267,1035949974583173326),(1268,3514709),(1269,10805780576),(1270,8302007711854148780053),(1271,1013427024415604872),(1272,1013428126947205273),(1273,3383655),(1274,2941285),(1275,508966138433749040),(1276,15384967400829514850324),(1277,508967237341282352),(1278,1013428127954034847),(1279,1612349146651058246),(1282,14942245541958624911366),(1283,2951794321361308139528),(1284,1715904446934171668),(1287,414364154623983636),(1289,270246217769025556),(1290,50581092057124),(1292,3136189716049103593478),(1294,3121463),(1295,414364154758316070),(1296,8191210140077684605070),(1297,72845455265533977341075592),(1299,2292187139941325809354706210111532),(1300,277331515939669825596911108140),(1301,564544788650871282852390412329),(1303,2150098843603716459575852614696964),(1304,50581696118816),(1305,210014305050718),(1306,10330559516385485201430),(1307,18135842865286575351300104),(1309,34154368198067297917779976),(1310,554661822473859659052858130574),(1314,2271904730338006202848682145497134),(1315,423372453524684838),(1316,188022998622275),(1317,3449175),(1319,262463237744567271133242507268),(1320,72846082666534655126773920),(1321,3449161),(1323,1333121018059104264),(1324,3579091732649788833800),(1325,3137847),(1326,231452566929416),(1328,1032498819066746063026261762116),(1329,117110270582931),(1330,3449129),(1331,486442092378849357),(1332,27985150012),(1333,436900847076114492),(1334,436899746759016480),(1335,1387141674270367780),(1336,42540184515161372426549391290252247202),(1337,13134536697925339521029),(1338,3800443658184346435652),(1339,122060489269407),(1342,13134536681430517702697),(1343,436900847075967008),(1344,67102098387169056237207694),(1347,968374535400382488),(1348,436896998315491350),(1349,3514711),(1350,26297272838396777641328665),(1352,10920927384338698674214),(1354,170427993727014),(1356,1531278304836354068),(1358,3984933619668022165536),(1359,99516473852051),(1360,1540282755446382662),(1362,2287666510258040471572),(1364,1585329197751697433),(1365,1477242806694625288),(1366,5192910944804581875748040917319765),(1367,436900847075950624),(1369,59377789141024),(1370,59377185062944),(1372,9445746394413442785361),(1373,1031445275444158597),(1374,1607818055877165076),(1375,53332152868889),(1376,25502294061),(1377,208914793013293),(1378,3514697),(1379,2695465),(1380,193520556802127),(1381,1585329197751713809),(1382,986407080079646870),(1384,1531279404817883156),(1385,1477224662940590105),(1386,123709353918617),(1387,1531279404817883218),(1393,414377898989232148),(1394,136903559774294),(1396,50583239565332),(1397,53332018634777),(1399,25502122037),(1400,50583239565337),(1401,77380144857964065150337196),(1402,549700692219197857197966221462),(1407,1531305793096949828),(1408,2150190453584585897409895756611588),(1409,6641584521856076283929),(1411,14610298737421724516418),(1412,454914142919532576),(1414,25636487227),(1416,208914457731149),(1419,10920927384338228887577),(1420,34155733464315227883773977),(1421,31133049971388881184170004),(1422,1333088032240312328),(1423,279245718563242001),(1425,633894821650777292973083459718),(1428,1265558230038773780),(1429,6896281736338326593711902633803780),(1430,3481897),(1432,1261030437799796756),(1433,1265559329550417942),(1435,124830151204892793897754711),(1436,210013231177783),(1437,136354543149262),(1438,27808430166941764950343700),(1439,50581561860128),(1441,2629913),(1442,1540278906014343187),(1444,14093816931553764818988),(1445,23958749244),(1446,9445746397711977652305),(1447,15237402456538739040278),(1449,1261030437799796758),(1450,27985281116),(1451,508962288934813732),(1454,10330415389651463372805),(1456,10920927384338228887560),(1457,436899197473046560),(1458,87421241950355),(1459,1657386791655301168),(1460,999920074226868371),(1464,454914144463069225),(1466,860283196406923411),(1467,2941225),(1468,208914793406556),(1470,75263602088697212062343316),(1473,109413756493959),(1476,3984951637364395507720),(1477,33551491928950896100589612),(1480,16710983780),(1482,14647012062339038109700),(1483,62128246087728),(1485,196820165517379),(1486,1657386792527913008),(1487,210013231210558),(1488,3726683706234373513257),(1489,77379554463065167451390111),(1490,77380144799408473029337248),(1493,208914793406524),(1494,130857386434599),(1495,15238051027663786270742),(1496,1085469776657268881),(1497,101167352037399),(1499,7969822190145161576581),(1501,101167351193623),(1504,846777897163235461),(1505,1585320401457291344),(1506,1035945576267300947),(1507,1080981565830127687),(1509,968375087236694163),(1512,1477224662806372377),(1513,828762946817564807),(1514,1040432681274491015),(1515,1612349146651090982),(1516,67102135271651103913197713),(1518,101167352111254),(1519,508963388580306952),(1520,1612349146651205670),(1521,1121476580557750356),(1522,131951059410985),(1525,436900846606352444),(1526,72846082459336082153635976),(1527,1612345298226176038),(1528,136351724019863),(1529,71939277558301698171330705),(1531,1441214007192395808),(1532,12101573072442370629639),(1533,3023129),(1535,118208171507859),(1536,118209647992979),(1537,25994340335139282386731012),(1538,2287666498711490576404),(1540,436899197338763296),(1541,1531277205727518788),(1542,1396163717401862163),(1544,1585320401255964704),(1545,13208332681418425950249),(1548,1117015317564457119),(1549,1612350795918647366),(1552,12101519022650443505689),(1553,11437373169107428777991),(1554,208913316880444),(1555,3137817),(1556,1603343596663906372),(1557,3210116307782828728345),(1562,31133566412661804285370376),(1563,25635987503),(1567,3948067158065498464297),(1568,1396146124343336982),(1569,1540287703248216083),(1570,12617964804669589348377),(1571,229254953082957),(1572,25502122043),(1573,1612345298024325127),(1575,10330559509787811454981),(1577,25636462686),(1578,4169450606049742061616),(1580,107606942186589563183054925),(1581,1612345298225651719),(1582,21475319840),(1584,13134536695175419764772),(1585,122115601602514899060604972),(1586,1333088032240345093),(1590,14508622630532926236950536),(1592,968378385771577503),(1594,49183504813245866964854251157456994308),(1595,968378385771470887),(1596,2271899778577775274351287710793772),(1597,33854018585804027250196524),(1599,1819512527466668073),(1600,1085495069048758447),(1601,1612350795918622807),(1604,2287612460464636952584),(1605,4169243416824295890964),(1606,5192910944804581875748044407046296),(1607,886432171481282684980134993958),(1608,25637150814),(1609,7674638256168252850309),(1610,8892262976071775912072),(1611,279245718563225617),(1614,14942340134597927993410),(1615,14610298741271156064322),(1617,101167351906343),(1619,1585320401457291296),(1620,122060220317767),(1623,1117016417612955807),(1626,72846082454832482526281868),(1627,270246217769156630),(1630,824242854582845526),(1631,136905304703076),(1632,29319919527918515347783700),(1635,8117490733720645304465),(1636,72845455265533977341075596),(1637,53198639737299335484866695),(1638,1441214007326769193),(1641,195719848542285),(1642,4058720597062372016160),(1643,8301863595016805597320),(1644,1396172513025081391),(1645,508963389520248849),(1646,2150158270771006118240176891420676),(1647,7895895594564756512854),(1648,126451421151299),(1649,1117012568382750917),(1650,175924880547857),(1652,25502253109),(1654,14499438108649850052614),(1655,508966138433732688),(1656,557139212270719285252192338054),(1658,229255758520380),(1661,123709487833241),(1662,4169450599999676424224),(1663,29319919527919614859411478),(1664,4169419078102967418933),(1665,999917878961954969),(1669,1035946675980648595),(1671,7969822189595405721735),(1672,7637744768020833730696),(1673,7969822190145161560199),(1674,7248240688),(1675,756688860038086696),(1677,15089828501747556081668),(1678,1121496924274548889),(1679,56631359103061),(1681,6789122479188201316485),(1683,815243901531111464),(1684,32039854985043497655443502),(1685,49185168260547003370952711881441484836),(1688,56826646987983072070380302455355416580),(1690,208914457518133),(1691,210028196233263),(1692,8191340761509778415758),(1693,3800484189481279455252),(1695,210561845985288),(1697,3210102794234831904775),(1698,99143871148965503038455812),(1699,552184128711348520985161769100),(1700,47834460708919),(1701,1387141674270367764),(1702,170427993702422),(1704,18135842874288826065534996),(1705,62129185398825),(1706,1441214007326711849),(1709,9445746397715938082969),(1710,463924643528040470),(1712,2695489),(1713,1013430327178879126),(1715,9445854485756329459865),(1716,7969961814377993674887),(1717,153933305790481),(1718,968373436022988947),(1720,117661570228367),(1721,8191327264457945718919),(1722,557139516568425717738950090902),(1723,3579082718850914066440),(1725,1477234008655208465),(1726,1121528814003601508),(1728,2924853),(1729,118761685901462),(1732,77380144848956864352092305),(1734,55616823417926319323906193),(1735,170427993726998),(1736,28991782972),(1737,100616455241791),(1739,7969822186296669437985),(1740,1396163716932083737),(1741,202317723713553),(1743,1040453574142976135),(1745,1878054926186635317),(1746,229254684647477),(1747,122060287959175),(1748,9445746397715736666272),(1752,2287580933617575141384),(1753,1013422626436186257),(1755,8302007711854148894868),(1756,8302007711854148878472),(1757,9445746397716004733009),(1758,15385025955320782168085),(1759,1441205211233689625),(1760,126457663250599),(1763,15053034108739421585474),(1764,421967749342159458715783104809592705564676),(1768,486442092378890272),(1770,495449291633631264),(1772,86871619936289),(1773,32039855016569794759639046),(1774,229254684647484),(1776,184667377609375761),(1777,210014103625815),(1779,67102098400679855119319182),(1780,5030592243528567713122289458528404),(1781,1153045214363517087),(1782,1787965337627672585),(1783,1035927981732978822),(1784,12685050031),(1786,1000287590490655056357805555744),(1788,1603336999258464292),(1790,210021687107687),(1793,1531277205459083284),(1795,9445818456959444811921),(1796,123314344747336099095494722),(1797,9445746396616225054880),(1798,13134545706772720951337),(1799,2150158273491163044391430960373764),(1800,1265563178176782358),(1801,28412966877236173258014740),(1802,508939744919584785),(1803,436899747228778528),(1804,1612349146651205719),(1805,10846928735012546469897),(1806,1540282755445891091),(1808,1540287703248683030),(1809,93393578326355713534165036),(1812,136353803935839),(1813,8264857501485405077600),(1814,981897982155816976),(1816,9445818456959444689056),(1817,1657386790648406055),(1818,4169428084752600662048),(1819,105016045478050),(1820,262472003526792244406432153644),(1824,7139670653093635900657790280368160),(1825,119311306506264),(1826,1391626030229389320),(1827,1121515609998917656),(1828,131956831281231),(1829,136349710721158),(1832,1612345298024448007),(1835,8412679160296561352741),(1840,9187564043776003080376),(1841,508963386768678960),(1842,1008926177124515936),(1846,1067474069577007252),(1847,824258249356419222),(1851,119687567288493311217205314),(1852,10330320810210863775751),(1857,10920927384338698674184),(1859,968375087236694169),(1860,7969822190145161552008),(1861,510088727061914898415020589200),(1862,1657386792192319536),(1863,227056735281214),(1865,1842030525804879918),(1867,34156176199688194714189870),(1868,1873554076613664806),(1869,8486502191234995904659),(1870,3800484193329906098217),(1871,1477237308465479748),(1873,1585320400853245984),(1875,1540282755446136851),(1876,463926290647785513),(1877,13134545706773861802025),(1878,180326282944580),(1879,65289927187904618030112904),(1884,9445746397715535364256),(1885,855784546662342809),(1887,229254013558861),(1888,208928684621869),(1889,2150190453584401461496005454520324),(1890,15348082927576656674823),(1891,14647106643980540108804),(1892,8191210155471317229710),(1893,12581143367518601535526),(1894,1612345298024652847),(1896,10330568516986596392967),(1897,10330415394599735599109),(1898,8296352310013454361379438493581316),(1899,1720563079983022159),(1900,1531279404482338836),(1901,123314344738325600836091970),(1903,25502195757),(1904,10330568516987066195975),(1905,10330361342607443001351),(1906,8301967182756440096913),(1907,202326246514785),(1908,25636487223),(1909,1121514518004293785),(1911,25502244917),(1912,262471398990104467996261335084),(1914,1387164214124453908),(1915,25502253115),(1916,1085494519158923462),(1919,1040432130981879958),(1920,1387137825308483604),(1921,10920963408737201324040),(1924,9150648037628500541540),(1925,59847953106111429574983815),(1926,14610298739071461736514),(1927,262470492369517728868474404903),(1928,8892321549808993599661),(1929,41210611658986026706001381884588925076),(1930,1477228511097069575),(1932,1540278906819895303),(1934,7010591510957521100935),(1935,18135842811238431282331656),(1937,614084758006532751171349897364),(1938,8412404431376664789092),(1940,1914091971288031280),(1941,981897982156013608),(1943,810734804546527253),(1944,115456216225864118448963628),(1946,8264952076524132671509),(1947,1603338098971279396),(1948,8855247886883912065045),(1949,8412399899736201928725),(1951,10805780496),(1952,1441214006856720401),(1954,9187302802008038432921),(1956,1008890439170834528),(1958,860288145685758111),(1959,549700692145365843807275499662),(1960,1387164214124494893),(1961,1062184593820167800035664404501),(1962,6789217066326187851929),(1963,75263602088697212062343304),(1964,8264965591174996852832),(1965,15089819494548301324294),(1968,10330559509787341668357),(1969,77379554463065167250063519),(1971,6789090952340602355733),(1973,122115602805093648588161077),(1974,228702579818544),(1975,5050874653734763719376046192853046),(1976,25636356143),(1979,8191340761509711257750),(1981,1294388),(1982,68010047175525681025196180),(1983,1335348),(1984,15033172020),(1985,1116993323573371012),(1986,6789226072425796722838),(1988,228703116754952),(1989,12215107647),(1990,9187491959788853706900),(1991,226506979524625),(1992,14906410425567597207584),(1993,29319587441460051418726420),(1996,4169401036213244305413),(1997,1387137825644060713),(1999,9150274191577006022788),(2003,153933305774097),(2006,2292174757216165572668443964325932),(2008,10957820880733260390441),(2009,8153915791976446951432),(2010,65287897906426778783719557),(2012,77379554490089513927573649),(2013,77380403053827703516528799),(2015,1842034377115516977),(2017,6247244631740855176926266120110086),(2018,14906410421716219428896),(2021,4169428086949476229161),(2022,32040039493021579400593414),(2023,89467299877542882445697032),(2024,828762948294140054),(2025,123615100264526885496700934),(2027,495447641896403014),(2028,6789117975588439728263),(2030,136901412159542),(2031,1387141674538803220),(2033,1387141674135879699),(2034,125358352932996),(2035,162730472669201),(2036,102762605791365006471888902),(2037,436896996302168089),(2040,202326179454993),(2042,68916446482411162749247630),(2043,6247190149987231109247751772323846),(2044,1387154318989631524),(2047,3099161103420054618116),(2049,62870046294216368882516103),(2050,11363649245956488470569),(2051,18135916674775919785852948),(2052,232759023736076107084845989908),(2053,2271892347914966736099684710367248),(2055,1603468391099310157),(2057,175925014896672),(2059,13208332681416278089735),(2062,13208377720165559361615),(2063,1720437186975457367),(2065,99143871148965503710101574),(2066,15089733919008555704326),(2067,633898146602654646518249029806),(2068,12101528030948404568089),(2069,2150190453584770364850632852127748),(2070,77379554490089513994674321),(2071,1040435979809448071),(2072,12618036868861837647879),(2073,15237506057473787895815),(2074,3800484190578979282985),(2075,62129319977047),(2082,945851479941218434641363648622),(2083,1121520016703283359),(2084,42540326459839134726127979782456148113),(2088,1603340847884836949),(2089,1878060425154437205),(2091,77379554481079565960872095),(2092,1035947775090065607),(2093,13023815693936053395461),(2094,32040039493016631397294126),(2095,67103352950414751847989380)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695783 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118614e84610531 0x1a2c1fa801d0519 0x118448e89c5048a 0x144c28d82830776) (w 0x17470b8397073a 0x58408d8117021a 0x21dc2c284d702b6 0x220443988790b22)) (q (w 0x744070802310fe 0x330482d8992803b 0x17628c81d1194e 0x2e0c02e853109b9) (w 0xd345ee824f0076 0x8c439832d06aa 0x2c0c00e84c101c2 0x44c40788770a32))) (q (q (w 0x60c0c7858680bb 0x349c0ec809d0382 0x63c04e8de6831f 0x44c5818d2703b2) (w 0x73c3f7805d105a 0x138407088770a32 0x404407801d01fa 0x14c4113405d8892)) (q (w 0x21fc440887300ba 0x21dc28c81d10046 0x7407e84e10aa6 0x2d5202ec101101e) (w 0x11dc35b812318f2 0x15440ad84a700ae 0x183c02e8f93119e 0x38444088730aa6)))) (q (q (q (w 0x138443b851903a2 0x404407801d01fa 0xf3423f89a480bb 0x138443b851900ba) (w 0x203c0e8801d01fa 0x16ca00ec0e10202 0x20b4407813309d2 0x17601181cb03a2)) (q (w 0xd7207ec1dd1f69 0x273c0b981c70e9e 0x1fbc35487810e4e 0x35cc465874701fa) (w 0x3cac685854f0896 0x1464011862f0266 0x13a4224801d00ba 0x14641528877105a))) (q (q (w 0x58200ec64310ee 0x2aba02ec1d1057e 0x163443b40fd8a26 0x7600e88790c86) (w 0x362080c387167d 0x206cc4ed020e 0xe3c00041078c92 0x63e10680008247)) (q (w 0x20e7c3610001 0xd54000420d8432 0x89e19580008433 0x2088c3170221) (w 0x3e400041098212 0x3de07b800081f3 0x2082c1050001 0xd4c00042138426))))) (q (q (q (q (w 0x85610a8000848b 0xd9a141c31706d5 0x2f04000428d862e 0xafe6008000854b) (w 0x2195ca610001 0xc5c6f843539ada 0xd86737800086ab 0x3cba1b3c3171e69)) (q (w 0xc5c79c436b862e 0x112654f8000871f 0x2230cf550001 0x335c00044d79d76) (w 0xdde18b837689b7 0x218bc3170991 0x128c0004205840a 0x23a401188e08003))) (q (q (w 0x132608c8ee28947 0x118e33884630ce5 0x154612f8bad0835 0x405a2a9c0e11b19) (w 0x312c36a81591c36 0x1a6449d8fc30dd6 0xb940c98ce90fb2 0x15f407685d70776)) (q (w 0x1adc38f833f0406 0x5661c38cf50f2a 0xcfa0c9c3810a15 0xd2a19fc38b0406) (w 0x252c674450b848a 0x16160ed8e308ac3 0x27cc19b863b1825 0x146c2898c78866f)))) (q (q (q (w 0x161e332866311fe 0x158a2c6c1ff13b5 0x7e47814563893a 0x24d463089da8b23) (w 0xe6c7e545a187a2 0xcc45638d448b4b 0x1cc394868b07e6 0xb6c6fa88688b4f)) (q (w 0x3c7c07480e30b4e 0x252c2c345a780e6 0x161e38e871f12c6 0x1994674843f0bcd) (w 0x327472045a9870e 0x294c3be814a8b6f 0x1e942d487d30fae 0x404c16d8c5d0dde))) (q (q (w 0x1cc2d381f90b0e 0xcc20a5c38703a2 0x38c6018c5b16ee 0x58c78f8b5316ba) (w 0x239442a416383fe 0x1a643c583b3173e 0x1f4c69b88ff0726 0x1c7c3ef87450fb2)) (q (w 0x15f4534881b0cca 0x23b472b8aeb0a32 0x22ec321864111b6 0x98c4538839070e) (w 0xbc4746433190f2 0xcc619888f68b0f 0xcc4477802311ed 0xe1c0e782a48663)))))) (q (q (q (q (q (w 0x3df441c45a786fa 0xd8c07f8db88b77 0x13c46dc45bf89e2 0x73c75488a68b8b) (w 0x8c47785c506b6 0x3fc57285bf10f2 0xac27885ba8b7f 0x372419145bb8b7e)) (q (w 0x23c472b830b1ea2 0x21e411588ed1176 0xfcc4eb89450a12 0x97c61a86dd0db6) (w 0x1fec02f801905de 0x1904476800719be 0x21e42dd88a70456 0x8c47785bf00fe))) (q (q (w 0x266c2d38a6e800f 0xd6c0e788a71cae 0x190443c88ed000e 0x8c47785bf00fe) (w 0x354c15888f4800f 0x21e475488a7197a 0x23b4003802311de 0x205c05f87fa8563)) (q (w 0x32f42eb85610f62 0x23d41b1800709e2 0x9a447a40078fa2 0x229c01188ef0fa2) (w 0x23dc47682b1000e 0x2f82003c8f70a12 0x2fe2fb86e11946 0x1bda158c35f12a9)))) (q (q (q (w 0x1bda191c39b0bee 0x1a1afc22b0736 0x2ba2003c8f70c82 0x190447b424d849a) (w 0x93628c824c8b4f 0x1e3c0b789e915fd 0x7dc1098df912d2 0x20418281dd04fe)) (q (w 0x8143bb86a90ff6 0x146412683d11072 0xd8c0a7864311b6 0x15f42e1800711d6) (w 0x23b447b802311de 0x816003867d0b4e 0x23d446d85c312d5 0x23bc0a78269049a))) (q (q (w 0x1c47588f70046 0x81647b82050a12 0x27822d3c5d71311 0x1fea2ddc2f503a6) (w 0x26743548ad10aa6 0x29a43e981310eee 0x236c28c86651072 0x190447683630c86)) (q (w 0x23ac10288a711ee 0xc92102c387000e 0x814284455383ee 0x1e3479b420591ee) (w 0x17161c3869a8b7f 0x814003833111d5 0x5e2003c8f70a12 0x166c3db42058a06))))) (q (q (q (q (w 0xc840fc81fd0c76 0x4748034331864e 0x27cc4ff84c68b8f 0x14dc2fc83f5127e) (w 0xf1e1e38fe48b93 0x15ca2a1c54313cd 0xb1463d45d583c2 0x106020868c8bb7)) (q (w 0x33522f3c643110d 0x1f6456145f1890e 0x345a2f9c6991c46 0xd6c15981771ad2) (w 0x5ac13488710272 0xace320888682d7 0xbb418f82a10c31 0x12411a4385870a))) (q (q (w 0x17c60e885f08bf7 0x3e9a305c49d2059 0x4240d1461181da 0x121c5e146138112) (w 0x188e23c86168c3f 0x18ce03a813702dd 0x104a31cc4e50a85 0x106a322c3cd08fe)) (q (w 0x116c58646499c36 0x366a22dcc791452 0x10ac31c464b97f6 0x3b344e9442b8046) (w 0x193e01d8fe88c73 0x3fa2328c01d110d 0x37f42cc465390c6 0x142444345998bee)))) (q (q (q (w 0x1fbc0f2816a8caf 0x139425f8cdb101e 0x21f42f3805710ee 0x221c159802310fe) (w 0x7443d416b8cae 0x14ba00ec88702d6 0x19dc2a481db0b0a 0x1394215801d110a)) (q (w 0x221c416865110f6 0x5ae32f84bc803b 0x20340728ded1e19 0x1e6476c84b50832) (w 0x1d7c3b1898d0e76 0x14be1f7857d094a 0x108436c879b1da9 0x2d1429e853f0bb2))) (q (q (w 0x14bc62284c71c42 0x15c16483ef101e 0x15f425288731102 0x21dc443802310fe) (w 0x21f400e88790bce 0x194443d401d8566 0x152c7dc401d803a 0xace19a890680af)) (q (w 0x182a164c599096d 0x130c3ee43358a62 0x1d5a25bc11d0bee 0x130e56883d10b7e) (w 0x14be769868b05b5 0x7403e807711b1 0xb7c17880c50b0b 0x18042a08f308b7f))))))) (q (q (q (q (q (q (w 0x36c22a0ce191dbe 0x2c0472845e780e2 0xc3418781fd0662 0xcc619083270c76) (w 0x1074209801b0081 0x10628c88a48037 0x19462c985190945 0x195e47b87dd1229)) (q (w 0x160c35386d70e2d 0x33a43328c25160e 0x252c75f8da314de 0xc2c252838713ae) (w 0x10522c1c0e701de 0x376c0ea84830166 0x14f426286c9160e 0x363c78c89a91d8e))) (q (q (w 0x1d7c3ef83b50766 0x160c38f870d0e6e 0x12941c380ef01ce 0x10f2059cd4901aa) (w 0x43c25c8ce91d82 0x27a438f87d90f3e 0x1c1c4eb86990dd2 0x352c64585150a3a)) (q (w 0xe1c6a480b315d2 0x19c78f40b3894a 0x26fc338443d81d2 0x12e60768d508907) (w 0x72024c0490831 0x85400e427f84fe 0x131609c8360842b 0x160e096813711b1)))) (q (q (q (w 0x1f021fbc3d107ed 0xb744744661892a 0x1e603c801c8cd3 0x13a4011812d1a15) (w 0x19f6098883e825b 0x399213dc27b0039 0x2362340c54f0a9a 0x348c28182bf0c66)) (q (w 0xb9c37746858266 0x3a4c1da83bb072e 0x2742b7469ba026 0x25522b7c1c70386) (w 0x258c69a8ac30c72 0x1ec43d7894b13e6 0x33bc30b851b0a26 0x17dc24385d70afa))) (q (q (w 0x18e60108ffe8c2f 0x20ea34ec96308c5 0x8347c246a19bb2 0x136c5b28bd311b2) (w 0x5c12281311f1a 0x1a967bd8503029e 0x1182361c1311ef5 0x4140b7802d06c2)) (q (w 0x53c00b82450396 0x2d943c143618d86 0x914281816f17a6 0x1b0c35281cb1076) (w 0x1a146f4436186c2 0x142416a88471012 0x72c1b081d30a06 0xd8636186a5048a))))) (q (q (q (q (w 0x22415281ad0331 0xa960279002835b 0x1a163f481d10ff9 0x1a960e681d31039) (w 0x744361c5091051 0xf22363c3611f02 0x32d424984990496 0x28c08480891926)) (q (w 0x1b242b1874c8d93 0x4ec0a0823b0596 0xb2e1d283490146 0x3e0a0d6c1090359) (w 0x3dfc1c681ad0a12 0x72c3638f7b0596 0xd8436141ad86c2 0x73428488088597))) (q (q (w 0x6b60d685638596 0x13465780912005 0x27401a8f4d17b2 0x2362361c49d10da) (w 0x1b267a6820d0892 0x1b5e43686c30696 0x1b261a5886d0d91 0x23c48685bf1321)) (q (w 0xd2c1c98f4d020e 0x2f5404e89150bee 0x1b5c48f86c9001a 0x158c284884710da) (w 0x6b60e586c7035a 0x66a2b1ce1d0d0d 0x33c40848851011e 0x5142918183085e)))) (q (q (q (w 0x184a291c549057e 0x15be2b78bd90246 0xe3430982a511b1 0x15bc65780911992) (w 0x12741a78ee51676 0x6cc59d819e854b 0x23c18180350d5e 0x12741d28f4d071a)) (q (w 0x184c7c182a48367 0x24465742a58366 0xe340c880a3196a 0x3b242884191893a) (w 0x32bc77280a51f06 0x144624e852b1676 0xa940bf80f90339 0x20240d981910a22))) (q (q (w 0x7141a081c08323 0xb2c0e681908367 0x21b40e581ad0432 0x148a0c8c1ad0432) (w 0x151464681b3013a 0x13da0d9c2190306 0x8a4171849920ae 0x7d410c824b0366)) (q (w 0x24342d388e88367 0x69c1fe891f122a 0x143c2bc84f7020e 0x6cc2a580570926) (w 0x64433c83610396 0x202416a81ad0432 0xb2c0e681ad0432 0x7440d682191206)))))) (q (q (q (q (q (w 0x86442341918596 0x23620c8c191035a 0x183431641ad8c82 0x7162a486808367) (w 0x342a0fac6a50d09 0x78c05e42198046 0xa960f18d22817b 0x252165c13b16c9)) (q (w 0x7cc01b40958216 0x7ce2958374806f 0x28a202bc1e100ad 0x180c1d042e38b96) (w 0xd8601185ae8683 0x31e21bac5cd1489 0x17fc28343a18b96 0x144629c8f528a0f))) (q (q (w 0x3a2a291c3871915 0x146480543a38746 0xe07680028adf 0x36f21b1c3630039) (w 0x95c00e81af0afa 0xacc3b187990e76 0x24d479b897f0b02 0xf442528e210ebe)) (q (w 0x95e2e1801c835f 0x72159c2ff0039 0x83c00e42ff8602 0x63e0c7801c841f) (w 0x72180c5c10039 0x16e400e45a78b6a 0xd661ac801c8b5f 0x72182c3050039)))) (q (q (q (w 0xbe400e42fb85f6 0x9ce139801c85f3 0x72133c2670039 0x1fc00e40818102) (w 0x1f603e801c80ff 0x7203bc0770039 0xd5c00e42138426 0xabe157801c86af)) (q (w 0x72137c26f0039 0x8f400e423b8476 0x90e121801c847b 0x72120c2410039) (w 0x85c00e42118422 0x9b6136801c842f 0x72132c2650039 0x8fc00e427184e2))) (q (q (w 0xce619c801c847f 0x7213bc2770039 0x9f400e427584ea 0x7613c801c84fb) (w 0xda2127c253049d 0x94c041427984a6 0xa0e12982828107 0xffa129c2530519)) (q (w 0x27d46fc428d870e 0x293a1b4c57d17de 0x13c473043ff80ca 0x154a2dac36304ae) (w 0x7740bc827f01c2 0x1aa471683050102 0xe1c33287d70efa 0x10a441585090a32))))) (q (q (q (q (w 0x190c3a5836304ae 0x53c00b842f084a 0x1d3446c85b50f06 0x13a468f8768884b) (w 0x1e0c321874b084a 0x8c3b9874d0b6a 0x347c3a5442591b2 0x13c427787690f06)) (q (w 0x2364011877309d2 0x1dac3208a2a8853 0x8c3b9835b039e 0x380a0e7c42511b2) (w 0x34dc2528ec5043e 0x1da45d08699133a 0x1f643e9871f0fbe 0x29a43d681ff0afa))) (q (q (w 0xe1c13187490cca 0x109439783bd0c82 0x190c3a585190ee6 0x1e0c0a78023002e) (w 0x10a40e7865d0cee 0x236428488d90e9a 0x87e28488d8839f 0x1eac4cf8ec51431)) (q (w 0x7fc1e884a5035e 0x2f8c217c38704aa 0x1dcc12a87ad0ed2 0x10a40a78023002e) (w 0x1d340e785bd0e92 0x2364212821f070e 0x1d2209ec13d002f 0x242209ec13d035a)))) (q (q (q (w 0x3b41e8905102d6 0x1dfa0b5c935131a 0x210a0d6c01715d6 0x44c82f84b90396) (w 0xc2c41589a10a92 0x19741ac876b070e 0x6b43c1867709ca 0x4f412b80170efe)) (q (w 0x4f65f188d90e9a 0x190c46c41ad91b2 0x7346728fc4839f 0x146c2f28a9c84ab) (w 0x30ac3b4442588fe 0x73c3a58387035a 0x3e22214c0170efe 0x5ac1f787510512))) (q (q (w 0x1d2476c857d07a2 0x8c3b984290c82 0x73c3a580ed077a 0x5c3bf81ad0ed2) (w 0x6b610f801791b2 0xc140e7c1e717d9 0x72144c089043f 0xf2200ec2410b5e)) (q (w 0x27424c874d0216 0x14a406280c9019e 0x9c45e581ac818b 0xd5c743402d805a) (w 0xacc03e80ce8193 0x8fc0d6408b8116 0x246c011890e84e3 0xbfc17d8294877b)))))))) (q (q (q (q (q (q (q (w 0x2d841ff8a908853 0x194024825c87ff 0xc7a024c7370dba 0xc344628e090546) (w 0x106463f847f08a2 0x7fc1e88e83083a 0x39c077868b03d6 0xc3402c42a381a2)) (q (w 0x7fc092405983fe 0x8e416183b2824b 0x1c7c1f68125200a 0x1a2c63f86830da6) (w 0x7fc024805907fe 0x3bc36e838707a2 0x205448d80d101ce 0x3fe456b4059829e))) (q (q (w 0x38343c687570e0a 0x103c02c8e0907f6 0xa8c06881eb0e66 0xe1c1e881ff0092) (w 0x205448d86dd0e6e 0x29f418f4059829e 0x1d6c3ab86990f1a 0x11dc4628e09096a)) (q (w 0x7ac02c84130c8a 0x205439b83870092 0x7fc1e8891b029e 0x19aa02cc0d101de) (w 0xe1c6a541258a32 0xdfc0e58b228473 0x369c26c84d50226 0x8c28489a90a62)))) (q (q (q (w 0x6b2151c4e50cee 0x2e00a80110016 0x19dc6d48ba50856 0x13942a3401189ca) (w 0x236c2a48836802b 0x8b4012867e8587 0x2994621892504c2 0x40a403983ef1496)) (q (w 0x17e431143fb94a6 0x33c02580ca87ff 0xae01580828097 0x3a240bb81350359) (w 0x4d402681ac826b 0x9045d98bae809b 0x107603c81ac881f 0x5cc6b480f50359))) (q (q (w 0x2edc25cc13902ee 0x4bc09481ac89ab 0x154e12080c88a8f 0x323a0accd5302b1) (w 0x28cc82285310442 0x16e62fb89f312c6 0x32477584671b81 0x3aaa064c0231a06)) (q (w 0x89a233c1ff157a 0x93a082c1050426 0x4fc5e5834b05a6 0x8843c988dc827f) (w 0x1e0c095834d0c86 0xd8c02f807900fe 0xb4e01188fb07de 0x5cc0bb80791e91))))) (q (q (q (q (w 0x3d2403f81788b7f 0x20ec2df812f1c56 0x9ea2e0c36313d6 0x85c2e1c27f1bde) (w 0x20ec098812f1c56 0x5940d788f90602 0xd8c01188fb0226 0x4be2e084ef11ba)) (q (w 0x59612b82ff04fd 0xf445f789f51851 0x594480864111f2 0x23ec110825100f2) (w 0x13bc46e83630046 0x9da128c2870b82 0x118213bc25705fe 0x94413b890104d2))) (q (q (w 0x8c47d885d1152 0xb5a128c28706c6 0x2754480816505a6 0xd3411087450726) (w 0x23ec1f7836304a2 0x94641d812f0046 0x142413bc39b0165 0x23740a788fd117e)) (q (w 0x3d1445485c109de 0x94642e883b04a2 0x37e2169c34d1151 0x23e418f857d1b02) (w 0x63c10883870616 0x29c0d6462383ee 0x70c0e3817f0302 0x29c1c980b2814f)))) (q (q (q (w 0x1bfc49f8aa10a62 0xe1c185831f13d6 0x53c47e885d117e 0x2ce01188fb07de) (w 0xda43c383330f79 0x23e42be81af1bf2 0x23ec31180b3042a 0x13bc46e84a50046)) (q (w 0x7dc41d812f0b82 0x34ec47c40b384a2 0x3d1410881c39ece 0x2cc45482d304ca) (w 0x217441d825103ee 0x12941b1802311f6 0x4bc2e084ef11ba 0x7dc10b81c28167))) (q (q (w 0x129401188fb06c6 0x4bc2e084ef11ba 0x3d12097c0b300fe 0xb5a0b2c36302ca) (w 0x20ec0b289010d1e 0x1fc01188fb10ba 0x23e20b2c12f0166 0x95c18089010d1e)) (q (w 0x1fc09781650b86 0x8c47d80b3000a 0x2034353400586c6 0x23ec81a82d68167) (w 0xe747d6412f8046 0x1f8c666861b161a 0x27cc3cc87270f5e 0x17dc3ee8c830f3a)))))) (q (q (q (q (q (w 0x23f445f890105e2 0x70e21a848e82cb 0x59414b8f451075 0x22a401188fb10ba) (w 0x18ec0028509025e 0xd34027824e82cb 0x27ac0988d1d02de 0x3841ad80231076)) (q (w 0x14284812f1152 0x8562fb85f2809f 0x1f8c338843f0309 0x1c9c4a5856114d2) (w 0x1e743ca87990726 0x183c41d859d0e8a 0x5940ff81fd1602 0xc9c31d830f061a))) (q (q (w 0x23f445f8f010642 0x22a401188fb07de 0xe1c0278005025e 0x3b642a041658a12) (w 0x10fc4b189f30742 0x26bc67483870cca 0xb9c6954185927e 0x61210bc29703f2)) (q (w 0x4c410b8e230c02 0x2cb44f487d91076 0x1c143838699042a 0x22fc1c381650dfe) (w 0x8c47d88fd10ba 0x142409788a906b6 0x16481804f000a 0x13e12085af04f9)))) (q (q (q (w 0x1082097c3831fbd 0x3a5c2ee88e51fa6 0x31fc38988f282cb 0x10fc171418585ce) (w 0x23c03b8cca842b 0x298c5ec81ad0566 0x180c338421783b2 0x39141934251873a)) (q (w 0xfe45998ed084cb 0x7f451b42d38236 0x8ac191406780ce 0x19bc766885a861b) (w 0x15f45c5867112e6 0x178c10185888647 0x80e1c585e31696 0x2a199c8cb0381))) (q (q (w 0x152c0054383974a 0x1fc00b438b8a42 0x83c13843f980f2 0x51c1a64271869a) (w 0x23aa0a3c2af047e 0x3efc2104005800a 0x82436787a089df 0xd5c26581348a83)) (q (w 0xd5c75741358102 0x24405082288b13 0x8a2050c04b019a 0x28605084990926) (w 0x2a114c5410b51 0xc441b94541814a 0x1bd4360828502fa 0xb8c2b0417d85ee))))) (q (q (q (q (w 0x17743334285825e 0xdce7868c25160e 0x2072102c1e50409 0xfe40bb4005800a) (w 0x170e24b800a8b83 0x4a60bc812907f1 0x76404782b3019d 0xbec11e827c8bbb)) (q (w 0x50c785427d8b5e 0x90e201824300ee 0x331a201c3f317f1 0x2edc026462383c6) (w 0x35540c883b8809b 0x7e463b825a8c8b 0x142e09c850a84b7 0x1994331851d05c5))) (q (q (w 0x19ae0328dda8ccf 0x3db233fc30b1f35 0xe62340cda5070e 0x1f43a64399870e) (w 0x5fc00b468580ee 0x24403b807d0336 0x5e18288a10a5a 0x4c004800f0359)) (q (w 0x3e02881a68013 0x2282009c85103b2 0x4e40b7405183c6 0x150406646a586ae) (w 0x2a066c1d91142 0xc1445080cd092a 0x1a9e1ab834a8a83 0x3d3a027c305009d)))) (q (q (q (w 0x125405280350a9e 0x1b0600481d9028a 0x11fc2ae869b0841 0x19ac20d469b8a6a) (w 0x1a6c654866b8826 0x1b1e09c85310a6a 0x1b26032822d04b9 0x1b5e1ac83571051)) (q (w 0x31c236cc139150d 0x4cc0bb46e38482 0xd8c09685c08dcf 0x17060eb813309d2) (w 0xfe4373c1d70dcd 0x1b9a379c363025a 0x150237ac3630102 0xe4c35346f783b2))) (q (q (w 0x180466a46a78272 0x39e237ec53b08ee 0xc3c39081270d72 0x1acc55283b5180a) (w 0x211a093c3510dfa 0x14c416f88090026 0x7442f889e10b76 0x4e00489150bee)) (q (w 0x206472386f5106d 0x13040e981d10ff2 0x4cc0eb85b2861f 0x20a472181030be3) (w 0x3a466e46b38982 0xe6c509837f0dfa 0x111237ac1d1070e 0x8ec13782670c1a))))))) (q (q (q (q (q (q (w 0xc41c9834f0696 0x1acc2988c190a9e 0x1672133c847028a 0x1ae4343857d08da) (w 0x1c8458383a113e6 0xa5c07480e30e3a 0x49c6df86fd1566 0x7441c383931e9a)) (q (w 0x29c22a7c0090dea 0xd2c11d826f0ee2 0x60c0048429069e 0x232c2a781c90302) (w 0x51413384dd07d2 0x245435986f5116a 0x183c46b891b0982 0x2ffc0d641c9908e))) (q (q (w 0x36c6c18acd012a 0x20a472181030266 0x3a40c340db8982 0xe6c509837f0062) (w 0x33520c3c1d1070e 0x18dc2fa84751b26 0x14c460c85ed088a 0x29743904267828a)) (q (w 0x122463883931b7e 0x7402f807d1012 0x367c1f481ad041e 0x1fd417f826709ba) (w 0x22d41208a63028a 0x16bc06d81d1030e 0x211c46b891b0392 0x155c33d801d8012)))) (q (q (q (w 0x146447485130a36 0x5c409988468393 0x1234404808103c6 0x24342eb8cf50f62) (w 0x20a472181030c8e 0x83e48f83870982 0x175c133c6471219 0x1b8c1c98ab304df)) (q (w 0xe5c29d84ee869f 0x245400988b11c6a 0x211c0c388b5069e 0x246c243820f03a2) (w 0x247c474838711ae 0x146428d85130392 0xbb401086548027 0x33645378239072a))) (q (q (w 0x1c5434c8dbf0776 0x8618583870e4e 0x72645283590cb9 0x106a107c9c90061) (w 0x37b43438a5307e6 0x36fc07480e30e42 0x156464f89c9024e 0x22941ac8145041e)) (q (w 0x146c1c384c1030e 0x20dc45b88e30a26 0x391c37941278a32 0x20dc18781271032) (w 0x4c26086430946 0x10cc00540138a32 0x38cc0718164824f 0x58430e8b67008e))))) (q (q (q (q (w 0x1ae43da8aab124a 0x1c8c4eb8a5314ca 0x2fdc4d3871f0e42 0xe1c17884871476) (w 0x99a023c1d100e6 0x38c601846d162e 0x1ae47698b5302c2 0x1cc46b84c114ca)) (q (w 0x404c17385b682cb 0x1de462e83bb05b6 0x7440c381650e42 0x59646b891b070e) (w 0x83e42380db0d65 0x52a0b2c8e902ca 0x1cc023818702c6 0x190c25188e3116e))) (q (q (w 0x144c0b283870982 0x74400985190a36 0x19a41318040808f 0x59402386430946) (w 0x4e00985190a36 0x1067ec82a50359 0x11e274835b09a9 0x58e0eb814b8272)) (q (w 0x59679d88ab107a 0x2c24b803f106d 0x139400a86770856 0x170a0c3c64311ba) (w 0x5433b8d670856 0xb0c3cb8836861f 0x13942608269114a 0x190c25188e711ba)))) (q (q (q (w 0x9a44524187830e 0x4c28781868587 0xd3e3258610830f 0x52a1cac39b1d1d) (w 0x10a618688a913d6 0xf84181811106ed 0x244664844d0882 0x76400585e90936)) (q (w 0x2d0c3d441118d82 0x442220c61107c3 0x8c0a28219159a 0x11043fe883b0b7a) (w 0x1f1447c817b1152 0x23f41c384af0a1e 0xf840f84219903a 0xf86754817a83e3))) (q (q (w 0x2442f48cc90365 0x409a0d9c1d90936 0x214414383030bd6 0x2436081b3038a) (w 0x8c006813e838b 0x60c19981a6801b 0x196c00681110a9a 0x8c0ec8145038a)) (q (w 0x22a43fe883b0b7a 0x12bc28783e103e2 0x8c47d88fd070e 0x8643e288f906ce) (w 0x351c1a5400d903a 0x2c74d849b0122 0x7640a280230222 0x3c42841118d82)))))) (q (q (q (q (q (w 0x3e00481d90a9a 0x1f41f38f111fa1 0x2c2a081110936 0xc140ec86c1001e) (w 0x5141ac82570046 0x4fe1e982288223 0x27e40e2c7250532 0x1af44eb894b02d6)) (q (w 0x1bc3088f1f0d6e 0x12bc08887fd03ea 0xd9c01188fb070e 0x1bfa037c901103a) (w 0x8e41cd81118d3a 0x23f4260806f1152 0x143c41d8367117e 0x2404006851d0a2a))) (q (q (w 0x27ec23c8e96801b 0x2d9a037c5f713ee 0x10c423c84570e16 0xe5c1ce806f80de) (w 0x22fc47e84c10d56 0xe1c178802311f6 0x2fc16b4219903a 0x9a44548359028a)) (q (w 0x86441d802311f6 0x61c28e8515001a 0x296c231400d8026 0x22fc47e839b152a) (w 0x75c0a588a90456 0x20ec01188fb0982 0x75c09985be817f 0x13a410cc3631076)))) (q (q (q (w 0x13a405f82188453 0x4c28e8515001a 0x54c405400d830e 0xfc1c3836503fe) (w 0x2c24b84170ae2 0x190400a86770856 0x2fe272850f0982 0x54e24984990015)) (q (w 0xbc473187971155 0x119a10cc90b120a 0xe1c6a98913071e 0x8c3208218850f) (w 0xa1c2a484e5070e 0x210403742198046 0x1aac4198397073a 0x1304405884505e2))) (q (q (w 0x8c41f8219070e 0x147428a80bf0432 0x2fe00681870026 0x21141788e631061) (w 0x8c67d883f070e 0x143c18781e50296 0x10e205fc00d017e 0x14c40e583871f16)) (q (w 0x125c2b8803f0af6 0x10ac32e800b06b2 0x139412b80150cee 0xe6c088893c802b) (w 0xe1c48b88271166 0xd3c3f9403f831a 0x9a4409842b02a6 0x54260803f0bee))))) (q (q (q (q (w 0x411c27285490ae6 0x3b411b403f83b6 0xfc4108913115a 0xfe00a8023208e) (w 0xac414583af02b1 0x4461c38833107a 0x9a41a886411016 0x130401f883f108a)) (q (w 0x8e200ac0150046 0x1f7c34c8da30962 0x3fc09e403f8fce 0xfe40bb8179026e) (w 0x540f28363025a 0x147400684e5017e 0x4c28781870a2a 0x12442a187c0801b))) (q (q (w 0x164c4238911092e 0x4c48188e909be 0x29dc04a4015801a 0x1a5c42385490cb2) (w 0x23a426f8015122a 0x2400680131206 0xbd41378ab4802b 0x19e41978809039a)) (q (w 0x20a42878015123e 0x4c48188e909be 0x2240d64015801a 0x1a140f38d110142) (w 0x33c048800a812b 0x1a140f38345012a 0x1b0420381a6812b 0x76c2a481450d86)))) (q (q (q (w 0x16c404c80828143 0x2842f5809d039e 0x214401a8303011e 0x5ec40488b5093a) (w 0x76c3e28441121a 0x246c00989030a92 0xa0c1c380151052 0x344238009001a)) (q (w 0x20240cb83448133 0x76c2bb84410143 0x19e442383870a92 0x4c481850f0132) (w 0x2660068829002a 0x22c05fc0770359 0x1b044288e9b0bba 0xfc23140cf8012))) (q (q (w 0x14540bd839b0afa 0x1274067403f8a3a 0x712067c1db0a92 0x275c4a587531212) (w 0x184478f86b70d7a 0x3b4404892d039a 0xfc45a4137870e 0x246c2608915019e)) (q (w 0x4c481813711ae 0x20a400a80990c1e 0x114c2b7403f801a 0x1cdc3ef84150cea) (w 0x3c22067c3870ea6 0x17d406783cb07a2 0x67c1c982b70c62 0x6b41f4817f18e2))))))))) (q (q (q (q (q (q (q (q (w 0x23c26e802d00be 0x214412085dd0116 0x152446b891b028a 0x16bc182849d0162) (w 0x76c09b803f0486 0x183c28780131206 0x2640068829002a 0x1f7c231402d8012)) (q (w 0x22d40bd839b1212 0x246c00984c1005a 0x14541c3882911ae 0x211c00680150a3a) (w 0x3854050402d801a 0x143c2a481db0aee 0x5407680131206 0x19e448f83871052))) (q (q (w 0x34423800d005a 0x5467d8846802b 0x3600680131206 0x2edc0a786d70971) (w 0x4e0a786d70272 0x238200ac5f70905 0x25f447f402d8a32 0x1540d3403f88ee)) (q (w 0x275c09789c480ab 0x28d463686b703f2 0x154204cc07301da 0x289a058cb2d0e76) (w 0x3f8c34640cf8bfe 0x3bc411281fd0cbe 0x4bc49282610c32 0x275c59687b51e02)))) (q (q (q (w 0x1cc07686b70d76 0x4de28e85150842 0xd3209ec07f0b05 0x14940054159847e) (w 0x1abc3e0417b8a5a 0x1ddc4a58aee830f 0x240c48f81979552 0x23a20cfc829001a)) (q (w 0x11fc00e41c595d6 0xe1c5578a6d0a6a 0x240c0e8800d0cf6 0x20a40cf8903038a) (w 0x159c23b869a803b 0x1af435f87250f02 0x1a6a0cfc92b02c2 0x2abc3ec84770e4e))) (q (q (w 0x7161c3866514da 0x74446b891b001a 0x7600e89031052 0x2b20d3c8cb034d) (w 0xa5202ac1c700aa 0x241c640ad8012 0x16e004805a8433 0x1182112c0091e99)) (q (w 0x2457a42378012 0x9be00487f484c3 0x2142143c00917b1 0x2432c42958012) (w 0xade0048e368563 0x29a17ac0091761 0x2410b40a78012 0x85e761825e8013))))) (q (q (q (q (w 0x402187caf111d1 0x22d411c8d8f02a2 0x1c5434c884713fa 0x7400686650fb2) (w 0x3418783871052 0x69c0e3401d9052 0xcbe23b8742834f 0x5fc26e88cb1375)) (q (w 0x93445a43338266 0x3843278e4a869f 0x3d41fc43659236 0x2b221b3c17702e6) (w 0x1f021c6c8ff12f6 0xfe21c7cc191eee 0xd9429886a50666 0x1a9c4b1899d0ce6))) (q (q (w 0xe3445a87cd0fa6 0x75c1c3824d0cca 0x24540a7800d0982 0xcce00e84e311d2) (w 0xfcc1f682930a19 0x1aa40f687810eee 0x1c424482ef03a6 0x97c032865283db)) (q (w 0xebc12d8b010dd6 0x1b1c3398393072e 0x258c4ce8a5304a2 0x1f343e987270dca) (w 0x22d407380ef0fb2 0x2ba40e28665071a 0x211c1998387049a 0x3426084e311d2)))) (q (q (q (w 0x740a7891b11ae 0x53c107425b922a 0x4c1a7420f803a 0x83c474884703ae) (w 0x4e00e814f0982 0x7408185f1108d 0xcce07085b28527 0x211c79f813315d2)) (q (w 0x4c14988e903da 0x7448d800d04b6 0x72009c903122a 0x211c009825b99f6) (w 0x53c260824c8027 0x83c12688e88527 0x154c45a814f0982 0x83e4818013003a))) (q (q (w 0x7206dc14f01b5 0x294c36342938526 0x1f643e9853b0e4e 0xa4c45a866517d6) (w 0x235c1c38ae901ce 0x138c47484871236 0x34481891f003a 0x14c405e82b08527)) (q (w 0xe1c3148beb1012 0x3409980db11d2 0x247c2438013003a 0x83c42382931206) (w 0xac6099838e8527 0x34260858d00b1 0x166481820f003a 0x9e30780270025)))))) (q (q (q (q (q (w 0x18dc1f484750cd5 0xa1c27e85eb09ba 0xb7c48d8c190f82 0xd3c2f48d88869f) (w 0x249c14a434f85be 0x18dc31683030bea 0xe4c15885e90936 0x2b2433d834f0d02)) (q (w 0x1cdc31580e70266 0x22d46d287df0eee 0xe1c3148809004e 0x23a4006890315d2) (w 0x4c2d8801d01b6 0x36c4748059121a 0xa4c1078013003a 0x96c4234013908e))) (q (q (w 0x65c40c40138026 0x208430b82cc803b 0x121c6708af11046 0x341bd801d0046) (w 0x237200ec01309c2 0x7440e802795e2 0x4c27284e1001a 0x1660a281a6803b)) (q (w 0x172c1a8839b0029 0x36e3218012802b 0x2f8460d8b0d0bf5 0xb944f98963072a) (w 0x10342b3877b0eea 0x102c67741978bee 0x69e2fb85d716f2 0x83e48280c311c1)))) (q (q (q (w 0x229212dcaf111c1 0x44441b4293862e 0x166429882930f2e 0x27cc4b1899d1466) (w 0x9a43e687d306a2 0x190410783870cca 0xb32088c0230982 0x340888821034e)) (q (w 0x36c009801d0046 0x209c57888e6803b 0x7606d800d003a 0x7e45cd86990661) (w 0x199450787950fb2 0x1b9c41f411194d2 0x83e1b184e90046 0x5e40bb80ff1069))) (q (q (w 0x17dc1cd85bb1e7e 0x65c0998d9682ef 0x540bb88ab1062 0x190427484c1041e) (w 0x121c09683f906c6 0x258c1648904802b 0x1dd41e8898d13e6 0x3842b389a50eee)) (q (w 0x3cc2c481750396 0x13a401180150272 0x4b41fc83630c82 0x6ac6814015890e) (w 0x93445988450b12 0x1304321801511ce 0xfe4274814f001a 0x56009801d025a))))) (q (q (q (q (w 0x23ec48081a711f1 0x1904011800d002a 0x3cc45240158026 0x34044f684ba82eb) (w 0x238448283d10bae 0x4e42dc4177870e 0x9a433288ab0f9a 0x5de1c38177034e)) (q (w 0xe6c11c84650005 0x7942c440038616 0x1a644f980031166 0x19943ec87cd0e2a) (w 0x239c48583870afa 0x8c26081771226 0xd8c09683f90c82 0x3400a864309d2))) (q (q (w 0x2382001c01d0026 0x53c01184c1049a 0x20fa00ac643061a 0x58e01188ad02c6) (w 0x2b243128653193d 0x1df42cc84030abe 0x26344f9896314a6 0x1ec43d787b30f72)) (q (w 0x5d40b184870b0e 0x1304321801506a2 0x560a7881509d2 0x8c00a842911f5) (w 0x2e8c7b19058802b 0xe646c8416393e2 0x58a0bbc39b070e 0x5dc001416383be)))) (q (q (q (w 0x77c0234197801a 0x22b409c883f008f 0x1b2c48e41a78046 0x2e746cd85df03aa) (w 0x1f5439387b517ee 0xe1c45e86650fb2 0xbc42ab814f0bee 0x11a0d5c4c106a2)) (q (w 0x6ac0d340478272 0x740018015032e 0x244a00ac00d0026 0x52a0d3c02304c6) (w 0x8c48981ed1e7e 0x69c459818b122e 0x11c422414b9202 0x540a581971166))) (q (q (w 0xc009801d001a 0x148c0df88208007 0x20fa00ac39b04d2 0x1f14470401d8046) (w 0x1d6c7f44047920a 0x2de05b88f88297 0x62e45287c51155 0x8c0cbcaeb11c1)) (q (w 0x2abc33689b2834f 0x28c433283c1078a 0x67a0d5c387038a 0x74446388e101da) (w 0x67e0e881ab00e6 0x15340078303050d 0x4060e88100801f 0xe7423f85351389))))))) (q (q (q (q (q (q (w 0x29b45578203072e 0x15f41c38a31071a 0x69c57588b711be 0x190c0e8810106a2) (w 0x7220d3c6410982 0x237427286770546 0x1f344b18af104ae 0x69c32183870cca)) (q (w 0x31742ae801a834f 0x403c19184fb0842 0x26743c58251097a 0x1c7c39b87950fbe) (w 0xe343e984a70952 0x19942e982031b4a 0x190c40c83d1070e 0x20842be8823102a))) (q (q (w 0x258c151401b8046 0x19941ac87cd1026 0x139433b865d070e 0x69c40f801b103a) (w 0x67a00dc64104ae 0x8c260810106a2 0x3400980030036 0x215c41b410181b6)) (q (w 0x139433b8af10ff2 0x1f6439387a9016e 0x40406d83870cca 0x4c001801b0c82) (w 0x49c58340b7801a 0x218c36c86c1001e 0x130c1978c0b06d6 0xf444108823102a)))) (q (q (q (w 0x79c1c1400f9032 0x13942158677082e 0x1b243f4800f103a 0x1b9456289e91fce) (w 0x3aac40987910f1e 0x7fc06d88191d52 0x6c05b8821103e 0x4c011800d0c82)) (q (w 0x934418400f8006 0x190c06486e7106e 0x13a4260836307f2 0x291a00dc12d029e) (w 0x8ac18584d90a62 0xcca05bc39b08e6 0x22940d58ae90396 0x130405b8351115a))) (q (q (w 0x6c274860f0046 0x285205bc6430266 0xe1c0ff85d30c7a 0x59457440c9920a) (w 0x19943e9878b1d56 0x8c064c0c9070e 0x2dc32080f3065a 0x22b205bc01b0c86)) (q (w 0x98c41840db88e6 0x324079410181b6 0x8c080832d0c82 0x190c05b801b0c1e) (w 0x8c33b81628037 0x3dba05bc62f09d2 0x2ba40bb80e113d6 0x2dc2e0864311ba))))) (q (q (q (q (w 0x8a205bc01b09d2 0x20f200dc01b0b6a 0x5d400e86411d56 0x19943e981770f16) (w 0x6c05b8643070e 0x340098003001e 0x3ec0bf8db28007 0x167a006c0950f82)) (q (w 0x3e1f785f713e6 0x10fc21b86910521 0x2642ff81368027 0x6e28a851d146a) (w 0x761fa853f0c99 0x2ab204ac1810159 0x14c427f876d03b6 0xfbc3ee89030026))) (q (q (w 0x235c48a85f7206e 0x23dc423850f1236 0x214c05040138006 0x33a43ec8fbb0e4e) (w 0x240c3b68433087e 0x246c46b84ff0a72 0x211c33c891f0a1e 0x26600188f7070e)) (q (w 0x121c0e889971f21 0x312050c6f10eda 0x1a1469c80c10176 0x2f444048393068a) (w 0x258c52988530ce6 0x76c5318fbb0e4e 0x1f643e687d3195e 0x146c21b8ce91206)))) (q (q (q (w 0x143c219843f0876 0x22d41c38847123e 0x2de00188f70ba2 0x15c00682730b55) (w 0x19bc40483e90bea 0x258c2078853098e 0x1f643e68727127e 0x904323890d1756)) (q (w 0x174445a8679123e 0x354c133400d908e 0x144c2808903001a 0x26405b80a109fa) (w 0x143c48d88d711d2 0x20a400188f7070e 0x3648f86790026 0x20248248417195d))) (q (q (w 0x2bac27b8e151206 0x143c00684af01da 0xc1c388470cf2 0xc4a006c91f1052) (w 0x131c021863d15a6 0xfac23c845f099a 0x2eac00188f711ae 0x252c5258a531582)) (q (w 0x19bc3ef87e10fc6 0x342fe853f0be6 0x20a448d88d7070e 0x3600188f7123e) (w 0x54a009ccaf0ba9 0xc3c33c8eb914ee 0x1df4554890303c2 0x1c9c42988090fae)))))) (q (q (q (q (q (w 0x211c48f86650fb2 0x3bd44864043870e 0x1bc4631864701d2 0x19cc21983971a62) (w 0x235c0218531195e 0x258c49f86991236 0x240c3e6845d061e 0x1f643eb877d1552)) (q (w 0xe1c423891f0cca 0xd82021c00311ee 0x131c2fa83e90c8e 0x10c29e84ab1bc6) (w 0x1f344b1893f061e 0x1f6438a8d99116a 0xc47b83870cca 0xa0c1c282348087))) (q (q (w 0x2c348198bd70c76 0x24542fb8c83001e 0x1a6448f891b0086 0x34dc3ea87b513e6) (w 0x22d439387cd12c6 0x19943ec87151b32 0x23dc4148387001a 0x17bc226400d8006)) (q (w 0x40948044043812e 0x25e43384470842 0x10846f6902500b9 0x7445b185371cee) (w 0xaa4381405d87de 0x6e404f80948133 0xd46498f8311b2 0x2563038495014a)))) (q (q (q (w 0x4094034828d16b9 0x146c21080971a36 0x14e470b803f10ce 0x1bda01fc38703a2) (w 0x2d8c01f40698b0a 0x74448d88d7007f 0x24541f788291206 0x390204fc00311ee)) (q (w 0x44c3ba826f052e 0x146c1208097166e 0xe741cb88b501fa 0x2afc29c8e170062) (w 0x20a40e8891b11ae 0x23dc1c3800d0b5e 0x146c04b40a18006 0x235c45a811d155e))) (q (q (w 0x74407e88f71236 0x25e4148003070e 0x240c04f80a1108d 0xc71489028143) (w 0x3e0c1f181ac816f 0xc428783931576 0x74400188f71c2e 0x2bac4748a63070e)) (q (w 0xa0c05b80971052 0x2bac4748029121a 0x13e41c3891b03a2 0x240c050809f11ee) (w 0x211c46b88290006 0xc608e837e8053 0x20a400188f7116a 0x371c14e86ee812f))))) (q (q (q (q (w 0x94462e809f8776 0x258c39286650cc6 0x1adc35a86bd1296 0x2ae1d280aa8143) (w 0x24745188dc71565 0x1f040558261052e 0x1a2c210843314ee 0x44c08d8d1b11d2)) (q (w 0x57c5ae80ed01c6 0x20a448d88d702c2 0x25c01481db070e 0x23dc29f853d0a62) (w 0x34dc04f40b78006 0x1c94332866318ba 0x1ad435e894b12c6 0x235c29f80b70d6e))) (q (q (w 0xe1c00188f71236 0x288c7c18260813f 0xa2424e80b78bba 0x25c04f805f125a) (w 0x76c298800d1052 0xd0c0be40978052 0xb044eb894b01c6 0x32dc293870d080a)) (q (w 0xc2c08e8d990736 0x29dc03440bb870e 0x20a407688e914c6 0x34dc3774069801a) (w 0x1c940978dc70542 0x275c534856112c6 0x99435b86b50d7a 0x15ca060c38702ba)))) (q (q (q (w 0x29400482d109ee 0x1774381808b0b0a 0x3040898009850e 0x14fc05d88b500d2) (w 0x23dc48d88d70a7a 0x76c29880030c1e 0x20241828029093a 0x344148097039a)) (q (w 0x22d414480b68117 0x14f404580bb00be 0x25c0e68809093a 0xc47b891b03b6) (w 0xa4006860f1052 0x11ca045c8470a62 0xad433140979266 0x2241b740b78cca))) (q (q (w 0x20a062c377050e 0x29404e87c1011a 0xc0c3818e6d019a 0x23a42948a77018a) (w 0x76c29880e101da 0x27c0e68809093a 0x25c45a802900e6 0x20a4006860f0116)) (q (w 0x1f02046c00311ee 0x66c01781830c42 0x2cec01580831cda 0x1c0c04780a5039e) (w 0xa1c361802b8606 0x22d404680c10226 0x734404849d012e 0x235c29f81db013e)))))))) (q (q (q (q (q (q (w 0x3430788f71236 0x1cc29880290006 0x211c04582831052 0xa647e18214805f) (w 0x275c53485610e4a 0xe1c0b086b70d7a 0x2e422a809a8107 0x258c351866f016a)) (q (w 0x954175871d0e46 0x10e41cb839d0dda 0x1a400b8cae8117 0xddc042808b1012) (w 0x1a7c29486ed052e 0x38c67688e90d16 0x20c07080ed01d2 0x219c21c839d072e))) (q (q (w 0x34307891b11ae 0x22d401481db070e 0x23dc414802f0ba2 0x161414440178006) (w 0x22034c13b1f06 0xa8409f400983b6 0x15844fc8909064e 0x2161c389d71296)) (q (w 0x248476b83750cdd 0x1c7c3af87df1a6e 0x22c07080848117 0x23a418784a50a2a) (w 0x16140da8a630336 0x10cc04888a10196 0x242a58caf1676 0x202424e830500d2)))) (q (q (q (w 0x174445a8017039a 0x3430788f711ae 0xbc1c388290006 0x26423802903b6) (w 0x19bc814841f0c09 0x294c1ed8a690a3e 0x1c8410585e512c6 0x247455a871d0e3e)) (q (w 0x1cc43b78c7f05b6 0x33b4812868b0f4e 0x20c07680e901c6 0x219c21c839d072e) (w 0x7fc1424017870e 0x3c04193843f1ee2 0x275c534856112c6 0x20e1c386b70d6a))) (q (q (w 0xae24e81db0055 0x2360ed86c31fa2 0x23a2041c08302b9 0x384076819b0a52) (w 0x332405681810106 0x5047c1802b0112 0x202424e808d0226 0x22d40ed8017039a)) (q (w 0x246c46b85d1108e 0xc006860f11ee 0xbc01485571052 0xa1a004c0090506) (w 0x1bdc2ee80690a8a 0x23dc2e88847116a 0x1cc02f802f0006 0x20a4004892d093a))))) (q (q (q (q (w 0x35c2004c00d0052 0x1cb2006ca3d08d6 0x187430d855b0bf2 0x2b0c4b682588053) (w 0x5bc08184f2805f 0x20e1fc816e80d3 0x291a046c48714d5 0xdca04bc30b0456)) (q (w 0x27a43bb87d708fa 0x26e28c833b1bba 0x8e418f81210c71 0x1f9c06a869912b2) (w 0x53c18583871672 0x27e00188f70012 0x1a205ac357081d 0x211c09a80810262))) (q (q (w 0x1dd456588091e7e 0x155c29c8357016a 0x1a647b9037122a 0x2e617889830c89) (w 0xe5c4e2850714cd 0x27ec0de85ff0172 0xbc42438387005e 0x247c03482f1172e)) (q (w 0x14e4004891b11ae 0xc47b809f116a 0xd5c120834c805f 0x75c531808280d3) (w 0x211c08183570262 0xeb405cc8e90107 0x22d400188f707de 0x2022060c009013e)))) (q (q (q (w 0x1f0c063807f009e 0x245405a80690eea 0x14e400483570182 0xc47b809f116a) (w 0x26543e7404f805e 0x92478540b5818e 0x258c648800c8183 0x1ee03d8f9e818b)) (q (w 0x25645080950f81 0xddc063cc9502f5 0x19cc1c980950606 0x3040d680891316) (w 0xbc0818a6300f6 0x4c406289631012 0x2d479f809f116a 0x14e44238009009e))) (q (q (w 0x25600188f70aae 0x19441f88a1915d1 0x27c4748a89075a 0x61a062c00311ee) (w 0x262c1bb83031142 0x302064c0090206 0x23c46c8225001a 0x199428780c90112)) (q (w 0x298c04a807b0f9a 0x3cfc404802f018a 0x14e42ab804f016a 0x211c098800311ee) (w 0x3604f88b50012 0x32204ac3a505f9 0x6044da40c1818e 0x236411280ad013a)))))) (q (q (w 0x2540608089011e 0xeb44748a6300f6 0x4c4006891507de 0x2d442388091e7e) (w 0x27c45a85390012 0xbc2ab800311ee 0x1a2a006c387009e 0x8e43898ea71f32)) (q (w 0xe6449f8c230cfe 0x1eec3d787150d32 0xe42017c30b05e2 0x382c671404f80fe) (w 0x79433c85210af6 0x240c56a852909da 0x2564238009001a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15385413281934387879988),(1,1761333),(2,123159664394264),(3,14362550358),(4,16644243509),(5,14631420108),(6,16643792949),(7,15237839367828423893079),(8,9187564039927511048352),(9,614086269680442223555658375313),(10,8486457120597863751733),(11,152464114598868662741425597312834629476360),(13,153825244005682902143533853496705015816214),(14,508963388580839503),(16,71946757446618206006997776272118251545),(17,2040039),(19,8265096160925614252057),(20,4103783585772530560229411914626462057274818608),(21,5030634336813010461359727646392361),(22,1035944469373657181),(23,61312933480337065524452015043479248937),(24,391843407708028953),(26,8892267487368991350926),(27,1013431426019287174),(31,2150190462954831027686882161197081),(32,55616454456021597966975121),(33,8449599692039964360877),(35,69521647297957988753809433),(36,1873534831133229063),(37,7674638256168252833927),(38,534847527736942039470343110802),(39,9150301217023463596072),(40,8892253978218906919048),(41,113260906021007),(42,38385961605593104122368803532262523024),(43,9445746396615620681873),(44,69521425950588290358050975),(45,67103500272161364815036564),(46,144296839352552605758951502426187583602694),(49,391859900516835353),(51,18135842865286574613102597),(52,1040432129505411112),(54,4169419072055183638548),(55,10323037393357311715845904448945610829480707039257),(59,79723788034088),(60,84121834545192),(61,1116976830026489993),(62,79723788017704),(63,84121834528808),(64,84122371432488),(65,9150544427896149549096),(66,126034649148332710471868436),(67,2292174759029775690051315902521369),(69,8437759722100972388278939922481212),(70,508960090515800124),(74,136355549716533),(75,3800452651637692342313),(76,7674696810111240904846),(77,8032114009535053263823112883421244),(80,695754342413060666200588517408),(83,67102393526067036335292548),(85,68009715129624356646543510),(86,12483674284),(88,128457150024608933168357384),(89,3992279858616742088602626690423983275237228548),(91,940866469933289028899884777532),(92,9150409303410023505960),(93,2271892346101356510625471899312144),(94,972861642219069573),(95,657605269384101928),(97,62129185718357),(103,279808000481118873212244410412),(104,454910295165706260),(106,53332153114679),(107,155037179535383),(108,1013427027905290373),(109,8486321990618071867433),(110,262463237633895815541051154436),(120,1918569481602930360324),(123,84122639949876),(124,10000425012),(130,6936804518167793008680),(131,1876020),(132,10000310324),(134,14295408692),(135,1531279404348096532),(136,279806489213159373139123445780),(145,12684992564),(146,1711427238538944565),(148,4381456084686117369848141829283880),(158,9150553418602596343848),(163,968374534258720808),(164,32439284269078),(165,130567899642501477490130950),(166,136903560454228),(171,12101424437709265641493),(172,828762946817548328),(181,15385048483766427099161),(186,1121512865716142134),(194,122112945239815046927032358),(197,68916593957205938360623129),(198,1491011),(199,95118829191208),(200,12281348129),(201,224857241919534),(202,436896998315261972),(203,8486457093108999299097),(208,846779399838072843353343565830),(210,1540282755446136839),(212,9187505487084369928276),(214,9798992004),(215,463926292795531286),(216,402911936754022087368104000825898427424786),(217,5192893615759947253182974357921937),(219,454916894383251488),(221,32039744336100953516482585),(222,436900847009005628),(225,2271892347914856037619194072154128),(231,8892344050210917417096),(244,23019094076),(245,15089819494550180372486),(247,51513264173823492832552645276297535510),(248,270238519308484625),(249,1013431976446238865),(250,123155504037921),(253,58488323989294119036182413722093928452),(258,8302007711854148780084),(259,10773132750418941878276),(260,10773348923201055662084),(261,55528357437472),(262,101166680678452),(264,125905692565544),(265,90718635196456),(267,402911936794586904157408128491944904032260),(268,12685000756),(270,463924093772029977),(271,8892344033168151609384),(274,105015642783903),(275,846777896022474804),(280,255044967753962742426009722905),(281,3800277004653611393031),(283,828757999954894900),(285,100617059360808),(286,127005338427432),(287,100616522227752),(288,127005875298344),(289,8523364123394603802664),(290,101717107744820),(293,131956496638158),(295,1035923583015108649),(296,25636429871),(297,1116994424627699753),(298,14906410421716219273233),(299,136905372803112),(300,1657386790648389673),(301,8486457093108663754777),(304,67102135280663800793260182),(307,16644743268),(308,62129319632949),(309,8412679184485817065497),(310,101716033871912),(312,55617339989817375044288552),(314,6789194543930004275240),(315,32039744336098754493325336),(316,1116994424628510761),(317,8560118003803140194344),(318,8892371076208741384232),(319,8560118009300698333224),(323,8191178622027521245329),(324,8892344033167883149352),(325,508963389520183344),(327,508963389520486485),(328,180326148710470),(330,8191322743263783542929),(335,210559631171616),(338,828746454143213701),(339,2951794321361308123144),(342,8302034751048126169233),(343,101717106917416),(345,97318390079528),(347,12819341489),(348,15906668685),(350,122112982164856432774217781),(351,118208171499572),(353,7822239204514351185973),(355,1477295581440581649),(357,100615985463443),(359,1032508491654038715962998825001),(361,31133049957863237821300743),(362,1744948),(363,136904230862944),(364,67103352950413652806238343),(365,14906410421715749642272),(366,1121512867729408024),(369,33853944789819433645621292),(372,25501999173),(377,4169450606049742200894),(378,132503634845841),(380,97318524297256),(381,132503030849576),(383,132503030833192),(384,136904835899432),(386,132503030603816),(387,508963389520461865),(388,115154353777909426801123369),(390,62129319632937),(394,72846562295392469364818062),(396,3800421130838347161622),(397,7674561691126296838279),(398,1612350795918647383),(402,3394583748519789887508),(404,508940844431228945),(405,1032498819066385770107799896116),(410,77380144799410668293988447),(411,1022632168001088806074351689766),(412,136901613223976),(415,508963389520125997),(416,56631627276335),(418,1117016417277452433),(424,7181353014),(425,968358592548855860),(426,12685008949),(427,101717107744808),(428,136901614297128),(430,101715093651496),(431,60480052191273),(433,136901614051368),(435,65288783381669163634696232),(436,3800484190580992426020),(438,46525130010744942251767831228198420505),(440,262462330902642123870004674578),(441,980563363236326156445042622524),(442,277332120254960645426268094510),(443,8117342099538973917237),(447,30240126795798),(453,633893310419688775145080750239),(456,1116980129031184516),(463,1878034033922203674),(464,277331515718263861816842534956),(465,62266579616683673280233616),(467,86871082541081),(468,34155954870293305093259286),(469,2150170652891814121086016708526124),(470,53332153114694),(478,876646),(481,69288301455047769355612546311119028268),(483,8043739797770785562756),(484,4868323061667661521313334222291077),(491,508962288934993997),(495,122112945239815046994165782),(498,117111680180356),(507,30528956027997584028368913),(508,689131016530862120),(509,8539149489011801638991632645038105),(511,1657386792527913039),(516,12618969110134265290759),(519,124830114099735459160317992),(523,1153045214162165905),(526,689131016531509288),(528,15053020595190753755202),(530,436891499079508000),(533,136904298946775),(534,14130669886754983174168),(535,3800484190580992548905),(536,262472306053458114634320543810),(540,51681207746592),(542,18135842833758628912242693),(544,3136216737648075808785),(545,1031444175261311109),(548,87421241942068),(549,7969961827575153287321),(556,7221379674953011108132994792587316),(557,519970068058180081307268407388601273663532),(561,945818230090430551098858684478),(564,1072088113691553320437907980313),(569,504459237049933865),(576,122406949352292283289100309),(578,8412152194057900466201),(583,2271892347914856037619194541916176),(591,62129185759317),(592,508962289740341333),(593,14227914836),(603,508963388580618265),(607,508962288934756377),(610,968374536943902772),(612,10330424401798520537095),(613,6789226065278367047813),(615,1657386792661942313),(616,71946615422696261450314445896686911492),(617,16711401572),(619,855784545185898548),(621,8301863579623441367092),(631,279806488733480985624857493553),(634,126038486647587183983501353),(641,10268876852),(642,486442092177580112),(644,2039860),(645,968378385771470900),(648,129661205300309603727384597),(651,7896161280000776380441),(663,53174799168548894943934784293369430022),(675,87421443301508),(688,27985281077),(689,983027757818548724374880436228),(692,124832438024648248009343016),(694,4401807827395076979691941702762632),(695,277330608765622217464292589584),(703,1044962114592628775),(706,1116972981668618280),(709,56826647010265992777517147403539652617),(712,10920963413135516311560),(717,13208377720165357707305),(720,1878056575655452708),(721,8301953676907440758934),(722,508963389520142377),(723,128108608659496),(724,14021164867862984564780),(727,132506789404712),(730,1121528813467148328),(738,279253417023815712),(739,26296350433634148407255060),(740,15237519568273341603919),(744,51682885427225),(745,454914145604223036),(748,55531042127949),(749,33854018585804027250180135),(755,279245719435739153),(761,765081100491530248771632332853),(773,77380144799411771899371665),(776,1261054628464893969),(777,8117414157132810461236),(783,1585329197751713877),(784,8707854109071898083461),(785,8117490733720175542417),(787,716156463525953590),(788,436899745416683537),(793,64986551926765506207555719),(799,235302065684530),(804,812177524770745469035511873575),(808,127007820882013),(811,1117019165787299934),(816,9150670547930928742545),(819,940868283469569872239704522796),(821,6652892820490043647825519931891730),(830,1035928529878048870),(833,1769950938648330244),(835,1787965337157812228),(836,1751958533056086060),(837,1823994134176776196),(838,1842008532686258180),(839,62129320009815),(841,1071984270166900942),(842,12654930343813439741990),(844,3547445),(846,1022570512526124128142604386366),(848,123155906756641),(853,508963386902937641),(854,77380144799408472895103136),(856,1441205210763829265),(860,3449113),(862,3514649),(863,3547417),(864,8892299031259624235153),(866,3350811),(868,1333122117302255623),(870,3350817),(871,3252517),(874,3252519),(879,8117526762517664358547),(880,197369921331301),(882,3547433),(884,14352044320389790793794),(885,1783483730447679532),(886,1819512527466643500),(888,14942340130748496445506),(891,8892312515667676954664),(893,77380439978843247752970392),(894,463924093235216416),(897,7674638263316085088398),(906,3547447),(908,229254751731762),(915,3547457),(924,34156139355743492426244121),(925,3481929),(937,15384967400829514850329),(946,1724939137335443543),(958,3514721),(972,3481959),(981,15385039458423552778281),(986,3481969),(991,51177427936563469212387987541813526534),(992,136354073264332),(993,1116993323170717828),(995,9445746396616224137249),(996,1035890043883544624),(1005,3137845),(1006,62129319952471),(1026,3984951637365066612804),(1034,548888),(1035,202317723639825),(1073,14647097636781151133702),(1077,4058747622507218919465),(1101,508962287257051184),(1104,8892253978219376681096),(1118,508963386902937648),(1122,32039670540121858879045636),(1126,123622995615119366364069913),(1128,27808430103891370167140360),(1132,136349240836228),(1138,169328750534692),(1166,222108462866476),(1168,1540287703718486098),(1174,136349105725449),(1177,463918594066292761),(1178,3416421),(1180,25637544159),(1183,3383639),(1184,2810185),(1185,3800452665382459850760),(1186,3383607),(1187,18740379517029239962648584),(1188,208914793275469),(1189,3416445),(1195,31133049971380634846961686),(1196,436896996302168086),(1197,186923755462741),(1201,3383679),(1206,3121521),(1212,34155954870293305429254226),(1216,27716730942),(1221,8080633258977015267468),(1222,3416405),(1224,508967237810896944),(1230,3449173),(1233,23019241566),(1236,25636356151),(1238,3137857),(1239,188023401308247),(1240,60477300670496),(1244,175925551824928),(1245,8191070525740457050254),(1248,3023207),(1250,262470492037476332793191841836),(1253,9150670551779823460556),(1258,508963387439824934),(1259,3416373),(1261,1878056576125411364),(1263,436896998315434008),(1268,3514709),(1269,10805780576),(1271,1013427024415604872),(1272,1013428126947205273),(1276,15384967400829514850324),(1278,1013428127954034847),(1282,14942245541958624911366),(1283,2951794321361308139528),(1284,1715904446934171668),(1292,3136189716049103593478),(1294,3121463),(1295,414364154758316070),(1296,8191210140077684605070),(1297,72845455265533977341075592),(1303,2150098843603716459575852614696964),(1304,50581696118816),(1315,423372453524684838),(1316,188022998622275),(1317,3449175),(1320,72846082666534655126773920),(1321,3449161),(1323,1333121018059104264),(1324,3579091732649788833800),(1325,3137847),(1329,117110270582931),(1332,27985150012),(1335,1387141674270367780),(1337,13134536697925339521029),(1338,3800443658184346435652),(1339,122060489269407),(1343,436900847075967008),(1344,67102098387169056237207694),(1349,3514711),(1350,26297272838396777641328665),(1356,1531278304836354068),(1372,9445746394413442785361),(1376,25502294061),(1377,208914793013293),(1385,1477224662940590105),(1386,123709353918617),(1387,1531279404817883218),(1393,414377898989232148),(1394,136903559774294),(1396,50583239565332),(1397,53332018634777),(1400,50583239565337),(1401,77380144857964065150337196),(1411,14610298737421724516418),(1412,454914142919532576),(1416,208914457731149),(1420,34155733464315227883773977),(1421,31133049971388881184170004),(1422,1333088032240312328),(1423,279245718563242001),(1428,1265558230038773780),(1429,6896281736338326593711902633803780),(1430,3481897),(1432,1261030437799796756),(1436,210013231177783),(1437,136354543149262),(1438,27808430166941764950343700),(1439,50581561860128),(1444,14093816931553764818988),(1446,9445746397711977652305),(1447,15237402456538739040278),(1451,508962288934813732),(1458,87421241950355),(1460,999920074226868371),(1464,454914144463069225),(1466,860283196406923411),(1468,208914793406556),(1470,75263602088697212062343316),(1476,3984951637364395507720),(1480,16710983780),(1482,14647012062339038109700),(1483,62128246087728),(1490,77380144799408473029337248),(1493,208914793406524),(1501,101167351193623),(1506,1035945576267300947),(1507,1080981565830127687),(1514,1040432681274491015),(1519,508963388580306952),(1522,131951059410985),(1527,1612345298226176038),(1528,136351724019863),(1529,71939277558301698171330705),(1537,25994340335139282386731012),(1540,436899197338763296),(1542,1396163717401862163),(1544,1585320401255964704),(1552,12101519022650443505689),(1554,208913316880444),(1555,3137817),(1562,31133566412661804285370376),(1563,25635987503),(1567,3948067158065498464297),(1568,1396146124343336982),(1569,1540287703248216083),(1571,229254953082957),(1572,25502122043),(1575,10330559509787811454981),(1577,25636462686),(1578,4169450606049742061616),(1580,107606942186589563183054925),(1582,21475319840),(1586,1333088032240345093),(1592,968378385771577503),(1594,49183504813245866964854251157456994308),(1599,1819512527466668073),(1600,1085495069048758447),(1601,1612350795918622807),(1604,2287612460464636952584),(1611,279245718563225617),(1619,1585320401457291296),(1623,1117016417612955807),(1631,136905304703076),(1638,1441214007326769193),(1641,195719848542285),(1652,25502253109),(1662,4169450599999676424224),(1663,29319919527919614859411478),(1671,7969822189595405721735),(1673,7969822190145161560199),(1674,7248240688),(1684,32039854985043497655443502),(1691,210028196233263),(1693,3800484189481279455252),(1695,210561845985288),(1697,3210102794234831904775),(1700,47834460708919),(1702,170427993702422),(1705,62129185398825),(1709,9445746397715938082969),(1710,463924643528040470),(1712,2695489),(1713,1013430327178879126),(1717,153933305790481),(1720,117661570228367),(1722,557139516568425717738950090902),(1723,3579082718850914066440),(1725,1477234008655208465),(1726,1121528814003601508),(1736,28991782972),(1741,202317723713553),(1753,1013422626436186257),(1755,8302007711854148894868),(1757,9445746397716004733009),(1758,15385025955320782168085),(1763,15053034108739421585474),(1768,486442092378890272),(1770,495449291633631264),(1773,32039855016569794759639046),(1776,184667377609375761),(1779,67102098400679855119319182),(1781,1153045214363517087),(1782,1787965337627672585),(1793,1531277205459083284),(1795,9445818456959444811921),(1797,9445746396616225054880),(1799,2150158273491163044391430960373764),(1800,1265563178176782358),(1801,28412966877236173258014740),(1803,436899747228778528),(1808,1540287703248683030),(1820,262472003526792244406432153644),(1828,131956831281231),(1829,136349710721158),(1851,119687567288493311217205314),(1857,10920927384338698674184),(1863,227056735281214),(1867,34156176199688194714189870),(1868,1873554076613664806),(1870,3800484193329906098217),(1871,1477237308465479748),(1873,1585320400853245984),(1878,180326282944580),(1887,229254013558861),(1888,208928684621869),(1891,14647106643980540108804),(1893,12581143367518601535526),(1899,1720563079983022159),(1900,1531279404482338836),(1901,123314344738325600836091970),(1903,25502195757),(1904,10330568516987066195975),(1906,8301967182756440096913),(1907,202326246514785),(1908,25636487223),(1911,25502244917),(1912,262471398990104467996261335084),(1915,25502253115),(1916,1085494519158923462),(1919,1040432130981879958),(1920,1387137825308483604),(1926,14610298739071461736514),(1927,262470492369517728868474404903),(1929,41210611658986026706001381884588925076),(1930,1477228511097069575),(1934,7010591510957521100935),(1937,614084758006532751171349897364),(1938,8412404431376664789092),(1940,1914091971288031280),(1944,115456216225864118448963628),(1952,1441214006856720401),(1963,75263602088697212062343304),(1964,8264965591174996852832),(1965,15089819494548301324294),(1968,10330559509787341668357),(1971,6789090952340602355733),(1973,122115602805093648588161077),(1976,25636356143),(1979,8191340761509711257750),(1985,1116993323573371012),(1991,226506979524625),(2008,10957820880733260390441),(2009,8153915791976446951432),(2022,32040039493021579400593414),(2023,89467299877542882445697032),(2024,828762948294140054),(2027,495447641896403014),(2028,6789117975588439728263),(2030,136901412159542),(2035,162730472669201),(2036,102762605791365006471888902),(2037,436896996302168089),(2040,202326179454993),(2042,68916446482411162749247630),(2043,6247190149987231109247751772323846),(2062,13208377720165559361615),(2063,1720437186975457367),(2065,99143871148965503710101574),(2068,12101528030948404568089),(2069,2150190453584770364850632852127748),(2071,1040435979809448071),(2072,12618036868861837647879),(2075,62129319977047),(2089,1878060425154437205),(2094,32040039493016631397294126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695783 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e3108043014d 0x25404fc27711d1 0x53c47b891b11ae 0x29e0048003116a) (w 0x2d65d58a1d1a99 0x32bc4c589cb0ae5 0x79427680d90066 0xce0818ad50a52)) (q (w 0xe444f78b6507f1 0x40c00689030066 0x29e05388470012 0x27a02dc18300b5) (w 0x23dc48d88d7014e 0x22d40018009029e 0x29e00480b9013f 0x20242fb8e8f1f1d))) (q (q (w 0x9d42d382b3122a 0x243205cc21104f6 0xe4c11280b900da 0x3d9c725823f068e) (w 0x23dc1c3835702de 0x3448181e50006 0x1b604f80090262 0x1b41fc81670595)) (q (w 0x27c1ab813106ce 0x24006890303ca 0x1b648f80a7108e 0x20e0048083013d) (w 0x7dc1088d3b1219 0xd1c11282ff04ea 0x3d9c0b78e4b047e 0xd5c006884713d6)))) (q (q (q (w 0x245404188e9094a 0x2404f806d00d2 0x27c5f8800311ee 0x392c06f40698012) (w 0x4ac03c884702fe 0x2404f806907f2 0x1b67638f0c80d3 0x794081825302e5)) (q (w 0x3448184ed00d2 0x13d413340838012 0x44c1c38d4d0e1a 0x22d418580690106) (w 0x24006890309da 0x32bc02d87c08107 0x12d44d78dda80b7 0xfbc2528ecb0d2a))) (q (q (w 0x246c46b8276813f 0x23a445a8009029e 0x20e00188f70106 0x2f5204ac09511d1) (w 0x24540048e4b02d2 0x252461286f0814f 0x1c8c3ea87e31ed6 0x3fc405840b9870e)) (q (w 0x1c42458bdf122a 0x133a058c7b505e2 0x195c2fb85311b76 0x2641bb40c1922a) (w 0x2443118577036a 0x29c02d84991b66 0x202402b80c10b26 0x2e5c05c87b50162))))) (q (q (q (q (w 0x235c098867905e2 0x247c0f280831236 0xc47b809500d2 0x266004800d1206) (w 0x202466683931dc9 0x2e43ec80b10e4e 0x92c22783870cca 0x246c46b80990a1e)) (q (w 0x344818069123e 0x211c098800311ee 0x2660418009012a 0x32bc6ad83450af1) (w 0x2e40588809082e 0x26433c82f1172e 0x246c46b81e5108e 0x247c00689030012))) (q (q (w 0xc47b809500d2 0x1c0c02580ae812b 0xddc1aa82a9011e 0xb3c36e404b8346) (w 0x12442b940999d06 0x4c41ee8caf00b6 0xe1c04c8847121a 0x13b42948ad50206)) (q (w 0x1a4177807103ca 0x20c0068903012a 0x163c318405b8012 0x5b40d180390552) (w 0x6b41a380930436 0x2a42388e4b049e 0x17ac5b484911442 0x4c4055854b04c2)))) (q (q (q (w 0x10bc486884703ca 0x20c0068903012a 0x245402d88e90012 0xe600188f700d2) (w 0x3afc4d783a119d1 0x1c7438f893f1296 0xa5c01c83930766 0x113c2a580ab04c2)) (q (w 0x10bc17781e50c1e 0xc47b838711ae 0x4c40068903012a 0x245402d88e9108e) (w 0xe6041800900d2 0x27e449f8a191c41 0x236439b87350076 0x10c1e584430832))) (q (q (w 0x3ddc3e084970bd2 0x12941f781e5065a 0x25400188f7070e 0x20c098800d1206) (w 0xee423800916d2 0x26bc128845b19d1 0x258c4c0894b1d7e 0xa5c38e871f127e)) (q (w 0xe1c1c982250766 0x30940fc8f308087 0x1b944a587e51fce 0x10cc3b3875f1516) (w 0x235c2988caf1242 0x16c4748387094a 0x240c00188f700d2 0xe46ba4099801a)))))) (q (q (q (q (q (w 0x243403881e50076 0xbbc21780430262 0x20c04a860f0012 0xc47b800d1206) (w 0x211c04c88d71236 0x2454034805b11d2 0xecc815825e8073 0x98439386e5052e)) (q (w 0x2ac3ec80e701de 0x143c59d866515d2 0x211c09880990072 0xbbc02d88e9070e) (w 0x79448d88d700e2 0x24041800d1206 0x3fd201cc069122a 0x794211846f0c8e))) (q (q (w 0xee56a84ed055a 0x4c4531807b13dd 0x109c04483e48133 0xec04c85550096) (w 0x13b41568ad50206 0xc00481e50106 0x2540068903093a 0x23c18181ce8077)) (q (w 0x4c45b4828700f6 0x19bc22a856e8097 0x1f941e584b50826 0x2a2c226898d0e76) (w 0x2442f4875f0ec6 0x12c2988caf1242 0x12942178847121a 0x246c46b803b11d2)))) (q (q (q (w 0xfbc00480830c1e 0x1a448a800311ee 0x240c01c8809093a 0xa1a01dc095001a) (w 0x4c465780a5006a 0x2662958b3b108e 0xe4404849d0076 0x34481809503ca)) (q (w 0xf1a01cc0090106 0xcc2b98a770922 0x2540f284ed15aa 0xce004800d1206) (w 0x168c15582b70345 0x3be42f580a70c62 0x4c42c981e50b62 0x124421180830012))) (q (q (w 0x254303800d1206 0xf447d8403b8072 0xec2b940a59d06 0x16c464082610922) (w 0x240c0f28039012a 0x20c0048131001a 0xecc4d686708077 0x35c402985ac814f)) (q (w 0x17d40538393038e 0x24342d8803b0d26 0xe1c01988e9014a 0x4c417780710072) (w 0xc0f28809108e 0x344818069012a 0x199a019c0830012 0xe741cb87df1296))))) (q (q (q (q (w 0x17d414b80a70cde 0x16c46408693015a 0x16c47480a5121a 0x183c298854b0746) (w 0xbbc0388039070e 0x79440488470262 0x240c03480950006 0xee0418009001a)) (q (w 0x2d2425a83970755 0x267414b8d370766 0x1294130872712c6 0x2ac3ec87cd0fa6) (w 0x2cec33288e9089e 0xec019850f0a52 0x202417788470262 0x183c034891b11ae))) (q (q (w 0xc0f288f7070e 0x20c0068903012a 0xce01c85930012 0x36cc1bb81b50069) (w 0x32bc048831b1c96 0x79404188470096 0x240c019849d0012 0x127404c8095001a)) (q (w 0x240c04a81e50066 0x260048083001a 0x206a006c1fd0879 0x407c05b4033800e) (w 0xfec3e987e1172e 0x3a5c79480b8806b 0xe741cb8b970a7a 0xbc41c387dd0d56)))) (q (q (q (w 0x12b400f86828073 0x294c49086d31d3e 0x1dd43bc893f0ad2 0xfbc52c8565007a) (w 0x4a41b3401f890e 0xfbc58c403b83ae 0x16e0eb8b7c8097 0xea2034c6410351)) (q (w 0x25b4773401f803e 0x47400f40719dde 0x40c40fd401f8752 0x1d9c3c080e901c6) (w 0x7441c380210b8e 0x3c3e680b68043 0xffa041c53d0a7e 0x1baa048d01d1382))) (q (q (w 0x38c343805d084a 0x8cc118814901d2 0xe1c185811d0b8e 0x6940d0405d83a2) (w 0x1a6449f8a6f0642 0x256185873f0e6a 0x1cac3d785c90dd1 0xfbc24390230052)) (q (w 0xc81b80328053 0x29632180088133 0x2ea053c94b016d 0x17441bf853d039a) (w 0x128447040ab823a 0x1a445240af91f6 0x2c628b88ea80d3 0x7a05dc19711f5))))))) (q (q (q (q (q (q (w 0x2bac0e888b70a72 0x7e01180bb05ae 0x2374034805d0041 0x7c25f88e3116e) (w 0x2401180bb07de 0x7e00180a50162 0x22fc47e803911b9 0x2c405d801f0096)) (q (w 0x29400480230006 0x863208904803f 0x2940048023015e 0x12e001801f0066) (w 0x7dc2e486ff11c9 0x1cac13f86e90d12 0x408c16f82e505da 0x106c28d805f0052))) (q (q (w 0x14e404a808d037a 0x206418088a506c6 0x20541c388df05ba 0x492014c48707de) (w 0x27a410487d70bbe 0x14641c38e03064a 0x14641c381e880bb 0x106c5348736811b)) (q (w 0x7ac0468e21007a 0x39dc21086cf00ba 0xf341e985330a6e 0x129428c8a7512f2) (w 0xfbc24380710052 0x2940048815070e 0xc00f8033000a 0xcfc1ef40298096)))) (q (q (q (w 0x1bc41858ec7057a 0xf541e788a5160e 0x24440285050352 0xc1f78487051e) (w 0x175c2c080a50012 0x12c01480710afa 0x7c0198005102a 0x96426840298006)) (q (w 0x39dc30f802f0f02 0x350c431809b079a 0x39c24383870616 0xb2c0d6402f81de) (w 0x22b41ad84cb1fb2 0x38441f8801005e 0x2f144108ae90c52 0xe1c052802d11c2))) (q (q (w 0x1c40018033102a 0xa404c80090046 0x7e001801f000a 0xeb200ac14f0029) (w 0x239c0118913178e 0x2404004800311ea 0x2b9200fc01f014a 0x1c40d8009097e)) (q (w 0x1e00180a511b6 0x1f7200ac0230029 0x5445283590106 0x8c47088e3116e) (w 0x7c2ab80a50012 0x8200ac007070e 0x320a010c023097e 0xc8405c863b0f32))))) (q (q (q (q (w 0x17dc07683870be6 0x320a014c4a5003a 0xf143a9802d8f2a 0x1584016402f877e) (w 0xbc01485cb0b9e 0x540108029870e 0xb0a00ac0070012 0x2401188e105ba)) (q (w 0x22b2010c015014a 0x243c40a82770cfa 0xd8c1b3802d9042 0x8c41084f103ca) (w 0xec07f8626805f 0x13c40f2836306ce 0x192201dc8131062 0x27541db82e50c2a))) (q (q (w 0xdcc36a86f1123a 0x371c36681d51dde 0x33a456182911b36 0x1f3439a87af0cca) (w 0xec1ac800f0e3a 0xfbc3ee801d0a7a 0x129440a83870aae 0x8401785f704d2)) (q (w 0x2400f8007002a 0x147428a806e800f 0x3b4088839d072e 0x23c447788db117a) (w 0x155c05280031176 0x1c178801f070e 0x6a007c0090046 0x147428a80671c1e)))) (q (q (q (w 0x238412d80ed172e 0xd200ac8c7121e 0x5401488e3116e 0xe1c2ab80a5001e) (w 0x1c6a982f1003e 0x3f3a007c0090046 0x3d5c1ad8b2d00be 0x2e5c41f88ad0172)) (q (w 0x13c40f2802d04ee 0x29448788e11042 0x8c00382f1003e 0x3c01988150012) (w 0x5d440c40158006 0xbc43e480388037 0x29400a82690036 0x20540048023000e))) (q (q (w 0x1e001800f0066 0x2c1c6ed8ded0829 0x388476b856f0236 0x1d7c3ef86111886) (w 0x2f1c04286b70e6e 0x1474252891711a6 0x23d40768ae30a2a 0x239c0118913070e)) (q (w 0x1c0048003014a 0x39244d18920801f 0x2c6c08b8ddb0a7e 0xb4c07684a512ae) (w 0x244c5718515001e 0x3b425289170046 0x23d405288e7070e 0x3e00480070006)))))) (q (q (q (q (q (w 0x8c48981af197d 0x209c1b183670226 0x5641381e509e2 0x1346878be50085) (w 0x4c407a80ff035a 0x22cc422835b00b6 0x245c4698277085e 0x13c441380231226)) (q (w 0x3c00a882703ca 0xc47a80a511ce 0x1e00f8009000e 0x1f4044898b0ded) (w 0xc05288da801f 0x76356838a802b 0xc1470389390c69 0x1f7c30887fb093a))) (q (q (w 0x2bc4042850f0d6e 0x19dc12b80ed0c1e 0x2400184af0162 0x2a00fc015000e) (w 0x20e402b85450366 0x110428787fb1c0e 0x19dc1c3802315e2 0x7c13585bd0162)) (q (w 0x2400a84af0006 0x85c1904015800e 0x1aec0fc89d7165a 0x18446f0800d0d6e) (w 0x1cc07681cd05de 0x7e1ac86fa801b 0xc1413f82711fa1 0x8403e80be8043)))) (q (q (q (w 0x14a400e85748043 0x29447180aa803b 0x3f7400a80070c1e 0x24001814d0012) (w 0x22a447e80aa8053 0x2bac003860f005b 0x3b5c2c5402f802a 0x1adc3af87df02c2)) (q (w 0x147407684a5010a 0x1fca01acaf10a2a 0x22c0e685310c16 0x22bc4188085006a) (w 0x147428a8063115a 0x240118af10a1e 0x3b425280070c1e 0xbc0c68015070e))) (q (q (w 0x2eec0ad402f8052 0x21438f86b7076a 0xe1c076860f006b 0xbc00383590052) (w 0x5ac74c40398012 0x44c1a6883d0442 0x7e12b801e8077 0x200404585311c0d)) (q (w 0x1ffa01ec60f118e 0x8845f7803b0c16 0x24840898531069a 0x1d7c3ca803d1c42) (w 0x12943078023010a 0xd64320838701da 0x145428e850f039a 0x7c00a802915e2))))) (q (q (q (q (w 0x1c0a7802f0072 0x22b200fc0030012 0x8c307890f0156 0xa60048015000e) (w 0x22a4017c3ef007d 0x19dc0c68031115e 0x2400a8007003e 0x74401640298052)) (q (w 0x7c33b860f0052 0xa60048015000e 0x29403480ed0069 0xcb4003860f0006) (w 0xe1c004802906b2 0x3d64085800e805b 0x1052007ca630042 0x3b5c1e881550ade))) (q (q (w 0x1d7c3ef88f91c42 0x3b404286410e6e 0x183c1f78069094a 0x23ec0e6832d002a) (w 0x9c47e88bf0046 0x53c35081f5001e 0x95c01483590396 0x19dc01681d10006)) (q (w 0x3e0038009003e 0x72c41884eb0039 0x22b4457802e803b 0x7e0c681d11fd6) (w 0x3c003860f01b5 0x15ba010c0090046 0x2b8c15380170a7e 0x29445280ed001a)))) (q (q (q (w 0x1cc0c680070c1e 0x24cc1c388af07de 0x3c011801f0042 0x62a006c009002a) (w 0x19dc006801d0c82 0x7c01089331152 0x5400380090046 0x2504814400d801e)) (q (w 0x314a00ec3bf1492 0x7e2e685cf0eca 0x74429c801d005e 0xb6c21a86f0803b) (w 0x1af439d87252052 0x1cc503815f0d76 0x8629f853d07de 0x46c29780a70e3d))) (q (q (w 0x14fc01080a1022e 0x5c1c3801d0a7a 0x2b4a00bc01d00e6 0x1f4c52990290386) (w 0xfbc29e853f016e 0x16441cb82e28043 0x33a41748d370ce6 0x1c9c372894b0fca)) (q (w 0x13343b3875f1516 0x9e1c383ef1286 0x248405b863d1411 0x1efa014c387135e) (w 0x15843f285911a6e 0x2a2c39386e50d32 0xb61c387670ebe 0x180419087db0cdd)))))))) (q (q (q (q (q (q (q (w 0xb449080290c7a 0x74039811b02a2 0x7405d4029870e 0x3c00a80090046) (w 0x9a00ec557014a 0x5c0e680210052 0x22dc0d48581070e 0x8c00188e111c6)) (q (w 0x34003860f0012 0x1cc00a801d014a 0x37ac005400d801e 0x19dc02b849d0366) (w 0x11c6be883f1002 0x1c00480230176 0x143c0f880d1014a 0x34076838715c6))) (q (q (w 0xb44904017801e 0xcd2010c4a51f9a 0x210400f88030cee 0xefc010401f91fa) (w 0x2c6c1698117003e 0x2b8c287801712ae 0x1294076838703e2 0x1c0048073001a)) (q (w 0x3600e800f002a 0x14fc30083f51fad 0x1bfc1858ff6801f 0x25644c0811f0242) (w 0xcc29c83870736 0x29400d8003001a 0x11ca00ac009001a 0x171200bc0070c1e)))) (q (q (q (w 0x287c04b850f0f8e 0x8ac1c3830b0736 0x7200bc017003b 0x8c470801b0cee) (w 0x3440c85b509e2 0x1405280070012 0x56001800d002a 0xc00689df0065)) (q (w 0x205413b401b802a 0x142da801d9046 0x5400480070036 0x7e001800d0066) (w 0x27e2010c6410011 0xda45f787951b7a 0x204c1ac834d0442 0x15f40d78113003e))) (q (q (w 0xe1c010881f07a2 0x129401185b51042 0x6c0028033002a 0x1c0048003001a) (w 0x3400e8032803f 0x19dc00b401d8006 0x7c00e84f1000e 0x6c0028009002a)) (q (w 0x16a200bc003001a 0x1a6400ec94b1e02 0x72010c73f0e6e 0xb1c2bb401d93ae) (w 0x22c16d853103aa 0x183c010801d0e3e 0x134c0ed83ef070e 0x140038677003e))))) (q (q (q (q (w 0x1084366850f0036 0x3c28a86f10f46 0x240118821094a 0xcc28e8823102a) (w 0x7600a8003001a 0x252c36481f90b51 0x3c5439f87370dca 0x1e8c00e84b310c6)) (q (w 0x147428a8f0d0de2 0x208c40a80070c1e 0x2084252800f003e 0xcc00a80090046) (w 0x2c7200ec003001a 0xf34208848f045a 0x388425a866b1432 0x24fc4ce8a53135e))) (q (q (w 0x1f343e980e70dca 0x743328ae90fb2 0x2054003860f001e 0x541c3801b094a) (w 0xcc1f78823002e 0x2401188210006 0x2084217801f001a 0xcc00a80090046)) (q (w 0x7600f8003001a 0x1b740bc805f18e9 0x3bc3d5804903ca 0xf440ff80e101ce) (w 0xd6c32e8d7d01a2 0x19dc40a8023115a 0x541c3801f000e 0x2400e84f1002e)))) (q (q (q (w 0xc006801b000a 0x2c2a284d2802f 0x15d42bd8e0b092e 0x1c33b850f13d6) (w 0x14004801d09e2 0x86001800d0036 0x26bc4908ab90cd5 0x1f4c073893f14a6)) (q (w 0x199457489eb0f9a 0x1c33b84a5001e 0x742788015070e 0xfbc00d80050012) (w 0x5c001800d0066 0x245c88021003e 0x1cdc3ca80b2800b 0x39c07787ab0092))) (q (q (w 0x7fc2be8e9d187e 0xfbc00280d107a2 0x5400f8387002e 0xe001800d0066) (w 0x6b2002c3fd0895 0xc16a400780ea 0x3600181068013 0x198200ac0030a11)) (q (w 0x379c0c18a2300a2 0x5e0ee89bb1502 0xc6200dc945066d 0x9420c401d87de) (w 0x1cd436d806b04ba 0x862648fe8803f 0x18fa012cc1106d9 0xe242ca839d06e2)))))) (q (q (q (q (q (w 0x29fc6ea80e50a22 0x14e40ca8e17075a 0x9e00184a503a2 0x1f4c35f899d0041) (w 0x92010c6651b22 0x1c9435c877d1d46 0x48a012c1d10e42 0xc10640298006)) (q (w 0xbe0018226805b 0x3da018c0030219 0xc10340358006 0xee00182188073) (w 0x116201ec003057d 0xc195403f8006 0x11e00183708087 0xd4a024c0030909))) (q (q (w 0xc078404b8006 0x1460018448809b 0x135a02dc003046d 0xc26d405d8006) (w 0x19e00180f880c7 0x140a034c0030489 0xc000406f8006 0x1c600181088003)) (q (w 0xce203ac0030c25 0xc1ae40838006 0x22e0018212810b 0xaba046c0030321) (w 0xc0c740918006 0x25e00184c4812b 0x81204cc0030209 0xc0a3409b8006)))) (q (q (q (w 0xe001850a8143 0x1bc0b880bd000d 0x1c344a58c48800f 0x6a052c18518fe) (w 0x7c036401b8456 0x3c1cd801b013e 0x4841f784a50456 0xc52007c01d023e)) (q (w 0x152c30380a90802 0x764a58ec08037 0x52a00fc0710359 0x29408c8469140a) (w 0xe6c644894705ce 0x74234406d80e6 0x118c3f387df0e4e 0x7628a851d0736))) (q (q (w 0x4c59d860717e5 0x2024298849d03e6 0x2c7c2e883e9122a 0x6ec08e8933108e) (w 0x23a448d88f709ee 0xa22009c39b029e 0x35c6a6407180fa 0xc441c0839f0d8a)) (q (w 0xda03ec9c50842 0x27c4002857505b2 0x76c2a484e700de 0x2024249824a806f) (w 0x76c29885790aea 0xe6c2e886790652 0x4740a784f70c1e 0x5ca04fc8f7108e))))) (q (q (q (q (w 0x1bc0f2809b027a 0x9d2052c08509ce 0x247a040c08105f2 0x60c37b40a7802a) (w 0x50c04e80770382 0x24474407783b2 0x2ae1d881b08153 0x26344ad8c4708c5)) (q (w 0x2c63288a7e815f 0x35da021c37d0085 0x5bc404805f0a32 0xf403781d70082) (w 0x4cc042890d07a2 0x2ce423800d1052 0x202401e806f0081 0x211c09980b303a6))) (q (q (w 0x2cfa020c829010a 0x180c28c81b71a52 0x246c0c6886b0dfa 0x22d41cd8c09121a) (w 0x35846bd40b3801a 0x19459540b98d62 0x1c7c6448019131a 0x2741dc8223035a)) (q (w 0xe0400b8c7f0326 0x14c429d86f10842 0x2c432881b7167e 0xf4059807b122a) (w 0x302448d818d095e 0x2e440481330736 0x20a445a890d07a2 0x247c020800d108e)))) (q (q (q (w 0x12a45178a468033 0x12d462482010c7a 0x1f7c4c6894b13b6 0x1961e8839b1352) (w 0x6642b6818105e9 0x27401d81ad0112 0x19429880170146 0x1ec003851916e2)) (q (w 0x211c01e806f0266 0x2e440480190396 0x22d40c684af0082 0x24341e888291236) (w 0x2a424f800d123e 0x5e0068903121a 0x27144668c27186d 0xa6c0db8c5d0842))) (q (q (w 0xe6c01283b50772 0x146453f853b03a2 0x744604891b031a 0x3448688b50736) (w 0x5e05480171206 0xbc1bc80950159 0x2640d680350096 0x9601682248033)) (q (w 0x51401e834b035a 0x6201ac0a10122 0xc03480a10076 0x2dd40d64019812e) (w 0x1bc0f182a50c66 0x25c001813900d2 0x6600c88288007 0x7dc404851907ed))))))) (q (q (q (q (q (q (w 0x1a4486805b0006 0x3400c8829012e 0x6601a88468007 0x5c48180030092) (w 0xe47b800d0152 0x29ca00bc067003d 0xa00fc3d91532 0x197c8294003802a)) (q (w 0x2ba020c4390fbe 0x10c534404992c6 0x12e006890c8087 0x12c001842d1671) (w 0x128a02dc003043a 0x16c001800901aa 0x178c023871880b7 0x33fc06987770c06))) (q (q (w 0x329c6ea8dd114fe 0x23a42528519032a 0x246c29c857d0012 0x3445a808d121a) (w 0x22c03f827a808f 0x9042d7834d0f86 0x22d40428047122a 0x16c001891f1052)) (q (w 0x8ec1d28346808f 0x8fc78e40678122 0x103c48a40898122 0x146465380270eea) (w 0x744048800911d2 0x16c023891b116a 0x9e00a80030a72 0x3c4a023c29f1ee1)))) (q (q (q (w 0x22d4423806903ae 0x23a441480d500de 0x247202dc0030982 0x65467f8a7f0902) (w 0x74425285191612 0x235c48d890d11d2 0xc29c800900b6 0x9e00a800d004e)) (q (w 0x374202dc0d511d1 0x175c47488b5011a 0x14e4004805b0096 0xe00a80270006) (w 0xe00180151205 0x1972013c0151219 0x9a025c08304ae 0x2940014027801a))) (q (q (w 0x2a04bc01500b7 0x24540028b3b14a2 0x17c40482ef186a 0x358c01e8171000e) (w 0x152400a84e700de 0x27c41f4813303be 0x9c0018015108e 0x36da002c0a7012e)) (q (w 0x4e4034800780de 0x5400184e7116a 0x544144005800a 0x6b2002c033000a) (w 0x672038c07100ee 0xec056800b0312 0x23c31886090c0e 0x16bc10f88a10572))))) (q (q (q (q (w 0x340f38305093a 0x147434e86b480ef 0x155c46881610a2a 0xe6c196818d0006) (w 0x118c23d8d3e811f 0x155c28a851d1e1a 0xe6c196818d0006 0x1bb461b89b8812f)) (q (w 0x16843ef871f0702 0x25c59f83890072 0x3ac5028b950da2 0x634404892d011e) (w 0x23a41e8891b065a 0x152403840398232 0x12435a4071807a 0x73401c8d6b0d6e))) (q (q (w 0x2447480711012 0xcb40c680030aae 0x14423839b1236 0xdf401f4039804e) (w 0x11a459f875b0f22 0xc2ab820b003a 0x231201fc32d031a 0x43c20c8c2108a2)) (q (w 0x263449a8a53003e 0x147423187df0fc2 0x63400185570a2a 0x7e1e88073065a) (w 0x2ac0328ead0041 0x10c5b886dd0e6e 0x46408a8151003e 0xfc1cd832d031a)))) (q (q (q (w 0x3b040f7401f87a2 0x1c9c38a86bf1296 0x372010c7e70fbe 0xcf46a68f6114ae) (w 0x2bc38686b70dba 0x155c474801f0042 0xe6c48d818d0006 0x53c196827900e6)) (q (w 0x1401c8009003f 0x18040364021804e 0x20fc00e822b06be 0x142ab88371082) (w 0xc011832d031a 0x2e9420b800a803b 0x2400e81cb074e 0x139433b804b000a))) (q (q (w 0x2e00180210856 0x1524008c1db0021 0x2e00180210016 0x7628a80411e61) (w 0x8659889810d69 0x6b201cc015108d 0x3c8c0d1801b0126 0x245477f803b04c2)) (q (w 0x235c010801d01c2 0x234105800303b6 0x1cd200ec51d0a1e 0x10c475687370092) (w 0x235c0018557003a 0x7628e851507a2 0x113c01d807500a5 0x40bc4e28247035a)))))) (q (q (q (q (q (w 0xe5c63881c700b2 0x147400e8393073a 0x235c2a4850f0a2a 0xf44fe88e9028a) (w 0x23401a820b03b6 0x114601401d8006 0x3c8a010c5e7163e 0x202436082951676)) (q (w 0x1524518837d0042 0xd40ed808d11ae 0x152010c003116a 0x40bc12382610056) (w 0x841c98c7100b2 0x234407080eb01ca 0xd403983d1003a 0x15241a8814f03b6))) (q (q (w 0xc4fe88e9028a 0x152400888b5011a 0x14001800b0072 0x17845884005804e) (w 0x4600a88f68017 0x1a002c0a7000a 0x76042809b009e 0x1c544c6895b00f9)) (q (w 0x2e2439f87370bc6 0x44c031805f0832 0x15f41a083ef035e 0x12942ec83d10006) (w 0x860028d49004e 0xe4403180510839 0x6b2015c0850132 0x1fc03c856b16d2)))) (q (q (q (w 0x16bc304827d15e6 0xd600682fb010a 0x8408980671169 0x143c01a8915035e) (w 0xdf401d80290ba6 0x9c001801d0056 0x1294042891b102a 0x2447488471052)) (q (w 0x334c82e401d800a 0x2d3c3e68787016e 0x17446ae83ef0a7a 0xc2ab857d0682) (w 0x1408e88d71236 0x8625780270736 0xcf433883110bb5 0xe6c4a289631a9a))) (q (q (w 0x1b7c2c28076806b 0x2dc6b5837d1012 0x246c2ab87cd0d6a 0x14a40ed84af11ae) (w 0x19c2018c0030062 0x258c5a7833d0afe 0x14f40188039928a 0x24542d785d10a7e)) (q (w 0x211c1cd811d0042 0x7404888b5000a 0xcf42cb86708043 0xc64a28963169e) (w 0xecc37c825505ed 0x3b7c62c905d0de2 0x1c743e687510f0e 0x9c2be83410062))))) (q (q (q (q (w 0x14fc252839b023a 0xc600285d10a7a 0x9b431882b9043d 0x20242d5849d060a) (w 0x26e454681cd07d2 0x17d41ba8c37058a 0x174429e853f0ce2 0xe43e6800b0e3a)) (q (w 0x235c01889150b5e 0x22d408e839b1236 0x7401088e90122 0x340138003000a) (w 0x8bc7ad8ed8807f 0x1f7c38a833d00fa 0x2c210803f0fce 0xe43e687511dbe))) (q (q (w 0x14f401889150b5e 0x8447485d10a7e 0xe6c08e88d71236 0x24445a8005004e) (w 0x296c6204021803a 0x55c76c403f986e 0x26e40e6848f07a2 0xc2ab905d007e)) (q (w 0x1c742e8853d0a7e 0x1f3400587510e6a 0xc448a85af0072 0x4741cd891b11ae) (w 0x1400e800911d2 0xfc17b4041804e 0x1408e83b304aa 0x1bc402086f90736)))) (q (q (q (w 0x1c743e6800b1dbe 0xc448a85af0072 0xe6c2e8853f0a7a 0x235c48d8027023a) (w 0x74002800911d2 0xd2c0458f828017 0x760448017005e 0x7401d823b0691)) (q (w 0x3e0c0ac8016803b 0x254014802d005e 0x2c45a801d044a 0x6b2005c021108e) (w 0x2b40498f230036 0x2da40ce81a30302 0x6e01d806f03be 0xd412f806b1d8d))) (q (q (w 0x2b5c3ad87510dca 0xb84111801b0a1e 0x2c1c1ba82bb0502 0x19cc77485310a7a) (w 0x3524423839b0006 0x245401384a50bb2 0x22d400488e9001e 0x1400588291236)) (q (w 0x88c632400f91ae 0x256c204807d009a 0x292c7608c0d1db2 0x1c54372898d1296) (w 0x1f9c3ef87e10e4e 0x246c6a485d9001e 0x12941cd802711ae 0x2c45a800911d2))))))))) (q (q (q (q (q (q (w 0x3c3c20c400f800a 0xb14390853d14a6 0x32241dc89b10ce6 0xd2c1c983b9135a) (w 0x234196880905de 0xb2c03d401b80be 0x5bc1e885d90036 0x211c0ef813100de)) (q (w 0x1a400488e9094a 0x9c0018829001e 0x3e48d800b000a 0x130400180090025) (w 0x1400788b50016 0x19cc76b8eda8027 0x1a3449f89631d7e 0x39408d871d0e3e))) (q (q (w 0x325c58f83b901d6 0x158a00dc4a505de 0x292c3758c4f1dc2 0x1f9c3f083810d7e) (w 0x7602386730872 0x313a010ce1102bd 0x281434583d91652 0xa6252811b022e)) (q (w 0x8470980611409 0x1adc7708a048043 0x38e47788ebf167a 0x247401480210a7e) (w 0x82c252839d072e 0x3eca016c027000a 0x1cc2ec8573091e 0x14fc29e84f7093a)))) (q (q (q (w 0x6c00e88090a62 0x129410581db005a 0x211c046800911d2 0x235c007814f0026) (w 0xc2ab800b1236 0x5400284c1004e 0x20dc0d7883e800b 0x54002891e8017)) (q (w 0x211a007c30d000b 0x16c0078915006e 0x1430786790006 0x4e45a88290066) (w 0xc2738139000d 0x4c019882900d2 0x22ac00789048027 0x54009401b801a))) (q (q (w 0x6b424c83c88027 0xf402b8577002e 0x143c42385490486 0x79c17980c3122a) (w 0x183c33c8f411012 0xe6c002890d0bae 0x34001800911d2 0x2de477b80ce802f)) (q (w 0x258c4a586711582 0x142eb871d0e3e 0x7400f8016803b 0x22d41cd800911d2) (w 0x4c0c6890d1236 0x76c5a64017801a 0x152447487390186 0x175c00c884713fa))))) (q (q (q (q (w 0xc00b8679121a 0x3400980050c1e 0x229400784a28027 0x4400a8012801f) (w 0x4e0fb80808023 0x3448680230035 0x20c0428828802f 0x4434780048033)) (q (w 0x166c174905c8037 0x3154183828b0612 0x22b42fb857d0dc2 0x4c404401f915e) (w 0xec40b8b57047a 0xac48a87b106fa 0xc42382f30002 0xe6c47488290032))) (q (q (w 0x1448685d7116a 0x3c92009c00d0012 0x26c0038d1300fe 0x207c278806f03ca) (w 0x9e00680190006 0x1fc08985470015 0xc278809b000e 0x1e01180190022)) (q (w 0x9c003801b1041 0x1e00980090046 0x1304001809f1169 0x1c00480050022) (w 0x1425b89048007 0x2e00680110046 0x417427785ff1321 0xef41cd80050702)))) (q (q (q (w 0x174429e853f0036 0xc4427740138022 0x14f4009889b016a 0x2f142e883d70a7e) (w 0x2c00d83bd11c2 0x1400884c1023a 0x1a3c456400b8046 0x44002800b1156)) (q (w 0xc0118007031a 0x38e2001c00d0012 0xf0c3ef89a907ae 0x1e1c485ff0bfa) (w 0x22d41cd889b1322 0x3454252818d1236 0x2400785d705e2 0xc00b80050022))) (q (q (w 0xbc40c6801e8017 0x5c00280110bae 0x2e00580230006 0x226c4c883bd000d) (w 0x3454005839b0b4a 0x5c00784a50bae 0x14004800305e2 0x3e0a001c18d0022)) (q (w 0xd341a48847004a 0x1e5418e89150482 0x24400488e90002 0x1448680030022) (w 0x741dc4001801a 0x23a448688d71236 0xbc4001808d0012 0x1e00680050002)))))) (q (q (w 0x841eb905d19f9 0x17441480870052 0x1c1c9839d123a 0x246c001808d0416) (w 0x243400285d711ae 0x2447484a50002 0x5400688470022 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h14 h15 h28 h32 h36 h44 h52 h58 h59 h62 h63 h64 h78 h96 h100 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695783 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3911,(R u1 Z3 1),(R u1 Z3 1)⟩,Z899,Z1810,(R u63 Z2823 63)⟩,⟨⟨Z184,Z4028,Z184,Z184⟩,(R u21 Z1044 21),(R u36 Z2023 36),Z3318⟩,⟨⟨(R u78 Z497 78),Z4137,(R u78 Z497 78),(R u78 Z497 78)⟩,Z1221,(R u37 Z2281 37),Z3564⟩,⟨(R u78 Z647 78),(R u62 (R u32 Z1504 32) 62),Z2541,Z3764⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3933,(R u1 Z43 1),(R u1 Z43 1)⟩,Z936,(R u37 (R Z1888 u5 5) 37),Z2893⟩,⟨⟨Z333,Z4051,Z333,Z333⟩,(R u21 Z1083 21),(R Z2059 u100 100),Z3385⟩,⟨Z532,(R (R Z1311 u28 28) u58 58),Z2356,Z3616⟩,⟨(R u78 Z722 78),(R u63 Z1571 63),(R Z2620 u59 59),Z3813⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3975 u15 15),(R u1 Z92 1),(R u1 Z92 1)⟩,Z971,(R u101 Z1932 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z389,Z4086,Z389,Z389⟩,(R u21 Z1133 21),Z2170,Z3443⟩,⟨Z555,Z1373,(R Z2404 u15 15),Z3661⟩,⟨Z772,(R u37 (R u1 Z1672 1) 37),Z2688,Z3840⟩⟩,⟨⟨⟨Z149,Z4002,Z149,Z149⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1985 101),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z459,Z4117,Z459,Z459⟩,(R u32 Z1187 32),Z2252,Z3512⟩,⟨(R (R Z591 u28 28) u44 44),Z1436,(R (R Z2458 u44 44) u64 64),Z3719⟩,⟨Z812,Z1757,(R u62 Z2770 62),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3915 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,Z906,(R Z1815 u100 100),Z2839⟩,⟨⟨(R u78 Z284 78),Z4034,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1064 85),(R u36 Z2029 36),Z3323⟩,⟨⟨(R u78 Z502 78),Z4143,(R u78 Z502 78),(R u78 Z502 78)⟩,(R Z1230 u96 96),(R u101 Z2311 101),Z3570⟩,⟨(R u78 Z654 78),(R u62 (R u32 Z1515 32) 62),(R (R Z2563 u52 52) u58 58),Z3776⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3937 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,Z944,(R u101 Z1894 101),Z2904⟩,⟨⟨Z344,Z4056,Z344,Z344⟩,(R u85 Z1104 85),(R u57 Z2074 57),Z3415⟩,⟨Z539,(R u122 Z1332 122),(R u78 Z2368 78),Z3620⟩,⟨Z757,(R (R Z1603 u96 96) u127 127),(R (R Z2642 u113 113) u123 123),Z3821⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3982,(R u1 Z104 1),(R u1 Z104 1)⟩,Z982,(R u101 Z1938 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z402,Z4090,Z402,Z402⟩,(R u21 Z1144 21),(R (R Z2193 u44 44) u59 59),Z3471⟩,⟨Z559,(R (R Z1389 u89 89) u123 123),Z2415,Z3670⟩,⟨Z776,(R u101 (R u65 Z1698 65) 101),Z2700,Z3866⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4010,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1021,(R u101 Z1996 101),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨Z473,(R Z4121 u60 60),Z473,Z473⟩,Z1195,Z2259,Z3519⟩,⟨Z607,(R Z1445 u96 96),Z2464,Z3735⟩,⟨Z821,Z1765,Z2791,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3923,(R u65 Z27 65),(R u65 Z27 65)⟩,Z922,(R u36 Z1831 36),Z2862⟩,⟨⟨(R u78 Z288 78),Z4040,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1069 85),Z2045,Z3331⟩,⟨⟨Z509,Z4149,Z509,Z509⟩,(R u57 Z1248 57),Z2330,Z3577⟩,⟨(R u78 Z705 78),(R (R Z1548 u96 96) u126 126),(R Z2590 u113 113),Z3783⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3965 u15 15),(R u65 Z66 65),(R u65 Z66 65)⟩,Z954,(R u101 (R Z1904 u69 69) 101),Z2908⟩,⟨⟨Z353,Z4060,Z353,Z353⟩,(R u85 Z1108 85),Z2124,Z3427⟩,⟨Z544,Z1353,Z2382,Z3641⟩,⟨Z763,(R u32 Z1620 32),Z2674,Z3827⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3989,(R u65 Z118 65),(R u65 Z118 65)⟩,Z988,(R u37 Z1959 37),(R u122 Z3091 122)⟩,⟨⟨Z406,Z4094,Z406,Z406⟩,(R u85 Z1159 85),Z2205,Z3495⟩,⟨Z566,Z1422,(R Z2429 u127 127),Z3707⟩,⟨(R u32 Z796 32),(R u36 Z1726 36),(R u101 (R u85 Z2736 85) 101),Z3875⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4018,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1029,(R u101 Z2000 101),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z480 u14 14),Z4127,(R Z480 u14 14),(R Z480 u14 14)⟩,(R u32 Z1200 32),Z2268,Z3534⟩,⟨Z613,(R u21 Z1458 21),Z2482,Z3752⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1774 36),(R Z2801 u126 126),Z3901⟩⟩⟩,⟨⟨⟨⟨Z35,Z3929,Z35,Z35⟩,Z926,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z300,Z4044,Z300,Z300⟩,(R u21 Z1077 21),Z2052,Z3339⟩,⟨⟨Z520,Z4155,Z520,Z520⟩,Z1294,(R u62 Z2341 62),Z3591⟩,⟨(R u78 Z718 78),(R u32 Z1558 32),(R (R Z2615 u52 52) u59 59),Z3789⟩⟩,⟨⟨⟨Z87,(R Z3971 u15 15),Z87,Z87⟩,Z962,(R u37 Z1909 37),(R u57 Z2926 57)⟩,⟨⟨Z379,Z4082,Z379,Z379⟩,(R u85 Z1112 85),(R (R Z2141 u44 44) u58 58),Z3434⟩,⟨Z548,(R (R Z1364 u28 28) u59 59),(R u63 Z2388 63),Z3654⟩,⟨Z767,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2680,Z3831⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3996,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1010 u28 28),(R u37 Z1970 37),Z3096⟩,⟨⟨(R u65 Z434 65),(R Z4098 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1169 85),(R (R Z2219 u105 105) u123 123),Z3506⟩,⟨(R Z586 u28 28),Z1429,Z2437,Z3713⟩,⟨(R u78 Z805 78),Z1732,Z2765,Z3879⟩⟩,⟨⟨⟨Z175,Z4024,Z175,Z175⟩,Z1038,(R u36 Z2017 36),(R (R (R Z3312 u96 96) u126 126) u127 127)⟩,⟨⟨(R u78 Z491 78),Z4133,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1214,(R Z2274 u100 100),Z3550⟩,⟨Z617,(R u85 Z1487 85),Z2486,Z3760⟩,⟨Z894,Z1785,Z2812,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3912,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z901,Z1811,(R u63 Z2824 63)⟩,⟨⟨(R Z191 u100 100),Z4029,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1057 21),(R u36 Z2024 36),Z3319⟩,⟨⟨(R u78 Z498 78),(R Z4138 u60 60),(R u78 Z498 78),(R u78 Z498 78)⟩,Z1224,(R u37 Z2291 37),Z3566⟩,⟨(R u78 Z648 78),(R u62 Z1507 62),Z2548,Z3769⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3934,(R u1 Z44 1),(R u1 Z44 1)⟩,Z941,(R u101 Z1889 101),Z2894⟩,⟨⟨Z334,Z4052,Z334,Z334⟩,(R u21 Z1085 21),(R Z2060 u100 100),Z3395⟩,⟨(R Z533 u15 15),(R (R Z1312 u28 28) u58 58),(R u78 Z2359 78),Z3617⟩,⟨(R u78 Z723 78),Z1591,Z2630,Z3816⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3976 u15 15),(R u1 Z99 1),(R u1 Z99 1)⟩,Z972,(R u101 Z1933 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z392,Z4087,Z392,Z392⟩,(R u21 Z1140 21),Z2181,Z3447⟩,⟨Z556,Z1375,Z2409,Z3663⟩,⟨Z773,(R u37 (R u1 Z1677 1) 37),Z2691,Z3841⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4004,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1016,(R u101 Z1986 101),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z462,Z4118,Z462,Z462⟩,Z1189,Z2253,Z3514⟩,⟨Z597,Z1440,(R Z2459 u64 64),Z3721⟩,⟨(R u78 Z814 78),Z1758,(R u62 Z2771 62),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3919 u15 15),(R u65 Z23 65),(R u65 Z23 65)⟩,Z908,(R u36 Z1819 36),(R Z2856 u127 127)⟩,⟨⟨Z285,Z4036,Z285,Z285⟩,(R u85 Z1065 85),(R u36 Z2030 36),Z3325⟩,⟨⟨(R u78 Z503 78),Z4144,(R u78 Z503 78),(R u78 Z503 78)⟩,(R u57 Z1239 57),(R u101 Z2317 101),Z3572⟩,⟨(R Z670 u69 69),(R u62 Z1518 62),(R (R Z2565 u52 52) u58 58),Z3778⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3962 u15 15),(R u65 Z63 65),(R u65 Z63 65)⟩,Z945,(R u101 Z1895 101),Z2905⟩,⟨⟨Z346,Z4057,Z346,Z346⟩,(R u85 Z1105 85),(R u57 Z2076 57),Z3420⟩,⟨Z541,(R Z1335 u89 89),(R u78 Z2370 78),Z3632⟩,⟨Z760,(R u32 Z1608 32),(R Z2643 u113 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3983,(R u65 Z115 65),(R u65 Z115 65)⟩,Z983,(R u101 Z1941 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z403,Z4091,Z403,Z403⟩,(R u85 Z1156 85),(R (R Z2194 u44 44) u59 59),Z3473⟩,⟨Z560,(R (R Z1390 u89 89) u123 123),Z2417,Z3680⟩,⟨Z777,Z1712,(R u37 (R u21 Z2710 21) 37),Z3868⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4011 u60 60),(R u36 Z157 36),(R u36 Z157 36)⟩,Z1022,(R u101 Z1997 101),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z474,Z4124,Z474,Z474⟩,(R u32 Z1196 32),Z2261,Z3521⟩,⟨Z610,(R Z1446 u96 96),Z2467,Z3737⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1770 36),Z2792,(R Z3897 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3924,(R u65 Z31 65),(R u65 Z31 65)⟩,Z923,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2863⟩,⟨⟨(R u78 Z290 78),Z4041,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1073 85),Z2046,Z3333⟩,⟨⟨Z512,Z4150,Z512,Z512⟩,(R u57 Z1251 57),(R u62 Z2332 62),Z3578⟩,⟨(R u78 Z715 78),Z1553,Z2594,Z3784⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3967 u15 15),(R u65 Z68 65),(R u65 Z68 65)⟩,Z956,Z1905,Z2909⟩,⟨⟨Z370,Z4061,Z370,Z370⟩,(R u85 Z1109 85),Z2135,Z3430⟩,⟨Z545,Z1355,Z2383,Z3651⟩,⟨Z764,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2675,Z3828⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3991,(R u65 Z126 65),(R u65 Z126 65)⟩,Z989,(R u37 Z1960 37),(R u122 Z3092 122)⟩,⟨⟨(R u1 Z408 1),Z4095,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1166 85),Z2214,Z3500⟩,⟨Z567,Z1423,(R Z2432 u127 127),Z3708⟩,⟨(R u32 Z797 32),(R u36 Z1727 36),(R u101 (R u85 Z2742 85) 101),Z3876⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4020,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1033,Z2009,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z481 u14 14),Z4128,(R Z481 u14 14),(R Z481 u14 14)⟩,Z1201,(R Z2270 u100 100),Z3545⟩,⟨Z614,(R Z1470 u61 61),Z2483,Z3756⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1775 36),(R Z2804 u126 126),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3930,(R u1 Z37 1),(R u1 Z37 1)⟩,Z928,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4045,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1078 21),Z2053,Z3341⟩,⟨⟨Z521,(R Z4156 u60 60),Z521,Z521⟩,Z1296,(R u62 Z2343 62),Z3613⟩,⟨(R u78 Z719 78),(R u63 (R u32 Z1560 32) 63),(R (R Z2616 u52 52) u59 59),Z3791⟩⟩,⟨⟨⟨Z88,(R Z3972 u15 15),Z88,Z88⟩,Z967,(R u37 Z1910 37),(R u57 Z2927 57)⟩,⟨⟨Z383,Z4083,Z383,Z383⟩,Z1129,(R Z2142 u58 58),Z3436⟩,⟨Z550,(R (R Z1365 u28 28) u59 59),(R u63 Z2390 63),Z3656⟩,⟨Z769,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2682,Z3832⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3998,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1011 u28 28) u52 52),(R u37 Z1972 37),Z3097⟩,⟨⟨(R u65 Z437 65),Z4114,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1170 85),(R (R Z2220 u105 105) u123 123),Z3508⟩,⟨(R (R Z588 u28 28) u44 44),Z1430,Z2439,Z3715⟩,⟨(R u78 Z807 78),Z1737,Z2766,Z3880⟩⟩,⟨⟨⟨Z178,Z4025,Z178,Z178⟩,Z1039,(R u36 Z2018 36),(R (R (R Z3313 u96 96) u126 126) u127 127)⟩,⟨⟨(R u78 Z492 78),Z4134,(R u78 Z492 78),(R u78 Z492 78)⟩,Z1215,(R Z2275 u100 100),Z3557⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R (R Z1496 u89 89) u125 125),Z2487,Z3761⟩,⟨Z896,Z1791,Z2813,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3913,(R u65 Z19 65),(R u65 Z19 65)⟩,Z903,(R Z1813 u100 100),Z2829⟩,⟨⟨Z247,Z4030,Z247,Z247⟩,(R u21 (R Z1059 u5 5) 21),Z2025,Z3321⟩,⟨⟨Z499,Z4141,Z499,Z499⟩,Z1227,(R Z2299 u61 61),Z3568⟩,⟨(R u78 Z650 78),(R u32 Z1511 32),Z2560,Z3774⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3935,(R u1 Z45 1),(R u1 Z45 1)⟩,Z942,(R u101 Z1890 101),Z2902⟩,⟨⟨Z335,Z4054,Z335,Z335⟩,Z1102,(R u57 Z2067 57),Z3399⟩,⟨(R Z534 u15 15),(R Z1313 u58 58),(R u78 Z2362 78),Z3618⟩,⟨Z754,Z1596,Z2639,Z3817⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3977 u15 15),(R u1 Z102 1),(R u1 Z102 1)⟩,Z979,(R u101 Z1934 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z400,Z4088,Z400,Z400⟩,(R u21 Z1142 21),Z2188,Z3449⟩,⟨Z557,Z1384,Z2412,Z3665⟩,⟨Z774,(R u37 (R u1 Z1678 1) 37),(R Z2696 u100 100),Z3854⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4007,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1018,(R u101 Z1988 101),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z463,Z4119,Z463,Z463⟩,(R u32 Z1191 32),Z2255,Z3515⟩,⟨Z600,(R Z1441 u96 96),(R (R Z2460 u44 44) u64 64),Z3722⟩,⟨(R u78 Z816 78),(R Z1761 u100 100),(R u62 Z2773 62),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3921,(R u65 Z25 65),(R u65 Z25 65)⟩,Z920,(R u36 Z1822 36),(R Z2858 u127 127)⟩,⟨⟨Z286,Z4037,Z286,Z286⟩,(R u85 Z1066 85),Z2031,Z3327⟩,⟨⟨(R u78 Z504 78),(R Z4145 u60 60),(R u78 Z504 78),(R u78 Z504 78)⟩,(R u57 Z1242 57),(R (R Z2325 u105 105) u125 125),Z3574⟩,⟨(R u78 Z701 78),(R u78 Z1532 78),(R (R Z2567 u52 52) u58 58),Z3780⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3963 u15 15),(R u65 Z64 65),(R u65 Z64 65)⟩,Z946,(R u101 Z1896 101),Z2906⟩,⟨⟨(R Z349 u69 69),Z4058,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1106 85),(R u57 Z2080 57),Z3424⟩,⟨Z542,Z1341,(R u78 Z2373 78),Z3635⟩,⟨Z761,(R u32 Z1609 32),(R (R Z2644 u113 113) u123 123),Z3825⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3984,(R u65 Z116 65),(R u65 Z116 65)⟩,Z984,Z1957,(R u122 Z3089 122)⟩,⟨⟨Z404,Z4092,Z404,Z404⟩,(R u85 Z1157 85),(R (R Z2195 u44 44) u59 59),Z3475⟩,⟨Z562,(R (R Z1391 u89 89) u123 123),Z2421,Z3684⟩,⟨(R u32 Z794 32),(R u36 Z1723 36),(R u37 (R u21 Z2716 21) 37),Z3873⟩⟩,⟨⟨⟨Z158,(R Z4012 u60 60),Z158,Z158⟩,Z1023,(R u101 Z1998 101),(R u63 Z3231 63)⟩,⟨⟨Z475,Z4125,Z475,Z475⟩,(R u32 Z1197 32),Z2262,Z3524⟩,⟨Z611,Z1447,Z2472,Z3742⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1771 36),Z2795,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3926,(R u65 Z32 65),(R u65 Z32 65)⟩,Z924,(R (R u36 Z1840 36) u44 44),Z2875⟩,⟨⟨(R u78 Z291 78),Z4042,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u85 (R Z1075 u69 69) 85),Z2047,Z3334⟩,⟨⟨Z515,(R Z4151 u60 60),Z515,Z515⟩,Z1256,(R u62 Z2335 62),Z3579⟩,⟨(R u78 Z716 78),(R u32 Z1554 32),Z2606,Z3786⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3968 u15 15),(R u65 Z69 65),(R u65 Z69 65)⟩,Z957,(R u37 Z1906 37),Z2910⟩,⟨⟨Z374,(R Z4062 u60 60),Z374,Z374⟩,(R u85 Z1110 85),(R (R Z2138 u44 44) u58 58),Z3432⟩,⟨Z546,Z1358,(R u63 Z2385 63),Z3652⟩,⟨Z765,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2677,Z3829⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3992,(R u65 Z127 65),(R u65 Z127 65)⟩,Z990,(R u37 Z1961 37),(R u122 Z3093 122)⟩,⟨⟨(R u1 Z411 1),Z4096,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1167 85),(R (R Z2217 u105 105) u123 123),Z3501⟩,⟨Z570,Z1424,(R Z2434 u127 127),Z3710⟩,⟨(R (R Z799 u14 14) u15 15),(R u36 Z1728 36),Z2753,Z3877⟩⟩,⟨⟨⟨Z172,Z4021,Z172,Z172⟩,Z1036,Z2011,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u78 Z486 78),Z4129,(R u78 Z486 78),(R u78 Z486 78)⟩,(R u32 Z1202 32),(R Z2271 u100 100),Z3546⟩,⟨Z615,(R u85 Z1475 85),Z2484,Z3758⟩,⟨(R u85 (R u65 Z868 65) 85),Z1782,Z2806,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3931,(R u1 Z38 1),(R u1 Z38 1)⟩,Z930,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z331,Z4046,Z331,Z331⟩,(R u21 Z1080 21),Z2057,Z3372⟩,⟨⟨Z522,(R Z4157 u60 60),Z522,Z522⟩,Z1305,(R u62 Z2346 62),Z3614⟩,⟨(R u78 Z720 78),(R u63 (R u32 Z1562 32) 63),(R (R Z2618 u52 52) u59 59),Z3792⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3973 u15 15),(R u1 Z90 1),(R u1 Z90 1)⟩,Z969,(R u37 Z1911 37),(R u57 Z2928 57)⟩,⟨⟨Z386,Z4084,Z386,Z386⟩,(R u21 Z1130 21),(R (R Z2143 u44 44) u58 58),Z3437⟩,⟨Z551,(R (R Z1366 u28 28) u59 59),(R u63 Z2394 63),Z3658⟩,⟨Z770,Z1659,Z2684,Z3833⟩⟩,⟨⟨⟨Z139,Z4000,Z139,Z139⟩,(R (R Z1013 u28 28) u52 52),(R u37 Z1974 37),(R Z3103 u123 123)⟩,⟨⟨(R u65 Z443 65),Z4115,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1180,(R (R Z2222 u105 105) u123 123),Z3509⟩,⟨(R (R Z589 u28 28) u44 44),Z1434,Z2444,Z3716⟩,⟨Z808,Z1755,(R u62 Z2767 62),Z3881⟩⟩,⟨⟨⟨Z179,Z4026,Z179,Z179⟩,Z1040,Z2019,(R (R (R Z3314 u96 96) u126 126) u127 127)⟩,⟨⟨Z495,Z4135,Z495,Z495⟩,Z1218,Z2276,Z3560⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1500,(R u57 Z2490 57),Z3762⟩,⟨Z897,Z1808,(R u63 Z2814 63),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3914,(R u65 Z21 65),(R u65 Z21 65)⟩,Z904,(R Z1814 u100 100),Z2838⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R Z4031 u60 60),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u85 Z1060 85),(R u36 Z2028 36),Z3322⟩,⟨⟨Z500,Z4142,Z500,Z500⟩,(R Z1229 u96 96),(R u101 Z2304 101),Z3569⟩,⟨(R u78 Z651 78),(R u62 (R u32 Z1513 32) 62),(R (R Z2562 u52 52) u58 58),Z3775⟩⟩,⟨⟨⟨Z61,Z3936,Z61,Z61⟩,Z943,(R u101 Z1891 101),Z2903⟩,⟨⟨Z343,Z4055,Z343,Z343⟩,(R u85 Z1103 85),(R u57 Z2070 57),Z3412⟩,⟨(R Z538 u15 15),(R (R Z1314 u28 28) u58 58),Z2366,Z3619⟩,⟨Z756,(R (R Z1601 u96 96) u127 127),(R (R Z2641 u113 113) u123 123),Z3820⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3978 u15 15) u60 60),(R u1 Z103 1),(R u1 Z103 1)⟩,Z980,(R u101 Z1937 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z401,Z4089,Z401,Z401⟩,(R u21 Z1143 21),(R (R Z2191 u44 44) u59 59),Z3470⟩,⟨Z558,(R Z1388 u89 89),Z2413,Z3668⟩,⟨Z775,(R u101 (R u65 Z1692 65) 101),(R Z2699 u100 100),Z3861⟩⟩,⟨⟨⟨Z155,Z4008,Z155,Z155⟩,Z1020,(R u101 Z1995 101),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z469,Z4120,Z469,Z469⟩,(R u32 Z1193 32),Z2256,Z3517⟩,⟨Z606,(R Z1442 u96 96),(R (R Z2461 u44 44) u64 64),Z3724⟩,⟨(R u78 Z818 78),(R Z1762 u100 100),Z2776,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3922,(R u65 Z26 65),(R u65 Z26 65)⟩,Z921,(R u36 Z1825 36),Z2859⟩,⟨⟨(R u78 Z287 78),Z4039,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1068 85),Z2035,Z3328⟩,⟨⟨Z505,Z4148,Z505,Z505⟩,(R u57 Z1245 57),Z2329,Z3575⟩,⟨(R u78 Z702 78),(R u78 Z1543 78),(R u122 Z2581 122),Z3782⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3964 u15 15),(R u65 Z65 65),(R u65 Z65 65)⟩,Z953,(R u101 Z1898 101),Z2907⟩,⟨⟨(R Z352 u69 69),Z4059,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1107 85),Z2117,Z3425⟩,⟨Z543,Z1352,(R Z2376 u126 126),Z3639⟩,⟨Z762,(R u32 Z1614 32),(R (R Z2646 u113 113) u123 123),Z3826⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3986,(R u65 Z117 65),(R u65 Z117 65)⟩,Z985,Z1958,(R u122 Z3090 122)⟩,⟨⟨Z405,Z4093,Z405,Z405⟩,(R u85 Z1158 85),(R Z2196 u59 59),Z3491⟩,⟨Z565,(R (R Z1393 u89 89) u123 123),Z2426,Z3689⟩,⟨Z795,(R u36 Z1724 36),(R u37 (R u21 Z2719 21) 37),Z3874⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4017,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1024,(R u101 Z1999 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z479,Z4126,Z479,Z479⟩,(R u32 Z1199 32),Z2265,Z3525⟩,⟨Z612,(R u21 Z1449 21),Z2473,Z3749⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1773 36),Z2798,Z3900⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3927,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z925,(R (R u36 Z1841 36) u52 52),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u78 Z293 78),Z4043,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1076,Z2051,Z3337⟩,⟨⟨Z516,Z4154,Z516,Z516⟩,Z1288,Z2340,Z3589⟩,⟨(R u78 Z717 78),(R u63 (R u32 Z1557 32) 63),Z2613,Z3787⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3970 u15 15),(R u65 Z70 65),(R u65 Z70 65)⟩,Z959,(R u37 Z1907 37),Z2911⟩,⟨⟨Z378,Z4081,Z378,Z378⟩,(R u85 Z1111 85),(R (R Z2140 u44 44) u58 58),Z3433⟩,⟨Z547,(R (R Z1363 u28 28) u59 59),Z2387,Z3653⟩,⟨Z766,(R (R u32 Z1630 32) u64 64),Z2678,Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3995,(R u65 Z128 65),(R u65 Z128 65)⟩,Z992,(R u37 Z1969 37),(R u122 Z3094 122)⟩,⟨⟨(R u1 Z417 1),(R Z4097 u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1168 85),(R Z2218 u105 105),Z3505⟩,⟨Z576,Z1428,Z2435,Z3712⟩,⟨(R u78 Z804 78),Z1729,(R u62 Z2764 62),Z3878⟩⟩,⟨⟨⟨Z173,Z4023,Z173,Z173⟩,Z1037,(R u36 Z2016 36),Z3307⟩,⟨⟨Z488,(R Z4130 u60 60),Z488,Z488⟩,Z1205,(R Z2273 u100 100),Z3547⟩,⟨Z616,(R u85 Z1481 85),Z2485,Z3759⟩,⟨Z883,Z1783,(R u63 Z2811 63),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3932,(R u1 Z39 1),(R u1 Z39 1)⟩,Z934,(R u37 Z1879 37),Z2889⟩,⟨⟨Z332,(R Z4047 u60 60),Z332,Z332⟩,(R u21 Z1082 21),(R Z2058 u100 100),Z3384⟩,⟨⟨Z528,(R Z4162 u60 60),Z528,Z528⟩,(R (R Z1310 u28 28) u58 58),(R Z2351 u14 14),Z3615⟩,⟨(R u78 Z721 78),(R u63 Z1566 63),(R (R Z2619 u52 52) u59 59),Z3810⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3974 u15 15),(R u1 Z91 1),(R u1 Z91 1)⟩,Z970,(R u37 Z1913 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z388,Z4085,Z388,Z388⟩,(R u21 Z1131 21),(R Z2165 u105 105),Z3439⟩,⟨Z554,(R Z1367 u59 59),(R u63 Z2399 63),Z3660⟩,⟨Z771,(R u37 (R u1 Z1666 1) 37),Z2686,Z3835⟩⟩,⟨⟨⟨Z141,Z4001,Z141,Z141⟩,(R (R Z1014 u28 28) u52 52),Z1983,(R u62 Z3178 62)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4116,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1182,Z2250,Z3510⟩,⟨(R (R Z590 u28 28) u44 44),Z1435,(R (R Z2456 u44 44) u64 64),Z3718⟩,⟨Z810,Z1756,(R u62 Z2768 62),Z3882⟩⟩,⟨⟨⟨Z181,Z4027,Z181,Z181⟩,Z1041,(R u36 Z2022 36),Z3317⟩,⟨⟨(R u78 Z496 78),Z4136,(R u78 Z496 78),(R u78 Z496 78)⟩,Z1220,(R u37 Z2278 37),Z3563⟩,⟨(R u78 Z645 78),(R u32 Z1501 32),Z2511,Z3763⟩,⟨Z898,Z1809,(R u63 Z2815 63),Z3910⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
