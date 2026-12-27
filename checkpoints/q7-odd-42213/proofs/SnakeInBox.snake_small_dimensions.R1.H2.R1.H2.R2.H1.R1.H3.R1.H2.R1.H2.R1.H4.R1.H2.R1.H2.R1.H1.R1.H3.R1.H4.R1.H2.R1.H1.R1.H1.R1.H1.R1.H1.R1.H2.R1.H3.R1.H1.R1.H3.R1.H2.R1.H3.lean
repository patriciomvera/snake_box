import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2695236 : Store4 := (node (node (node (node (node (lf 57349) (lf 104466222637210) (lf 139104396091597) (lf 57349)) (node (lf 10134659219) (lf 14295801989) (lf 141303352131776) (lf 10134659219)) (node (lf 55528088969221) (lf 16174948559) (lf 3342661) (lf 55528088969221)) (node (lf 7449468967) (lf 1135030266232520908) (lf 3416479) (lf 7449468967))) (node (node (lf 13221568645) (lf 8389107757) (lf 62129856946225) (lf 13221568645)) (node (lf 98966046916740) (lf 1044949476048404616) (lf 3522835) (lf 98966046916740)) (node (lf 2751782919) (lf 12544200348022960848916) (lf 3359063) (lf 2751782919)) (node (lf 62126769446957) (lf 123710025097375) (lf 116561118134336) (lf 62126769446957))) (node (node (lf 1122313) (lf 11732417495893935505438) (lf 811091) (lf 1122313)) (node (lf 2080595987) (lf 7315497029) (lf 3326245) (lf 2080595987)) (node (lf 8560118009301034123428) (lf 6241869907) (lf 3375461) (lf 8560118009301034123428)) (node (lf 106114751733905) (lf 827491) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 9887797121270329483268) (lf 106115557171377) (lf 1711436585126035516) (lf 9887797121270329483268)) (node (lf 10551960982613777399830) (lf 7449862223) (lf 3473717) (lf 10551960982613777399830)) (node (lf 7315365933) (lf 6510321749) (lf 3375473) (lf 7315365933)) (node (lf 103915996881045) (lf 196819963920422) (lf 103915996881045) (lf 103915996881045)))) (node (node (node (lf 1204357) (lf 4094124085) (lf 1135039063399170220) (lf 1204357)) (node (lf 172051) (lf 1630279) (lf 3252619) (lf 172051)) (node (lf 10773348923201055662084) (lf 16174948557) (lf 3260747) (lf 10773348923201055662084)) (node (lf 16040468655) (lf 6510338127) (lf 3539325) (lf 16040468655))) (node (node (lf 13221798021) (lf 106115557138605) (lf 13577312605488510795824) (lf 13221798021)) (node (lf 253975) (lf 647245) (lf 3473689) (lf 253975)) (node (lf 11342766215) (lf 120960776315076) (lf 3490135) (lf 11342766215)) (node (lf 62126769446929) (lf 1585320401457348688) (lf 1867876) (lf 62126769446929))) (node (node (lf 2751537157) (lf 12953575583) (lf 1024123) (lf 2751537157)) (node (lf 102815008776339) (lf 15906513101) (lf 3457321) (lf 102815008776339)) (node (lf 385069) (lf 6376087579) (lf 3506533) (lf 385069)) (node (lf 3557187603) (lf 1603340847750594596) (lf 3557187603) (lf 3557187603))) (node (node (lf 96216999387271) (lf 9445602264933595545776) (lf 140754468831420) (lf 96216999387271)) (node (lf 8191210140627843072142) (lf 16040714439) (lf 3277119) (lf 8191210140627843072142)) (node (lf 11879686285) (lf 68725718556749) (lf 3482023) (lf 11879686285)) (node (lf 103366241058964) (lf 131957033566376) (lf 103366241058964) (lf 103366241058964)))) (node (node (node (lf 1409359877) (lf 4362575925) (lf 7584211023) (lf 1409359877)) (node (lf 696341) (lf 13826056326) (lf 3350935) (lf 696341)) (node (lf 125906229469349) (lf 16174948497) (lf 3211601) (lf 125906229469349)) (node (lf 35737416622121) (lf 6510338079) (lf 3441023) (lf 35737416622121))) (node (node (lf 4764803079) (lf 864795044787683500) (lf 141303419347121) (lf 4764803079)) (node (lf 86871553228934) (lf 1794253) (lf 3277083) (lf 86871553228934)) (node (lf 22542605918217) (lf 6375923735) (lf 3318163) (lf 22542605918217)) (node (lf 106114751783057) (lf 193520556802128) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 9731907717) (lf 1581121) (lf 1007675) (lf 9731907717)) (node (lf 6241624085) (lf 15906611405) (lf 3244331) (lf 6241624085)) (node (lf 1532079) (lf 1810525) (lf 3424615) (lf 1532079)) (node (lf 33538661720085) (lf 129757943210148) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 10035389090457605750792) (lf 9445602263833815416992) (lf 210014909087838) (lf 10035389090457605750792)) (node (lf 123708011454609) (lf 62128917192781) (lf 3408193) (lf 123708011454609)) (node (lf 12684992653) (lf 105181121531399715726983244) (lf 3391859) (lf 12684992653)) (node (lf 12416622761) (lf 62129722662957) (lf 12416622761) (lf 12416622761)))) (node (node (node (lf 4630814725) (lf 8389140541) (lf 909391) (lf 4630814725)) (node (lf 5704425477) (lf 14564237449) (lf 3383707) (lf 5704425477)) (node (lf 1026915284316102788) (lf 1744981) (lf 3424597) (lf 1026915284316102788)) (node (lf 62126769446959) (lf 778319) (lf 1179664) (lf 62126769446959))) (node (node (lf 13355786375) (lf 4362592303) (lf 9445818463007429755056) (lf 13355786375)) (node (lf 153933104447496) (lf 5436448837) (lf 3522845) (lf 153933104447496)) (node (lf 1333091880732508168) (lf 188022797156374) (lf 3473761) (lf 1333091880732508168)) (node (lf 132503030833321) (lf 8302034753247350751392) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 1155085) (lf 175926223028284) (lf 1711436586065690684) (lf 1155085)) (node (lf 1279072875734843412) (lf 5436465223) (lf 3227955) (lf 1279072875734843412)) (node (lf 4094042157) (lf 6241869909) (lf 3178861) (lf 4094042157)) (node (lf 11363464594523139899412) (lf 7449894983) (lf 11363464594523139899412) (lf 11363464594523139899412))) (node (node (lf 7674638256168252850316) (lf 1459212463857246212) (lf 141304224686305) (lf 7674638256168252850316)) (node (lf 29140078370853) (lf 12396716473473078771788) (lf 3522881) (lf 29140078370853)) (node (lf 4228259887) (lf 123709890928845) (lf 3187075) (lf 4228259887)) (node (lf 4228358203) (lf 68726792429613) (lf 4228358203) (lf 4228358203))))) (node (node (node (node (lf 155653) (lf 1548349) (lf 139104396091565) (lf 155653)) (node (lf 10403094675) (lf 15369543813) (lf 3162371) (lf 10403094675)) (node (lf 29140078338053) (lf 14027448465) (lf 3162443) (lf 29140078338053)) (node (lf 7449600047) (lf 1826911) (lf 3441021) (lf 7449600047))) (node (node (lf 13221601413) (lf 106115557187765) (lf 62129722499121) (lf 13221601413)) (node (lf 116558232961156) (lf 1044953874094915720) (lf 3375385) (lf 116558232961156)) (node (lf 1324083581899038726) (lf 121510599237781) (lf 3408215) (lf 1324083581899038726)) (node (lf 35737416572945) (lf 122610177917086) (lf 1572928) (lf 35737416572945))) (node (node (lf 1140924423) (lf 12953575611) (lf 811059) (lf 1140924423)) (node (lf 3959676955) (lf 7315628109) (lf 3227943) (lf 3959676955)) (node (lf 8560118005452542083208) (lf 8255152219) (lf 3391845) (lf 8560118005452542083208)) (node (lf 132504104607913) (lf 1876069) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 112161729912964) (lf 106115557105825) (lf 141304224653501) (lf 112161729912964)) (node (lf 10551960982613777367054) (lf 7449731087) (lf 3506485) (lf 10551960982613777367054)) (node (lf 7315234829) (lf 68725987057741) (lf 3408241) (lf 7315234829)) (node (lf 103366442524836) (lf 16175145189) (lf 103366442524836) (lf 103366442524836)))) (node (node (node (lf 1204359) (lf 68723570860085) (lf 1135037413527748780) (lf 1204359)) (node (lf 3556941843) (lf 647239) (lf 3260675) (lf 3556941843)) (node (lf 10773348927599370608644) (lf 132506252353741) (lf 3293515) (lf 10773348927599370608644)) (node (lf 16040583343) (lf 794719) (lf 3359103) (lf 16040583343))) (node (node (lf 1105927) (lf 139101174472885) (lf 1657386792661942320) (lf 1105927)) (node (lf 188423) (lf 745549) (lf 3490073) (lf 188423)) (node (lf 11745419399) (lf 120960776315028) (lf 3539287) (lf 11745419399)) (node (lf 106114751783081) (lf 193520556818524) (lf 1966192) (lf 106114751783081))) (node (node (lf 2751602697) (lf 106115691307167) (lf 8389615707) (lf 2751602697)) (node (lf 6241624091) (lf 14832738501) (lf 3506473) (lf 6241624091)) (node (lf 163831125229612) (lf 8255135771) (lf 3539301) (lf 163831125229612)) (node (lf 1378133375302656018) (lf 1603336999258325028) (lf 1378133375302656018) (lf 1378133375302656018))) (node (node (lf 96217938927759) (lf 9445602264933595545760) (lf 140754468700348) (lf 96217938927759)) (node (lf 106113677910161) (lf 8781650092566125265038) (lf 3309887) (lf 106113677910161)) (node (lf 15906250925) (lf 6241820749) (lf 3506545) (lf 15906250925)) (node (lf 846777897163456660) (lf 1941613) (lf 846777897163456660) (lf 846777897163456660)))) (node (node (node (lf 2483101701) (lf 68723839311925) (lf 7584210991) (lf 2483101701)) (node (lf 3556941829) (lf 14027382921) (lf 3416479) (lf 3556941829)) (node (lf 125906229502117) (lf 696403) (lf 3293521) (lf 125906229502117)) (node (lf 26941189333009) (lf 778331) (lf 3473791) (lf 26941189333009))) (node (node (lf 4765048839) (lf 1135012671898730668) (lf 9445818464107210014928) (lf 4765048839)) (node (lf 153933104447496) (lf 1794255) (lf 3326235) (lf 153933104447496)) (node (lf 26940786647049) (lf 188022797254726) (lf 3375457) (lf 26940786647049)) (node (lf 132504104607919) (lf 123710025212121) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 11342520453) (lf 35738356260913) (lf 2072701) (lf 11342520453)) (node (lf 6241624077) (lf 14832738445) (lf 3309867) (lf 6241624077)) (node (lf 12483674284) (lf 68725987057755) (lf 3457383) (lf 12483674284)) (node (lf 1387141674136125476) (lf 127558718357668) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 10035389090457605734408) (lf 1613893) (lf 210014909087806) (lf 10035389090457605734408)) (node (lf 105563922088080) (lf 53331750395921) (lf 3440961) (lf 105563922088080)) (node (lf 15906349229) (lf 123709890978005) (lf 3424627) (lf 15906349229)) (node (lf 12953526441) (lf 68727060930637) (lf 12953526441) (lf 12953526441)))) (node (node (node (lf 9463472261) (lf 4094074925) (lf 132507191861423) (lf 9463472261)) (node (lf 5704687637) (lf 14564335753) (lf 3244301) (lf 5704687637)) (node (lf 1026919682631049348) (lf 1531274456545771588) (lf 3473749) (lf 1026919682631049348)) (node (lf 35737416605737) (lf 778271) (lf 1294366) (lf 35737416605737))) (node (node (lf 10134610055) (lf 4362592287) (lf 1007715) (lf 10134610055)) (node (lf 18790662152) (lf 6241787981) (lf 3359007) (lf 18790662152)) (node (lf 1333091880732491784) (lf 15101272277) (lf 3490145) (lf 1333091880732491784)) (node (lf 106114751766673) (lf 9445746397716005126304) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 1140957189) (lf 1441187619047702576) (lf 1711436586065559612) (lf 1140957189)) (node (lf 1279072875734794252) (lf 7449747535) (lf 3375413) (lf 1279072875734794252)) (node (lf 7315267629) (lf 8389369947) (lf 3309933) (lf 7315267629)) (node (lf 1387141674136010772) (lf 196819964149830) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 7674638256168252850312) (lf 1459221259950268420) (lf 141304224686273) (lf 7674638256168252850312)) (node (lf 55528357437477) (lf 12396644407632502292496) (lf 3547567) (lf 55528357437477)) (node (lf 7449485359) (lf 139103322218709) (lf 3219847) (lf 7449485359)) (node (lf 8254873627) (lf 13429734148748914294828) (lf 8254873627) (lf 8254873627))))) (node (node (node (node (lf 141838207991812) (lf 35738222026805) (lf 139104127590573) (lf 141838207991812)) (node (lf 84672462880915) (lf 125908377247941) (lf 3187075) (lf 84672462880915)) (node (lf 55528894341157) (lf 132506252353743) (lf 3195211) (lf 55528894341157)) (node (lf 11879702695) (lf 6510338139) (lf 3473789) (lf 11879702695))) (node (node (lf 11074183301) (lf 139101174472891) (lf 1657386792662171728) (lf 11074183301)) (node (lf 1237015) (lf 1044953874766020744) (lf 3408153) (lf 1237015)) (node (lf 11745435815) (lf 119311307415701) (lf 3424599) (lf 11745435815)) (node (lf 62126769446953) (lf 1843297) (lf 1736788) (lf 62126769446953))) (node (node (lf 2751537159) (lf 106115691405471) (lf 679987) (lf 2751537159)) (node (lf 6107160603) (lf 7315496973) (lf 3375401) (lf 6107160603)) (node (lf 8560118009301034123400) (lf 6241869851) (lf 3424613) (lf 8560118009301034123400)) (node (lf 132504104607889) (lf 55531981545509) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 25840603766799) (lf 106115288670369) (lf 139104127525053) (lf 25840603766799)) (node (lf 8191075032088930599054) (lf 14027448519) (lf 3522869) (lf 8191075032088930599054)) (node (lf 90673421238059478307602444) (lf 6510321741) (lf 3441009) (lf 90673421238059478307602444)) (node (lf 103366442524820) (lf 15638241449) (lf 103366442524820) (lf 103366442524820)))) (node (node (node (lf 9798992004) (lf 8389107771) (lf 1957999) (lf 9798992004)) (node (lf 172037) (lf 581639) (lf 3293443) (lf 172037)) (node (lf 99517413531813) (lf 16175079633) (lf 3342667) (lf 99517413531813)) (node (lf 8781505959783715618958) (lf 6510338079) (lf 3383707) (lf 8781505959783715618958))) (node (node (lf 1006706695) (lf 139101174472877) (lf 1657386792527724592) (lf 1006706695)) (node (lf 10671546515) (lf 181425459019852) (lf 3522841) (lf 10671546515)) (node (lf 1384489) (lf 118761551593620) (lf 3391835) (lf 1384489)) (node (lf 97318524493969) (lf 1585320401457348688) (lf 2064508) (lf 97318524493969))) (node (node (lf 9731907719) (lf 12819325087) (lf 8389615675) (lf 9731907719)) (node (lf 4093812749) (lf 15906480325) (lf 3522857) (lf 4093812749)) (node (lf 1433773) (lf 104576584825608357357961242) (lf 3359079) (lf 1433773)) (node (lf 1482805) (lf 130307766132901) (lf 1482805) (lf 1482805))) (node (node (lf 113810124972175) (lf 9445602264933595480224) (lf 139104060407996) (lf 113810124972175)) (node (lf 123705863954577) (lf 1712209) (lf 3350935) (lf 123705863954577)) (node (lf 12684992677) (lf 8389369941) (lf 3539313) (lf 12684992677)) (node (lf 104465954029718) (lf 68727060930661) (lf 104465954029718) (lf 104465954029718)))) (node (node (node (lf 4630585349) (lf 4362575917) (lf 7584211023) (lf 4630585349)) (node (lf 5704425477) (lf 15638143175) (lf 3514795) (lf 5704425477)) (node (lf 125906229436549) (lf 745555) (lf 3375445) (lf 125906229436549)) (node (lf 62125695688745) (lf 6376087583) (lf 3506559) (lf 62125695688745))) (node (node (lf 10134560903) (lf 1564735) (lf 8892402629997261095088) (lf 10134560903)) (node (lf 153933104447496) (lf 14631420108) (lf 3440925) (lf 153933104447496)) (node (lf 1333091880732508196) (lf 188022797254678) (lf 3408225) (lf 1333091880732508196)) (node (lf 132503030849681) (lf 141302345375905) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 11342585993) (lf 1441187619047702576) (lf 68727732019293) (lf 11342585993)) (node (lf 1279055281267048460) (lf 8707854109071898083468) (lf 3326251) (lf 1279055281267048460)) (node (lf 1417261) (lf 6510321755) (lf 3506535) (lf 1417261)) (node (lf 1387141674136125460) (lf 129757741613220) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 7674566190327676371080) (lf 55531042086981) (lf 210014908956734) (lf 7674566190327676371080)) (node (lf 123156108132496) (lf 62127843418129) (lf 3473729) (lf 123156108132496)) (node (lf 1433647) (lf 139103322218715) (lf 3252619) (lf 1433647)) (node (lf 106115288703145) (lf 68727060930605) (lf 106115288703145) (lf 106115288703145)))) (node (node (node (lf 10000343173) (lf 68723570810925) (lf 16040706222) (lf 10000343173)) (node (lf 117110136283283) (lf 1044953874766020804) (lf 3457297) (lf 117110136283283)) (node (lf 1368103) (lf 1531274456545771540) (lf 3490133) (lf 1368103)) (node (lf 26941055115281) (lf 6375989279) (lf 1376296) (lf 26941055115281))) (node (node (lf 13355901063) (lf 4228341791) (lf 1007699) (lf 13355901063)) (node (lf 18790645768) (lf 7315529805) (lf 3522847) (lf 18790645768)) (node (lf 97318121808009) (lf 15034163412) (lf 3514795) (lf 97318121808009)) (node (lf 132504104607917) (lf 9445746397715736690848) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 3020038157) (lf 175926223028272) (lf 14020088513050138345532) (lf 3020038157)) (node (lf 1302559) (lf 6375989319) (lf 3391797) (lf 1302559)) (node (lf 4094009381) (lf 53332555767885) (lf 3342701) (lf 4094009381)) (node (lf 103916265447573) (lf 196819964149798) (lf 103916265447573) (lf 103916265447573))) (node (node (lf 1204243) (lf 14295867589) (lf 141304224555201) (lf 1204243)) (node (lf 29139809902597) (lf 12396716465226540220432) (lf 3178821) (lf 29139809902597)) (node (lf 4228243495) (lf 139103322218701) (lf 3375485) (lf 4228243495)) (node (lf 12819341499) (lf 13429788193594314162220) (lf 12819341499) (lf 12819341499))))) (node (node (node (node (lf 1106053) (lf 4362575931) (lf 1080994217999302828) (lf 1106053)) (node (lf 1220629) (lf 1026937276964839556) (lf 3227907) (lf 1220629)) (node (lf 55528894275589) (lf 15101206733) (lf 3244363) (lf 55528894275589)) (node (lf 12819243183) (lf 6510338139) (lf 3506557) (lf 12819243183))) (node (node (lf 13221666949) (lf 139100906021045) (lf 1657386792662171696) (lf 13221666949)) (node (lf 188435) (lf 1044953874766004360) (lf 3424537) (lf 188435)) (node (lf 96218610196615) (lf 121510330671253) (lf 3473751) (lf 96218610196615)) (node (lf 62125695639569) (lf 53332690051153) (lf 1835104) (lf 62125695639569))) (node (node (lf 1140924421) (lf 12953575599) (lf 1666398938913718322) (lf 1140924421)) (node (lf 10404369013426501148690) (lf 14832771277) (lf 3408169) (lf 10404369013426501148690)) (node (lf 8560118009301034107016) (lf 6376087635) (lf 3457381) (lf 8560118009301034107016)) (node (lf 3959857203) (lf 1603340847750594628) (lf 3959857203) (lf 3959857203))) (node (node (lf 43432789811215) (lf 7121298999747529801888) (lf 140754468831452) (lf 43432789811215)) (node (lf 8191210140627843104918) (lf 14966972615) (lf 3211583) (lf 8191210140627843104918)) (node (lf 11879686309) (lf 8389402717) (lf 3457393) (lf 11879686309)) (node (lf 101167217803412) (lf 16175145129) (lf 101167217803412) (lf 101167217803412)))) (node (node (node (lf 872488965) (lf 35738221977645) (lf 925807) (lf 872488965)) (node (lf 434197) (lf 13893165191) (lf 3326211) (lf 434197)) (node (lf 99517145063557) (lf 15101206673) (lf 3178833) (lf 99517145063557)) (node (lf 1450033) (lf 6510338127) (lf 3408255) (lf 1450033))) (node (node (lf 2617319431) (lf 139100905971885) (lf 132507192074417) (lf 2617319431)) (node (lf 10671546503) (lf 1695949) (lf 3244315) (lf 10671546503)) (node (lf 26940786663461) (lf 120960574849172) (lf 3277149) (lf 26940786663461)) (node (lf 132503030849705) (lf 193520556818512) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 11342520455) (lf 12819226783) (lf 1007707) (lf 11342520455)) (node (lf 6241296397) (lf 13758931085) (lf 3195179) (lf 6241296397)) (node (lf 1532077) (lf 122060556427418) (lf 3408231) (lf 1532077)) (node (lf 33538661834789) (lf 129757943210180) (lf 33538661834789) (lf 33538661834789))) (node (node (lf 26939175837705) (lf 9445602264933327044768) (lf 1153060608667254972) (lf 26939175837705)) (node (lf 123708011454623) (lf 62128917192783) (lf 3375425) (lf 123708011454623)) (node (lf 15906218149) (lf 8389369933) (lf 3359091) (lf 15906218149)) (node (lf 12953526453) (lf 62129722662989) (lf 12953526453) (lf 12953526453)))) (node (node (node (lf 4630683653) (lf 68723839311917) (lf 7584210991) (lf 4630683653)) (node (lf 5704687637) (lf 15638143173) (lf 3547567) (lf 5704687637)) (node (lf 810742502202318980) (lf 679955) (lf 3391829) (lf 810742502202318980)) (node (lf 35737416622097) (lf 6376087583) (lf 3539327) (lf 35737416622097))) (node (node (lf 11208302727) (lf 4362592315) (lf 9445818464106941382832) (lf 11208302727)) (node (lf 18790662164) (lf 1679437) (lf 3490077) (lf 18790662164)) (node (lf 1333088032240467976) (lf 188021991850006) (lf 3440993) (lf 1333088032240467976)) (node (lf 106114751766697) (lf 9445746397716005191888) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 756683911430455428) (lf 1441187619047702576) (lf 1711436586065690716) (lf 756683911430455428)) (node (lf 1279072873453092876) (lf 1695823) (lf 3391789) (lf 1279072873453092876)) (node (lf 3288703013) (lf 68725718605909) (lf 3539303) (lf 3288703013)) (node (lf 1387137825643986964) (lf 1062977070777794724) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 7674638247921714299016) (lf 55531042021381) (lf 210014103650366) (lf 7674638247921714299016)) (node (lf 1351717) (lf 62128917192721) (lf 3506497) (lf 1351717)) (node (lf 3288719399) (lf 139103053766869) (lf 3449251) (lf 3288719399)) (node (lf 105565532881064) (lf 68726792429645) (lf 105565532881064) (lf 105565532881064)))) (node (node (node (lf 11074084997) (lf 8389107765) (lf 1974385) (lf 11074084997)) (node (lf 117110136283269) (lf 972891882010476680) (lf 3522833) (lf 117110136283269)) (node (lf 3154452519) (lf 1531270608053633044) (lf 3539285) (lf 3154452519)) (node (lf 35737416605713) (lf 123710025195679) (lf 1474612) (lf 35737416605713))) (node (node (lf 13356032135) (lf 4228243487) (lf 1007667) (lf 13356032135)) (node (lf 1269787) (lf 6241755205) (lf 3309861) (lf 1269787)) (node (lf 6789194545579406164104) (lf 6376104027) (lf 3539297) (lf 6789194545579406164104)) (node (lf 132503030833297) (lf 9445746396616225063072) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 5167521805) (lf 175926223011888) (lf 14020088513050138345532) (lf 5167521805)) (node (lf 10551960965571011592206) (lf 7449731143) (lf 3424565) (lf 10551960965571011592206)) (node (lf 3020201997) (lf 68725987057749) (lf 3285391) (lf 3020201997)) (node (lf 101716973625493) (lf 196819158614054) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 82814444134824463330082835) (lf 15369674949) (lf 141303419248833) (lf 82814444134824463330082835)) (node (lf 55528894308389) (lf 15101206735) (lf 3227973) (lf 55528894308389)) (node (lf 3154436111) (lf 139103053717709) (lf 3391869) (lf 3154436111)) (node (lf 12685107355) (lf 139104396091621) (lf 12685107355) (lf 12685107355))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16be14583890665 0x14de25385770a6d 0xcd22d8c44908e9 0x16042a145b38626) (w 0xce22dac5630a87 0x16de25184990a42 0x16ee1c685b98176 0x14822dec09703a9)) (q (w 0x16042bf45bf8b1a 0x115c2e1c5350b83 0xfdc1b185c58756 0x172620784728b8f) (w 0xcd42e5c5bf0945 0x173e22283348b9b 0x162a2e8c3130639 0x17562be85d38b1a))) (q (q (w 0x11241cd845b08ea 0x27c140832c8baf 0x176e2e085628bb3 0x54a2eec42508ae) (w 0xf6a125c2450496 0x163428a45df8782 0x3bc2d145e18a42 0x13c22f1c5a70b36)) (q (w 0x163429945e58b02 0xebc2f4c58b0bcf 0x12642b784468bd7 0x12642c584748adf) (w 0x15dc26f45ed89de 0x154c2b4852689bf 0x17c62c085168bdf 0xf941e745f38a6a)))) (q (q (q (w 0x179e2f385208beb 0x13dc2fbc53d0a75 0x17ee2f284dc8bf3 0x31a2fec5f70759) (w 0x11c20fdc34b03f6 0x15dc28c434b8892 0x36c19084b50a33 0x125427181d68643)) (q (w 0x10f423844b58a3a 0x18062f584748bff 0x13ba301c27d0651 0x13bc12e46058b1a) (w 0x11cc303c58b0932 0x182e2c6857c8c13 0xd161a483450759 0x54a1a4c38b0759))) (q (q (w 0x10fc23841b7836e 0x15862c68560875b 0x158a25bc495096d 0x14c4285460d8b02) (w 0x183e0a582ad09a6 0x11aa308c09d03c9 0x124426a46138456 0x4a40f644d58296)) (q (w 0x110c1e546158492 0x186614483328c2f 0xeba30dc38b075d 0x11da30ec4950a76) (w 0x160426e461f881e 0x147429e84e28c43 0x151c2b4851a8c47 0x189e1e5831f0c4b))))) (q (q (q (q (w 0x162a314c12503d9 0x181c23b46058c0a 0x18ae2fd825e8c0f 0x11241f6840f0bb9) (w 0x147629e851c8bbb 0x1532316c3eb08dd 0x113c23a462f8b1a 0x18ce21f84748c63)) (q (w 0x52a31ac445063d 0x15842c544d389a6 0x100c0dc84388ac3 0x18de1b380da8b17) (w 0x160a26fc4df0b05 0x137c22d46398aee 0x18ac0ed44df83b6 0x116a315c0ff034a))) (q (q (w 0x17942bf463b8892 0x131a31ec2590bcb 0x9fc1e9463f8b02 0x190e1c583328c83) (w 0x1644292c5770a49 0x15d424346458666 0x192600284d10c8f 0x10240b5816f028d)) (q (w 0x89c11781528813 0x1432385068c97 0x15fc22d4647855a 0x170c22d464d8926) (w 0x193e2ba85068b87 0x11d2328c0ff0795 0xe4430046538bd2 0x124424743918476)))) (q (q (q (w 0x124629e8528891f 0x4d2294c38b0755 0x14cc1d5460181fe 0x126629084990cab) (w 0xc72290c44908ad 0x19661b086578136 0x96232dc5f30755 0xeaa2fdc1d50bf6)) (q (w 0x179422c45c38b86 0x197e109825f0cbb 0xeaa2ddc0a90b75 0x125c256466186ce) (w 0x6941f6865e895b 0x199617b83ae8cc7 0x12333c5190b05 0x116a243c489090e))) (q (q (w 0x18fc28b4489843e 0x19a602580ba8c7f 0x1332335c3eb0869 0x8d423944cd892e) (w 0x10860c7842104ce 0x52a24bc49709c9 0x13440a544e58c92 0x115c333831c89a3)) (q (w 0x19b621e84568c93 0x54a283c5070559 0x15a42b3466f8446 0x10b4338c5390acf) (w 0x160425246738762 0x5b40f2467589ba 0x19e604b81d68cef 0x19ee05e85370761)))))) (q (q (q (q (q (w 0xeaa315c2110c55 0x17c4252467d86c2 0x121424180048cff 0x12162b484c88907) (w 0x19fc05b44c98952 0x3ac133467f863a 0x129e2bb84a68d03 0x1a1605b868389e6)) (q (w 0x13dc24a853b0a51 0x24c05e449584be 0x75421f845a8a77 0x124c26e857f0d0f) (w 0xce42f383ae8927 0x1176224845c89bb 0x179e2c384e30d0d 0x170a262c58d0989))) (q (q (w 0x1124343c367043e 0x1a2e1f684568d13 0x1a361fa821d08b1 0x8ca337c2290cdd) (w 0x1584213416d82da 0x133409a456188e2 0x1a16342825e8d1f 0x11d2348c21904bd)) (q (w 0xf22349c39b0476 0x116a34ac1d70886 0xdb42e886978cce 0x2f234cc21f0136) (w 0x11041ed469b8992 0x174234fc3370d3b 0x11a2350c09106da 0x172c05a416b82d6)))) (q (q (q (w 0x1a5e34b831c8d47 0x1a9e22486a586da 0x11c2354c06b00f5 0xdb418e46ab881e) (w 0x1abe2bb85908d5b 0x2c600480070161 0x1a9a31cc6390a89 0x178418e46b18122)) (q (w 0x12b405a45e18b66 0x1164305854c8d67 0x182e1e083ed07ba 0x1ad61f085ef066d) (w 0x53e0a7811903c5 0x78c04080250019 0x15dc2b246b783ca 0x15961ee8551084e))) (q (q (w 0x182e224840f0c15 0xf6a35cc5b5084d 0x103c21346bb881e 0x1afe21d83da8d7b) (w 0x1b061be8307077d 0x151222fc66708bd 0x18941e345458aee 0x199e35785508c4b)) (q (w 0x9ac13881bd0495 0x154e2b485528d5f 0x1162262c4c50a99 0x15a42a3454d87da) (w 0x7940fe816c8a8f 0x6f40a9416d83ce 0x9ac1388243048e 0x1b0e121815283fb))))) (q (q (q (q (w 0x12362c3ff08d1 0x6cc337448f891e 0x9bc123866e8d8f 0x8ec2eb46c984e2) (w 0x1b2e08a81e68baf 0x145a366c3c107b9 0x79a28bc4270c1a 0x8d40f646778cee)) (q (w 0x183421346cf823a 0xdb42eb457f8afe 0x13ec27c45d78432 0x18362cb825b09f3) (w 0xbaa368c18503d9 0xc4c35342eb80da 0x92c13746a78122 0x1c051424b81de))) (q (q (w 0x1b5633384768da7 0xcaa2a8c5770aa1 0x8940a946d786f6 0x26c356422d845a) (w 0x91c368826e8db3 0x178618985e08da3 0x12f234cc4490d31 0x112434944bd89f6)) (q (w 0xab432784fe8db7 0x1b1c0fe464f84f6 0x6f413846c98d92 0x2bc30a46dd8452) (w 0x5ae117816a8c2b 0x12246c48d0009 0x128403f40058916 0x52e267814a80ff)))) (q (q (q (w 0x72a0b2c4d702c9 0x140c15641cb89b2 0x128628282ac8917 0xab2267c5090559) (w 0x143415644d78a16 0xd36296834c855b 0x111a26cc571088d 0x163425d44478ae6)) (q (w 0x5962c081648977 0x13621a6c5810699 0x15a424e44d98b02 0x111e2bb8446893b) (w 0x12e2255c53d0955 0x13ec24f44b989f6 0x1fe27d807e893f 0x52a245c5790915))) (q (q (w 0x15ec250414b8af6 0x130e2ba84c28943 0x72a27dc57509fd 0x157c00241cb8aea) (w 0x133e2af84ce800b 0x123227fc5310a25 0x14c426b448d8a62 0x130627684c089af)) (q (w 0x1852259c4ed0965 0x3fc34a44ed83e6 0x3fc30b81d28a07 0x7240e384e48a0b) (w 0x76c0ea80fd0a13 0xf8c13f82a68a17 0x150c282450d861a 0x150c1e445058c42))))))) (q (q (q (q (q (q (w 0x198c12f843b09e2 0x11aa289c0ff07da 0x183a0b9c40702e6 0xf241e5815b0582) (w 0x14c608781e68a5b 0xc820b9c17308cd 0xf2202dc27700b6 0x1b0a29ec4e10a8e)) (q (w 0x9c413581b10376 0x15a6123826e8abf 0x157e2af822d0362 0x144e0d282130a25) (w 0x53c2b8c02503c5 0x15ce27e8278829f 0x18842f8863503a9 0x47c09084e48aeb))) (q (q (w 0x53e0a781e48aef 0x6ee0dd81b102a5 0xab22bcc3870c61 0x10922bdc2ef05e2) (w 0x23405e458187de 0x18560d2825e8b1b 0x3230bc4ad0ad9 0x1662318c051009a)) (q (w 0x17a41d541bb8376 0xe1e1c383aa8c6b 0x78a331c3510c59 0xfc4213469583de) (w 0xe1e1aa83868dbf 0xb3c03146e18af6 0x1b8e147829e859f 0x1232372c37f0c05)))) (q (q (q (w 0xf0435d46e78112 0x1ba622882408d77 0x99e12481ef04cd 0x2f2375c23d08e9) (w 0xfb41e341338266 0x1bbe224854c8ddb 0x1482378c4230761 0x5ec239452187da)) (q (w 0x5ec23b46f382f2 0x21c05e46f582f2 0xbf4245850e8def 0x1be60ad83fc8a1f) (w 0x9e613c848f0a01 0x7bc0f24017802e 0x5ec0bb86cc8a03 0x12404a80bc82f7))) (q (q (w 0xb8617083da812b 0x1be237dc22b0a01 0xf041e346fd857a 0x7bc11581e28dff) (w 0x1be426a855c8e03 0x8dc22884748e07 0x1c1e16183c68e0b 0xe3c1d782db08e1)) (q (w 0x404024813a871f 0x1c2e25580b68e13 0x1c3605e84c90275 0x134a387c45108e5) (w 0x9a2388c1910336 0x18ea389c1ef0492 0x8642e147158406 0x17b62f682588e2f))))) (q (q (q (q (w 0x183a38cc451040e 0x13cc12c47058e0a 0x1a0c05e471b894e 0x115c31c83c68d07) (w 0x9b215cc3f70572 0xad2136c1c501d6 0xe0222bc3010612 0x18f431d42b38566)) (q (w 0x16c631a85b08c73 0x11a231ac68304b9 0x18f60a9864b0806 0x96238ec4490b85) (w 0x15bc28a465d8cba 0x1c862fc83aa8e3f 0x54a264c4c90175 0xeba391c1bd0366))) (q (q (w 0x97a392c0bd0a6e 0x8414e47278bca 0x2741964021854a 0x17ce2f9831c8e53) (w 0x15c40f2472b8756 0x1b3409784268ae3 0x11c2396c5670792 0x103c2f4c3ab0bd2)) (q (w 0x1e2398c4490e5f 0xad2399c1b500d6 0x5ec12e473580da 0x152428e831a82f7) (w 0x1ec00d80788a93 0x1ce610984588e6f 0x171239dc38d0b85 0x6c031473d86ce)))) (q (q (q (w 0xef200dc07900f6 0x158239fc3a105fe 0xa422b0c40f0892 0xffc23342e785ce) (w 0x8b439185688e83 0xcd20fec1fd044a 0x1d1629987438b7e 0xeaa3a3c43d0669)) (q (w 0x11ec0fe47458e8a 0x170c21e874483fb 0x120c27e827a8e93 0x1d1421e873a8907) (w 0x14cc21e874289fb 0x7b21c8c3af0722 0x194c1d5473b823a 0x1d0e20a84708ca7))) (q (q (w 0x17be19c85ef07b5 0x36a376c3c10dd9 0x2fc06c474b8406 0xcec13f83288e9b) (w 0x16fc317869e8e9f 0x1d4618684388d3f 0xf222afc0f10abd 0xc543a247538782)) (q (w 0x1d5e1a983850eab 0xd1e19f83470639 0xcaa385c70b09c5 0x2da3acc329004e) (w 0xe2c33e475b811e 0x1d7631181d48cfb 0x152a3afc27f0659 0x125c2a5468f8d1e)))))) (q (q (q (q (q (w 0x15bc26d81d48ec3 0x101e16684068ec7 0xf1e1e385b50849 0x2e003800b0141) (w 0xc7a2dac47d0c25 0x864358475d8eba 0x1d9e0d2842a8ecb 0xeaa3b4c5eb08ed)) (q (w 0xc34153476b871a 0x118610884608edb 0x7923b7c37b0651 0x4440f3477183e2) (w 0xc941e9477383e2 0x8416682868eeb 0x4440f14021853a 0x6de0d581b6859b))) (q (q (w 0xa9c17480390521 0xc9c1434777853a 0x196c32c4027804e 0xcfc156428786c2) (w 0xa408b465b8586 0xbae18182ea8053 0x4fa042c09d0109 0x7523bcc025003a)) (q (w 0xde430145098a12 0x1dee1a885e08c07 0x111e223859108e9 0x2da38bc3670e2d) (w 0x12ac05e471b8e36 0x12c0d186348efb 0x1dfe04f85308c6b 0x1e06087801d0285)))) (q (q (q (w 0x2f22ffc5ff0669 0x20c10047838096 0x1b5636a83dc8f0b 0x1e1e224838b0d55) (w 0x88e0fa82230599 0x18b23c4c27f065d 0x8ec12c462d8406 0xc3419d83be8f17)) (q (w 0xb6421e86428f1b 0x188c18e438f871e 0x1e3e10881da8c87 0xc2e200830b0871) (w 0x9a3c8c6670d55 0x108c37e40278596 0x143619d850c8597 0x1b5a298c1f10a61))) (q (q (w 0x7bc36446fd8676 0xae615d82b88d93 0x16a2afc47d0abd 0xabc159405b8132) (w 0xace1c583908133 0xe462ce80550b31 0x1e4e2ce804f0019 0x19423cac10d0e01)) (q (w 0x23437346518782 0x1e5e08381d68dcf 0x1e660908045026d 0x6fe20181bf0871) (w 0x80c18e862303b5 0x188e233846906a2 0xefa27fc4ff0ab5 0xc341dd455b861e))))) (q (q (q (q (w 0x2dc2e585b28f37 0x10fc22286968b97 0x100c117846e888b 0xc3419d83b68807) (w 0xbe01781228d2f 0x191a3cec0a70669 0xccc053879f8516 0x60421547a18b66)) (q (w 0x10f43a1418182ee 0x1e8e2a185028e87 0x183a2f5c5eb0d55 0xf2c1e482c107e2) (w 0x113c1c984708f4b 0x39607680e48f4f 0x1ea6054839b0bfd 0x1eae1c983990c1d))) (q (q (w 0x119a3d6c1c70b79 0xeaa202c173080a 0x14ba233c3af0576 0x67c307452f899e) (w 0xb041fe419f8a1e 0x3fc1e086510792 0x5bc0b384348583 0xf0420786d48f5f)) (q (w 0x42424684be8dab 0x134426181228f63 0x1ed61cc84768f67 0x1ede20083090865) (w 0x5023dcc0ff03ad 0x172a00fc145003e 0x54411847bb8152 0x7c40f14151829a)))) (q (q (q (w 0xe241c285068f7b 0x16f610885bc8f7f 0x17223bfc1f10efd 0xfd430745c98892) (w 0x15ae2fe856a8f83 0xf3a2fec68f0791 0x1362014c3d10052 0xd44294468f862e)) (q (w 0x5740b083c88a53 0x1f160c1860e8f87 0x1ab41b684450e3d 0x7242bb44458432) (w 0x2a42dc471f838e 0x1f1e2bb81348b73 0x131630084c50d99 0x180634f84a3016d))) (q (q (w 0x15443a9812f07b9 0x1514396412f8a86 0x15f42c185850c5e 0x1c8412f45858782) (w 0xfc41f7860e8e43 0x191632286aa8e5b 0x17223e4c0ff03a5 0x1040a2460d8c1a)) (q (w 0x1f360e381d28f97 0xab23e7c0490a75 0x1d0c19947d18732 0x139c12042d985b2) (w 0xebc1a9857a89cf 0x2ac24747438756 0x82c22c47d3814e 0x1f5e30787d5889a)))))))) (q (q (q (q (q (q (q (w 0x9ba3ecc4490d55 0xc3c1dd47db83e6 0x8e411b84d28fbb 0x1f6e12487da8fbf) (w 0x142e0ed80f90a15 0x103c355843b07b9 0x1b8637083ae8fc3 0x1f8e0be818307b9)) (q (w 0xcda3f2c48d0fbd 0x1f9e3e9848f051a 0x1c1e13a87070635 0x141c3d0828b05c1) (w 0x18bc2df8313090e 0xa84186833c85c3 0xfe422c47e98546 0x1c0401280a28fd7))) (q (q (w 0xcc09b47ed8df6 0x4de0558045066e 0x1fbe05580a70905 0x2f43f8c0150905) (w 0x193a3f9c0a70156 0xcdc05c82dd002a 0x1fd600a80bc85bb 0xafc2d9834705b9)) (q (w 0xb76189831d063e 0xd1e107810503b5 0x11aa3fbc3590639 0xc4c32c47f988fa) (w 0x1fae10b87ea8ff7 0xd0c3d383d90add 0xf8c21c43438ba6 0x47c30743d987fe)))) (q (q (q (w 0x1b3c30f47fd8516 0x83c0ed46cf8fc2 0x114437547ff81f2 0xb7c22782ac8dd7) (w 0x4ea400c47708ea 0x5841fe42cb8596 0xff607f850303b6 0x1f32401c24904d5)) (q (w 0xafc24147cd8416 0x15ba402c31d063e 0x2bc0f6456f839e 0x202608f8134900f) (w 0x92a03fc0c100fd 0x202e23f81c30dba 0x6da406c225036d 0x90e138826b0486))) (q (q (w 0x89411681b70ad1 0xc419b42718486 0xcde21f81d28063 0x15a6102820f09a5) (w 0x1d4219bc33708b5 0x6e40a9480f87ce 0x6840844811835e 0x204e054875a8213)) (q (w 0x54a40ac1110f79 0x1f6a126c24f049a 0x112c1a647db901a 0xc341f38436869b) (w 0x205e00c8804901b 0x9a203fc1c900fd 0x66412b4819845a 0x6410787b09037))))) (q (q (q (q (w 0x207e13b8646903b 0x2032410c4130855 0x1dde0e183e70eee 0x90a406c129100d) (w 0x90e23e80ef0fb6 0x18a23edc20102a5 0x8bc411c64b049a 0x4940d787ca904b)) (q (w 0x6dc0a347cb816a 0x6de088822307ca 0x1c1a111c2470d85 0x1b0e2a185f10782) (w 0x1c1e23c83050775 0x109a12bc6f304ad 0x46c0a046f3882e 0xf14241411b803e))) (q (q (w 0xc7c0eb82bf0032 0xdb410f845e878b 0x2b4006445f8db2 0x19c421540ad815e) (w 0x3dc2a187528db3 0x19f41b085f2904f 0x112422245f38626 0x79433b8822888b)) (q (w 0x2b41e084450b5a 0x111629887730b52 0x11dc171843b0a59 0x96c07186930dd6) (w 0x13e425e85430b2a 0x124410180f702ea 0x192c1ac852b0a46 0x17842d981e503ce)))) (q (q (q (w 0x8ec2eb80a90b5a 0x16a4222859b0736 0x1a9221dc3130ee6 0x2d2222c4490432) (w 0x18bc25383dd005e 0x1aca298c4ef09e6 0x109c2b2856d005e 0x14c412d87df07e2)) (q (w 0x135c261840f0782 0x17c190402f8a0e 0xba12dc36b04ea 0xba190c3930732) (w 0x17842f783590516 0x16a41e0825b0642 0x16ac2cc840f07ca 0x1de40c78811035a))) (q (q (w 0x89c0ba81250f02 0x2b42b882030c96 0x11142d6812d014a 0x18a43ed402f8626) (w 0x28c0868083049a 0xbc41285710f7a 0xc4c22285ad0632 0xb8c0168646805f)) (q (w 0xc7c23b80150182 0x165405a80e101c6 0x124425684bd0be2 0xdac1ac852b0a46) (w 0x8ec05485e10b66 0x10ec017859b0736 0x1b4a016c0910626 0x1c543b8402f8102)))))) (q (q (q (q (q (w 0xdb4356851d0b0e 0x16a2060c6fb0b5a 0x202c40a85ab0d16 0x161c2d385e30e2a) (w 0x1ab42f0851d0716 0x3742d6844906da 0xbc00680b10fda 0x30418c80a50102)) (q (w 0x18a2017c3130b46 0x2c6114866f0446 0x4a410080830019 0x88c31481ed02a6) (w 0x2c42b887bd021a 0xc4c2d180c1005e 0x1f82016c091005a 0x149c24885530b2a))) (q (q (w 0xb6016859e805f 0x7b2058c3610bc1 0x50c0c387930102 0x4b41f287810282) (w 0x192c09281110ee6 0x3062d685a9102a 0xb40a0c1f10b3d 0x54e2ed854c805b)) (q (w 0x19220c3c3130ec9 0x1d120d6c36d0122 0xe8415a4227871a 0x10ee1d087068643) (w 0x1d02222c0910cfd 0x103c35f447788f2 0xe8e15883a28a63 0x51c0c2864b0599)))) (q (q (q (w 0x13e42b641438286 0x6162a483ca828f 0x13720a1c1110285 0xb361c482ef0516) (w 0xc6a2a4c3f30f81 0x11e4235431b8c4a 0x176e1b684448acb 0x166a2f7c28d0d69)) (q (w 0x7c405280a9104a 0x19261b0867e8c4b 0x95a33ec6990059 0x41c28482578472) (w 0x147c24b81db068e 0xc7c2ba84f10b1e 0x19f633e85ac8d17 0x1f42352c1990de5))) (q (q (w 0x1ab618985b30fce 0xa8c15382e50521 0x189c2b785148547 0x1f4c15642e5863e) (w 0x12ac28e82dc8adf 0x1ace26d84e30b7e 0x4c2ba84a50171 0x191e32386b58032)) (q (w 0x1eca35fc6210b79 0x17e412f46d38472 0x26c2f945f98762 0xec2379c02d0dd7) (w 0x112422f470785ee 0x1c56108875c88bf 0x169a3a0c28d0f3d 0x6418f47658dd6))))) (q (q (q (q (w 0x18842f881d7100a 0x1e0613a881e8ef3 0x11f43cfc38b0b4d 0x129405b47bd8b46) (w 0x1a2a3e0c0970d7e 0xb96221843f05ca 0x1a92345c1c90f02 0x121c15684d107de)) (q (w 0x81424b8797091e 0xc7c3ae851f041e 0x158c05386a58f02 0xc4c34586bf0f82) (w 0x2e23aec02d012e 0x2ac25285230062 0x8443ef871a8063 0xd1c18f827509ae))) (q (q (w 0x2ac01886210be2 0x1ef404b83130eba 0xe6423c85ab005a 0x2e633e85a70726) (w 0x76c0e4836b0c8d 0x25c10885bd088a 0x1ef404b83130d66 0x19f41c98399005a)) (q (w 0x25c38a46478172 0x75440e86788e2b 0x1fd4402471b812e 0x1c5438d84e30a3a) (w 0x4b41898779094a 0x19f401687bd012e 0x1c5632380a70172 0xc7c40280190f1d)))) (q (q (q (w 0x155c2a784970be2 0x1c54221840f07b6 0xc4c32380a70662 0x16ac01687bd012e) (w 0x2e433e85a708f2 0x76c08486848aaf 0xafc15682110982 0x1acc2f8831f063a)) (q (w 0x155c00080ab0062 0x16ac1cc83930172 0x4b418985a708f2 0xb433e87bd012e) (w 0x25c2e540018716 0x1a9205cc02d0063 0x42634586bf0ac6 0x1f7c27881a104bd))) (q (q (w 0x8442de85fb0c42 0xc4c18f8277091a 0x130605580a7012e 0xb643da82530855) (w 0x16fc2e9856703aa 0x147c28a851b092e 0x2ac08484150982 0xb404b80b9014e)) (q (w 0x14943d042538626 0xb9423882770b22 0xaa420a8253087e 0xb404b83130212) (w 0x42605c80ab014e 0xd1c1e287df088d 0xc7c13b848d063a 0x16fc1a1833284a7))))))) (q (q (q (q (q (q (w 0xc4c18e825309b6 0x113c05580a7012e 0x1e5c3f2847484a7 0x145424b85d3068e) (w 0x29c04b82530a3e 0x181a129c44f0156 0x134c3ef8199082e 0x4141f8853c85b3)) (q (w 0x9dc24682d9068e 0x94c22181c705ca 0x2e405380ab0212 0x2e601680970626) (w 0x174c30f86d30fc1 0x83c10285150c5e 0xc4c38d81d5063e 0x2e40168097025a))) (q (q (w 0x11f42d184790b56 0x29c000867d0b4e 0x14ec32741098156 0x1fc41458253857e) (w 0xccc18f831d057e 0x138c2df84ab0a3a 0xb6604b831309b6 0xc74402801504a5)) (q (w 0x163c25685f1063e 0x1914355828b0b2e 0x2ac16c8109087e 0x25c1898031014e) (w 0x11e42d580b9005a 0x19f42d3847d0b46 0x113c35541098002 0xc7c3f982dc84a7)))) (q (q (q (w 0x164425685f10a4a 0xaac12985970b1e 0x168c2d580b90212 0xc4c2d3847d08f2) (w 0x401680970cfa 0xf9430c82a48213 0x2f41d7804105da 0x17c425685bf0a6a)) (q (w 0xe9419e851f0a2a 0xb7604b83130632 0xb9605580a70fe1 0xa2417683e50539) (w 0x16fc29f8333075e 0xb9405e84a3095a 0xc641d2833d0626 0x422172c2730b52))) (q (q (w 0xb41898001050e 0x42611d861e8003 0xd4404d86430b79 0xf161cd87ba8687) (w 0x65c12a44178b36 0xd1c3d687df09aa 0x1294255862109ee 0x1f4a215c211012e)) (q (w 0x10ac05b80bd008e 0xc4c12d82ad09ae 0xe4c1cc8211012e 0x12e43a680e4888f) (w 0xad4052851f00da 0xdd41be8445063a 0x166407687dd06a2 0x25c1898383088e))))) (q (q (q (q (w 0x10743db40e58422 0x1004237815107ce 0x1e6c21d839f056a 0x39c2c5824c82a3) (w 0x12e406c80bf07ce 0xad428f83a1060a 0xd441ba837d063a 0x14ea05fc31302a2)) (q (w 0x135c3e9842b008e 0x25c108825b055a 0x7fc1a740e78626 0x10720a8c46b0462) (w 0xf9c3db830b035e 0xad41cf815083ff 0xc341f3858b03fe 0x8c63ef825483ff))) (q (q (w 0x2f41a380db00de 0x13e425684970972 0xc7402d851f091a 0x39a02dc211012e) (w 0xd441ac81ff05ae 0x2fc076859900b6 0x29405380ab0b56 0xc4c07285cb0172)) (q (w 0x25c000867d039a 0xb410885a704a2 0x1bcc0168097082e 0x1ad427d827a80b7) (w 0x12940ed85070aea 0x111405b86b306d6 0x1be10880970626 0xc1c15a840502a1)))) (q (q (q (w 0x76a05cc3bb05fe 0x18842f88575102e 0x39612f84f1017f 0x2e407685990352) (w 0x73418984770b56 0x16a412880970002 0x2ac05383830422 0x19f41cc839300de)) (q (w 0x2e6016805b0b4e 0x3c0638487095d 0x12e405e80db01b2 0xc740e3851f095a) (w 0x2ac05c83510686 0xe641c9806f014e 0x84402d80970626 0x76a037c0dd005a))) (q (q (w 0x68416c85090026 0x97c05e82530472 0x13c4252858f04b2 0xc4c23b85ab017e) (w 0x2ac05382110b52 0x2e604b85a70b96 0x36c009815f0f61 0x125c25c80bd03b6)) (q (w 0xd4418e851f095a 0x172c05380ab0172 0x19f4096831300de 0xb4108805b012e) (w 0x1be0168097082e 0xc7418f835d05c9 0xc404b831305ba 0x16c037838b0b52)))))) (q (q (q (q (q (w 0x98c4074031805a 0xfac1f8846f0b56 0x4140ec84430792 0x8f411f80cb09a6) (w 0xab403380e301be 0x10c023848f091a 0x125c03f8543016a 0x14ac29184ad097a)) (q (w 0x17842d9836b06b2 0x166401680970626 0x2a400082710abe 0x7cc121859b0736) (w 0x16e33e80310b46 0xc7c02180470905 0x12b403f85f1016a 0x16cc1b5852b0a46))) (q (q (w 0x2a404b83130bc2 0x157c2cc802d00b6 0x7cc121859b0736 0x1dec33e80310b46) (w 0x90c2cd80a90736 0xb404b867d03e6 0x19fa021c0310b46 0x10c2d3405b86a2)) (q (w 0x8420d82908087 0x9a421b83ff045a 0x16ac0e183e70872 0x14d41d482ed05ee) (w 0x166432c83610be2 0xc64276824901d6 0xe2c0f982710626 0x1be05480b08043)))) (q (q (q (w 0x25c1c580210b36 0x10c18c83a5067a 0xb400080310b46 0x154c1ed40018cfa) (w 0x2ac14686008043 0x109433883ae805b 0x1fe24883328087 0x1b3a058c4b50639)) (q (w 0x18bc2e98335014a 0x14dc3c140b58b7e 0x1a8c2d940b98cca 0x147c24b850a818f) (w 0xfac28140cb8156 0x148c23784970a86 0x178419a83510a56 0x11428540df8626))) (q (q (w 0x39e04b80c70d66 0x80c295849703b5 0x37e07f80df0b66 0x5460ed862d0a05) (w 0x456141811507a5 0x1f820afc0870df5 0x16720ecc62f0ba6 0x198c28140018002)) (q (w 0x18842f88543063a 0x8fe256878283ff 0x3ac32c85990a3e 0xc4c1e2859b0bc6) (w 0x1cd403d4243812e 0x1f74187837506fa 0x94e020804b0b32 0x166a12ac1ef0b3d))))) (q (q (q (q (w 0x5ac2f087130152 0x1c04235811906a2 0xc4c143859e82d7 0x96e23e85a70f7a) (w 0x166407581bb04cd 0x79406480a28377 0x6ec12282010ae2 0xc6403780b90b36)) (q (w 0x167a05cc15f00df 0xd44235415f8dd6 0x6ee2cf80970bc2 0x1b4122c7830b31) (w 0x147c1d084ad01d2 0xdd41be831d056a 0x166c12487f906a2 0x169c0dd80a50152))) (q (q (w 0x90c04b831302be 0xc4c02d41bb8b3e 0x16e2cf809708d6 0x147c03684ad0489) (w 0xdd41be831d056a 0x29407487f906a2 0x169c2cd824900b6 0x6ec1c1838b0736)) (q (w 0x167c04b83130486 0x9ac3dd85e280b7 0x44c2d5822300de 0x1c04096816b0d8a) (w 0x1be0f785710122 0xe6c2cd85e31005 0x16c0f7806f0716 0x1be3ca822280b7)))) (q (q (q (w 0x96c02dc05b0001 0x40f780b882d7 0x11ec2d587bd02d6 0x16e02d847d0b4e) (w 0xc4c32480cb0cb1 0x32e06f80e68173 0x16fc28e87f70f41 0x9dc13a84db09c6)) (q (w 0xf0407f862703b6 0xc341ec40df8626 0x147404a880481cf 0x2fc252850b09c6) (w 0x32c05580a701be 0x167c11681750626 0x2fe11580910406 0x16a423280ff0c45))) (q (q (w 0xc4c39180e70f36 0x32e115859f044a 0x1e940e484510ec5 0x13842df85470d5a) (w 0x76c13b827509b6 0xc4c1e080ff0c4e 0x142c09085ee81bf 0x103c18980df0d66)) (q (w 0x138c129877c81bf 0x2ac368850b04c2 0x32c2d580df014a 0x2fc1c183990726) (w 0x169c12183c50b36 0x167c11681750172 0x16c101822b0122 0xa1c2d340018002))))))))) (q (q (q (q (q (q (q (q (w 0x167c000847d0f7a 0x6189805b0456 0x16e0f981250235 0x76a05cc3610e55) (w 0x42d140bf8cea 0x32e0da86a88003 0xff206fc4790ec9 0x125c2a387e70aba)) (q (w 0x2c428f851b0392 0x189c13a8277063a 0x25c18980ff0782 0x46e30286328163) (w 0x12342bb87110bf9 0x1ffc33c82050392 0x1d4c2a5849703b6 0x2c41a8846f07d6))) (q (q (w 0xf04313827708a6 0x131c07f8523026e 0x107c189800103fe 0x93439d40b18136) (w 0xb0437c8155026a 0x3fc05287d30aba 0xf140fb859b016e 0x420f825108a6)) (q (w 0xc4c313827504ee 0x167c07f87530782 0x138c24285470956 0x80c07f81db09c2) (w 0x167c2d480df0162 0xf42058c59f0136 0x169c073802902ce 0x2c40af83e307fe)))) (q (q (q (w 0xa62ce859f01be 0xeda058c6b90ea5 0xc7a06fc2ff0742 0x4de13b87090c7e) (w 0x1a1405580a701c9 0x135c3ef40e58626 0x97404a87e482ab 0x57e25684f9034a)) (q (w 0x31e0558045018d 0x2ea0b5c2110001 0xc4c05c4045808a 0x2ee05385768173) (w 0x15a20ddc2350c69 0x18ac2ce41ef8332 0x42cf80290b56 0x5ae0b5859e83ef))) (q (q (w 0x42d581a501c9 0x7dc014859f0b3a 0x46c2fd402982d6 0x167c04d802881cb) (w 0x8e01182ce8053 0x1c0a04dc47901cd 0x7d40db40e782b6 0x3060f880c08237)) (q (w 0x89a0adc0910789 0xc4c3d0416b8152 0x7de1cd8108836f 0xc820ffc74107bd) (w 0xc40144225873e 0x17cc2d340298002 0x12b404a82e0844f 0xbaa121c51f0a2a))))) (q (q (q (q (w 0xecc15a8253085e 0xa5423c837d06ea 0x916025859901da 0x94e36082250779) (w 0x1ccc1f5864b08d1 0x6fc13980230636 0xa242cc87e901da 0x2f419980410096)) (q (w 0x147c28a84ad0b7e 0xc3423c8313063a 0x82011c3190052 0x1d0415685270832) (w 0xc7c13b848f036e 0x861b583590486 0x31c18983c10046 0x166c2e580a70b3a))) (q (q (w 0x1d2a011c227078a 0x100416a846f00b2 0x166407687dd044a 0x12e405e804b048a) (w 0x11e418e851f095a 0xf040108297061a 0x167406383130046 0xf142cd85cb014e)) (q (w 0x1fdc1704021844e 0x129425185f10d86 0x12c0d180bd026e 0x94c07685990782) (w 0x172c2cd80a70042 0xc4c2ce83c5018e 0x89c18684790002 0x18f43c280a28043)))) (q (q (q (w 0x189431487710ae2 0x192a011c1f1014a 0x14ac2b284ad0f96 0xc4c2f0833506a2) (w 0x1661f3802903e2 0x2a4011824d0b35 0x841f3858b00b2 0xc3423c80290632)) (q (w 0x4c40c24021844e 0xf0417083df04ea 0x12b43178095017a 0x2ac198851f0a2a) (w 0xc4c33f831d014e 0x17411840238b3a 0x127427b807301a6 0x68c05e84a90956))) (q (q (w 0x14442cc82f90096 0xeec25084d701da 0x16741d2835106d6 0xc3423c841f0046) (w 0x166c1c983990706 0x89c00080210736 0x6bc00f80ac8047 0x7c43258825024a)) (q (w 0x20c100863c803f 0x15c435b80a30c52 0x934406801f0ee2 0x8c0f883e70b16) (w 0xc64010839b0b36 0x89c18684790052 0x62432586c4803f 0x26c1ff83e30866)))))) (q (q (q (q (q (w 0xa4186801f0b52 0x2c200fc22708f2 0x97c1f8815d081e 0x860d284f902be) (w 0x20043ef840f0dbd 0x165c18f833304ea 0x8428f852b0ada 0x172c05387d3091a)) (q (w 0x31c18981a5026e 0x42ce801f0b56 0x8428f831e8047 0x2ac3e982ad04ea) (w 0xc4c0d28137014e 0x135c3ef825c8043 0x12ac1b5821509ee 0x8405b867f0d0a))) (q (q (w 0xe641c981a50626 0x16ac000859d0046 0x860008031003e 0x2540b085171009) (w 0x13e4256815f04be 0x1c32011c40f034a 0xc7c4028019002a 0x29c0d280230a3e)) (q (w 0x16ac18985cb0047 0x16740638001003e 0xa422980210182 0xb418980228063) (w 0x5840aa4023881e 0x1d9c213825d057a 0x12a4255856709ee 0x103c01180b70d0a)))) (q (q (q (w 0xc41c98399034a 0x422980c10b3a 0x8400f85ab0052 0x7e013829e8003) (w 0x2010c0e504b1 0x66426a40018122 0x192c23540238342 0xb602585988053)) (q (w 0x3fc310854302a1 0x1662e680b68063 0x75a041c57b0c39 0x2560e480a70e16) (w 0x16618b80a700b1 0x142204dc5b7016d 0x28e1a381db020e 0x1e8a060c7df0041))) (q (q (w 0x1b641d740c78c42 0x12b429f861a81cb 0x14dc05b4131817a 0x4de1c680a9075e) (w 0xcec2cc85e30ab5 0x2f405b804b0152 0x16941bd85a70b3a 0x168c2d3847d0002)) (q (w 0x556247857a82a3 0x1f120aec38f075d 0x7bc12e415f85be 0x3a20b0c7df04b2) (w 0x1d1a074c3a100da 0xad20c2c6930736 0x820c4c37706fe 0x10434141b78476))))) (q (q (q (q (w 0x6843ef41ef84b2 0x8062b480a283e3 0x89e103821509a5 0x8c612c81f104bd) (w 0x90e104821b09a5 0x15a2122c0150795 0x5260b082310292 0x1d3a0b0c1c703a9)) (q (w 0x55c12f425386f6 0x892107c20f03b6 0xabc1d1425b84fa 0x9ae14282b484c3) (w 0x9c6039849f0a7d 0x1c42022c0ab0089 0x9ee12f8259046e 0x5e0ed81c9002d))) (q (q (w 0x752141c3770651 0x128c31085bf0b9e 0x23c142c75b094a 0x129214bc0a9050f) (w 0x7d413440318062 0x19d43dc41f58386 0x173a160c08f0eb6 0x2a425182c10b7e)) (q (w 0x2fc05e42c19026 0xa5e1cd8296817f 0x2ca167c76103b5 0x1a403b40b38096) (w 0x1de116846a80d3 0x5340e183e700b5 0x5361cd85b880b7 0xec216ac08d016d)))) (q (q (q (w 0x64412e42d986ca 0xb7604787828323 0x6a0c8c2390321 0x1aaa00dc07902e2) (w 0x2d20b8c61f0dd2 0xb6205ac6ab087a 0x5c28242d985e2 0x1f4a00bc0ff0f92)) (q (w 0x1242c642df8092 0x174c2df815c85c3 0x8540cd825e82bb 0xbae21e86aa85cb) (w 0x123a17cc40f0f4d 0xa82182c0930116 0x1d4a185c3e504fe 0xf940a141cf839e))) (q (q (w 0x2d62e980b48287 0x91629d81070489 0x8ac037847b03e9 0x7d61f2864080df) (w 0x1af218dc33b0dc9 0xe414e431f87d6 0x22c02c4039854e 0x2ac14683388643)) (q (w 0xc5e18b879c8663 0xcf6055828d0d3d 0x168a1a1c1a1084d 0x123c370434f88f6) (w 0xd7604f86ca86b3 0x1821b0c38b0d11 0x1b1c1254061858a 0x10a2125c6dd0d5e))))))) (q (q (q (q (q (q (w 0x13e43c54147828e 0xdd600085a486d7 0x11f4037805b00ed 0x1b940b9405b86f6) (w 0x16e1bd847d00b6 0x16c2ce803102a1 0xdec23e859f011e 0x94419d82530b52)) (q (w 0x16941bd85b5074a 0x120423740318002 0x163c097859080b7 0xf043ec840f0ac2) (w 0x324119406f87da 0x3261b7860e80ef 0x4be0cb81990a1d 0x15220a8c2f10b01))) (q (q (w 0x1c320cbc44d0896 0x54c2134199834a 0x54e1f6840f0892 0x282119c1a904bd) (w 0xe142b740a1839a 0x1f8c0bd425385de 0x179430a417b8782 0xcda1bec21908ba)) (q (w 0x4ea19bc6210b82 0xd8c1d8437f8992 0x23c10f81da871f 0xe8601f82a4873f) (w 0x76a195c09d0655 0x1c720abc15902ae 0x47c39641598716 0x159c366870f084e)))) (q (q (q (w 0xe5c1ce862f0ba6 0x97430384ef09ea 0x1b1212ec1a50476 0x6ce23d81b3045a) (w 0x6c4075806b0035 0x89e11382308037 0x1aea118c0f71011 0x135a084c1090cce)) (q (w 0x116c1cc87df0586 0x1e9c1a5847308b2 0x136c24b85d30b12 0xd400643978892) (w 0x572040c081003a 0x44c34a415d8716 0xf3a089c2230cde 0x68c348426b84d6))) (q (q (w 0x9f418482a6873b 0xb8402284868747 0xdcc1bc82b48753 0x1860b1806086f3) (w 0x180a074c0ed01d1 0x91c08941638676 0x91e23f824a8227 0x5a04ac08b0129)) (q (w 0x4bc0cf40178c42 0x1b6c302878a825f 0x92e1c5872e833f 0x5721b9c3730e9d) (w 0xece25184ad0a7e 0x1e21dbc0970f75 0x1efc370407985a6 0xeee243848f05a7))))) (q (q (q (q (w 0xb7e05b82df0179 0xe14156857b071d 0x15ca1c7c7430712 0x47c1ee43c58916) (w 0xea43df43d18826 0x66c39387ea87b3 0x17dc0ae4217842e 0x17e21edc4ef09ee)) (q (w 0x1c5a1efc21906ce 0x1e321fec4490716 0x1c8a200c47f01de 0x70c11581b3029e) (w 0x6ce337859e829f 0x592202c30d0eed 0x1f0c07d819d00ba 0x167a02ec54307f2))) (q (q (w 0x1dd40f540fb8456 0x67629886aa82cb 0xe2c3a2843d0ca5 0x104e147829c8457) (w 0xa7a20bc1c90d1d 0xa7a01fc03f006e 0xb44205403d807a 0x106e1f187508833)) (q (w 0x7b220ec6c90b3d 0xa5a212c037006a 0x32c1164297843e 0x109e23d86128197) (w 0xaf417e84ff07f5 0x52e0a584e6857b 0x1eb20a3c14704bd 0x15a413d4205840a)))) (q (q (q (w 0x18841cf42fd8322 0x126419c43fb894a 0x10ae18b83a88673 0xe3c12f87d50045) (w 0x125c2fb84f10b12 0x10be10984e30c42 0x201a219c48f071d 0xd9c1be443b8492)) (q (w 0x111604e81e88887 0x1f5a223c5f70bcd 0x5a4031444d8d1a 0x16b203ac07b00ea) (w 0x1d5203dc001030e 0xad20b4c38506aa 0x14dc3834307860e 0x175437744598f06))) (q (q (w 0x92a234c7d908cb 0x2c2125c44906be 0x2c60d083f1020a 0x5ca082c44f0bd1) (w 0x167a0b9c3770562 0x1bc422e41a18ae2 0x129425685c10a7e 0x83a158c685016e)) (q (w 0x4342cf420f811e 0x78e0f1859e821b 0x167a0f3c1e70b3d 0x8a42cf41e583ca) (w 0x7a60f4859e8453 0x167a0f5c1eb0b3d 0x7742cf409d813a 0x27e04f859e83bb)))))) (q (q (q (q (q (w 0x167a0efc1df0b3d 0x4442cf410f821e 0x45e0e681168223 0x167a0f0c1e10b3d) (w 0x19dc2cf422f845e 0x5b60b6859e88df 0x167a239c64b0b3d 0x1a542cf44758df6)) (q (w 0x11f6389859e88ef 0x167a241c5010b3d 0x99c2cf44998bb2 0x216042859e84cf) (w 0x167a24fc7730b3d 0x1dfc2cf44038806 0x46e08d859e895f 0x167a25ac8150b3d))) (q (q (w 0xa42cf4115822a 0x50e0a1859e8053 0x167a123c2470b3d 0x1ca42cf432b8656) (w 0x131e308859e8983 0x2a089c1130b3d 0xd742cf400b839a 0x5960b2859e839b)) (q (w 0x167a1aec4450b3d 0x109c2cf414f829e 0x111607c81da884f 0xcb217fc2ff060d) (w 0xc1e260800d013e 0x10aa00dc01b0365 0x13bc27985bf094e 0x135c283827b065b)))) (q (q (q (w 0x9ee1b283550716 0x11424386e700b1 0xb8411b87df09a2 0xecc12c82e50322) (w 0x9ee1c5827b07b6 0x14fc1c384670e09 0x128c25683b30ba6 0x1621d9c19105ca)) (q (w 0xecc1d4442b8112 0x166a196c42b065a 0x16fc05280ad030a 0x6dc2cd41858ba6) (w 0x600085ac836f 0xece1f2811107ad 0x91a1ebc4650b91 0x654410424781de))) (q (q (w 0xc0e18186e288cb 0x9ae1c083ff04d5 0x16b42d3821f02b1 0xd842d64381861a) (w 0x9ac1bb838086c3 0xa74163830d0602 0x9ae1a883e304fe 0x15a163c47f0809)) (q (w 0xef4078875f003a 0xc3413f82e7058e 0x1d7a163c47f0a1a 0x4f408b42e7803a) (w 0x16241f5846086ef 0xe7c09e8497086a 0xb1c3d785a3022e 0xa4c173809905d2))))) (q (q (q (q (w 0xf8c13f82a30522 0x16b407b826b06a2 0x1ebc1bb84348133 0x115c01282e90546) (w 0xa0c3af83ff0312 0x9ac1f1827f0132 0x1d7a012c3e30c82 0x9fc19480250016)) (q (w 0xad418084128017 0x2c260800c804b 0xc2401c409984fe 0x45413f8099004a) (w 0x19ea012c3e30016 0x169c2cc859d0096 0xbb418886410222 0xca404383510072))) (q (q (w 0x941b9800d0ebe 0x9fc00584c1022a 0x63c348400b87c6 0x12bc04e800c804b) (w 0xe2c2e24099893e 0xf3c1f583670892 0xcec2d383e304fe 0xffc1e7400b8016)) (q (w 0xf8c13f800b0b5a 0x456097825e8017 0xc0a08bc36702b1 0xbdc098412f809a) (w 0x4f630b87828263 0x1c340ed81950485 0xd5424784d701fa 0xeac370833105de)))) (q (q (q (w 0x16fc310838b0e4a 0x12b429f82d90946 0x23c02080bd094a 0x90c09883908487) (w 0x10400e80a100fa 0x4c600585ab011e 0x14fc09885290f11 0x23c02080bd095a)) (q (w 0x167402780988263 0x1cc06787068133 0x12742fb8783019f 0x13cc27a84f7094e) (w 0x1c1a121c2f7034a 0xbdc06880cd04e2 0x34c24e8072819b 0x33405e84590952))) (q (q (w 0x69417b82430466 0x33616c83ba80e7 0x23426580ab0bee 0x3dc0cc813b06fe) (w 0x1f42d181a506ba 0xb8402280cc81a3 0x13cc27b84a70bee 0x1f406882030c2a)) (q (w 0x1664028804d001a 0x1042d1809900e6 0x1ce098800b0b56 0x6c0d8806b00f1) (w 0x166c24180eb0366 0x1e2414d83510ed6 0x9fc00484c100ae 0xac09680730262)))))))) (q (q (q (q (q (q (q (w 0xbdc0d380ce8013 0x2400680510b32 0xac02284a9093a 0x16ac02082d90776) (w 0x23404480870016 0x11d43c385ac8013 0x21c00485330ba6 0x1cc098800b0b56)) (q (w 0x1174211813a8013 0x79c1b380f70762 0x80c23a82550b5a 0x1094006809d098e) (w 0x14fc0898255039a 0x12a425685c1090a 0x10400480bd094a 0x1cc098800b0b56))) (q (q (w 0xf9408883d28013 0x9fc09880090b3a 0x44c12a81ec8013 0x13c40cb864c8037) (w 0x47c1ce821906fa 0x16b416b869b0272 0x168c1a8837b06f2 0x1042d581a70036)) (q (w 0x1d3c00485a70016 0x13401a80370b32 0x740508793001a 0x1d7c00485a7010e) (w 0x7600485a70676 0x23c020877d0bcd 0x16b410f832906a2 0x9fc00e84c10ede)))) (q (q (q (w 0x2600485a70676 0x80c2d6836709f9 0xe3405481e508ea 0xcc41708358803b) (w 0xbc21584a30a66 0xc1a01ac38b016a 0xcec1b982ff007e 0x6c08e80350b4e)) (q (w 0x2408d859d04fe 0xc1a01ac00b0b56 0xcec1b982ff007a 0x128a01bc00904fe) (w 0x7404380b7016a 0x166c01b85a7071a 0x73401a80a5015a 0xc1a00ec00b0b56))) (q (q (w 0xbfc14f8379051e 0xcec004827f06e6 0x16b201bc74f006b 0xfac2ce846b0886) (w 0xf3c240811103c2 0xca414a83d30f12 0x168c00585ab04fe 0xf601b85a7003a)) (q (w 0xac439083f304a5 0xd9c10c844307be 0x66402d80490b5a 0x6942d380f7079a) (w 0xfe0f185ab0b46 0xb7c028c2d905a5 0x29c25385f70752 0x185434284f309ee))))) (q (q (q (q (w 0x16740d2803f0406 0x168c00585ab07ca 0x21c01b85a7003a 0x7841e9403f8f12) (w 0x4d410380ba80af 0x13341728615016e 0x1242b684f9095a 0x3dc1f58199085a)) (q (w 0x16b402b816500b6 0x168c2d581a507be 0x102202bc0870b4e 0x9fc1d981430592) (w 0x15c2ce406b8016 0xfc15082ed00d6 0x24005827f0f12 0xca401e8037003a))) (q (q (w 0x80c24a403d84fe 0xf41a881e5007f 0x16ac00e85a3034a 0x15e01b85a70016) (w 0xfcc05384a707b1 0x110c390868509e6 0x6242d682190d22 0x116400685990606)) (q (w 0x21c04f809d0646 0x169c004827f00ae 0x69401e8351006e 0x2c2d5801d0b46) (w 0x50c1688408803b 0x742ce83e50766 0x24005827f007a 0xde08881f4803b)))) (q (q (q (w 0xb7a01ec38b0e61 0x15e25383a90112 0x854266880909a1 0xcb4390853f040e) (w 0x168c0d2879f0756 0x2c2d580f704aa 0xd42d38351003a 0x16b2035c0370b3a)) (q (w 0x16ac2d38351007a 0xd4401f81e880e7 0x16742d185ab034a 0xdc03582550b4e) (w 0xfe005801d006a 0x116400683030b31 0x21c04f809d0646 0x9fc0398189007e))) (q (q (w 0xdc2ce83510012 0x2c2d580350b4e 0x16b418f805a806b 0x12ac2b384f70d22) (w 0x168c0d283a50952 0x81c3e340378b56 0x132c17286150216 0x14201fc1a509ee)) (q (w 0x123425f803f0bee 0x2dc16f80a70752 0x16742d1803705c2 0x34015814104aa) (w 0x21c04f809d03ba 0x16ac01a801d0786 0x7601a87890016 0x7401bc74f0b4d)))))) (q (q (q (q (q (w 0x47c285401d806a 0x16241f084970242 0x1124249845b0a9e 0x16b4047821f081e) (w 0x167401b835106f6 0xa9c14f83e50512 0x169c19d837305fe 0x2400585ab04fe)) (q (w 0x1141824035803a 0x1194272403785be 0x159c02287cd043a 0x14e42568497066e) (w 0xe3c2bd853f0a6a 0xe14343403f812a 0xd4c01e40458896 0x2c2d580350b5a))) (q (q (w 0xdc3e7803e80a3 0x7401a85ad07f6 0x14400585ab0b3a 0x18bc34e8332807f) (w 0xe24208828b0b7e 0x16b41b3803e80a3 0x744099403f806a 0xd8c1f9845d0ce6)) (q (w 0x144022857b055a 0x14cc25685c1006e 0x16aa022c53f0a6a 0xfac1ea403d807a) (w 0xe9c19a40518faa 0x16e1e884650882 0xf402d805109a9 0x17042df862f0ace)))) (q (q (q (w 0x1f4c25284a30952 0x3f4022838f006e 0x167401f80f701f2 0x16ac2d6801d04fe) (w 0x7d201bc0350016 0xc2a01ec03701ee 0x102415782c90522 0x7cc2fa83e50016)) (q (w 0xfe01b800904fe 0x11601b827f0be9 0xfc2d1842f073d 0xd400e800b0b56) (w 0x1141f5803d0b5a 0x19740f8865e807f 0x74c049843f091a 0x168c109842f03b6))) (q (q (w 0xfac01f802b09da 0xdc00585ab008a 0x16b401e8035012a 0xb542194037803a) (w 0x55201ec4ab0bee 0x16ec04d84dd0022 0x5aa008c38d0152 0xfe1b183f30cda)) (q (w 0x11600e839f0b59 0x16fc01ec3310079 0x25402284db09c6 0x742d6800b0b56) (w 0xdc2cd838d0152 0x124401e4045806a 0xa341b38338807b 0x166c1c680a90b5a))))) (q (q (q (q (w 0xc2a028c035006e 0x3f409b859d05da 0x4424382890126 0x161c01f850700a2) (w 0xe3400e8009007a 0x166c05482cd0eae 0x2c2d585ad006e 0x741908045006a)) (q (w 0xd401b859b071a 0x14fc26a86e08023 0x12b410d8209032a 0x3f417080bf0e1a) (w 0xde049859d0092 0xc2c14482eb0665 0x174c29f83af05da 0x2425184ad0b7e))) (q (q (w 0x2600585ab006a 0x7cc0e082490d01 0xf610182110b46 0x1b8425981fb0d55) (w 0x174c25b85f701aa 0xf40ed84db09c6 0x4c00780470b32 0x2440980bd0b36)) (q (w 0xd401b80930006 0xe2c00585ab003a 0x103c2ff4003806a 0x262df85d30716) (w 0x2da007c0b70946 0x23c1c586e10fa6 0x16ac01a8003003a 0x4e29984a30016)))) (q (q (q (w 0x10a41b282c501ad 0x16bc25c85670a0e 0x7ec29f85390dea 0x1b840b8857b087a) (w 0xe2c20787a70d56 0x1424384eb0962 0x29c05487d3091a 0x23c00482510156)) (q (w 0x2c2d580350006 0x4c2e985bf003a 0x16ac0048034800b 0x13da004c0130016) (w 0x103c0a487a70106 0x29c3e9848d0716 0x142d180090156 0xd400180130ba6))) (q (q (w 0xe00e800b0b56 0x1a32002c0ed0771 0x112424b83970b12 0x4e01987b28013) (w 0x18200ec5d70001 0xfbc13c40338936 0x561e583c9002a 0xbf201ac7910d75)) (q (w 0x1b6a01bc7cf091a 0x167201ec6ef0baa 0x12405f403f896a 0x4442ce40458126) (w 0x16e0fc870e80a3 0x2030c3e70b39 0x1a9c000406b8d42 0x1e6224825680e7))))))) (q (q (q (q (q (q (w 0x167203ec40f04b9 0x4342ce40838372 0x2360d5859c8113 0x1672049c1c30b39) (w 0x6bc2ce409983e6 0x15602a859c8137 0x1672027c04f0b39 0x5042ce40a1821e)) (q (w 0x2ee092859c814b 0x1672066c1270b39 0x4a42ce405380a6 0x34609f859c819f) (w 0x462069c1450b39 0x4b41f440d5825a 0x3de04980d281af 0x3e6049809904dd))) (q (q (w 0x1ea207ec3a90a0d 0x3da085c52b0b2e 0x15540ce40f78132 0x7240eb410d8b2a) (w 0x103c004408b8116 0x44602881e6821f 0x7fa089c20b02c1 0x11543b181c90e3e)) (q (w 0x1d4c18e83f906ae 0x138c31785470a3a 0x9d413b84db09c2 0xf0407f862703b6) (w 0xcc208cc0010626 0x33c07b411b8716 0x78a08ec04f00c2 0x47e052822f0112)))) (q (q (q (w 0x8b2011c0230559 0x60c0a541258176 0xd1c00c864e824f 0x4a6310857503b6) (w 0x4b607f82cf0ca1 0x4c62e983ad0f71 0x4ce0ec80130219 0x15fa09ac21d0889)) (q (w 0x4de1fa868d02ae 0x11441f881790265 0x3943b485330bee 0x103c1d785eb0086) (w 0x3961b685a48087 0x2640f6812504d1 0x2ec1118818824b 0xc4402a80f7037e))) (q (q (w 0x3d404c809300c2 0x4ce124826c80ab 0x32e09980eb0195 0x150405b82450fa5) (w 0xab404c80b50946 0xe2c047836506aa 0x16b401885a70782 0x10f424885ae81d7)) (q (w 0xe2c1458035021a 0xc42d380eb0267 0xdd400185a90b5a 0x188409840eb8b5a) (w 0x141c1d484a50946 0xe2c047836500b2 0x16a409980eb06aa 0xc400185a7081e))))) (q (q (q (q (w 0x1662d185ad06ea 0x18bc19e812307b9 0x141c261844d0afa 0x44c09b860e81d7) (w 0x48e2268589092e 0x396229801101c9 0x48c305817702a5 0x103c224808f043e)) (q (w 0xaec1e3412387da 0xf040918131857e 0xd2091c40f07da 0x4de224828b0732) (w 0x163c2a181cf09b1 0xe4c1a082f908d2 0xfb41e081370246 0x16422480e50b52))) (q (q (w 0x14bc1b840598b56 0x48e161813081cb 0x419f838b01c9 0x84404780c081cb) (w 0x1eca060c12309ae 0x15440e386cd02f6 0x164414684f909b2 0xbe401a85970b1e)) (q (w 0x394060844f0682 0x103c1e081230162 0x43421e807e8263 0xa2c1cc807f806a) (w 0x105c00a813a821b 0x163c09084cd0a86 0x113c17c84c50b2e 0x4c406081a501fe)))) (q (q (q (w 0x2c4091810d01ca 0x103c00185a90782 0x3062d6800106ea 0xf0417c812301d5) (w 0x174c1f68449081e 0x174c03c86ef0afa 0x1bbc2c4857d09f2 0x114c00885a90a26)) (q (w 0x148c3f340e58426 0x18343ef81290206 0x7540ed80230392 0x25c109810f040a) (w 0xd5c15684d70626 0x30407285a506d2 0x1fba011c5ab00b2 0x16cc2ba81db0032))) (q (q (w 0x16a400885a5012e 0x16442e085250a9a 0xe64004834b0b1e 0x112401182a9082a) (w 0x16406084530426 0xc140ea40098b56 0x2d401784db0236 0x5ac120809902fa)) (q (w 0x187c21f843d08a2 0xc42d3838b0d56 0x76a011c5ad0b46 0xc5c1828487020e) (w 0x164424b85250236 0x1f8a017c38b0b2e 0x5ac12084db0c5e 0x10fc21e84510f92)))))) (q (q (q (q (w 0xbc355861f0046 0x168c01885a70716 0x1952011c3c10b5a 0x169c1c58099016a) (w 0x1662d685a30062 0x9040ca817d0989 0x187c02d843d02d6 0x16e1c5840f0d56)) (q (w 0x1d4c1a480150595 0x150c2fb87990116 0x163c2ca84cd092e 0x16407f805b0b2e) (w 0xab427485590046 0x428384cf0916 0xc2d481330782 0x168c01885a706ea))) (q (q (w 0x15ac0a840158b5a 0x103c082402385e2 0xc42d3838b0b56 0xc2d48023002a) (w 0x168c01885a70716 0x16b420783750012 0xc142fd40158b56 0x1824277843f067a)) (q (w 0x16620781a90466 0xdec19d830f0009 0xe2c1cd85a70b36 0xc14100405b8706) (w 0x159c17d83310302 0x164c01784970a4a 0x187c36a85970b22 0x1f7c02c859900b6)))) (q (q (q (w 0x128426b82ad0a22 0xc2d480b10a0e 0x434108840f06ea 0xbe1ba80030b52) (w 0x1660d482f5028d 0x16a41f7805b0b32 0x894002405b8006 0x166c1b5810a800b)) (q (w 0x1642cc830f000a 0x8c2d3837b0676 0x16a41f782b700b6 0xdd401782110006) (w 0x16ac2d68009081e 0x8e440d4023802a 0x71c10880170f66 0xd436684d9051a))) (q (w 0xc2d483c10162 0x163c2c884f90aa2 0xe4c18a82f90b2e 0x5401182ab089e) (w 0x16b40008375081e 0x158b56 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1015893),(1,1876181),(2,68010194893607205692760209),(4,16106889269),(5,16175112405),(7,62128916709396),(8,16913309909),(9,2619698892536864374823),(10,16107143221),(13,1031430428681224244),(14,5704785951),(15,68916926151806324590157960),(16,3468280653922062213140),(18,175933739737153),(19,125359158239381),(20,1153060607593136180),(22,9664012297),(24,16980385985),(25,1783485376896278532),(27,96724396038614726914228230),(28,1044953874766004359),(30,4612194980714980540447),(31,125906698272808),(33,4169419077553345921064),(34,270245117452124165),(39,9195020328),(40,125905154768936),(41,9195003944),(42,633901773564544882001864540200),(43,231474648424489),(46,126035128835760960305438737),(48,16175145000),(52,62870636662084321626095751),(53,2785365),(55,563012082607046697),(57,696380),(58,62871669612198455084646532),(59,76169411036720840718901395),(60,14094753692918695297071),(61,696385),(62,508962287592480799),(63,62129185734726),(64,10134659209),(65,132503030833192),(66,959351393092788276),(68,95118829191208),(70,106114751782952),(73,132504104607784),(74,3557064723),(76,12953526312),(77,132503030849576),(78,117107988783156),(79,117107988668468),(80,90718635196456),(81,762601591975086493424551100422),(82,12415565864),(86,10671546500),(89,1261030437128667153),(90,227061500092510),(92,53332622876692),(93,11745419304),(95,270245117116448776),(99,15385071001762416369684),(100,37782363362721722995687468),(101,633901773564472824407692288136),(102,96218475716648),(103,11208286248),(104,6789194543930004275240),(105,8560118009300832550952),(106,1026915284114505769),(107,131957033566249),(111,9445746396616225054879),(115,37480832969660160073408558),(116,8301967182756440096913),(123,8892375584755567099944),(124,9445818439365110792232),(125,139101174472756),(126,10330582048129866342418),(132,4169419075902467743775),(136,1031425479670136872),(137,1387177408666705940),(138,6490648398941154126036351932923962),(139,8389402684),(140,3726625141846561857556),(142,132504104263720),(143,139099831173160),(146,77380587377136757713846312),(147,4095465449378181120030),(150,3726548580652896559124),(151,972891332120027271),(153,62129185759311),(154,11363757328498583478292),(158,202862646951953),(166,4697874440),(167,9335137974922450968628),(172,68725987049532),(173,696351),(174,227072774250575),(175,33551012250551835888664620),(177,15101239501),(180,6510305302),(182,9298023809293778845748),(185,9445872508401713111253),(194,227059285655617),(195,8389304385),(196,139103053717710),(200,175926222905385),(207,68723839303711),(208,103366442131508),(214,563017030879060050),(217,106115557081140),(219,5829594501395346006036),(221,860223265707294737),(229,1787960941393371154),(238,103916265185332),(239,101715899752500),(241,103366442385460),(242,103366442254388),(243,101166076821556),(244,103365100077108),(245,846777896022474804),(247,617028887238901780),(251,210014304739359),(254,1139543209829400736),(263,1441321209911746605),(267,4612235513111626752041),(274,123710025072799),(275,1819630178901958702),(276,106115557072948),(277,53332488470550),(278,139101174472878),(280,1333156202632568873),(287,238047019040785),(291,8892344059559383654452),(293,68727060832341),(294,12819202207),(298,12953526324),(301,1013432526000660639),(304,14966956190),(307,7121289985949594542132),(310,77380144655278989489987729),(317,436900295508197417),(322,423371353878609940),(323,51681073471510),(331,8389042207),(342,224306412503116),(345,436893148682379286),(348,4612235513113841639501),(350,33853944789822183766851600),(352,454915242968031263),(366,153935184994321),(367,224868918698004),(380,25636511835),(383,15101280465),(397,139103322153165),(405,990910679572701236),(406,1787982384688799785),(412,436900847076032534),(417,13577312605488510672941),(418,1585320401255923739),(421,210015110414430),(422,126035128804232467466305562),(423,141304224686144),(432,16912228405),(442,2072788),(444,123709890928846),(451,23623114843),(462,1441220604597706769),(463,169333179719716),(464,8560262142081161560199),(465,8892375597403105501320),(468,218271848931346),(475,51682751193119),(482,3320792278522472734724),(491,563012082606784572),(493,21542740047),(510,8389402689),(512,8892344074404737065119),(513,9445872508950931677236),(515,1080994217999245484),(524,1135037413527888044),(525,9445818463007228567728),(526,1153054008711315508),(528,7748358370276404903083675552161841),(530,104465953792135),(531,1139543211641413684),(533,770067),(541,869295894293635207),(547,13023964316573926596628),(559,563009332754137141),(563,193520556818509),(564,563012082607046716),(567,101166680801332),(569,139100905914420),(570,139101174136884),(571,106115489890356),(574,9445602263833278406708),(578,3481897),(579,218254266122244),(580,1711436586065559605),(582,222652312633348),(587,3547445),(588,118761551077428),(590,3481873),(595,3449113),(597,3514649),(598,3547417),(603,3514653),(604,3547421),(605,3383583),(606,3547423),(611,959370087072161844),(614,3547433),(616,217707194990636),(617,222105241501740),(618,224854020571180),(619,222657145061452),(620,1878068121400131634),(623,37783433282875301464145940),(636,3547457),(643,217709342736460),(652,3449173),(656,1711436585461653596),(662,7220787912409933663545093641322532),(673,3416421),(674,3449189),(675,3481957),(691,3481969),(700,210013231210558),(706,14056927951404959309865),(727,188022998581327),(728,563003286044246078),(735,3383639),(736,3416445),(737,4612235510914550038588),(739,4612235513113774637133),(744,186923151433748),(745,3383679),(749,68725181661206),(750,563012082607030352),(751,196819964174406),(753,88517129011230),(755,15790975927630359339028),(756,549499634189058140),(758,549490835948290108),(760,3416405),(761,6510256148),(763,3514721),(784,3416373),(791,3383655),(792,9799082121),(795,10478313637150787272716),(796,563000535318773820),(797,208915598639164),(811,1531274456545771573),(813,1837528577726980174),(814,4612235516959917588540),(816,193522435891294),(818,1585329197751713809),(820,153934379532305),(821,8892402627796626964589),(836,68725987065909),(840,175930249584688),(843,9445818456959444811989),(844,8389304373),(853,210014909112414),(856,68725181661244),(862,202317723697200),(874,508962289538809894),(875,1139534415280119956),(886,1603350194404761668),(887,1711436585461653564),(891,18791702536),(894,139103322153108),(895,195720318328900),(900,1333121018260430853),(902,216195324518236168),(907,563017030140936257),(908,51681409089595),(912,3579091739246523285552),(914,436900846270316552),(918,34156176249234388490338350),(923,7674638256168252850309),(924,14020088513050138124341),(926,563017030879158366),(927,9445746394416597434527),(932,4612122919274463854614),(937,195720318328868),(940,120960776315013),(947,13577312605486631624745),(950,8892375602351109079176),(961,153934379515921),(969,80273543823400),(981,427883749934743596),(1001,27447713796),(1004,210015110439006),(1021,186923486978101),(1022,27203635166215822616371239),(1027,855785095411523719),(1043,229259248238693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695236,get4 s2695236 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695236 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x5e2d280970ba1 0xf12011c6570b49 0x1bb43a982b90032 0x16a41f683c10bba) (w 0x112422983190022 0x15143ec8399002e 0x15f42c185d30a32 0x2400a84490912)) (q (w 0x4401140178b56 0x17c42e085210b52 0x5c18a82f90b1e 0x16ac00a84530012) (w 0x4610882868013 0x56049834f0249 0x2b405d805301ed 0x168c1248015045a))) (q (q (w 0x45c2d6401580c2 0x9241348203002a 0x562d180990126 0x2400a847b06c1) (w 0x39c06340158b46 0x129417981930412 0x1e0c392870d017e 0x5e04780ff0096)) (q (w 0x32c1018041017d 0x5a00cc31104da 0x16b400c85990716 0x3fc1248009083e) (w 0xcc31b4017811e 0x12dc02587530752 0x2fc02285470956 0xe7c10f84e109c6)))) (q (q (q (w 0x6607f8095011e 0x642d6834f002d 0x16a400a85a30012 0xab200bc0090016) (w 0xaf416280d9068a 0x6410f82df01b6 0x14d425c835f08be 0x4d425687830be2)) (q (w 0x25c000851f092e 0x1fec28a85bf0b5e 0x5400b85a50626 0xde200ac009083e) (w 0x11fc200833b0e7e 0x71416e8598802f 0x46425685a90836 0x117c10f851f07d6))) (q (q (w 0x16b4004847f00d6 0x3e418980970062 0x5c2d2824908fe 0x542d385e30012) (w 0x7f200ac5a301ba 0x2642d6834f00aa 0xe3434440178b46 0x541d280170b36)) (q (w 0xe3416040178012 0xedc2d2800b0b52 0x542cd838d0012 0xa5c2cd4017802e) (w 0x169c01885ad002a 0x32200ac5a3002e 0xe6431d8079041e 0x174c2e082130726))))) (q (q (q (q (w 0x44c25584f70946 0x5e2528621011e 0xdbc2f384b701b5 0x84c1c983990a0e) (w 0xdec23c86968033 0x17c00c402386ea 0x11c3e98487055a 0x5c05e83990726)) (q (w 0x6605380ab011e 0x1403a806d06f1 0xa0400c859901da 0x169419d876d0746) (w 0xe6c2cd8699016e 0x5c05e8041061a 0xe2c2d380230b5a 0x5404780090706))) (q (q (w 0xafc1b683c48033 0x12407f812d09be 0x641f180610b52 0x16b42248017017a) (w 0xe4c1cc85a70046 0x8441c180090716 0x45200bc08f002a 0xebc233815d070e)) (q (w 0x138c31085f709e2 0x8e411b80a309b6 0x2c2d482110042 0x23c004841f06ea) (w 0x5400b80110156 0xd9c22386608023 0x84400b80110b5a 0x6da008c08f002a)))) (q (q (q (w 0xdd4011831b044a 0x5410880170012 0x6600885a7011e 0x10340c780610cd5) (w 0xd2c34880370e72 0x174c25584f10b12 0x136c2718621092e 0x169400585a90146)) (q (w 0x112401082390d32 0x2400885a7061a 0x29c05580190b5a 0x84400b808f050a) (w 0x3141a64009802a 0xdec1ba400b872a 0x16b401885a28023 0x5e0298792802b))) (q (q (w 0x6614e80390521 0x24236832703d1 0xc541ad800a8043 0x91c0a6859a8017) (w 0x78a017c00904aa 0x240f340338012 0xde00481e4806b 0x8a2020c00904a9)) (q (w 0x240f440458012 0x12600481ea808f 0x772029c0090139 0x2404f40558012) (w 0x16e00481de80b3 0x6ca02fc00901f5 0x2420e40758012 0x22e004846e80f3)))))) (q (q (q (q (q (w 0x11ca047c00902d9 0x240e540958012 0x2760048474812f 0x11f204fc00908ed) (w 0x2424c40a38012 0x2ae0048266814f 0x212058c0090341 0x2420140858012)) (q (w 0xa60048028816f 0x131a05ec0090655 0x240a740bf8012 0x31e00484268183) (w 0x6a064c009048d 0x24028401b8012 0x28600480a080a3 0x222052c0090149))) (q (q (w 0x2401f40898012 0x32e0048110807f 0x322004c009023d 0xc2d240d98132) (w 0x3761ba85ac81b7 0x36a072c3130bb6 0x20400d40db80f6 0x1d404680bb01a2)) (q (w 0xfc02880030b42 0x6e06d80a50196 0x1ca028c24b0b4d 0x6e00d803f0406) (w 0x170c0438203006d 0x11241c585f306be 0x2a407240378002 0xfe00185a50b36)))) (q (q (q (w 0x169a039c0db0b45 0x10401f80c9006e 0xde00185a500e6 0x27c3d584210461) (w 0xfcc26685d3016a 0x1454101820d0442 0x1ac35881ad0a3e 0xdc2d5805101de)) (q (w 0x10401f801b0892 0x169418980dd00e6 0x2c400640038006 0x164006401b817e) (w 0x28401a403780a6 0x25400d403f80b2 0x7b4028c0bb019e 0x260528009049a))) (q (q (w 0x3402c80a10091 0xfb439e4049817e 0x1660b380d480a7 0x29405d824f03d9) (w 0x294067880680d7 0x13c21880d280e7 0x254014804908da 0x118c024408180c2)) (q (w 0x34c21a8437009e 0x184040809b0316 0x236052837503da 0x232028c0a500a1) (w 0xacc11582ed06a2 0x7b42cd82350152 0x14405285a30012 0xa64197408d86ea))))) (q (q (q (q (w 0x13c00b8037017a 0x184040809b01a6 0x14cc1d58351002f 0x168c1c5808d030a) (w 0xdd402880a5007e 0x168a027c5ab0b5a 0xe2c02784490e2e 0x20623380fc809f)) (q (w 0x66c10a827b0e41 0x8dc268408d8716 0x15e404040958472 0xf6c2e984a70bee) (w 0x64427784f309ee 0xe2c215871909a2 0xcb40468095011a 0x13c2d180818716))) (q (q (w 0x2361fe85a2809f 0x4ba04ac08b01a9 0x3d40c480270646 0x31c04e80a30036) (w 0x17c23d81fd0182 0x13c2d580410b5a 0x8840af40278006 0x16c42f4833903f2)) (q (w 0xd9c0b487490b8e 0x49a04dc4490716 0x16c405481f90442 0xd9c04d81590bd2) (w 0xe2c01384490b52 0x9e001804f04a2 0x9c2d280910171 0xc2d440278716)))) (q (q (q (w 0xa40ba8226809f 0xe1c1d584d706a2 0x4cc17884ef0a66 0x2941c58043016a) (w 0x9c20f84810b5a 0x168c04085a3009e 0x2a40074043811a 0x27421d80870b36)) (q (w 0x16b402f804900a2 0x3e0218099004e 0x13415083250549 0x19941d7859905da) (w 0x2d406b82890a66 0xc20f838b00fe 0x16b402f809d0036 0x10c013804f0082))) (q (q (w 0x14c027400f801e 0x1124013801b8716 0x6a007c0dd001e 0x169c013800f0892) (w 0x136418a852c801f 0x123404b81010e12 0x1d4024401b8a86 0x10e01b86fc804f)) (q (w 0x5a026c0d50065 0x11e40148043019a 0x260568008802f 0x16b4008801706e9) (w 0x1dc0424017801e 0x12401b800d0116 0x7bc0684051807e 0x23c0448083010e))))))) (q (q (q (q (q (q (w 0x33c0398235049a 0x67c2cd80ad00a2 0x944229803f0432 0x1692029c0a5002e) (w 0x29400b8053030e 0x102c130869680a7 0xc3403084390832 0x12202fc003001e)) (q (w 0x11fc08e805f008a 0x1694049800f01b2 0x168c06c859b02b6 0x29400b845300a6) (w 0x1040644017801e 0x9943ac804c808b 0x12600181bd04c6 0x6d4031863100d1))) (q (q (w 0x2dc05e800701e6 0xc6c02183bf0052 0x4618684790022 0x442d68219033d) (w 0x168c2cd800f0676 0x4400e85a48023 0xd2008c59b0b46 0x177a00ec003012a)) (q (w 0x10341fb83dd0ffa 0xec139818d0dfe 0x150c005862f0652 0x129425181ed00ba) (w 0x1d4059812b0782 0x3400e8269010e 0x2a405e87590092 0x134a005c0790082)))) (q (q (q (w 0x19402e84d10036 0x38407180c300ce 0x13c01885ad0892 0x121425d84a50856) (w 0xdc01584410952 0xcd419d80a7003a 0x166433484a30b7e 0xe6c23f807901e2)) (q (w 0x56c2d280410152 0x166c00780170022 0x109400f800a801b 0xdc0068235047a) (w 0xc3419d80a7003a 0xc42d68041009e 0xbc144815b0b4a 0x1e407885990096))) (q (q (w 0x5c008800f08fe 0x8a005c0030b36 0x1c2006c31b044a 0x1eac23882db05c6) (w 0x116c1ad836f055a 0x13d42e985c1093a 0x68c1ce84ef09e2 0x135410c84490096)) (q (w 0x160b180048023 0x2b427c80250e6d 0x18ec03680e90b12 0x3b4002835106f2) (w 0x8e411b80110b32 0x15c2834005846a 0xe4c1fb84f30cb6 0x197431c82590732))))) (q (q (q (q (w 0x86402784490bda 0x112410c8217000a 0xc3419d800d0b5a 0x1142d18017009e) (w 0x1692002c00f0016 0x1142d1800500f6 0x162d5800f0016 0x2c401980590155)) (q (w 0x4a005c0030082 0x30c0bf872d0686 0x159c07080e3018a 0x165c2c9828b097a) (w 0x103c0fb81090daa 0x8ec1cd85a9000a 0x242cd80a9002a 0x42d280a5007e))) (q (q (w 0x26001800f0b5a 0xbfc15a827d0031 0x1420f817301be 0xc007833b06f6) (w 0x1b5c25686f6801b 0xcec17687670ada 0x46002840f001e 0x10c1dc825b0071)) (q (w 0x166c20f80d70676 0x1400485a900fa 0x3c2d6837b002a 0x4e00180010b4a) (w 0x4c187802d0021 0x3c2d680150012 0x82008c0010b4a 0xcec36b805b00aa)))) (q (q (q (w 0x21c11f4017801e 0x5bc35e80470ada 0x107c1f58463080e 0x5c0018005034a) (w 0x3b41da85990072 0x34021833b0022 0x542d4807d0b36 0x1420f800901ae)) (q (w 0x3c2d680010b4a 0x4f42cc400d8006 0x103c176830f0ece 0x740438015000a) (w 0x16940218007001a 0x2400785ad0002 0x7b421283a08023 0x4c07685990376))) (q (q (w 0x3400e80870022 0x35c03e859b015e 0x2400a85a9083e 0x10c003833b000a) (w 0x3c2d680010b4a 0x8d41eb40018006 0x166c056805100e6 0x141288219007a)) (q (w 0xfc00084530b52 0xca003c003014a 0x1aac101858f104e 0x41f6844908d2) (w 0x2600185a9000a 0x2b4039806b004d 0x241cd859b0492 0x29401f80070b46)))))) (q (q (w 0xfb422481ac800f 0xc4c2d480050002 0x1e00180070b4a 0x8642d185e30015) (w 0xe6c377859b0406 0xe94207806f0b0a 0x16a400083ed001e 0x18005000e)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h16 h27 h28 h36 h44 h52 h58 h59 h63 h64 h91 h100 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u43 := (R (R (R Z4130 u60 60) u107 107) u124 124)
  have u51 := (R (R (R Z4151 u60 60) u115 115) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2695236 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1496 u89 89) u125 125),Z2793,(R u1 Z3 1)⟩,⟨(R u65 Z434 65),(R u100 Z1753 100),(R (R Z3315 u124 124) u127 127),(R u65 Z434 65)⟩,⟨Z899,(R u100 Z2043 100),Z3641,Z899⟩,⟨(R u21 Z1142 21),(R Z2379 u78 78),Z3875,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u14 Z1520 14),Z2863,(R u65 Z65 65)⟩,⟨(R (R Z506 u76 76) u78 78),(R u100 Z1867 100),Z3410,(R (R Z506 u76 76) u78 78)⟩,⟨(R u51 Z946 51),(R Z2142 u58 58),Z3716,(R u51 Z946 51)⟩,⟨Z1197,Z2417,Z4068,Z1197⟩⟩,⟨⟨Z141,(R Z1574 u27 27),(R u57 Z2926 57),Z141⟩,⟨(R u14 Z619 14),(R u37 Z1911 37),Z3496,(R u14 Z619 14)⟩,⟨Z1037,(R u37 Z2281 37),Z3775,Z1037⟩,⟨Z1225,(R u57 (R u51 Z2490 51) 57),Z1225,Z1225⟩⟩,⟨⟨(R Z270 u5 5),Z1643,(R (R Z3184 u58 58) u64 64),(R Z270 u5 5)⟩,⟨(R Z747 u16 16),(R u37 Z1972 37),Z3568,(R Z747 u16 16)⟩,⟨(R u21 Z1085 21),(R u14 Z2342 14),Z3826,(R u21 Z1085 21)⟩,⟨Z1331,(R (R (R u51 Z2619 51) u52 52) u59 59),Z1331,Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u14 Z1506 14),(R Z2803 u117 117),(R u65 Z21 65)⟩,⟨(R u14 (R u12 Z460 12) 14),Z1765,Z3322,(R u14 (R u12 Z460 12) 14)⟩,⟨(R Z906 u17 17),(R u100 Z2049 100),Z3666,(R Z906 u17 17)⟩,⟨(R u85 Z1159 85),(R u43 Z2387 43),Z3879,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1537,(R Z2883 u64 64),(R u65 Z71 65)⟩,⟨(R u43 (R u12 Z519 12) 43),(R u37 Z1873 37),Z3436,(R u43 (R u12 Z519 12) 43)⟩,⟨(R u91 Z970 91),(R (R Z2164 u105 105) u122 122),Z3722,(R u91 Z970 91)⟩,⟨Z1202,(R (R Z2457 u16 16) u44 44),(R (R Z4145 u60 60) u124 124),Z1202⟩⟩,⟨⟨(R u12 Z155 12),(R u91 Z1585 91),(R u63 (R u57 Z3106 57) 63),(R u12 Z155 12)⟩,⟨Z656,(R u101 Z1934 101),Z3512,Z656⟩,⟨(R u21 Z1044 21),(R u37 Z2291 37),Z3782,(R u21 Z1044 21)⟩,⟨(R u57 Z1245 57),(R (R Z2563 u52 52) u58 58),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z332,Z1654,(R (R Z3206 u122 122) u125 125),Z332⟩,⟨Z775,(R u101 Z1996 101),Z3610,Z775⟩,⟨(R u85 Z1105 85),Z2346,Z3830,(R u85 Z1105 85)⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R Z2695 u115 115) u124 124),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u14 Z1512 14),(R u51 Z2812 51),(R u1 Z37 1)⟩,⟨(R u14 (R u12 Z472 12) 14),(R (R (R Z1817 u97 97) u107 107) u115 115),Z3328,(R u14 (R u12 Z472 12) 14)⟩,⟨Z924,(R u100 Z2056 100),Z3690,Z924⟩,⟨Z1187,(R u63 Z2392 63),Z3883,Z1187⟩⟩,⟨⟨(R u1 Z92 1),(R Z1547 u78 78),Z2900,(R u1 Z92 1)⟩,⟨(R (R Z560 u76 76) u107 107),(R u101 Z1891 101),Z3446,(R (R Z560 u76 76) u107 107)⟩,⟨Z992,(R u43 Z2188 43),Z3756,Z992⟩,⟨Z1216,(R (R (R Z2461 u16 16) u44 44) u64 64),Z1216,Z1216⟩⟩,⟨⟨(R u100 Z180 100),Z1606,(R u63 (R u57 Z3118 57) 63),(R u100 Z180 100)⟩,⟨(R u14 Z690 14),(R u101 Z1939 101),Z3521,(R u14 Z690 14)⟩,⟨(R u85 Z1066 85),Z2329,Z3787,(R u85 Z1066 85)⟩,⟨Z1305,(R (R Z2589 u113 113) u122 122),Z1305,Z1305⟩⟩,⟨⟨(R Z378 u16 16),Z1658,(R (R u63 (R Z3232 u59 59) 63) u64 64),(R Z378 u16 16)⟩,⟨Z823,Z2025,Z3615,Z823⟩,⟨(R u85 Z1110 85),Z2350,Z3835,(R u85 Z1110 85)⟩,⟨(R u91 Z1422 91),Z2766,(R u91 Z1422 91),(R u91 Z1422 91)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u14 Z1516 14),(R u63 (R u51 Z2823 51) 63),(R u1 Z45 1)⟩,⟨(R u14 Z477 14),(R u100 Z1859 100),Z3341,(R u14 Z477 14)⟩,⟨(R Z932 u81 81),Z2117,Z3710,(R Z932 u81 81)⟩,⟨Z1191,(R u63 (R u43 Z2399 43) 63),(R (R Z3915 u60 60) u124 124),Z1191⟩⟩,⟨⟨(R u65 Z118 65),(R u63 Z1562 63),Z2911,(R u65 Z118 65)⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u37 Z1906 37),Z3458,(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3761,(R (R Z1014 u28 28) u52 52)⟩,⟨Z1221,Z2483,Z1221,Z1221⟩⟩,⟨⟨Z247,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z3180 u58 58) u64 64),Z247⟩,⟨(R (R u14 Z694 14) u16 16),(R u37 Z1959 37),Z3557,(R (R u14 Z694 14) u16 16)⟩,⟨(R u21 Z1078 21),(R u14 Z2336 14),Z3810,(R u21 Z1078 21)⟩,⟨(R Z1313 u58 58),(R u51 Z2606 51),(R Z1313 u58 58),(R Z1313 u58 58)⟩⟩,⟨⟨Z403,(R (R Z1734 u33 33) u36 36),Z3304,Z403⟩,⟨Z894,(R Z2032 u36 36),Z3619,Z894⟩,⟨(R u21 Z1131 21),Z2366,Z3866,(R u21 Z1131 21)⟩,⟨(R u21 Z1449 21),Z2771,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1500,Z2794,(R u1 Z5 1)⟩,⟨(R u65 Z437 65),(R u100 Z1754 100),Z3317,(R u65 Z437 65)⟩,⟨Z900,(R u100 Z2044 100),Z3661,Z900⟩,⟨(R u21 Z1144 21),Z2382,Z3876,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1527,Z2875,(R u65 Z68 65)⟩,⟨(R (R Z507 u76 76) u78 78),(R u100 Z1868 100),Z3432,(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z957 u17 17) u27 27),Z2156,Z3718,(R (R Z957 u17 17) u27 27)⟩,⟨Z1199,(R (R Z2434 u107 107) u127 127),(R (R Z4076 u60 60) u124 124),Z1199⟩⟩,⟨⟨(R u12 Z146 12),(R u91 Z1580 91),(R u57 Z2927 57),(R u12 Z146 12)⟩,⟨(R u14 Z621 14),(R u37 Z1913 37),Z3501,(R u14 Z621 14)⟩,⟨Z1039,(R u37 Z2284 37),Z3776,Z1039⟩,⟨Z1226,Z2541,Z1226,Z1226⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1646,Z3199,(R (R Z298 u69 69) u78 78)⟩,⟨(R Z749 u16 16),(R u37 Z1974 37),Z3569,(R Z749 u16 16)⟩,⟨(R u21 Z1086 21),Z2343,Z3827,(R u21 Z1086 21)⟩,⟨(R (R Z1336 u89 89) u122 122),(R u100 Z2685 100),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1507,(R Z2804 u117 117),(R u65 Z25 65)⟩,⟨(R u12 Z462 12),(R u51 (R u43 Z1782 43) 51),Z3323,(R u12 Z462 12)⟩,⟨(R Z908 u17 17),Z2051,Z3668,(R Z908 u17 17)⟩,⟨(R u85 Z1170 85),(R u63 (R u43 Z2388 43) 63),Z3880,(R u85 Z1170 85)⟩⟩,⟨⟨Z88,Z1539,(R (R Z2884 u52 52) u64 64),Z88⟩,⟨(R u43 (R u12 Z521 12) 43),(R u37 Z1875 37),Z3437,(R u43 (R u12 Z521 12) 43)⟩,⟨(R u91 Z979 91),(R (R Z2166 u105 105) u122 122),Z3724,(R u91 Z979 91)⟩,⟨Z1213,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z4162 u60 60) u124 124),Z1213⟩⟩,⟨⟨(R u12 Z158 12),Z1587,(R u57 Z3111 57),(R u12 Z158 12)⟩,⟨(R u14 Z681 14),(R u101 Z1936 101),Z3514,(R u14 Z681 14)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z2296 37),Z3783,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1256 u17 17) u27 27),(R (R Z2565 u52 52) u58 58),(R (R Z1256 u17 17) u27 27),(R (R Z1256 u17 17) u27 27)⟩⟩,⟨⟨Z334,Z1655,(R (R Z3207 u122 122) u125 125),Z334⟩,⟨Z811,Z2009,Z3611,Z811⟩,⟨(R u85 Z1106 85),(R u14 Z2347 14),Z3831,(R u85 Z1106 85)⟩,⟨(R Z1340 u122 122),Z2753,(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1513,(R u51 Z2813 51),(R u1 Z38 1)⟩,⟨(R u12 Z473 12),(R u100 Z1851 100),Z3331,(R u12 Z473 12)⟩,⟨Z927,(R u57 (R u43 Z2067 43) 57),Z3694,Z927⟩,⟨Z1188,(R u63 (R u43 Z2394 43) 63),Z3884,Z1188⟩⟩,⟨⟨(R u1 Z104 1),(R Z1550 u78 78),Z2906,(R u1 Z104 1)⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R u101 Z1895 101),Z3449,(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1001,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3758,Z1001⟩,⟨Z1217,Z2462,Z1217,Z1217⟩⟩,⟨⟨(R u100 Z183 100),Z1608,Z3158,(R u100 Z183 100)⟩,⟨(R u14 Z691 14),(R u101 Z1940 101),Z3524,(R u14 Z691 14)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2332,Z3789,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R Z2591 u113 113) u122 122),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R Z379 u16 16),Z1712,(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z379 u16 16)⟩,⟨(R (R Z824 u76 76) u78 78),Z2026,Z3616,(R (R Z824 u76 76) u78 78)⟩,⟨(R u85 Z1111 85),Z2356,Z3837,(R u85 Z1111 85)⟩,⟨(R u91 Z1425 91),Z2767,(R u91 Z1425 91),(R u91 Z1425 91)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u14 Z1517 14),Z2842,(R u65 Z62 65)⟩,⟨(R u14 Z478 14),(R u100 Z1862 100),Z3375,(R u14 Z478 14)⟩,⟨(R Z934 u81 81),(R (R Z2138 u44 44) u58 58),Z3712,(R Z934 u81 81)⟩,⟨Z1193,(R u63 (R u43 Z2401 43) 63),(R (R Z3978 u60 60) u124 124),Z1193⟩⟩,⟨⟨(R u65 Z125 65),(R u63 Z1563 63),(R u57 Z2923 57),(R u65 Z125 65)⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u37 Z1907 37),Z3460,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u100 Z2260 100),Z3762,(R (R Z1015 u28 28) u52 52)⟩,⟨Z1222,Z2485,Z1222,Z1222⟩⟩,⟨⟨(R u14 Z258 14),(R (R Z1630 u16 16) u64 64),(R (R Z3181 u58 58) u64 64),(R u14 Z258 14)⟩,⟨(R (R u14 Z697 14) u16 16),(R u37 Z1961 37),Z3563,(R (R u14 Z697 14) u16 16)⟩,⟨(R u21 Z1080 21),(R u14 Z2339 14),Z3816,(R u21 Z1080 21)⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R (R u51 Z2615 51) u52 52) u59 59),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z404,(R (R Z1735 u33 33) u36 36),Z3305,Z404⟩,⟨Z896,(R Z2033 u36 36),Z3620,Z896⟩,⟨(R u21 Z1133 21),Z2367,Z3868,(R u21 Z1133 21)⟩,⟨(R u21 Z1467 21),(R Z2776 u53 53),(R u21 Z1467 21),(R u21 Z1467 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1501,Z2797,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R (R Z455 u89 89) u105 105),Z1755,Z3318,(R (R Z455 u89 89) u105 105)⟩,⟨Z901,Z2045,Z3663,Z901⟩,⟨(R u85 Z1156 85),(R u43 Z2383 43),Z3877,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1530,(R (R Z2880 u52 52) u64 64),(R u65 Z69 65)⟩,⟨Z512,(R u100 Z1869 100),Z3433,Z512⟩,⟨(R u91 Z967 91),Z2158,Z3719,(R u91 Z967 91)⟩,⟨Z1200,Z2435,(R (R Z4121 u60 60) u124 124),Z1200⟩⟩,⟨⟨(R u12 Z149 12),Z1582,(R u57 Z2928 57),(R u12 Z149 12)⟩,⟨(R u14 Z622 14),(R u37 Z1915 37),Z3508,(R u14 Z622 14)⟩,⟨Z1040,(R u37 Z2285 37),Z3778,Z1040⟩,⟨Z1228,Z2551,Z1228,Z1228⟩⟩,⟨⟨Z308,Z1649,Z3204,Z308⟩,⟨Z772,(R u101 Z1985 101),Z3570,Z772⟩,⟨Z1102,(R u14 Z2344 14),Z3828,Z1102⟩,⟨(R (R Z1337 u89 89) u122 122),(R u100 Z2689 100),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u14 Z1510 14),Z2806,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u14 (R u12 Z470 12) 14),(R u51 (R u43 Z1785 43) 51),Z3325,(R u14 (R u12 Z470 12) 14)⟩,⟨Z920,(R u100 Z2054 100),Z3670,Z920⟩,⟨Z1180,(R u43 Z2389 43),Z3881,Z1180⟩⟩,⟨⟨(R u1 Z89 1),Z1541,(R (R Z2885 u52 52) u64 64),(R u1 Z89 1)⟩,⟨(R u91 Z550 91),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3439,(R u91 Z550 91)⟩,⟨Z989,(R (R Z2167 u105 105) u122 122),Z3735,Z989⟩,⟨Z1214,(R (R Z2459 u16 16) u64 64),(R (R Z4165 u60 60) u124 124),Z1214⟩⟩,⟨⟨(R u100 Z174 100),(R u91 Z1591 91),(R u57 Z3112 57),(R u100 Z174 100)⟩,⟨(R u14 Z688 14),(R u101 Z1937 101),Z3515,(R u14 Z688 14)⟩,⟨(R u85 Z1060 85),Z2299,Z3784,(R u85 Z1060 85)⟩,⟨Z1288,Z2580,Z1288,Z1288⟩⟩,⟨⟨Z335,Z1656,(R (R Z3209 u122 122) u125 125),Z335⟩,⟨Z812,Z2011,Z3613,Z812⟩,⟨(R u85 Z1107 85),(R u14 Z2348 14),Z3832,(R u85 Z1107 85)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z2764,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u14 Z1514 14),(R u63 Z2814 63),(R u1 Z39 1)⟩,⟨(R u12 Z474 12),(R u100 Z1852 100),Z3337,(R u12 Z474 12)⟩,⟨Z929,(R u57 (R u43 Z2076 43) 57),Z3707,Z929⟩,⟨Z1189,(R u43 Z2395 43),Z3885,Z1189⟩⟩,⟨⟨(R u65 Z116 65),Z1553,Z2908,(R u65 Z116 65)⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3454,(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3759,(R (R Z1011 u28 28) u52 52)⟩,⟨Z1218,Z2481,Z1218,Z1218⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z1627 u16 16) u28 28),Z3166,(R u100 Z186 100)⟩,⟨(R (R u14 Z692 14) u16 16),Z1957,Z3525,(R (R u14 Z692 14) u16 16)⟩,⟨Z1076,(R u14 Z2333 14),Z3791,Z1076⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R Z2592 u113 113) u122 122),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z401,Z1729,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z401⟩,⟨(R (R Z825 u76 76) u78 78),Z2027,Z3617,(R (R Z825 u76 76) u78 78)⟩,⟨Z1129,Z2358,Z3854,Z1129⟩,⟨Z1431,Z2768,Z1431,Z1431⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1518,(R (R (R Z2858 u115 115) u117 117) u127 127),(R u65 Z63 65)⟩,⟨Z495,(R u100 Z1865 100),Z3395,Z495⟩,⟨Z936,(R (R Z2140 u44 44) u58 58),Z3713,Z936⟩,⟨Z1194,(R u63 Z2402 63),(R (R Z4031 u60 60) u124 124),Z1194⟩⟩,⟨⟨(R u65 Z129 65),(R u63 Z1569 63),(R u57 Z2924 57),(R u65 Z129 65)⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u37 Z1908 37),Z3467,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨Z1027,(R (R (R Z2272 u76 76) u107 107) u124 124),Z3763,Z1027⟩,⟨Z1223,Z2486,Z1223,Z1223⟩⟩,⟨⟨(R u14 Z261 14),(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z3182 u64 64),(R u14 Z261 14)⟩,⟨Z724,(R u37 Z1969 37),Z3564,Z724⟩,⟨(R u21 Z1081 21),Z2340,Z3817,(R u21 Z1081 21)⟩,⟨Z1326,(R (R (R u51 Z2616 51) u52 52) u59 59),Z1326,Z1326⟩⟩,⟨⟨Z406,(R u100 Z1749 100),Z3306,Z406⟩,⟨Z897,(R Z2034 u36 36),Z3632,Z897⟩,⟨(R u21 Z1140 21),Z2369,Z3873,(R u21 Z1140 21)⟩,⟨(R u85 Z1475 85),(R Z2777 u53 53),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u14 Z1503 14),(R Z2802 u117 117),(R u65 Z19 65)⟩,⟨Z459,(R Z1763 u97 97),Z3321,Z459⟩,⟨Z903,(R u100 Z2048 100),Z3665,Z903⟩,⟨(R u85 Z1157 85),(R u63 Z2385 63),Z3878,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1533,(R (R Z2881 u52 52) u64 64),(R u65 Z70 65)⟩,⟨(R u43 (R u12 Z516 12) 43),(R u100 Z1870 100),Z3434,(R u43 (R u12 Z516 12) 43)⟩,⟨Z968,Z2161,Z3721,Z968⟩,⟨Z1201,Z2437,(R (R Z4138 u60 60) u124 124),Z1201⟩⟩,⟨⟨(R u12 Z152 12),(R u91 Z1584 91),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u12 Z152 12)⟩,⟨(R Z644 u5 5),(R u101 Z1933 101),Z3509,(R Z644 u5 5)⟩,⟨Z1041,(R u37 Z2287 37),Z3780,Z1041⟩,⟨(R u57 Z1242 57),(R (R Z2562 u52 52) u58 58),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z309,Z1653,(R (R Z3205 u122 122) u125 125),Z309⟩,⟨Z773,(R u101 Z1995 101),Z3608,Z773⟩,⟨(R u85 Z1103 85),(R u14 Z2345 14),Z3829,(R u85 Z1103 85)⟩,⟨(R (R Z1338 u89 89) u122 122),(R u100 Z2692 100),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1511,(R u63 (R u51 Z2811 51) 63),(R u1 Z36 1)⟩,⟨(R u14 (R u12 Z471 12) 14),(R u100 Z1798 100),Z3327,(R u14 (R u12 Z471 12) 14)⟩,⟨Z923,(R u100 Z2055 100),Z3689,Z923⟩,⟨Z1182,(R u63 Z2390 63),Z3882,Z1182⟩⟩,⟨⟨(R u1 Z91 1),Z1544,Z2892,(R u1 Z91 1)⟩,⟨(R u91 Z555 91),(R u101 Z1889 101),Z3445,(R u91 Z555 91)⟩,⟨Z990,(R (R Z2168 u105 105) u122 122),Z3746,Z990⟩,⟨Z1215,(R (R (R Z2460 u16 16) u44 44) u64 64),Z1215,Z1215⟩⟩,⟨⟨(R u100 Z177 100),(R u91 Z1596 91),(R u63 (R u57 Z3117 57) 63),(R u100 Z177 100)⟩,⟨(R u14 Z689 14),(R u101 Z1938 101),Z3519,(R u14 Z689 14)⟩,⟨(R u85 Z1062 85),(R (R Z2325 u105 105) u125 125),Z3786,(R u85 Z1062 85)⟩,⟨Z1293,(R (R Z2588 u113 113) u122 122),Z1293,Z1293⟩⟩,⟨⟨Z365,Z1657,(R Z3210 u122 122),Z365⟩,⟨Z813,Z2019,Z3614,Z813⟩,⟨(R u85 Z1109 85),(R u14 Z2349 14),Z3833,(R u85 Z1109 85)⟩,⟨(R u91 Z1421 91),Z2765,(R u91 Z1421 91),(R u91 Z1421 91)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1515,(R u63 Z2815 63),(R u1 Z44 1)⟩,⟨(R u12 Z475 12),(R u100 Z1858 100),Z3339,(R u12 Z475 12)⟩,⟨(R Z930 u81 81),(R u57 (R u43 Z2080 43) 57),Z3708,(R Z930 u81 81)⟩,⟨Z1190,(R u63 Z2398 63),Z3886,Z1190⟩⟩,⟨⟨(R u65 Z117 65),(R u63 Z1557 63),Z2910,(R u65 Z117 65)⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1905,Z3456,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3760,(R (R Z1013 u28 28) u52 52)⟩,⟨Z1219,Z2482,Z1219,Z1219⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z1628 u28 28) u64 64),(R (R Z3179 u58 58) u64 64),(R Z188 u76 76)⟩,⟨(R (R u14 Z693 14) u16 16),Z1958,Z3528,(R (R u14 Z693 14) u16 16)⟩,⟨(R u21 Z1077 21),Z2335,Z3792,(R u21 Z1077 21)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2593 u122 122),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z402,Z1732,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z402⟩,⟨Z883,Z2031,Z3618,Z883⟩,⟨(R u21 Z1130 21),Z2361,Z3861,(R u21 Z1130 21)⟩,⟨(R (R Z1446 u76 76) u124 124),Z2770,(R (R Z1446 u76 76) u124 124),(R (R Z1446 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u14 Z1519 14),Z2859,(R u65 Z64 65)⟩,⟨Z505,(R u100 Z1866 100),Z3399,Z505⟩,⟨(R u51 Z943 51),(R (R Z2141 u44 44) u58 58),Z3715,(R u51 Z943 51)⟩,⟨Z1196,Z2412,(R (R Z4047 u60 60) u124 124),Z1196⟩⟩,⟨⟨(R u65 Z130 65),(R u63 Z1573 63),(R u57 Z2925 57),(R u65 Z130 65)⟩,⟨Z618,(R u37 Z1910 37),Z3495,Z618⟩,⟨Z1036,(R u37 Z2278 37),Z3764,Z1036⟩,⟨Z1224,Z2487,Z1224,Z1224⟩⟩,⟨⟨(R u14 Z262 14),(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z3183 u58 58),(R u14 Z262 14)⟩,⟨(R Z746 u16 16),(R u37 Z1970 37),Z3566,(R Z746 u16 16)⟩,⟨(R u21 Z1082 21),Z2341,Z3823,(R u21 Z1082 21)⟩,⟨Z1328,(R (R (R u51 Z2618 51) u52 52) u59 59),Z1328,Z1328⟩⟩,⟨⟨Z429,(R u100 Z1752 100),Z3310,Z429⟩,⟨Z898,(R u100 Z2042 100),Z3635,Z898⟩,⟨(R u21 Z1141 21),Z2372,Z3874,(R u21 Z1141 21)⟩,⟨(R u85 Z1481 85),Z2790,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
