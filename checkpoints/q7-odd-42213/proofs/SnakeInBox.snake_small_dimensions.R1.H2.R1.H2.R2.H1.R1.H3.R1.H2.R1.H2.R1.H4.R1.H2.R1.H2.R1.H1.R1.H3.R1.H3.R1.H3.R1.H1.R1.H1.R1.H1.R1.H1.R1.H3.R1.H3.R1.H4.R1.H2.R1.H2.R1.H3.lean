import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s2711031 : Store4 := (node (node (node (node (node (lf 155653) (lf 483375) (lf 50583239688212) (lf 3342685)) (node (lf 918828891648401540) (lf 1482805) (lf 59930162520133) (lf 16644333688)) (node (lf 10268893331) (lf 12953575611) (lf 131407143362735) (lf 2064579)) (node (lf 1318945) (lf 118211393151111) (lf 3318163) (lf 1318945))) (node (node (lf 4630585349) (lf 4094009381) (lf 119311441764505) (lf 3219847)) (node (lf 7674638256168252850312) (lf 12752183446) (lf 131407143297191) (lf 2064552)) (node (lf 1253401) (lf 1581121) (lf 2072825) (lf 16913186902)) (node (lf 319523) (lf 1794243) (lf 3211553) (lf 319523))) (node (node (lf 4764917767) (lf 7449468967) (lf 6241820749) (lf 16912613392)) (node (lf 46732801122323) (lf 1548349) (lf 991337) (lf 13087719478)) (node (lf 155037179789339) (lf 1153027620231151792) (lf 17249050813) (lf 17046683755)) (node (lf 8412490009117514285188) (lf 7449731143) (lf 3309867) (lf 8412490009117514285188))) (node (node (lf 1677860873) (lf 4362477615) (lf 140202699612375) (lf 139648178307096)) (node (lf 117108257235077) (lf 12685058221) (lf 13429720636300764741676) (lf 15772155968)) (node (lf 990895282853200020) (lf 5704818693) (lf 1153061708313116862) (lf 990895282853200020)) (node (lf 8486322024707295297670) (lf 14027440272) (lf 3162439) (lf 8486322024707295297670)))) (node (node (node (lf 1204357) (lf 1532077) (lf 51682885648454) (lf 3342687)) (node (lf 11745222791) (lf 32988906012692) (lf 486445941139456068) (lf 12080971828)) (node (lf 12282175639) (lf 140200686117047) (lf 1144045712696787118) (lf 125358553464916)) (node (lf 4362346513) (lf 4765294601) (lf 3326217) (lf 4362346513))) (node (node (lf 9463472261) (lf 12685025453) (lf 136354006204568) (lf 83572547584016)) (node (lf 3422724115) (lf 4228358203) (lf 127558852591782) (lf 12080144436)) (node (lf 18143619751945) (lf 35738221944865) (lf 2072805) (lf 136354743648356)) (node (lf 1351717) (lf 6241755205) (lf 3227941) (lf 1351717))) (node (node (lf 13355786375) (lf 11879702695) (lf 14832804045) (lf 98966247473176)) (node (lf 46732801122309) (lf 1423171021246464044) (lf 136355080093924) (lf 126456051843126)) (node (lf 14698111123) (lf 1153027620096835744) (lf 69827243663423) (lf 17047715966)) (node (lf 56628540137479) (lf 495447641359433742) (lf 3244337) (lf 56628540137479))) (node (node (lf 92919001325703) (lf 106114751783081) (lf 14967038159) (lf 12886237248)) (node (lf 14295670933) (lf 1564735) (lf 1957999) (lf 14227767363)) (node (lf 12819062935) (lf 97926681115943859833552900) (lf 141304358969537) (lf 12819062935)) (node (lf 128104984289447) (lf 5704933395) (lf 3342663) (lf 128104984289447)))) (node (node (node (lf 1335431) (lf 1925295) (lf 122610110881991) (lf 3342691)) (node (lf 1187857) (lf 1499191) (lf 1062977070777794724) (lf 1597608)) (node (lf 118209782161559) (lf 12819325111) (lf 7248609328) (lf 136353669906516)) (node (lf 1581217) (lf 6979878920) (lf 3326229) (lf 1581217))) (node (node (lf 11074117765) (lf 15906218125) (lf 6376087635) (lf 105562780467216)) (node (lf 3025491222364862709779) (lf 4228341811) (lf 66527500755045) (lf 125356405981236)) (node (lf 17593863929864) (lf 35738154827808) (lf 1876149) (lf 15772467302)) (node (lf 10773132750418740527108) (lf 14027432133) (lf 3211559) (lf 10773132750418740527108))) (node (node (lf 13355901063) (lf 12819226791) (lf 1826911) (lf 116558433779736)) (node (lf 99516071190675) (lf 12685107381) (lf 909419) (lf 16912924726)) (node (lf 14832328845) (lf 680003) (lf 69827176546366) (lf 14832328845)) (node (lf 96218610196615) (lf 14027448463) (lf 3277117) (lf 96218610196615))) (node (node (lf 92919001391241) (lf 97318390276241) (lf 6376103969) (lf 14228414548)) (node (lf 30238247673863) (lf 69823350956087) (lf 8523735119) (lf 15302418532)) (node (lf 12819030159) (lf 6912860231) (lf 141304157634752) (lf 12819030159)) (node (lf 792726454291169416) (lf 1744981) (lf 3260747) (lf 792726454291169416)))) (node (node (node (lf 873787397950718084) (lf 1417261) (lf 999917878962077846) (lf 3285391)) (node (lf 114908697043081) (lf 30239925518358) (lf 495453140528414790) (lf 15436415078)) (node (lf 12282159239) (lf 140200551833775) (lf 811091) (lf 126458199326806)) (node (lf 10805780625) (lf 1679555) (lf 3293463) (lf 10805780625))) (node (node (lf 1543577607) (lf 4228259887) (lf 14967070875) (lf 125353990062096)) (node (lf 84672462880915) (lf 12819341499) (lf 8121032807) (lf 136351522422836)) (node (lf 972865490711134356) (lf 106115557105825) (lf 8523833435) (lf 16643981419)) (node (lf 125905692598437) (lf 15906480269) (lf 3162411) (lf 125905692598437))) (node (node (lf 1140924423) (lf 16040583343) (lf 8523604055) (lf 10201423896)) (node (lf 10268876933) (lf 139101174472885) (lf 1958123) (lf 116561118134336)) (node (lf 14832607381) (lf 1613893) (lf 141304358887615) (lf 14832607381)) (node (lf 127004935774343) (lf 16040845519) (lf 3277119) (lf 127004935774343))) (node (node (lf 13758505101) (lf 3959857203) (lf 753696) (lf 15436374118)) (node (lf 47832446984199) (lf 11732417495893935570990) (lf 69826438291503) (lf 1925315)) (node (lf 999887088542466190) (lf 56630687948871) (lf 3227907) (lf 999887088542466190)) (node (lf 1044931881915957384) (lf 51132995510293) (lf 3277139) (lf 1044931881915957384))))) (node (node (node (node (lf 155655) (lf 10994736881380318609442) (lf 990910679573102740) (lf 3211615)) (node (lf 9731956871) (lf 33538661834773) (lf 59930162520101) (lf 2064419)) (node (lf 100615582834835) (lf 140200686117051) (lf 140203773255855) (lf 17046683715)) (node (lf 35736342700049) (lf 127008023044231) (lf 3326211) (lf 35736342700049))) (node (node (lf 2483200005) (lf 7315234853) (lf 136903762043033) (lf 3277179)) (node (lf 7674638256168252833928) (lf 12282282134) (lf 130857454854342) (lf 17047027838)) (node (lf 18143619768341) (lf 35738356260913) (lf 2040037) (lf 139652339056726)) (node (lf 811043) (lf 1925339) (lf 3326241) (lf 811043))) (node (node (lf 4765048839) (lf 4228243471) (lf 1567303803656110156) (lf 139647641436176)) (node (lf 29138736029701) (lf 35738222026805) (lf 128108608659625) (lf 116560447045686)) (node (lf 1269907) (lf 1153027620231151776) (lf 1153060608667254972) (lf 17047576702)) (node (lf 8412526040113556504708) (lf 5302181903) (lf 3326251) (lf 8412526040113556504708))) (node (node (lf 9739988966106397196292) (lf 4362477613) (lf 14967070935) (lf 1376419)) (node (lf 117110136316053) (lf 16980091061) (lf 139104127590573) (lf 136352327729216)) (node (lf 990895282853200012) (lf 55531042086981) (lf 140203706269886) (lf 990895282853200012)) (node (lf 97318121824421) (lf 14027423888) (lf 3211591) (lf 97318121824421)))) (node (node (node (lf 1335429) (lf 1925293) (lf 51682885648406) (lf 3162467)) (node (lf 13892706439) (lf 29140413874196) (lf 486445941139456036) (lf 12215189558)) (node (lf 14429659287) (lf 12953575599) (lf 7382859880) (lf 126458065109076)) (node (lf 1297071879269580816) (lf 6979895364) (lf 3178765) (lf 1297071879269580816))) (node (node (lf 10000343173) (lf 12684992677) (lf 6376104027) (lf 10939924496)) (node (lf 5570207763) (lf 4094124083) (lf 130857387475110) (lf 13087703092)) (node (lf 17593863946260) (lf 35738289143856) (lf 2072789) (lf 16913301604)) (node (lf 29140078338053) (lf 7315497029) (lf 3309861) (lf 29140078338053))) (node (node (lf 11208351879) (lf 12819243183) (lf 16980353237) (lf 100065759117336)) (node (lf 10182836929063844724740) (lf 106115557187765) (lf 136355080077480) (lf 12214689846)) (node (lf 10403094669) (lf 1597507) (lf 69827243532351) (lf 10403094669)) (node (lf 10846928735012479320070) (lf 14027448519) (lf 3309873) (lf 10846928735012479320070))) (node (node (lf 84122371432581) (lf 97318524493969) (lf 17114587351) (lf 1335363)) (node (lf 1237015) (lf 35738356244535) (lf 8523735143) (lf 14228676692)) (node (lf 14966546583) (lf 1026937276495052932) (lf 141304224751809) (lf 14966546583)) (node (lf 128104447402121) (lf 6107619411) (lf 3162443) (lf 128104447402121)))) (node (node (node (lf 1597575) (lf 1532067) (lf 122610110881943) (lf 3309933)) (node (lf 26940249612297) (lf 34638307581975) (lf 1892455) (lf 14228455508)) (node (lf 12282159251) (lf 140200551866551) (lf 1007715) (lf 16913170516)) (node (lf 10805780625) (lf 647245) (lf 3211543) (lf 10805780625))) (node (node (lf 11074183301) (lf 8707709976289488437388) (lf 8255168603) (lf 13087408144)) (node (lf 10134659219) (lf 4228341787) (lf 7047274597) (lf 126455917625396)) (node (lf 119307280490633) (lf 106115691421873) (lf 1745077) (lf 136354877866086)) (node (lf 10773348923200854310916) (lf 14832771277) (lf 3227943) (lf 10773348923200854310916))) (node (node (lf 13356032135) (lf 11745419407) (lf 6376087639) (lf 117657945423896)) (node (lf 117108257235091) (lf 16980091067) (lf 876643) (lf 139650191573046)) (node (lf 14832607387) (lf 811075) (lf 69827176415294) (lf 14832607387)) (node (lf 127005338443943) (lf 14966972615) (lf 3309885) (lf 127005338443943))) (node (node (lf 1206988890464952324) (lf 106114751766673) (lf 770140) (lf 14362632278)) (node (lf 47830433718279) (lf 69823350956079) (lf 8523735087) (lf 15436636262)) (node (lf 14966841495) (lf 6912925767) (lf 3162371) (lf 14966841495)) (node (lf 1044931881915957412) (lf 51132995625029) (lf 3293515) (lf 1044931881915957412)))) (node (node (node (lf 1089541) (lf 3288703013) (lf 122060287959190) (lf 3342703)) (node (lf 114910844559501) (lf 34088551759894) (lf 495453140528414758) (lf 1376363)) (node (lf 14429642887) (lf 17114325175) (lf 811059) (lf 14362173526)) (node (lf 12953329817) (lf 1925325) (lf 3326231) (lf 12953329817))) (node (node (lf 2617319431) (lf 7449485359) (lf 122060556427418) (lf 126453501706256)) (node (lf 1220629) (lf 12685107355) (lf 8121032805) (lf 16912908340)) (node (lf 972861642219094152) (lf 141300197728433) (lf 8523833403) (lf 16644923512)) (node (lf 99517145063557) (lf 8707854109071898083468) (lf 3195179) (lf 99517145063557))) (node (node (lf 1677795335) (lf 16040452239) (lf 8523604047) (lf 15771828248)) (node (lf 12147957909) (lf 12953559213) (lf 1941613) (lf 117660629778496)) (node (lf 14832607373) (lf 5704884293) (lf 140754603065566) (lf 14832607373)) (node (lf 127005875364007) (lf 16040714383) (lf 3326271) (lf 127005875364007))) (node (node (lf 11610988677) (lf 3557187603) (lf 6913040483) (lf 1335403)) (node (lf 10256632912558071889926) (lf 11732696719620923932718) (lf 110621361574202983892762670) (lf 16643981379)) (node (lf 999903581619568790) (lf 56630687883271) (lf 3252619) (lf 999903581619568790)) (node (lf 1044931881915941000) (lf 50583239802948) (lf 3178845) (lf 1044931881915941000))))) (node (node (node (node (lf 9518817198302440767492) (lf 1433773) (lf 1761367) (lf 3244383)) (node (lf 11745239183) (lf 33538661720085) (lf 55531981545509) (lf 2064547)) (node (lf 118207768879251) (lf 106115691372719) (lf 1144045712696983726) (lf 17047249022)) (node (lf 2214797329) (lf 963883583311200390) (lf 3350935) (lf 2214797329))) (node (node (lf 4630683653) (lf 7315365933) (lf 136903762026649) (lf 3309947)) (node (lf 1204243) (lf 104465886920854) (lf 130857454854310) (lf 100067638165556)) (node (lf 13745439023113) (lf 35738356260897) (lf 2040021) (lf 15301697636)) (node (lf 1351843) (lf 1053962173398220994) (lf 3178789) (lf 1351843))) (node (node (lf 10134560903) (lf 7449600047) (lf 14832853205) (lf 10939990040)) (node (lf 46730922074117) (lf 35738221977645) (lf 136904835915945) (lf 117659958689846)) (node (lf 1532059) (lf 9445602264933595480224) (lf 2089087) (lf 16913465464)) (node (lf 1368103) (lf 7449862223) (lf 3178801) (lf 1368103))) (node (node (lf 84122371432583) (lf 4362477585) (lf 17114587355) (lf 12080930868)) (node (lf 12147925125) (lf 16980091053) (lf 139104127393965) (lf 16913006656)) (node (lf 990895282853150860) (lf 46734412128261) (lf 141304359002361) (lf 990895282853150860)) (node (lf 128104447402149) (lf 5839167571) (lf 3227975) (lf 128104447402149)))) (node (node (node (lf 1597573) (lf 1433763) (lf 47834259308566) (lf 3195235)) (node (lf 13892968591) (lf 32988905898004) (lf 468429893160960036) (lf 12886278208)) (node (lf 100615582834823) (lf 140200686117039) (lf 60480388137008) (lf 14227955796)) (node (lf 1319065) (lf 57179302821896) (lf 3178773) (lf 1319065))) (node (node (lf 11074084997) (lf 11611185293) (lf 6241869907) (lf 98965710602256)) (node (lf 1812127763) (lf 4094124059) (lf 1908841) (lf 116560312827956)) (node (lf 13745371906056) (lf 35738289143840) (lf 2072757) (lf 139653278580836)) (node (lf 55528894341157) (lf 7315628109) (lf 3326245) (lf 55528894341157))) (node (node (lf 13355835527) (lf 11879702671) (lf 16980353229) (lf 105563317338136)) (node (lf 10182981044251920580612) (lf 12953559227) (lf 1925227) (lf 15772074038)) (node (lf 12684845205) (lf 565315) (lf 69826438225983) (lf 12684845205)) (node (lf 10847144907794593103878) (lf 14966989007) (lf 3326257) (lf 10847144907794593103878))) (node (node (lf 92918464454789) (lf 106114751783057) (lf 17114587343) (lf 1597603)) (node (lf 30238247673875) (lf 69823350956091) (lf 7449927759) (lf 14362001475)) (node (lf 12819062927) (lf 1630279) (lf 141304291885304) (lf 12819062927)) (node (lf 128104984289445) (lf 5839151123) (lf 3195211) (lf 128104984289445)))) (node (node (node (lf 1335443) (lf 1925307) (lf 119311441649815) (lf 3342701)) (node (lf 97316511015049) (lf 34088551858214) (lf 56631493189671) (lf 14362673238)) (node (lf 14429642899) (lf 17114325179) (lf 1007699) (lf 139652204838996)) (node (lf 12953329817) (lf 12175328519692063703106) (lf 3227927) (lf 12953329817))) (node (node (lf 7231862348606289805445) (lf 1433647) (lf 6376087579) (lf 116557896908816)) (node (lf 10403094675) (lf 8254906427) (lf 8121032807) (lf 12080472116)) (node (lf 720660063086346376) (lf 106115691323553) (lf 2039929) (lf 16913317990)) (node (lf 99517413531813) (lf 15906513101) (lf 3309863) (lf 99517413531813))) (node (node (lf 7305658333200028598407) (lf 16040452263) (lf 8523604059) (lf 125354526933016)) (node (lf 12147925139) (lf 106115557138605) (lf 1007723) (lf 12885450816)) (node (lf 12684796045) (lf 1614019) (lf 69826371108926) (lf 12684796045)) (node (lf 100616656707719) (lf 16040714439) (lf 3326269) (lf 100616656707719))) (node (node (lf 9731940485) (lf 106114751733905) (lf 6308986912) (lf 15301640227)) (node (lf 47832447000599) (lf 69823216705591) (lf 7449731119) (lf 1925187)) (node (lf 14966841487) (lf 5839052807) (lf 3187075) (lf 14966841487)) (node (lf 8560081976655523119240) (lf 51132995624981) (lf 3342667) (lf 8560081976655523119240)))) (node (node (node (lf 1409359877) (lf 4094042157) (lf 118761685827734) (lf 3252619)) (node (lf 6493974569610265067656) (lf 104465886920854) (lf 468430992672604198) (lf 1925288)) (node (lf 14429905047) (lf 17114325167) (lf 679987) (lf 15772336214)) (node (lf 12953329809) (lf 1695939) (lf 3195163) (lf 12953329809))) (node (node (lf 4764803079) (lf 4228243495) (lf 1810525) (lf 15771762704)) (node (lf 29138736029715) (lf 12819325083) (lf 860261) (lf 139650057355316)) (node (lf 972865490711134344) (lf 141300197630113) (lf 8255135803) (lf 2064491)) (node (lf 125906229469349) (lf 1695823) (lf 3244331) (lf 125906229469349))) (node (node (lf 1140924421) (lf 8781505959783715618958) (lf 69825364418639) (lf 136349643374616)) (node (lf 14295441557) (lf 139101174472877) (lf 7315693645) (lf 125357211287616)) (node (lf 846764701211852940) (lf 6778626117) (lf 140754603065534) (lf 846764701211852940)) (node (lf 6715398561535624495238) (lf 8781650092566125265038) (lf 3350935) (lf 6715398561535624495238))) (node (node (lf 13758472325) (lf 3959873587) (lf 106993846205060452603936802) (lf 1925283)) (node (lf 10256777027746147745798) (lf 11732696719070832541742) (lf 140203773452495) (lf 16644595832)) (node (lf 999903581619568782) (lf 98531217821735768159698950) (lf 3260675) (lf 999903581619568782)) (node (lf 385069) (lf 50583239802900) (lf 3244381) (lf 385069))))) (node (node (node (node (lf 1106053) (lf 1417379) (lf 52232641372183) (lf 3318163)) (node (lf 13892722831) (lf 32988906012708) (lf 59930162274341) (lf 17046986878)) (node (lf 10268893319) (lf 12953575607) (lf 1076488969238724782) (lf 117661971955796)) (node (lf 4362346521) (lf 1035941177349128326) (lf 3211529) (lf 4362346521))) (node (node (lf 4630814725) (lf 11879686309) (lf 136354006221012) (lf 3342715)) (node (lf 1543675923) (lf 1531963) (lf 1071984270166769830) (lf 105565196386356)) (node (lf 18143619768329) (lf 35738356162593) (lf 2039989) (lf 15772450916)) (node (lf 1368227) (lf 1679437) (lf 3195173) (lf 1368227))) (node (node (lf 11208302727) (lf 4058562945784431820814) (lf 16980353243) (lf 11275534360)) (node (lf 46732801155093) (lf 1423172670715281452) (lf 136904835899561) (lf 125356540198966)) (node (lf 1794203) (lf 1153027620231053472) (lf 69827243663455) (lf 139654620758136)) (node (lf 56628540203047) (lf 7449731087) (lf 3211569) (lf 56628540203047))) (node (node (lf 92918464454791) (lf 11215908654132681342992) (lf 140202699579599) (lf 12215148598)) (node (lf 14295408773) (lf 9298023808194401697964) (lf 1067481769849749676) (lf 139650862661696)) (node (lf 10805797015) (lf 55531042021381) (lf 141304359002305) (lf 10805797015)) (node (lf 97318121824393) (lf 6107603027) (lf 3293511) (lf 97318121824393)))) (node (node (node (lf 1204359) (lf 1532079) (lf 51682885550102) (lf 3309923)) (node (lf 927837190414786694) (lf 103366241058964) (lf 486445941139210276) (lf 1376323)) (node (lf 118207768879239) (lf 17114341567) (lf 7382827056) (lf 15772319828)) (node (lf 1319057) (lf 6979895304) (lf 3227925) (lf 1319057))) (node (node (lf 10000375941) (lf 12684992653) (lf 8255152219) (lf 100065222246416)) (node (lf 5570224147) (lf 8254890043) (lf 7047274597) (lf 117659824472116)) (node (lf 17593863946248) (lf 35738289045536) (lf 1876181) (lf 15435915366)) (node (lf 55528894275589) (lf 486439342458830860) (lf 3162407) (lf 55528894275589))) (node (node (lf 11208417415) (lf 16040468655) (lf 1135028616763703500) (lf 13087473688)) (node (lf 10268876947) (lf 139101174472891) (lf 893035) (lf 136351656640566)) (node (lf 12684845197) (lf 581699) (lf 69827176546398) (lf 12684845197)) (node (lf 100617059377319) (lf 16040730831) (lf 3178813) (lf 100617059377319))) (node (node (lf 92919001325701) (lf 106114751766697) (lf 1144036915530088654) (lf 14227767331)) (node (lf 47830433718291) (lf 35738356211759) (lf 7449927727) (lf 14362894422)) (node (lf 14966841499) (lf 5839118407) (lf 141304291852480) (lf 14966841499)) (node (lf 128104984289417) (lf 102157552558725185994768402) (lf 3244363) (lf 128104984289417)))) (node (node (node (lf 1597587) (lf 1053944579064430754) (lf 122060287959238) (lf 3244399)) (node (lf 97316510998665) (lf 34088551858198) (lf 61029808136231) (lf 15302197348)) (node (lf 118209782145171) (lf 12819292335) (lf 1007667) (lf 125358687682646)) (node (lf 12953329809) (lf 1695949) (lf 3277079) (lf 12953329809))) (node (node (lf 1105927) (lf 3288719399) (lf 14967087323) (lf 117657408552976)) (node (lf 10403111059) (lf 4501284810151336230938) (lf 860263) (lf 15772057652)) (node (lf 7969714099905612644488) (lf 141300197744817) (lf 140754200363224) (lf 139653412798566)) (node (lf 95119098552453) (lf 14027432077) (lf 3326247) (lf 95119098552453))) (node (node (lf 1122313) (lf 12819226767) (lf 6376054863) (lf 126454038577176)) (node (lf 14295408787) (lf 12953559221) (lf 1941739) (lf 13087801408)) (node (lf 14832279693) (lf 1630403) (lf 141304358887647) (lf 14832279693)) (node (lf 127005875314855) (lf 13893165199) (lf 3211583) (lf 127005875314855))) (node (node (lf 11611021453) (lf 3691421747) (lf 770080) (lf 15302156388)) (node (lf 47832446984211) (lf 69823216672815) (lf 69826438291535) (lf 1597547)) (node (lf 855771900466610318) (lf 6912794631) (lf 3195139) (lf 855771900466610318)) (node (lf 1044928033423917192) (lf 46734814781461) (lf 3162451) (lf 1044928033423917192)))) (node (node (node (lf 2483101701) (lf 7315267629) (lf 122060220711062) (lf 3187075)) (node (lf 7674638256168252850316) (lf 12752183462) (lf 495453140528185382) (lf 16644374648)) (node (lf 118209782145159) (lf 9371810785588751548590) (lf 67076786634802) (lf 136353804124246)) (node (lf 303139) (lf 1925327) (lf 3326235) (lf 303139))) (node (node (lf 2617434119) (lf 3154436111) (lf 6241869909) (lf 136349106503696)) (node (lf 46730922074131) (lf 104466222637210) (lf 8121032805) (lf 105565330604086)) (node (lf 972865490711117960) (lf 869299194305052832) (lf 13946306040904549089338) (lf 2064619)) (node (lf 99517413499013) (lf 6375989319) (lf 3260715) (lf 99517413499013))) (node (node (lf 1677795333) (lf 1450033) (lf 12913288357382577635406) (lf 16912678936)) (node (lf 99516071190661) (lf 16980123837) (lf 7315693613) (lf 126456722931776)) (node (lf 990879889287708812) (lf 6778691653) (lf 140754602934462) (lf 990879889287708812)) (node (lf 8486285992611741450374) (lf 14027440332) (lf 3227973) (lf 8486285992611741450374))) (node (node (lf 13758734477) (lf 3691405331) (lf 1876069) (lf 16643981347)) (node (lf 10256777044238822162438) (lf 106115691405495) (lf 140203773452463) (lf 2064451)) (node (lf 999903581619536014) (lf 127008023109831) (lf 3293443) (lf 999903581619536014)) (node (lf 483373) (lf 46734747664404) (lf 3277149) (lf 483373))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x102229fc4d50a7d 0x115c204474b86e6 0x31c095474d86f2 0x6fc170828e8e9f) (w 0x6ec14741bf81ca 0xf9420540e581ca 0xc0c18682168ea3 0x1d4e28a85528607)) (q (w 0x9dc3aac0c70511 0x15d42d281b28eaf 0xcfa3acc0050ae6 0x3d409541e783ce) (w 0x1d7627585508eb7 0xa5a3afc061025d 0x147420547618a2e 0x1d9613b82968ec7))) (q (q (w 0x106a3b3c3e507f9 0x41c00c47698216 0x14b43a2476b8202 0xc2c10b476d8a4e) (w 0x65409e476f8602 0x15a42b286e48ee3 0x1d242b586e68ee7 0x18842f6456b8ee6)) (q (w 0x1dde1f284088eeb 0x143a3bcc46b0835 0xc3c2af477b896a 0x1d1c2b386e28efb) (w 0x1b4a2b5c56b0e8a 0xa723bfc30f060e 0x146424647818636 0x1e1618d82a08f07)))) (q (q (q (w 0x10243c3c5150a9d 0x1e2e1f283fe8f13 0x1523c6c2f10aa5 0x18842ce478f83b2) (w 0x1e462c980fa8b3b 0x4d23c9c18d02ed 0x9bc10b4795831a 0x1e6613b828a8f2f)) (q (w 0x8fe121823f0529 0x1aea121c18d02f1 0x1e76293879b8a42 0x16623cfc46b0831) (w 0x14ac38845818b02 0x14ac35645998a42 0x1dea3d1c52d0f43 0x181c2f947a589d6))) (q (q (w 0x1e9e10183950b82 0x1e223d4c1d50545 0xa3a1e1c3c3078e 0xba415043c7836a) (w 0x65418783468f13 0x80c2c285c28f57 0x1eb63b886d88b87 0x1ebe18381d50539)) (q (w 0x4da3b4c46b0ed1 0x18742ca47b1831a 0x36c06e86ac8b2b 0x1ed627585548f67) (w 0x622cdc5850b35 0x2e237ec6810dfa 0x1ee606b87b78286 0x85a3ddc1cf0539))))) (q (q (q (q (w 0xc1c15043138626 0x1efe178832e8f7b 0x4d23e0c5390aa5 0x14741ff47c3832a) (w 0x17062e082028f8b 0x1daa0a4c1490875 0x1f1e08586730dde 0x1dae37586710ed5)) (q (w 0x1f260d382a30ccd 0xa523e5c0750139 0x36409f47cd85e2 0x1f460a5809c8f9f) (w 0xf4c21cc43908dd 0xa223e9c17f02ee 0x145c3c647d58a3a 0x1f6630e85788faf))) (q (q (w 0x11da3edc0050b7a 0x1f642f747dd8302 0xa623ecc395000a 0x9dc14347df838a) (w 0x1f8e22c84088fc3 0x10ea3f2c35f07f5 0x10ea3f3c147088e 0x146c14a47e9828e)) (q (w 0x1fb613b82948fd7 0xb4e16982e5042d 0x5fc0bc82bd063d 0x160e2c285828fdf) (w 0xfec2c2c5190911 0x1fce1af838a8fe3 0x156a3fac2f10fd9 0xd7c36e47f788d6)))) (q (q (q (w 0x11d60c384748ff3 0x11e21c2c3570709 0x3d420747fb830e 0xb6c3b747fd88b2) (w 0x1ffe0c88349068e 0x1002400c0eb025d 0x6441a1480386be 0x15ec2bc8004900b)) (q (w 0x15ee0c8817e8af3 0x201e145851d07f9 0x5ea404c18508f1 0xd7c358480b828a) (w 0x203e1af86c6901b 0x58a408c25f065d 0x31c3cc4813828a 0x205e22d8552902b))) (q (q (w 0x80a3edc7db0405 0x17bc1ca45bd8b7a 0xb2e16582168bdf 0x85a40cc4bd0fe5) (w 0x1fa2168c2e105a2 0xdb440c42e188ca 0x2076132832e9037 0x11da40fc0c70515)) (q (w 0x1d40b24821830e 0x20960a282be9047 0x12413c5170aa5 0x1caa2b9c5750ae6) (w 0x50c0bd45759032 0xdb429185749053 0x20ae183833e8aeb 0x10322bac5210ae9)))))) (q (q (q (q (q (w 0xb0419f482d81ea 0x20c6184855c905f 0xcfa419c4590eed 0x75c3464835832e) (w 0x20e613b8298906f 0x59241dc45908ed 0xc6c2b1483d8322 0x21060618130907f)) (q (w 0x15d629085750e25 0xcc2421c14302c1 0x1dc04f484584ca 0x212622c8472908f) (w 0x15d241bc8370d7d 0x1e41ef45758a4a 0x664425c09d0142 0x213e0a38160909b))) (q (q (w 0x1fd2428c14302ed 0x63409c4853838a 0x215e05a817890ab 0x180a42cc0570269) (w 0x180e22f83950eea 0x103215dc2bb05cd 0x94c04742e781d6 0x216e0c484788eeb)) (q (w 0x11e2165c2d50595 0xb6c10b42d58302 0xf94416485d859a 0x21861f2840c90bf) (w 0x1262431c1090541 0x219e20688658a32 0x282434c08d02f9 0x13ac2a7486b810a)))) (q (q (q (w 0x21be27f821690db 0x126a3fcc7f907fd 0xf54284487188f6 0x21d628c849c90e7) (w 0x1f2243bc5130931 0xdb425548798222 0x4f4015813890f7 0x21fe06d828e90fb)) (q (w 0xd0c1a482730edd 0x220e43a840c9103 0xa7a442c373081d 0x5140b048878612) (w 0x222e275870a9113 0x1572446c3730819 0x160c002488f849e 0x2246042817e8b07))) (q (q (w 0x143a189c3190625 0xba414e489389d6 0x13ac2864895838a 0x22662748562912f) (w 0xba414f489b85d2 0xa74129817e913b 0xc4c150489f862e 0x228e23d849c9143)) (q (w 0x85a43cc29110f1 0x223c452c2dd059e 0x229e27484aa911f 0x157a454c3070539) (w 0x4243c248ab85d2 0x85c18a855e915b 0x22c61af872a915f 0x706018822d0381))))) (q (q (q (q (w 0x702116c04b0ee9 0x136428341c1834a 0x141626c85048a0f 0xdaa1c3c357070d) (w 0x69c0ee435586aa 0x7860d381e083bb 0x14220efc1a703bd 0x135c273436b89b2)) (q (w 0x70e0d281c289cf 0x1382284c4d910e5 0x6840e544e1899e 0x6860d081cc8397) (w 0xda20e6c35107dd 0xd3c1be4369869a 0x6c60cf81b086fb 0x11f21f7c4d109f5))) (q (q (w 0x67c0d9447d89a6 0x13ee08c87ae8367 0xf0a3bac1971101 0xcec44743c388ba) (w 0x21ce25b88928f5f 0x123acc19f0eb1 0x15dc002457f8afe 0x162be80048aef)) (q (w 0x80a2bec5b90405 0x16fc10145b98b76 0x16ee2f583948407 0xe522dfc5ed0729) (w 0x17cc1ca45eb8be2 0xe562fa83948bdb 0x7322f8c5f90399 0x184423e41cd8bee)))) (q (q (q (w 0x17d6306847c8be7 0x11f22fbc60f08f9 0x188c29f447d8c16 0x182e313853e8bf3) (w 0x16ba29fc6250a7d 0x187c2f045af8c3e 0x15f630f857c8bc3 0x7322ddc61f0b75)) (q (w 0x187c23e41cd8c3e 0x169e31085a688fb 0x16e22bbc6210aed 0x18842df45b98c42) (w 0x17d631085f48b7f 0x16a22c7c61d0b1d 0x18742d945a98c3a 0x177e30e85de8b67))) (q (q (w 0x122f2c61d0bc9 0x186410140058c32 0x17ae30c85ea8407 0x15fa2f3c6070bcd) (w 0x181c2f6457f8c0e 0x176e2ee85da8bdb 0x167a2d6c5dd0b59 0x17742db459f8bba)) (q (w 0x16262ee85888b6f 0x17522c8c5dd0b21 0x17742d145d58bba 0x17362ee85cc8b47) (w 0x622eec6f90031 0x1bdc00c439d873a 0xd2e1a580188c0f 0x621abc3570031))))))) (q (q (q (q (q (q (w 0xe8400c43998732 0x183634880188743 0x62307c6f10031 0x1b5c00c46118dd6) (w 0x187638080188c33 0x6230fc7050031 0x1b0400c46218dde 0x189637980188c47)) (q (w 0x62313c64f0031 0x18cc00c464f8d56 0x5e00b83a48033 0xe92319c66d0749) (w 0x4c1d2400d801a 0xe9633e86328027 0x181a2eec67d0bb9 0x19ac1a546078cf6))) (q (q (w 0x17ce0d185f28697 0x11f22fbc1a30bed 0x68c2fa447d8346 0x1836331860c8beb) (w 0x1842307c6770c1d 0x19a430c46118ce2 0x1876342861c8c33 0x188230fc6870c3d)) (q (w 0x199c31146218ce6 0x189633c86248c47 0x193a313c6450c4d 0x18ac00c46338cca) (w 0x18ae19987ae8033 0x193e13d82790fb5 0x3400980170df9 0x75c254466d8e76)))) (q (q (q (w 0x1aae13b82888d23 0x15e2360c3730d65 0x102c20783ed06ea 0x1bae27586b28daf) (w 0x1c22377c35f0e59 0x12ec39546f1897e 0x1bde0eb84a48de7 0xd1a37cc46b0ef9)) (q (w 0x22943158701861a 0x1c1618283468c57 0x272315c62b0685 0x5923d7c24b04ae) (w 0x1f620e0c28f0382 0xa223ecc3e907ce 0x9b410b48818f8a 0x3b42bc427384e6))) (q (q (w 0x224e2268162911f 0x142a3e0c4550f81 0x134428648b389ba 0x118c3f348b5899e) (w 0x50c08a80b88fcf 0x142cb40d581aa 0x184c27048b781fe 0x9fc14b46138bda)) (q (w 0x1ef245dc0ed1173 0x10fc1fd47bd823a 0x22fe235855e917b 0xa5a460c4850a3d) (w 0x80c2e848c38a3a 0x159c37c48c58592 0x18c60c78630918f 0x232623484630cd9))))) (q (q (q (q (w 0x1862465c4eb0931 0x23360068013002e 0xa52467c4870a21 0x11043d348d18a2e) (w 0x154c23984f10a76 0x106a469c7c10aaa 0x159c2af48d581d6 0xd16187834491af)) (q (w 0x20c46cc0770139 0x133c268850a91b7 0x223e078888e91bb 0x176246fc5670ef9) (w 0x176615482fb0406 0x158a470c27d0a3d 0x46c37e48e3861e 0x8ec2a848e5822a))) (q (q (w 0xd341fd48e78472 0x8ec2aa48e986a2 0x6441a248eb8472 0x8dc46888e6868b) (w 0xc6c2af48d18472 0x23be2e6839491db 0x23c611c82370535 0x1b9a479c3630fe1)) (q (w 0x10424e48f588d6 0x10041b187d891ef 0x126247cc8e907fa 0x23da47dc3bf078a) (w 0xc6c45f48f7807e 0x23fe235874891fb 0x110a480c47b0911 0x17ac2bc85ff017e)))) (q (q (q (w 0x13442a749038bde 0x14ec2a9490589aa 0xeb4244490785da 0x242e29987129213) (w 0x183a486c47b11ed 0x243e00680170026 0x242a488c5710abd 0x474152490b8a5a)) (q (w 0x233637088cc9227 0x1df63a488ff0ef9 0x245626784d30911 0x17ba48bc53b0aa1) (w 0x188248cc37d0bca 0x1c7400b800d0026 0x24761f383fa9237 0x247e22684470cd9))) (q (q (w 0x10623ebc7d7052d 0x11542f6492186da 0x11542f7492388b6 0xf9c45e492588b6) (w 0x249e2358714917b 0xf7a494c11d0f09 0x110423c492b8796 0x24be1b6841e925b)) (q (w 0xbc43eb493181d6 0x24ce22884768faf 0x27249ac07902c9 0x17a41be49378106) (w 0xe2c1df84769273 0x24f623585629277 0xe2a47dc8fb08ed 0x15c0fa493f86e2)))))) (q (q (q (q (q (w 0xbbc0e382949283 0x25160e482989287 0x17042de857f111e 0x25261b6838a928f) (w 0x6c24a5c1150c1d 0x15d4251494d8446 0x142cb80fa929f 0x25460c2847681f7)) (q (w 0x5ec0bc8257011d 0x18ae184862a92a7 0x18aa4aac35f0719 0x159c2ae462b8ace) (w 0x2566088841c92af 0xe1a4adc45108e5 0xf4e20e841b07a6 0x1940c981070279))) (q (q (w 0x13b41b8849892bb 0x4e4022813e92bf 0x21d643a874a92c3 0xba4075829d038a) (w 0x1ac09a4963910a 0x9cc3ff406b81b2 0x13c42a742cd859a 0x3bc079858292cb)) (q (w 0x1b5e2f783950dae 0x13c41b783c30791 0xf262d485ee8787 0x1232166c2cd0ee9) (w 0x15a42af477586be 0x25a61af83fe92cf 0xffa4b5c2650a1d 0x12bc24545858b0a)))) (q (q (q (w 0x10c41fe496d88f6 0x1bc3e7496f8856 0x25ce0c3812a92e3 0x5fa4bac2770a3d) (w 0xe2a2b0c56104b6 0xd341a789778982 0x6f60de828e92f3 0x1da2470c2af11c1)) (q (w 0x78c25247698842 0x25ee16f854283c7 0x3ac4bec1950271 0x26062d481b292ff) (w 0x3640b28029026d 0x2616178832a9307 0xd0a4c3c0610261 0x1c409a4989832a))) (q (q (w 0x15942af498b8326 0x263e178832c931b 0x264620b80510835 0x1bfa4c9c11b083d) (w 0x2ec14449958a42 0x26664bc86fa932f 0xcfa4cdc381083d 0x41c09a499d8ede)) (q (w 0x6f616b81bc933f 0x9dc4d0c2f1052d 0x26564ca89989347 0x14424ccc1d70545) (w 0x2ec09a49a589b6 0x26a6184829c934f 0x4f24acc04912b1 0x42409a49ab8302))))) (q (q (q (q (w 0xd4c1a788ca935b 0x129428484a89197 0x26c6063875a935f 0x18424d9c7630531) (w 0x1c3c009800d002e 0x26de18a8824936b 0x26e606880df0c21 0x1e3e1c180830f1d)) (q (w 0x26ee06780d90c21 0xa6417580a70fb5 0xdaa3edc2951286 0x9a43cb49bd849e) (w 0xeb421583948f2f 0xbd417b87a6937f 0x270e1d4838a9383 0xaa410185d1058d))) (q (q (w 0x49c23b49c5848a 0x12dc4af49c7871e 0x304064858292bf 0x4c00b86269393) (w 0x215a4e5c65b001a 0x1d8c14b48578166 0xae410b476381ea 0x273e084829c939b)) (q (w 0xa6018802903e1 0xae019802b03e1 0x1ec2018c64f0511 0x109c09c464f820e) (w 0x9ec01380fa8f63 0xfe4144828d04ee 0x2746261869081f7 0x182a4c0c9810b79)))) (q (q (q (w 0xf6c283460b8866 0x10c20649d384b6 0x14fa4eac0f90532 0x11643a849d78bda) (w 0x276e0eb829e93b3 0x1ea24eec36d081d 0x67c3ba47a9823e 0xc5c14e419f8346)) (q (w 0x158c228840a8347 0x1e1e3c3840a93bf 0x11ca3c7c0670f1d 0x17ac2f849e1887a) (w 0x278e23589108be3 0xe124cec1951339 0x4d24f2c4a507aa 0x67a4f3c10d00d2))) (q (q (w 0x139a0cfc675097e 0xff2118c3b90462 0x9ac43543b9818e 0x19d629c851e89cf) (w 0x1a0a435c1870661 0x42c42a49e98a42 0x19fc294819e90ab 0x67e295866f13d2)) (q (w 0x1a0a337c06f027d 0x15c1c8419f833e 0x1a0e295856c8cff 0x17da4f4c9330835) (w 0xd4c2f945f786a6 0x11f61a9847c8be7 0x26e21a9c3530be9 0x12c445145f581c6)))))))) (q (q (q (q (q (q (q (w 0x26e625888709147 0x1e3a486c4b11219 0x133c4df478f8236 0x3e00783d2937f) (w 0xf0a1e9c4cf0c25 0xe5c1f043c388ba 0x11041ca43e187c6 0x47435f43e3887e)) (q (w 0x8c611881648c27 0x6bc14549eb8a86 0x27be1f287e493db 0xf8a4f8c0f50ea1) (w 0x67c3f283ff1392 0xfb4077840c93e7 0xa524fbc37313eb 0x126a4fcc2a90556))) (q (q (w 0x1fae11d82390fd6 0x4b24fdc3730931 0x1c9c48749fd81ea 0x27fe2b3897a921f) (w 0x1d22500c51907f9 0x280e32f86d1115a 0x1222502c43d08f1 0x281e28c835d09ba)) (q (w 0xa62504c18d02fd 0xfba505c0f704fe 0x16340654a0d8482 0x4e2507c19f0ae6) (w 0x1f0a068c10501a2 0x13fc2b140e381c6 0x12ac26c886e8f87 0x3400b801890df)))) (q (q (q (w 0x283a508c63d0026 0x284e07a80f701f2 0x2856216843108e5 0x285e11b82410a1d) (w 0x221a50cc51512c9 0x87c1e94a1b83ae 0x21a250ec50b0a1e 0x8bc4e64869863a)) (q (w 0x90c0af816104ae 0xfc07e422f82f6 0x1e9a12bc297052a 0x123424583ab09be) (w 0x1d842a849cd833e 0x287e25f838a8aa3 0x234a3aac2790ea9 0x67c2b948d3833e))) (q (q (w 0x160cf80048ae7 0x1f622bbc19f0aed 0x67c2c147d9833e 0x15e60cf85788b07) (w 0x17022bfc19f0afd 0x67c2e145c1833e 0x16f60cf85bc8b87 0x16e22bec19f0af9)) (q (w 0x67c10145b9833e 0x23e60cf88f88407 0x1e9a45bc19f116d 0x67c46247a7833e) (w 0x240e0cf8902918b 0x223a2ecc19f0bb1 0x67c4a3488f833e 0x1b5e0cf86d6928f))))) (q (q (q (q (w 0x27123edc19f0fb5 0x67c4e049c5833e 0x3ee0cf80fa9383 0x2722018c19f0061) (w 0x67c4c049c9833e 0x260606786fc833f 0x288606780d90df9 0x288e2bf85b50341)) (q (w 0x17022f5c5eb0bfd 0x16940d945ff8afe 0x75c26184a4944b 0x28a603881f0944f) (w 0x28ae2de85b30395 0x147c47c842f13ad 0x28b6034813c93af 0x272a517c5830729))) (q (q (w 0xe2a518c44d088e 0x45c20d4a3386de 0x7e401681f2946b 0xa240118758805b) (w 0x13c42854a37850e 0x11741b784089473 0xdd44e485f288bb 0x15dc3c84a3b86e6)) (q (w 0x28f60d682868f23 0x28fe0ec83830951 0x17ba520c0a7141d 0x28ba521c45708a6) (w 0x131434e4a4586b6 0x9dc07a8296948f 0x1364523894e9493 0x29360eb84aa9497)))) (q (q (q (w 0x27ca527c30f0e85 0x1741e084dd0fb2 0x2064287851100b2 0xd7c37a84cd0722) (w 0x2946294873e80bb 0x9d4508805d0e4e 0xe6c1cf825f0d3a 0x292c39d84c10746)) (q (w 0x10f42a1873e80bb 0x12443934a1189ae 0x14ac02e870e9497 0x7b40f1405d8e7e) (w 0x14c25141e389b2 0x7a434e41ed894a 0x295606d813494a7 0x1adc52bc52d0e7d))) (q (q (w 0x264a02ec05d14b3 0xe1425549938706 0x297608882a294b7 0x20ce1b98833149d) (w 0x434527c7650d99 0x1a74034813d01d6 0x295c35b833505d2 0x3ac067813894bf)) (q (w 0x1d0a530c277052e 0x2984366830910e6 0x1cc419a82e904be 0x177452b86b700ba) (w 0x4342ee4a5f94be 0xba414b41038206 0x297c19a887d01d6 0x1b3452b86b704ee)))))) (q (q (q (q (q (w 0x20cc38e4335860e 0x109621284230e1e 0x1cec18787a50e85 0x174398825f084a) (w 0x121c44b4335866a 0x201c18784010e86 0x243c35b80c70962 0x14a4296843d0e1e)) (q (w 0x135c12f85430a56 0xcd44e58333066e 0x1cc41cd839f0746 0x1cfa02ec73f00ba) (w 0xcd639d83338a42 0x31c096405d80ba 0x136402e8956884b 0x97c43947a58e7e))) (q (q (w 0xe2a3d2c7a50e86 0x291c398483386e6 0x1cc426c894f0f4a 0x3d44d948738f4a) (w 0x18413a863c948f 0x1cec260838f0d3a 0xdb4251487390e6 0x1e94398887314bf)) (q (w 0xe7c1d189cb09b2 0xdb44394a618736 0x1e9439884d90956 0xe7c1d189cb14a6) (w 0x1cfa439ca610736 0x14744164a618a56 0x78c2484a638532 0x130439d449189ae)))) (q (q (q (w 0x1e94398894f14cb 0x297c1c54a6789b2 0x1cc426c849106b2 0x14ac38744918f4a) (w 0xdb4534c81914bf 0x13643d287310946 0x299c248890f0e7e 0x1a741cf839b0746)) (q (w 0x299e1f6851e8923 0xa82535c0d90269 0x271414b41038206 0xa1c05d813501d6) (w 0x271613b83210f32 0x287a536c0f70815 0x13644e2848710f6 0x271626f8731099a))) (q (q (w 0xcf419c8a050a85 0x21cc26b89c50302 0x131439d81ef03d2 0x12b4288873f0a1e) (w 0x1a74261890f04be 0xe7c1cd83a30922 0xe120f7c7a50e62 0xa742558111021a)) (q (w 0x1a740f481ef0d9a 0x1741cf84d90922 0x43643987a50e62 0x7be028804d1411) (w 0x5fc047809514a9 0x65402e839f0422 0x3441ab409590e6 0x42c04a841110fa))))) (q (q (q (q (w 0xe1443981950cfa 0x43435b4095873e 0x11440f74095812a 0xdb4439805d0eee) (w 0x1cc404a83830e3a 0x38c35b405d8f4a 0x1440248873021a 0x17602e870f012a)) (q (w 0x2562558a530945 0x252068c35f0e4d 0x1743d2873109b2 0xd641af8a4a80bb) (w 0x114441f409589ae 0x3d43eb40e389b2 0x2544bb410d88b2 0x1cec0f184a306da))) (q (q (w 0x25634e84d9129e 0x1c9c26c881b0955 0x1c3c04a84c303d2 0x1bda04ac69d14c2) (w 0x209c14a41e389b2 0x3d4461882c83df 0xbc42b187428673 0x16e219ec4d905d2)) (q (w 0x2932208c5b10442 0x144c4fd449189b2 0x1cc425a84eb0eba 0xdcc43344d7812a) (w 0x25439884eb096a 0x147c21985f88def 0x7242bc83ed0816 0x16f423d86f50532)))) (q (q (q (w 0x1f6a219c4cd0406 0x6bc21980f90526 0xa1c14482eb035a 0x97c37a84cd0656) (w 0x25439882771286 0x143a219c05d0dc2 0x1bd426687a709de 0x17e604a873104be)) (q (w 0x12c42fc8371143d 0xf9c1d680950e62 0x122414283ff0802 0x1cc423d84b1091a) (w 0x1c3c16182c5012a 0x17e602e86e114c2 0x1c9c530870f06be 0x24f43a147a594a2))) (q (q (w 0x273c36687db85e2 0xba426c81870cb6 0x97c3d2832b0662 0x28aa433c05d0dc2) (w 0x225c079887109be 0x273c32d86f709d6 0xbb417882f30d9a 0x174370825f099a)) (q (w 0xba404a87310962 0x21ce06489ec8def 0x250c2de88c38af2 0x1b3448680f704ee) (w 0x133426c89cf13be 0x1cc402e86e10dea 0x230a4bbc3e5012a 0xa5c4ea85bd01ee))))))) (q (q (q (q (q (q (w 0xc6c36682771286 0x1c3c3a183e512ee 0xb0c530865b09ae 0xcbc1958187058a) (w 0x1cc412f86f5099a 0x135e02e86e1012a 0x61c36689cf0cb5 0x1bdc3d283310866)) (q (w 0x219c38e84d705d2 0x1b8412f8a510e4e 0x3ac446443380ba 0x10ce2198a5889af) (w 0x1bde26c82e90fb5 0x36c3d2c10b0269 0x10ce21983348fb7 0xcba433c31b139d))) (q (q (w 0xb142e148c3830e 0x1d4c3a549778586 0x58c0178160938b 0x277e08482a2805f) (w 0x220a43ac37310e9 0x1772441c37b01f2 0x4044c54a4b819e 0x16a42de4a4d819e)) (q (w 0x29be12f850e94a7 0xe1a30dc5c30c35 0x17e43934a7180a6 0x13bc3d345f994a2) (w 0x6240c3806294e7 0x15dc19883910b0e 0x27cc0d783e90bf2 0x13341af8377091a)))) (q (q (q (w 0x2984387825f0dea 0x228c43883c108f6 0x1c9c02e86e10962 0x71404a873114a2) (w 0x17619a8a590866 0x1e2a04ac0c712d1 0x271c207433586be 0x1c9a219c373096e)) (q (w 0xd7c24445f99032 0x294641086e09147 0x143a53ac0dd0271 0x13743d34a77892e) (w 0x1341c34a7989be 0x20c626c883094f7 0x251a53ec05f111d 0xc1c1a34a7f817a))) (q (q (w 0x2a0e44785bc9503 0x1e6414482210b79 0x133402f8125111e 0x4aa092c2770dea) (w 0x25342444a8581da 0x13dc2a7494d891a 0xd7c44044f788b6 0x9ec45b4a87818e)) (q (w 0x1ee608987b89513 0x2a2e1c883a908f1 0x245a546c88f0255 0x3cc2c14a8f85da) (w 0xdb42484a9181de 0x78c3984a938e62 0xccc39d84ad096a 0x1441c241e38d3a))))) (q (q (q (q (w 0xe7c0eb8491053a 0x2a5e4428730952b 0x1c9a54cc2630655 0x1244513836d14d2) (w 0x142a534c69d09b2 0x2a762878a9b843e 0x126411e80431456 0x13ac289853b0936)) (q (w 0x1334534873110da 0x196a0f1c1e30522 0x14b435b4a2b9042 0x2a7e1318331058a) (w 0x78c3a1895714a1 0x1cfc174865b09b2 0x1cfc3a88a5e83c7 0x2992528c65b01ea))) (q (q (w 0xb7c19f4a658666 0xba402e84770302 0x294438e86f70dc2 0x78e39f81e30d9a) (w 0x20c2528c4d912ad 0x29a439848318ace 0x29a60f1873f0f6a 0x1244513836d0bf1)) (q (w 0x1d0a248c69d09b2 0x1b8439f883114d2 0xdb44e348319456 0x1d840e287310956) (w 0x13642a981ef0f6a 0xc3c52847618cb6 0x1b343b089c78e86 0x1cfc51586e11062)))) (q (q (q (w 0xe2a0f1ca6503c6 0x38c3a1476186ba 0x1d542e040e388b2 0x143c49182c104c2) (w 0x13342208a11153e 0x196c0c381e30dea 0xc8419985450ade 0x124439884eb08f2)) (q (w 0x196c0c3852d0d6e 0x124441f87428923 0x12460f1845109b2 0x2fc062803d0af1) (w 0x3d43ad882d025e 0x1bd426683e51486 0x4c23adc65b03c6 0x31c3a782c3024a))) (q (q (w 0xcbc130852d0d6e 0x1d6c38e86f7065a 0x61c49684910d9a 0x1ef438e41258cb6) (w 0x49437081e301c6 0x1d9c0638a5881c7 0x5440bc44918cb6 0x223c14b475b813a)) (q (w 0x1bd426689251382 0x20b60f1845b0cb6 0x20b428583c50c05 0x14a43938363090e) (w 0x25bc2008221004e 0x31c3ab879904ee 0x11c4248852d0d6e 0x196c0f186f5099a)))))) (q (q (q (q (q (w 0x124639f80e30d9a 0x88400f882d138d 0x1e6413b896f0262 0x295c35b80c70eae) (w 0x38c3668491125a 0x1cfc0f181250dc2 0xec53140e38cb6 0x297a092c0f5007a)) (q (w 0x158a071c73f01c6 0x130407141e385d2 0x502071c3330e76 0x16e42d842b38566) (w 0x196e1df838a8923 0x1702248c4910341 0x1d7239dc2f305da 0x218c071482d90ee))) (q (q (w 0x218648688609063 0x262c09a8069011d 0x36c071839f0422 0x218e10880e30fde) (w 0x1d7243bc2d7067d 0x33c07149c78a76 0x38a508c0690bba 0xba44e24a2b8212)) (q (w 0x28ac4cc87311062 0x20c63a184590d3a 0x1f5c07587dd10c5 0x11bc19088310d9a) (w 0x116420283a3073e 0x1ec21d1c69d0e86 0x3ac0cd846f81b6 0x1b84299870f0ea2)))) (q (q (q (w 0x116420280e30746 0x126a1d1c3330e86 0x13ac43688318a26 0x71443a873090c7) (w 0x38c20289cf152a 0x1f8c3a58a929457 0x116451582e90ea6 0xb140d5828694a3)) (q (w 0x6842d885b90aee 0x15543f18241092e 0xbc407b80f90ea6 0x133413b87d70fea) (w 0x6ae22c89070dea 0x1a740d58a510d99 0x6ae1d186b70e86 0x1f5e22c83071455))) (q (q (w 0xcfc1a385410ad9 0x1b84071819500ba 0x1cc22a0c3330356 0x1ed40e287e310f6) (w 0x150417487ed0ea6 0x1a743eb86cd09b2 0xe8c35b81ab0dc2 0x38a0d5c74308b2)) (q (w 0x29aa1d1c1ab115a 0x2774437454180de 0x19f410581c50526 0x10f40b04743842a) (w 0x1d41ef80a28faf 0x2776122850e90f7 0x282c4d980f90af1 0xa4c3a18a969457))))) (q (q (q (q (w 0x1d0e1d186cd0356 0x98c528c2230a21 0x1d0c51585bd14bf 0x1bd426682eb05de) (w 0x9dc14482870046 0x1d0e52c83a30d9a 0xf8c26e8363075d 0x147c3a6853d0bde)) (q (w 0x1cc066847b07ca 0x162c2c685c10342 0x160c2bf85790b62 0x3dc51b85770ae6) (w 0x98c132826101f2 0x1d0c19587ed052e 0x38c09086f5099a 0x9dc14482870046))) (q (q (w 0x1ce52c83a30d9a 0xf8c2bf80c907f9 0x250c3a685c30b82 0xf9413b86f5099a) (w 0x14f6213813c875f 0x1cc443784a303d6 0xdb407580f7075e 0x1ddc3a8818d13aa)) (q (w 0xb14161870f07ca 0x1364105807314c2 0x101407182150cfa 0xe8c36682770356) (w 0x1ce34e833314b2 0x17439f85670f55 0x1cc37081ab01c6 0x7ae0cd833e80e7)))) (q (q (q (w 0x72444142158582 0x1b84228833c8667 0xcf61d186cd00e6 0x163426e88f30199) (w 0x15e42b98a371486 0xa5c23880f901ee 0x133452f833d065a 0x1cc07181210dea)) (q (w 0xa2414380230dc2 0x29641d186cd04ee 0xc9449687a6867b 0x162e37a84cd05de) (w 0x1cc425284c30bf1 0x71407b8407075e 0x13642c587ed052e 0xb14229845704ee))) (q (q (w 0x2754530870f0586 0xcf4530870f07ca 0xe8c36682770dc2 0xcf6039869d14b2) (w 0xe8e11e82450935 0xebe111821b0a21 0x1cc22888e30679 0xa82039c4d90356)) (q (w 0x1cc38e80e30222 0x1ea42ee41ab85d2 0x18f44c58a4d01b2 0x1c74088832d0312) (w 0x1a7419ec0e300e6 0x165a26cc6e10356 0x8c002c257000a 0x1fb4143803f014e))))))))) (q (q (q (q (q (q (q (q (w 0x162e13b86ab0eca 0x18f403887db0d6e 0x1bd419681810312 0x1c7437b80e30242) (w 0x1b3434e859780e6 0x21da26cc6e109b2 0xba423b805d0302 0x21442ee45f989b2)) (q (w 0x1bc0388069011e 0xe7c1088181026a 0x84623b80bb01c6 0x17740e2806f03e1) (w 0x3ac08781050532 0x6a410880e300ba 0x1b3413b86ab050e 0x1cc38e82e90356))) (q (q (w 0x6ae2fc86b70d3a 0xe42108c19b01c5 0x34602b853101a2 0x14cc387821114aa) (w 0x1c74071810b01c6 0x40a2fcc4d900e6 0x19f618380e301b2 0x40c03782110269)) (q (w 0x19f633e830701c6 0x1bd433e858b0d99 0x1adc0d580730242 0x1364071869d0bf2) (w 0x3ac0888a4e89b3 0x1cc38e80e309b2 0x6ae2fc86b70356 0x177403a89e102c9)))) (q (q (q (w 0x15e450b85bc89b3 0xd7c4f683ff07d2 0x9dc3f685290e4e 0xdc3d486cd0dee) (w 0x2ec06c80cf0bba 0x1c7407186f5099a 0x1cfc16182c500e6 0x162e3708a610e1e)) (q (w 0x279a2fcc7b70bb9 0x17e607185f90fba 0x38c2fc806f0269 0xd8420045f98fba) (w 0x5842bb843d0192 0x1bd407e81430b26 0x19f605280e30242 0x62431e80831099))) (q (q (w 0x1b84071805d073e 0x18f403884d90deb 0xfc23b81890cfa 0x1b3437b87ed0eca) (w 0x38c2c587dd0bf2 0x1c3c16080730e3a 0x1b8452c81ab14c2 0x1bdc3b244d98d3a)) (q (w 0x136407581110d9a 0x1c7407186e114b2 0x89428844d980e6 0x174108882a8bf3) (w 0x1c9e26c81ab0582 0x1e640d48a1103e1 0x38c02e80bb0056 0x1a433e85dc8057))))) (q (q (q (q (w 0xfc015813500de 0xba43f68297038a 0x38c02e8211067e 0x1cc39386cd04ee) (w 0x295c35b81ab0582 0x29d2015c4d90d3a 0x1c3c393c4210336 0x38c039871d0056)) (q (w 0x84419f402b89b2 0xb0402e829705d2 0x9dc07584d90356 0x38c01581110d9a) (w 0x295c35b80730e3a 0x6ae1af87828057 0x84607180d91495 0x38c06d80d10f29))) (q (q (w 0x13663d4821081a3 0x18f40b281891409 0x4d403780710102 0x82e071839b0416) (w 0x40a398c18d01c5 0x1bc160833d05d2 0x136439881350416 0x1a74039871d01c6)) (q (w 0x1464142848c8207 0x21ea105c7e51006 0x1bc02e839f0736 0x62440e428581c6) (w 0x1774142863d067b 0x1fb401f82c10cfa 0x1bdc3b280e3031a 0x1b342cb858b0e3a)))) (q (q (q (w 0x1adc34e86e10206 0x6ca142c07301a2 0x3041ff879906be 0x169412b8001015e) (w 0x8dc2dc857d0b26 0xa1403486f5065e 0xb1416187650fda 0x1b342cb86f704ee)) (q (w 0x133406886b70206 0x1cc38e80e30242 0x1fb2081c6e10d3a 0xcfc0f882e9038a) (w 0xa243cc82c10352 0x1a427d86cd04ee 0x66c02e80bb0422 0x24bc1c7405d81c6))) (q (q (w 0x1adc02e813500ae 0x1cc38e819b01a2 0x38c081802b08a2 0x108420d405d8d3a) (w 0x38c02e870f01a3 0xac22880730e3a 0x38c039871d0216 0x176213864e8057)) (q (w 0xaa039c0c90af1 0xf14287402b94ca 0x40e0208a4081c7 0x2182108c42f0a3d) (w 0xd8c1fd428586f6 0x2a441f1437b872a 0xff423884570256 0x175c17d439b87ca)))))) (q (q (q (q (q (w 0xe7e29686a085f7 0x4c2217c53f0a3d 0x10241c484cd830e 0x84098438987fe) (w 0xffc1fe839b08e2 0x5140bb439b87ca 0x14fe132851089b3 0x80e16382030ba1)) (q (w 0x162e16281ad0519 0xe7c1f280950d11 0xe7c2948696873f 0xb5c0e0439f8d42) (w 0xdbc51741c181b6 0x1384285459786c2 0x1776157851e8ba3 0x192431ec52d0cbd))) (q (q (w 0x7060cd81c08c9f 0x19f643188950f69 0xbfc18281a7042d 0x1a7601582a10546) (w 0xe5235bc3c10a15 0x28ec33a46cd86b6 0xf941af835b0b2e 0x13cc2aa46758182)) (q (w 0x1bd604180548dc3 0x1bde29d82a90aa5 0xdbc1b985ed0bed 0x1c3c2f6842e8e1f) (w 0x17dc28f471d86de 0x1cc616f86be8bef 0xa2239fc6cd07f5 0x165c13d871d0bba)))) (q (q (q (w 0x27241ff83e50e1e 0xf9421f844107c6 0x9408145dd86de 0xf943a883fb0812) (w 0x27fc35e4103932a 0x1c7601c838e8e1f 0x1d0e1ad83750b2d 0x5fc1edc3db0ac5)) (q (w 0xe541d585108e9b 0x1e561d583d28f07 0x2c23edc1a7053d 0x3dc206485181ee) (w 0x21be184855e90c3 0x151e2a384eb0bed 0x1af4352886f0d4d 0x17de35e86a70ace))) (q (q (w 0xe4243bc0f71171 0xac181487b803a 0x85e01582168607 0x1ffa3b7c02b0edd) (w 0xac16947ff8056 0xb4601582d085a7 0x2172165c02b0595 0xac189485d8056)) (q (w 0x220e01588a48627 0x228244ac02b115d 0xac00648a18056 0x9ce0158272801b) (w 0x5a009c02b0025 0xac31540178056 0xb3601582cc8c57 0x8ba3cbc02b0f2d))))) (q (q (q (q (w 0xac4ce422f8056 0x19844d686d28057 0x26540538790914b 0x22e6165828e915f) (w 0x164444680a70195 0x238e0128995072a 0x18ca479c25f067d 0x46414e499d801a)) (q (w 0x278617785c0935b 0xb222fbc5f70d75 0x5c3114225844a 0xe7c32342c9801a) (w 0x18c60c8863093cf 0x281635383b90c99 0x284635e83b90cc1 0x27244eac27713a9))) (q (q (w 0x28ee18183429457 0x1952173c36d05cd 0x6f43954a4b8a62 0xf941fe89e70176) (w 0x6f43964a4d93de 0x20943cb41bd8176 0x197c06386ba949f 0x5c009899c94ab)) (q (w 0xd241378302933b 0x293452a4a578686 0x1641c74a4d8ece 0x27243a1818b00b3) (w 0x3044ca87830b46 0x296618788f314ab 0x183c52fc42712e1 0x10141f88101020e)))) (q (q (q (w 0x1ec429881810a6a 0x10141f884790302 0x18ca530c0bb0a6a 0x4fc4b0810100de) (w 0x2ec1f884270272 0x48452c49618302 0xf941fd84790302 0x298e08488a094b3)) (q (w 0x272451b821b0f05 0xf9413b89d5050e 0x298c3684a658182 0x296416082db14ca) (w 0x29661f283fb132a 0x5400580110c39 0x114c23c896114b2 0x298429a840508ae))) (q (q (w 0x25864f78a4d0d42 0x1af452a825f0ffd 0x114c2b684790a62 0x1cb4090853508ae) (w 0x27bc52683fb0d0e 0x25863b383e512c2 0x27be4ea89c90d99 0x20124b0c9610dc9)) (q (w 0x1032402c77f0e62 0x3d41fd8a4d8e86 0x21bc4ca83e5100a 0x201632780bf0ace) (w 0x192c4ea89c906f5 0x26541f28805018e 0x114c3b3856710de 0xdee228896108ae))))))) (q (q (q (q (q (q (w 0x2842402c797067d 0x25841f2837b0a5a 0x21be22888de86f7 0x258252ac5290d61) (w 0x6f41fe486f90de 0x279c1bd886f1422 0xb3c3cb41bd87ca 0x19940ca87ab14ae)) (q (w 0x1e5c1a3437b8ace 0xb741678303068f 0x26223d5c56714ae 0x295e2b382df061e) (w 0x1dfc45281e7139d 0x27bc0ca81210da6 0xf9405d82df07f6 0x114c22b86a3132a))) (q (q (w 0x79e3b3852d0d7a 0xd241a182ff0f2d 0x220c3cb8704914b 0x79a382c8a5059e) (w 0x6f64b081bd10de 0x6f41f2852d1409 0x272439f41e792c2 0x1a9c45686bf13aa)) (q (w 0x1b9c36a83e50a5a 0xc7410b46d58ece 0x115c22986d48e7f 0x6f60f381bd12c2) (w 0x79e35280c70c95 0x228410b8167057d 0x1b56142865682cf 0x197a437c3e51455)))) (q (q (q (w 0xc842b848a58ff6 0x238c0d049618a6a 0xc43b8a0b05de 0x290c2c785b30196) (w 0x238e012845308ae 0x27be0dd80750069 0x10324b0c9610379 0x2a440978583007a)) (q (w 0x28ae1f28187017e 0xe5451588e30c95 0x94474845308ae 0x292a52cc3e507f6) (w 0x29621b1c3630ff6 0xfec228836311da 0x25840de876707ca 0x27bc31143638502))) (q (q (w 0x18bc080810700e2 0x11e40c081890f62 0x2ec29a840507e2 0xf941fd83590ece) (w 0xf941fd88e911c6 0xa0435081bd0ece 0xfec1ad83630242 0xd8e1b188ad07ca)) (q (w 0x19044c580eb1499 0x11e40c486bb0182 0x1a8405d8453114a 0xfec474876706c6) (w 0xd8e3a481bd07ca 0x2296084818d0f61 0xa6417784950341 0x1702203c407052e))))) (q (q (q (q (w 0x392471c2c3058a 0x44c0e7861d05a2 0x1e143ed829f0232 0x14b41b148e98636) (w 0x101c175842e92c3 0xc0548877081a 0x2a64ca80cb1426 0x32e07c83750819)) (q (w 0x5fa203c47b0919 0xc742b0440d93a6 0x192443786cc885f 0x265422b84530ff6) (w 0xf941fe81e707f6 0x1f0a2b0c1bd12c2 0x2c31146cd863a 0x1ec31147c3802a))) (q (q (w 0x5840a28143042e 0x188a03dc7c302ca 0x58403a814300ba 0x1b1a02ec18d02ca) (w 0x262e1af87c38a52 0x2a24f7c3e507f6 0xe542c785b310de 0x115c1f28a430bda)) (q (w 0x944ca835b08a6 0x4841f283fd07f6 0x6f41b1856113de 0x10be21788948ac3) (w 0x51c10b807f1395 0x28c40b28161028a 0x191436684fd05a6 0x274c26b817e8b1f)))) (q (q (q (w 0x158c16a858f0cae 0x1d9c05d84510636 0xfc43d842d587ca 0x63408480bb080a) (w 0x1fec3b382d509af 0x15841b181bd0a6a 0xff405d88a4837b 0x25842b081bd1422)) (q (w 0x14d41f2840507e2 0x4bc0928902837b 0x197c07a82d5818a 0x28aa1b1c9950da2) (w 0x14b41b14561818a 0x115c22084710856 0x2a43724363837a 0x187400d80e505ae))) (q (q (w 0x6343d88101020e 0x14d420286a10da2 0xd8c29681210176 0x10ac2f683e507e2) (w 0xf8c2c885b70882 0x2a622b81bd132a 0x14b44ca839b0cbd 0x934116802886c7)) (q (w 0x1d418e886902fa 0x39401a82d1029e 0x1874005806f0376 0x6343d88101020e) (w 0xd8c29686a101b6 0xfc405483ff06b2 0x114429a83e5080a 0x279c29688e88053)))))) (q (q (q (q (q (w 0x4842968a028153 0xa601482910152 0x2a6311807d0591 0xc6418982d1078d) (w 0x110416a839a81cb 0xefc07a842b08e2 0x1aa40de864910be 0xbac112424d8052)) (q (w 0x99440e83310a22 0xb56135809c844b 0x4040838a5f0c65 0x63429a840507e2) (w 0x1ec4014824d0d12 0x63429a840507e2 0x204404e4319849a 0x90c0bf814b05d2))) (q (q (w 0x41c112862d0106 0x33c06c863300d2 0xf8c2ea847108a2 0x1a9c0c686a908ae) (w 0x93435d868906f6 0x89618c81bd0052 0xe6a126c0850139 0x75c4e943198ac2)) (q (w 0x192408489cf02fe 0x994316818f0632 0xc6c2b184e90a1e 0x114422b83e30bee) (w 0x1a9434486a9037a 0x1b02014c029044a 0x192a112c36d13a2 0x79e14081e70736)))) (q (q (q (w 0x15e443b82b310a1 0x21bc14583ff004e 0x167c1f289d504ee 0xc66274896a8567) (w 0x644314864d0ac6 0xd8e063831b031e 0x63c2b183190c51 0x6441cd864d0636)) (q (w 0xacc0f3845106c6 0x1104521845707c6 0xa40de89950856 0x163c36a8a1c86c7) (w 0x197c18d856309d2 0x114405d80c71392 0x115c1f182b303ce 0x265421584411486))) (q (q (w 0xd8e1b18029037a 0x98414582791399 0x142c28784870902 0x159c274864d143a) (w 0x197c476831b0ac6 0x11441f283ff0736 0x79c1b1899508ae 0x265452183e30566)) (q (w 0x6f421584570882 0xb4c03d41e78052 0xa143e1407b8cce 0x63403d86cd0d92) (w 0xbf203dc0370da2 0xcc428782a9048a 0x135a142c265103a 0x2ec4e4807b0a6a))))) (q (q (q (q (w 0xf8c22085ef0566 0x79c215899508ae 0x11440de843d0052 0xa2416189d686c7) (w 0xd9c23d857904f6 0x9e417e437b87fe 0x174160832d0512 0xfc41bd8a1d09de)) (q (w 0x10f429a83e5080a 0x6f421589950bde 0x85a02ec68b00e2 0x58403b82fd828a) (w 0x1b341bdc2d302ca 0x634333805d0d92 0x10f41b182850c5e 0x1b4452b86bf08a2))) (q (q (w 0x17bc15984710bb6 0x265422b83e30882 0x6f4215802903ce 0x85c138809c80bb) (w 0x5fc0a2814b063a 0x188c083808302f2 0x1c402e80cf01b2 0x11c422882850c5e)) (q (w 0x1afc0c686670bb6 0xacc368868b14ae 0x115c1f184410bde 0x6f421581e7132a) (w 0x364311405d8052 0x17401b807b019e 0x17bc159843d08a2 0x265422b83e30882)))) (q (q (q (w 0x6f4215802903ce 0x1eaa014c1e7115a 0x274436f405d832a 0xc5c188821680f7) (w 0xa1629686bc83cf 0x31c1cd43638e92 0xa4330870306c6 0xe6e0a2880486c7)) (q (w 0x187c1e3c0690a79 0x22940c680d9019e 0x14d420283f10212 0xa435183630da6) (w 0x290c159828486c7 0x10ac22b844107c6 0xa43a48703037a 0x23a4368402986c6))) (q (q (w 0xa160758750837b 0x6f64f3852d0379 0xf641348a1b0a0d 0x159c16f89570682) (w 0x1a9435386bb0612 0x6f64f381bd0bee 0xa40de88210c9d 0x9a41378166837b)) (q (w 0x22820b3c3090682 0x159c0b382dd050a 0x1eac32586450cbe 0x28141dc865f0c8a) (w 0xd8e14089e707ca 0x18ac2b382df02cd 0x192c322864d0cbe 0x1024079859689af)))))))) (q (q (q (q (q (q (q (w 0x26541ff80ef07ca 0xf9426b80c70ea2 0xd8c220843f13ce 0x22ba1b1c029037a) (w 0x1043b384d78192 0x14f63a883e50812 0x1e2c2b0c35f0bb9 0x265429e84d70b1f)) (q (w 0x1d441f284090082 0xd8c4108029037a 0x40c1fe41bd8052 0x21ec520410387ca) (w 0x1d0c3c5436387f2 0x2654081843f06c6 0x27c43a880f901ee 0xa41f281bd0812))) (q (q (w 0x21bc1b783e28207 0x40c239858f132a 0x26543a880f90812 0x40e01483e5037a) (w 0x27ca0dec3d50ab5 0xd8e2ee836f0ac2 0xd8a1b7c18d08dd 0x394150436387ca)) (q (w 0x1a1436886bb01b6 0x14b434440e58d42 0x10143ee846e8a7b 0x7543c0446f8a6a) (w 0x1ec406c80cf0c66 0xfc423786a5031a 0x14f40758535080a 0xffa072c0eb01ca)))) (q (q (q (w 0x22402a446f8e86 0x21ec50741d183a2 0x1024020899507f2 0x11cc07280f707ca) (w 0x265423787510242 0x3dc21f83e50812 0xa43a8847301ca 0x62423b40e58206)) (q (w 0x102402084d68207 0x11cc1b180e488df 0x26543a884090082 0x8ba072c02907ca) (w 0x3bc3a1453d8286 0x10141f8836e8ac3 0xdbe3a880eb0a6a 0xb222c7c2c51479))) (q (q (w 0xbfc10b42c98026 0x394296874885ff 0x1c0c1b184728b23 0x1d441f284090082) (w 0xa407285910d7a 0xbbc130832e8053 0xb4c444821681cb 0x109c4bf875086c7)) (q (w 0x14d420283f108b2 0x8f40d0459193ce 0x167e50588770b2f 0x1a244f380db0b21) (w 0x11da2c8c0290d1a 0x193c2eec4590246 0x18ae01484590ea2 0x11741b086d70c79))))) (q (q (q (q (w 0xea43f1834f08b2 0x18ac1fe843f07fe 0x192231ec02907ca 0x11643a8863d0ac2) (w 0x10fc1ff87e3069e 0xa41f2862b07fa 0x15864b4872a869f 0x267a05ac0b502f5)) (q (w 0x40429e462b80d2 0x18f6137876e8a7b 0xa2345c9890692 0xc1417f46d588b2) (w 0x1b541b7834e85ff 0xdbe0cd86a6860b 0x10141f882850f61 0xd3c36a836f0a6a))) (q (q (w 0xf1c3194767860a 0x1d4407580d9019e 0xdbc29a840507e2 0x1b543b38591069e) (w 0xd84522434f860a 0xd9443d83fe86df 0x6842d885bf0aee 0x14e41e084970482)) (q (w 0x1e3407b855503de 0xf94204804105e2 0x160a1b2c0290ea2 0xcc21e3c0bf018a) (w 0xdbc1ff45918436 0xdbe1a6836e8ecf 0x1e2e32b89d10ca9 0x21c229ec0150a79)))) (q (q (q (w 0x142451341cb8396 0x144c2a9478d93a2 0x8c14e848d05d2 0x89452081d70d62) (w 0x1a9434486a90d82 0x102402080eb060a 0x1b543a883e507fe 0x19223e1c1210052)) (q (w 0xc141ff87c30bba 0xa436a875107ca 0x1774112880c8bbb 0xf9435286d50812) (w 0xd92112c3050d12 0xc1435482250daa 0x21641c84225869e 0x79c4058216860b))) (q (q (w 0xd9642e839a869f 0x1e421cdc4f30a19 0x31c06080c90082 0x26543a883ff0812) (w 0x143636a822507ca 0x1fe22eeca510519 0x175c17c407b80f6 0x70c0f947c38b72)) (q (w 0x6cc145402d805a 0x1e442d682c504f6 0xd3411283e301f6 0xd843a8804107f2) (w 0x1024014845d06be 0x189207dc6d507ca 0x4f4034860f13a2 0x1e440ca80a510fa)))))) (q (q (q (q (q (w 0x3ec03d80eb0242 0xd841af8373084e 0xd3429a840507e2 0xdb4090850d07f2) (w 0x1d441f284090082 0x1b5c3c5407b8daa 0x11741b68373087e 0xd841af83e50812)) (q (w 0x143403d83a9069a 0x188a03dc0290daa 0x2940cd8983145a 0x10fc20487430e62) (w 0x3ec07586bf084e 0xf9420283f10ea2 0xd3421e86d50a6a 0x48403d86d10a1a))) (q (q (w 0x102421f8742814b 0x294325875101de 0xf94286834d00f6 0x11bc3a8407b8daa) (w 0xf941fe83b90daa 0xff203dc22500f6 0x8840d940a589ae 0x16b4145828901f7)) (q (w 0xd7c3a183e304f6 0x10fc1f2845d06c2 0xba447943b987f2 0xee4286446f8a1e) (w 0x1b54204868f0052 0x29403d822507ca 0x1024020839f044a 0x1b5403d875107ca)))) (q (q (q (w 0x10fc15985ee80f7 0xf9422e83e30882 0x1ec1128029132a 0x1b5433a8776814b) (w 0x9dc05283fb07fa 0xa44ca83e513aa 0x1cba014c07b044a 0x13440e281d70936)) (q (w 0x228c392407b89a6 0x27ec39789d1014b 0x1a6c26984d1099e 0x14c439242258052) (w 0xe7e014835f0567 0x1ad41cf89150565 0xb9c15142b38052 0x9dc365807b044a))) (q (q (w 0x134c1f284d50a3e 0xa6014869b0566 0x12a203dc0eb0545 0x20ea112c4c513ca) (w 0x114444c42b3830e 0x40408386fc85cf 0xee64db8216873f 0x236a22ec0290ed9)) (q (w 0xb8c43f44d780ce 0x116446f87468a1b 0x5fa33ac75108a2 0x40431146d58496) (w 0x131427f894e8daf 0xee616883b88e5f 0x27623a1c1010c1d 0x9c426b476d81ea))))) (q (q (q (q (w 0x13bc0e3849a89af 0x13be08086328937 0x259a3bbc45d0d75 0x14843bb478b861e) (w 0x117622e80290d72 0x1d7a3bbc2df0d4d 0x9841cd47918306 0x1f7602d812c8737)) (q (w 0x1582253c4e9094d 0x197c22e80c707ca 0x5fc4e985628ac3 0x20460eb82248ff3) (w 0xa8241dc0271101 0x41c36b485983ce 0x1cd41b988188daf 0x217e39581091332))) (q (q (w 0xffc4e48a3307c5 0x32e1f2835f0196 0x32a434c3e50fca 0x1f9422e86d10dfe) (w 0x1584395885f07ca 0x9240f040cb8a46 0x217e0c389b08ac3 0xffa437c4f10f4d)) (q (w 0x8f42ec4871890a 0x21fe524887b8532 0x2112405c3151015 0x68c3c648458306) (w 0xa43a2478d83ae 0x204608c88109113 0x222244cc5230e55 0x21741a440cb8196)))) (q (q (q (w 0x7242ff43498336 0x129e1b684a69113 0x228e13b80eb052d 0x4f43d880691301) (w 0x109c0c68971073e 0xa432e840507e2 0x1ec42a08980873f 0x40c31f45418336)) (q (w 0x1bec43448a580e2 0xa2c16281b290d3 0x21410b48db8512 0x9c4135821691bf) (w 0x258622c856a91d3 0x3be07783e50ecd 0x11723b3c1870e9d 0x25841cf81870e9e))) (q (q (w 0x3cc07749678052 0x1bec22b845312ce 0x11741cf80c70052 0x1e5c1b282be81df) (w 0xc1c0c8833f0f76 0x18fc13a882a81e7 0xe2215fc181030a 0x3ca1b2c3e5018e)) (q (w 0x1b3c1b286e305be 0x3bc3a880eb01ea 0x1a04065845d073e 0x21a436740ef8052) (w 0x3bc22c874711da 0x3ce22e802908a2 0x229409b43898ea2 0x27821cfc3f1084e))))))) (q (q (q (q (q (q (w 0x3ac1cf43e585d6 0x63401484050176 0x1dbc1a34335866a 0x65434582dd059e) (w 0xe2419a86e3059f 0x3bc34080cb01e6 0x1ca2079c0290cba 0x14a406543358a52)) (q (w 0x3ce01480f30e52 0x114422c88ed0e8d 0x3bc01486cf06ca 0x25ca1a3c45d01e6) (w 0x3cc063834701ea 0x884101434788ba 0x1c121c4c2a906cb 0x1c121cfc6810322))) (q (q (w 0x3d433a416782ce 0x1b8c1cf86758d9e 0xa407780f3068e 0x50c0b140ef8196) (w 0x32c29080ee81e7 0x1ffc31e83428197 0x10440d0463d8322 0x15741ec855e8823)) (q (w 0x20ae44e88268e0b 0x1e9a434c089042d 0x3bc34f489d89e6 0x1a7a452c5210052) (w 0x1484340865d059e 0x4f40348540859f 0x109c0ca869f050a 0x10141f882cf12c2)))) (q (q (q (w 0x1ca2142c5210cba 0x13fc4ab42cf897a 0xa1426088a48a83 0x22962608028850b) (w 0xa1629082850e72 0x1502127c24f0a0d 0xb7644182dd0606 0x1d5a181c39f0d9d)) (q (w 0x1f6a07dc81501f6 0xc1c4ed439f860e 0xc0c3b682848a83 0xc0e45285210d3e) (w 0x3d436782bf08ed 0x258416f869f0ea2 0x229418182850a42 0xb7425b8732857f))) (q (q (w 0x1a7c077867502ce 0x15ac3a386810e72 0x229415f82850a42 0x3bc45286e281df) (w 0x1fc33640ef8a42 0xa160b08165028e 0x1cfa15fc1c5094d 0x141c2ae4303862a)) (q (w 0x129e2bf88e2862b 0xc5233ac4f310dd 0x13942a143158e0a 0x68a39fc2d3042e) (w 0x153428741a383b6 0x1d4613088e283b7 0x20fa3edc4ed14e5 0x103618d8109081a))))) (q (q (q (q (w 0x1a7a411c0d91045 0x96c52d486f8a42 0x26ea046c08d0112 0x118420f488381ba) (w 0x1b5e08486d691db 0x1f624b0c4bd140d 0x12d444b47d986a2 0x9fe13f8850912f)) (q (w 0x29e2345c1950d15 0x13443ed4851899e 0x236129808c8fb7 0x1faa117c18d045d) (w 0xc2cf4253838e 0x1fae17a89168b3f 0x1e0a0b3c56702cd 0xfb413f434d869a))) (q (q (w 0x135e0c784d684ff 0xd3229ec0cf0a79 0x60c4c3434d916a 0xcd625e83348307) (w 0x21bc39c80ef068e 0x22441a740ef8a42 0x2140be434783ce 0xfbe30d83ee8f07)) (q (w 0x1e4a30dc14702f5 0x1b543f7486f829a 0x133c26980a48dab 0x98c13085c2814b) (w 0x7bc15f855489a7 0x3ba3f1c4590fc6 0x12e435940ef914a 0x75c189829e9123)))) (q (q (q (w 0x259e0c486388627 0xa2a277c10709dd 0x1b842e0497f84f6 0x6bc01849818e76) (w 0x18ca018c58b051a 0xc24382458b8226 0x25ee225897a8e0b 0x3bc4c1c52b0d25)) (q (w 0x267e0d382a29313 0x1d461968751065d 0x267c42c49b18e76 0x1d4073816490b3) (w 0x26de043817e933f 0x21c0bf83cd0141 0x273612582169377 0x16624e8c05f1081))) (q (q (w 0x98c39d49d581de 0x61c03d812a93af 0x75c077852b0db2 0x238c01849db9312) (w 0xcb44eb83308063 0x2786459839493af 0x59a4f2c52b0db1 0x276a0b3c39f05ba)) (q (w 0x1b0a4c4c9890a82 0x7f447149db8a56 0x276a4d8c9b113ae 0x5024c4c0ef1312) (w 0x50620584350b3a 0x229a21ac2790511 0x103c3c3859d86da 0x275e2958650914f)))))) (q (q (q (q (q (w 0x16c24c4c0ef1312 0x6841f6827f0282 0x16c02f82a91446 0xa644fe86ab047a) (w 0x3d44ca82771492 0x9fe1f68a228283 0x124c07781410f41 0xafc3c347a19312)) (q (w 0x210a15fc7fd1366 0xbdc13f484381ae 0x26543b189b30816 0x1644146427f81ea) (w 0x3d415f4591858a 0xbf40be42bf88b2 0x1d8e1e783cd04ba 0x1e844c4c0ef13ad))) (q (q (w 0x11643a987e28f43 0xa64021840e8fc7 0xdb41c649db81f2 0x279e260850a871b) (w 0x1b624f7c1870659 0x27c6077852b0566 0x59403a81430c21 0x150434949f382c2)) (q (w 0x27c4077852b0d86 0x9fc02187fc8a83 0x116413fc0f51366 0x7425683909367) (w 0x124c4d982bf004a 0x288a2a0c7a10a82 0x5a4d9c12f00b6 0xc7412e49f18292)))) (q (q (q (w 0x13fc0e9826b010a 0x1f7a4fdc18f06f6 0xc6431a47df84ee 0x10f422889fb107e) (w 0x1b640c387fb08ee 0x1a4c260867102ce 0x59e05d80ef0e2a 0x11440c388d70db1)) (q (w 0x3bc09289db025e 0xba411e8a2301ea 0x3d413b8a490532 0x1c4438a81670d86) (w 0x124c077852b0dd2 0x1e8405e80c30a82 0x3bc3d141258a42 0xfac2054125824a))) (q (q (w 0x15cc2c680cc82cf 0x8c1434319932a 0xfb453643eb8632 0x49609289888a83) (w 0x102a1bdc18f06f5 0x1e8618c88af07da 0xfae13b83eb0d55 0x26ec0bb843902fd)) (q (w 0xa4c3a94439810a 0xa4e43a88850e96 0x1dda3a9c2a70f4d 0x150418c477785c6) (w 0x1e8e28b89648a83 0x1d2e43685150e95 0xcc4196826307c9 0x17ae2f58442910b))))) (q (q (q (q (w 0x62457c9050e81 0x440d281a71452 0x1242482c0150016 0x1d9414c82ef05d6) (w 0xe2c010836892cb 0x177c5214369871e 0xfb4430436986d2 0x8403185870aee)) (q (w 0xdcc199838b071e 0x96c42645df932a 0x238c442425b8a06 0x1dbc19f48618bda) (w 0x26ee25c87369313 0x273e24f81c5139d 0xc624edc2751069 0x64411849fd814e))) (q (q (w 0x8c622582df12f6 0x154a4bdc1930271 0x2372501c53b05ea 0x12f446e4a058982) (w 0x1ce2503c5230e4a 0x1062502ca07140a 0x4741504a07823a 0x1f563ea83fc941f)) (q (w 0x28461af84b31201 0xe3a4c8c991070d 0x2a22498c12f1262 0xa2401c805f04ee) (w 0x1ac2509c12b0262 0xc7a2c2c80d0b0a 0x3bc3574a2784b2 0x275438f4a298d5a)))) (q (q (q (w 0x275603086348e3f 0x28ae29580ef0c21 0x107a516c0ef0d29 0x21e43394a31823a) (w 0x28b6516869290f3 0x28ce1e58013070d 0x116c51ec4f10aa9 0xf3e1e783de9483)) (q (w 0x20ca170c44505c1 0x740954833896e 0x15043d04a45825e 0x1e86478832e8a83) (w 0x4bc13e803b0bfd 0x1e8414b829b148a 0xd5c20b47a19176 0x1b1407786c2948b))) (q (q (w 0x293601486da9497 0x185427049e593ca 0x11643a544e18b86 0x29660c986348e97) (w 0x12aa514c52b1451 0x14843424a5b834e 0x97c132890494bf 0x1a0652f868094c3)) (q (w 0x159634285650629 0xe3c12f89410cc5 0x25060d381a50a1e 0x12941b684e90982) (w 0x298e33c81a70952 0x1a12532c4c30c19 0x4400580151456 0xa9636b82a494d3)))))))))) (q (q (q (q (w 0x184436bc52b0d09 0x4400a800b14d7 0x2064532867694db 0x19e452d8a6d06da) (w 0x2c00a801114c6 0x2996261867694b7 0x18642878a610cc5 0x13a425680150016)) (q (w 0x296e5318a5b0022 0x2986332852d0d09 0x118623084670749 0x9dc06080c90009) (w 0x124c1c3841e800b 0x11ac085839714b6 0x83443c8213063e 0x543408a690c42))) (q (q (w 0x84e32280110016 0x14e424c83bf0f4d 0x1d7427587b50a26 0x119e33d866b05e2) (w 0x119c24cc93d0c3d 0x1aac16182c50a0e 0xe9c1cb8493041a 0x188c13b84b91286)) (q (w 0x119e00a80110016 0x72428387f50931 0x2c00a88e30afe 0x19ec335820d0022) (w 0xa6224cc3970926 0x15e40d981c9121a 0x19ec33585bd0b52 0x24f623587f8921b)))) (q (q (w 0x188419881810f8e 0x298e00880150016 0x29ce3f681c90009 0x19ac10d890d05d6) (w 0x30406484990fc2 0x84c13b894308ce 0x29b430c862114b6 0x29a453088790c46)) (w 0x4400586450d02 0x90d802a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1744497695670285838739836003065862),(6,119860593524869),(7,1035946675980648595),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(20,66527433515093),(21,7121289985950399873177),(22,70126110063690805182537894),(23,990895282853200005),(24,8194355953691415560143200380420102),(44,57179302404103),(46,9408978994411810865305),(53,720660063086321797),(57,119989023840511190087385094),(61,12282282007),(70,127007955738767),(74,454910297111961625),(82,125351507066965),(84,65894058047291064350457910),(90,8191210140627239084179),(101,761166618121920597),(104,999917329071677590),(106,14429888659),(113,57180980633648),(114,35737819275296),(119,16979255381),(121,990895282853142668),(125,88255274563518880117104644),(129,6308765713),(134,572004985794387993),(146,1139537711398584407),(160,3763527634444456501268),(164,122060556427411),(179,51683154124822),(193,35735805788177),(207,32040223829836485148057604),(208,1324114368627269638),(209,127005875363990),(213,468429892288667684),(216,1315079681447600132),(217,1315106069726666756),(222,1153061707239252167),(223,12148121733),(224,8412706195644597207193),(225,1026919682631049348),(229,727941992397229697565156818950),(230,14351972260597132320786),(232,7305698876042572267655),(237,572014333656555568),(238,819750800968704134),(239,1035923583082487942),(240,1035927981531652230),(241,140203706269759),(243,105015642783906),(245,869299194305052825),(246,130857454854279),(247,572008833883758630),(257,3910998007541573992492),(261,31435797966661147397955637),(264,441403896880578610),(265,923343489546346520),(266,869299193499557949),(267,102266259734690),(274,9187518997880366219398),(278,113260906021007),(279,67103500285672163697148052),(280,9445872501803636498580),(287,30239925592079),(289,999883789940473998),(294,6494042131851214160008),(295,131407076245681),(297,468430989786751023),(299,84023517582450822507331602),(301,77077839336829595006673032),(313,869296994543485073),(319,38387158331941710465277956),(322,614084758006532751171349807224),(329,4685941425714630418487),(338,7010586998011172257846),(345,69824827367449),(349,9298023808193998979227),(351,8560329651539981819929),(356,981897982156128310),(357,869298644079460514),(358,140750441693329),(359,136354743648361),(360,103915996954786),(361,139100905914530),(362,52896740328292604724740232),(366,9408979015304142626978),(368,17114554581),(371,140200484135007),(381,14462814842529937571886),(382,95669055668379),(383,869299743725289634),(385,140200551743650),(386,5903647236803349250116),(393,9408879909722651959458),(394,1153061707775983790),(396,3099161102320341663748),(409,468430991934283783),(410,139104864895081),(412,391851654649405465),(414,4362584081),(418,1153061705292939440),(419,67102135271651103980306577),(420,9445602257236074447001),(421,80273342496835),(422,15053011587991498956848),(423,67102135280663800927486102),(425,216060880781411),(426,125358554259588),(427,896305396087570564),(433,76472675441738631538278548),(434,3910998007541573992485),(436,2150192939741899187634674007064642),(437,139654017433774),(439,32039855016569794759639046),(445,9335043388883439091857),(446,12027736550504854511622),(450,117661570228358),(451,126457663250566),(452,3910998008641286946853),(454,109408386842632),(458,15053020595190753755202),(460,923326993851793540),(461,572016533283807279),(462,932334193106534532),(463,12953510051),(464,986377388634980484),(465,468430992672546863),(466,119860593524899),(471,6979690533),(476,1148517422460141730),(481,8523538511),(483,15089819494548301324294),(484,10810269458237556883522),(487,16040730828),(489,32946918338680239438708780),(493,1148539964663251087),(496,1712272),(497,15053020596840490975298),(498,14905446628856175190060),(501,25389656068923175989297158),(503,311994441502579288907440308268),(515,468430992873914404),(518,9408875427564239454361),(520,262474118187664802384907116550),(530,382835107062530056),(535,77380661294707545201705110),(537,56631157776409),(538,32989308690452),(540,5152261935094808904266996000104584),(558,57180443811892),(560,1148540514956050595),(563,35727160751160589744147254234101227540),(567,7121289977150145626175),(570,51683221053465),(574,213861857525859),(584,32040297616812779986280454),(588,2397609171955388344947572273339892460968624132),(589,468430992672481327),(595,2150098845719558045365482201071620),(614,35735805788168),(617,1842030526073356337),(619,95119098388615),(620,855786744276238478),(624,32947139744644019507281964),(627,7674633757517434462344),(631,810732055700734004),(635,69827176489039),(637,106115154387079),(642,139654017630382),(643,131407076245678),(644,139654017376430),(646,139100368961689),(670,999920074293977235),(671,59380607754257),(672,28412966872728175315566596),(675,122106193754026809466961970),(680,572017629976780822),(688,1035927981732978822),(690,9408961000355675881635),(693,141295700869184),(697,1751936540138848260),(698,2040007),(699,1769950938648330244),(700,1787965337157812228),(701,999905232900243598),(702,1751958533056086060),(703,1823994134176776196),(704,3318039),(705,1842008532686258180),(706,68915413032346338462171156),(708,3350793),(709,6752319061932744146996),(711,454899300049502253),(712,292763115857379348),(714,3252503),(715,1324114369768120326),(716,16979525716),(717,3350807),(718,127004733988935),(719,1324114371378864147),(721,3350817),(723,3219749),(724,3252517),(726,3350821),(727,3186983),(729,3252519),(731,3350823),(732,1769972931565568044),(733,14352044320389790793794),(734,1783483730447679532),(735,14499618272979467206722),(736,1819512527466643500),(737,1842030525603495980),(742,3350833),(744,13429725138800880484396),(746,3350845),(748,38085074315869460290191404),(749,3350847),(750,3837193012449508696084),(751,3837386685925652889616),(752,3187015),(754,3252551),(755,3318087),(757,32039965719555534293139522),(758,14942340130748496445506),(759,14610298737421724516418),(760,2150158273189152981948456065581074),(761,224307217989731),(762,815235655193903188),(763,8191165085933495566388),(764,57178698678317),(767,262463237744553761983627837444),(769,311992929939422362203222278210),(771,80273342496875),(773,1837537925454880826),(774,92368775725188),(775,1026900988382969956),(776,954843394345042004),(777,968379483134885942),(780,864771401797632064),(781,999919526551486614),(782,138548264091780),(783,1143994578694602878),(784,963850593599782998),(785,819735405523927094),(786,1035908187637710950),(787,684627416702812184),(789,761196308224704647),(792,10805051408),(793,810728206269186100),(798,1153027620096778402),(807,10200973336),(813,57180980633668),(822,1117012568181407864),(823,7969754636150751002757),(826,314470321581096005162735452204),(830,6752183940747769995358),(831,9194766404),(832,1335416),(833,141304291852501),(837,9445602263832808669337),(840,1044962120432017577),(846,106115154411670),(853,32989040254996),(859,59380607868999),(864,1035926876180766772),(870,140203236507823),(874,628940642424331268322118254734),(875,1745059),(880,69825297104943),(885,1035926878865449012),(887,1144039658134085701),(888,1026937271394050132),(889,138553766912105),(890,7305658333200229924999),(891,69825297096763),(892,140754602877121),(894,1116972980930379896),(896,9445881489758954578080),(898,1153061706232504503),(903,76473265944726119182745652),(910,57179302453255),(911,139104865665144),(915,968391030826279062),(919,1148554809680715945),(920,1139514621787897910),(925,14905541226988472623148),(927,77380587498742194661343394),(929,8412404431376664789092),(933,8523669591),(934,9408839390521353044118),(935,382835107532316694),(936,14905446628856108064800),(937,463021614547717266309927780396),(938,382838957635182617),(939,382838957366747161),(940,30225580658762184805892100),(941,549712177088217122676359151752),(942,69827176489022),(943,17593863946257),(944,57181383270470),(945,4239536171769933726358021562695822),(946,34088551882774),(947,382841706011369494),(948,140202162692249),(949,954847243776589908),(950,572004987136565273),(951,106115691282594),(952,972883632652992648),(953,141304358969408),(954,468429893161099300),(955,139100905013300),(956,140202229817494),(957,66527836299312),(958,1153060057501933694),(959,106115690905654),(960,140200014823574),(961,8191210148874247422097),(962,17114259606),(963,572017632124526614),(964,12282150975),(965,140204444467393),(966,9371986446864738492566),(967,1040449722765156487),(968,35735805804561),(969,855768601864618126),(970,32946918338680238968946732),(971,869296994543542434),(972,30240126828564),(973,16711581748),(974,2039860),(975,1148536666665304214),(976,2150098845719594947859730302967830),(977,69825297244211),(978,968361891083747464),(979,262470492037476332793191841836),(980,118209782292615),(981,9408978994411810865312),(982,65289816367810443771281472),(983,7047444454062500708488),(984,74961296977421648721526932),(985,84122639433780),(986,69825901346878),(987,10067542163),(988,14295687315),(989,855784546259771542),(990,14429986999),(991,571992890495336480),(992,8523571262),(993,32038895686787773938122796),(994,46733808001044),(995,84122774044758),(996,10939973686),(997,6493974569610265034885),(998,571992890495352870),(999,972865490711019653),(1000,53198639719287136334233736),(1001,76774685648313290471948430),(1002,414377898989232148),(1003,846764701211852893),(1004,32039670540121858879045636),(1005,33551491928950896100589612),(1006,13745371906055),(1007,91812912341014),(1008,32989040255012),(1009,8560329651539981877303),(1010,55531511914578),(1011,16980336855),(1012,14899970267),(1013,69826370822199),(1014,34088551882790),(1015,628940642424331266672850813070),(1016,3984965149814021595204),(1017,57181383336006),(1018,571992890495377446),(1019,140754603065559),(1020,9408875427564709216406),(1021,6174547993),(1022,572004986129932313),(1023,140750441808034),(1024,83015275585544),(1025,55531511914516),(1026,58337681405932863178948768),(1027,414377898519330836),(1028,6174220305),(1029,1148539963320828054),(1030,1026919676791791668),(1031,1026920776303419446),(1032,9187518997881305768087),(1033,990895284665188492),(1034,382836208453320729),(1035,69827176292414),(1036,6778691654),(1037,13355491413),(1038,35738288914449),(1039,382835108740366361),(1040,6308765721),(1041,8117414157133347430533),(1042,12752224443),(1043,69825297104947),(1044,999903581619536019),(1045,824249999797502003),(1046,4685968447862754295870),(1047,869299193499615293),(1048,554003234286264358),(1049,6912925764),(1050,869299194305052817),(1051,1040437078246555702),(1052,30240126844950),(1053,3136216737647807332357),(1054,990898033511268492),(1055,140203706269879),(1056,238708374114467845),(1057,990909028627644563),(1058,35738154639377),(1059,7674638263316085088398),(1060,8523579479),(1061,7600851279873414643848),(1062,7600851276025123946632),(1063,990912327162527892),(1064,32946955232168386186657838),(1065,752170961121763381),(1066,118761685459092),(1067,999887088206897294),(1068,12282331286),(1069,6174547985),(1070,106115557081250),(1071,3210116310531607797785),(1072,17614096554156082120668581585479909408),(1073,572014334193680422),(1074,495453140528291910),(1075,140200014823577),(1076,837764099563708551),(1077,35738154827801),(1078,69827176489054),(1079,7010614012461909713038),(1080,3726688205987186515988),(1081,454910295165779973),(1082,468430992404308006),(1083,47832917008403),(1084,100616253939798),(1085,2555846072693576652372803670343702),(1086,972865490711134341),(1087,171519926963825246001728762837231802195990),(1088,382843355748802580),(1089,84122639843412),(1090,14905446628855973863456),(1091,140200686051494),(1092,17614360195764928077432756408097587204),(1093,1035944471051493460),(1094,56630687973398),(1095,14647012062339038109700),(1096,1035926878462746676),(1097,9334975842585475760268),(1098,9445881505701738938530),(1099,572023680378134576),(1100,16913473636),(1101,140202631618623),(1102,2576140874392338483305826174320684),(1103,999899734335553686),(1104,1148518521837469846),(1105,83017289097269),(1106,8120885333),(1107,8523143429417253658646),(1108,106115154362518),(1109,140754602934335),(1110,17114259609),(1111,17046528094),(1112,138553766617157),(1113,60480119677005),(1114,7181500464),(1115,25994340335139282386731012),(1116,7121258459652959781012),(1117,34088551653395),(1118,6107603012),(1119,140754602877118),(1120,4501460462632102674469),(1121,35738289045529),(1122,3910984495093021786156),(1123,140204712845505),(1124,1117015317564457080),(1125,69825968529475),(1126,981897982156210240),(1127,468429891214639141),(1128,69822679752751),(1129,314468809981077105611274305580),(1130,122060287959063),(1131,1148557008100139198),(1132,6494033124651959435400),(1133,88255274473445787856699396),(1134,876648),(1135,837764099563724943),(1136,441397847553171511),(1137,14905446628856040955950),(1138,1117010915222388856),(1139,69827176046639),(1140,837766848812695697),(1141,69825296998447),(1142,1148538315932745878),(1143,11252991316006586122306),(1144,30239858483222),(1145,869299194304921649),(1146,1004420927289540672),(1147,468430992672219143),(1148,262473817100029646078455365636),(1149,468430992672677920),(1150,140754602877111),(1151,138553432137854),(1152,486445941273698372),(1153,17614157431096058850378155918396276740),(1154,792726454089752592),(1155,69825297129531),(1156,3837377684776262672452),(1157,1482836),(1158,923343487666364440),(1159,1026940575633997924),(1160,9408974521052310274238),(1161,118210252169382),(1162,58830852235332),(1163,69826370846779),(1164,2150187984959095415146879673450502),(1165,981902380337037398),(1166,50583642480708),(1167,1139547059999326328),(1168,999917878961684551),(1169,14942434715137905098818),(1170,14610393321811133169730),(1171,1004420928631717972),(1172,17114521783),(1173,14027423943),(1174,5704884256),(1175,122060220317767),(1176,8191322699823677906952),(1177,1826848),(1178,8117490733720645304465),(1179,6493974569610130817159),(1180,15053002578593220976646),(1181,57179906801696),(1182,9408875423716418519190),(1183,57181517504580),(1184,1044924731130445894),(1185,463906499438460975),(1186,463901001544548359),(1187,144296838723706290810476723457673614475268),(1188,13355515972),(1189,8412683654553561759844),(1190,88255422209552704338296836),(1191,136905171468519),(1192,6308438033),(1193,67102983767830900373586054),(1194,468429892288561160),(1195,1148557009173881022),(1196,7969961814377993674887),(1197,1826908),(1198,118757524643975),(1199,6913015887),(1200,6778675277),(1201,55312193634059060834254911),(1202,2150187977402165231818591191613446),(1203,1026899886589091873),(1204,55531042127892),(1205,60480119382033),(1206,59380540940324),(1207,52232909922324),(1208,972870438983245957),(1209,35735805804564),(1210,549493036112338997),(1211,15089914069593136472110),(1212,991299),(1213,972861642219094161),(1214,972883632652992660),(1215,29139474219027),(1216,122106193731505510781763628),(1217,16979918932),(1218,571992890830938160),(1219,17593863929873),(1220,7121289985950399873184),(1221,1139510766987681846),(1222,1148557009912316094),(1223,571992890830938144),(1224,8486502191785355886791),(1225,127008492937351),(1226,67),(1227,81917643235378),(1228,127005875314838),(1229,999917328668999815),(1230,981897982156111924),(1231,8117526762517664243845),(1232,571992890495352854),(1233,571992890495377430),(1234,15905652784),(1235,720660063086247957),(1236,1148524020133838998),(1237,972861642218995745),(1238,104465886920839),(1239,1144041864204501158),(1240,14905541226988472541216),(1241,2068969201561741969173824617463812),(1242,981901280825409620),(1243,8191286718314249896081),(1244,544996034964398118),(1245,1144040757646008425),(1246,139654017433777),(1247,15053034108739421585474),(1248,2576128490155799620174094440783916),(1249,57180846399558),(1250,572013783833829438),(1251,69825901084731),(1252,15089819494550180372486),(1253,981897982155882520),(1254,860289795288826018),(1255,57430728629137086601814086),(1256,29139205824517),(1257,16040902799),(1258,954842291477094409),(1259,139098422149144),(1260,69824827531286),(1261,869299194304995473),(1262,57178832896047),(1263,12282282137),(1264,1010192321428087880139038900290),(1265,9408974521051840512190),(1266,9335016377178527694912),(1267,8121073772),(1268,118761685434400),(1269,77380587534779238151618708),(1270,454892702778163205),(1271,35738289143833),(1272,999920077381402771),(1273,544757697290703325330637111380),(1274,47833453633555),(1275,56630687506451),(1276,33539064520742),(1277,631425893117021212385293271185),(1278,3099161103420054618116),(1279,1148557009039884481),(1280,54432000286740),(1281,69825297080375),(1282,107),(1283,999917878962077879),(1284,999903581149773966),(1285,47832447107091),(1286,13503584176538181550119),(1287,14429962423),(1288,59380540940373),(1289,25994340362177373765050388),(1290,745555),(1291,6979706919),(1292,69825297277007),(1293,1148544911525994665),(1294,33249297412579079886569538),(1295,66527232049220),(1296,1116976830227726456),(1297,30830043577577798159613956),(1298,1747451633954234372),(1299,9372022455321329352886),(1300,139102583685172),(1301,1139490979067232343),(1302,139102583947432),(1303,262470492037476332790507159556),(1304,122060220711095),(1305,1035947775090065607),(1306,999917878961954963),(1307,247607957346947703477347958790),(1308,69826236973135),(1309,77380661164111952772087968),(1310,69825297244222),(1311,1044962121572753543),(1312,8523472958),(1313,14610298740171107565634),(1314,67103352950414751847989380),(1315,423386197419933721),(1316,391847256133115929),(1317,1139528367697477686),(1318,7896071221203576725568),(1319,7121298999747059982498),(1320,57177826238501),(1321,1319612968828518444),(1322,139100301328436),(1323,140204712665241),(1324,954851641956925456),(1325,864780748921446502),(1326,118209782268057),(1327,2039971),(1328,1335348),(1329,5172583958779237992393944137695280),(1330,1049465718113067108),(1331,549493036447842323),(1332,1335383),(1333,734167012603887700),(1334,1335380),(1335,11879170152),(1336,126457663250599),(1337,2089301140554988055355866178846741),(1339,468430990860484647),(1341,126457663250575),(1342,14647012062339038109705),(1343,1182079702824601934320332160512943456423944196),(1344,1153027619761291424),(1345,2150098843603716468584700197396484),(1346,247715573369307155),(1347,454910295635566617),(1349,57179772289032),(1350,119988322814685248619708420),(1351,69826370871355),(1356,35738289143853),(1357,60480119250989),(1358,7382827053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2711031,get4 s2711031 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2711031 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24344c28a630c3d 0x30406484990926 0x29b413b894308ce 0x298443c86230426) (w 0x1a0452d8a690c42 0x2c00a86190c8a 0xe1c47642138022 0x2822233c011074a)) (q (w 0x187c230846707b6 0x2c00a82e905e2 0x29cc35543db8022 0x1f1c1ed8a6d0cd6) (w 0x298443c86230426 0x296c2498a690c42 0x2c00a86190d02 0xe92230c6450022))) (q (q (w 0x30403944678fce 0x84c233868480e7 0x2c00a8a690c42 0x23e446d44678022) (w 0x72412b80050002 0x16a447185810fda 0x170c33583e30b7a 0x250c23383bd0cf6)) (q (w 0x21e452d862304ee 0x298423082c3058a 0x19143408a6914da 0x4400580150c32) (w 0x11843e383da88c3 0x188443c86230426 0x1a0452d849314d2 0x4400580150c32)))) (q (q (q (w 0xddc2bc42138c8a 0x10041c580c10192 0xf8c239892306b6 0x19ac2de85c10b86) (w 0xc1432243db8cf6 0x7241bb849e860b 0x100405d830488c3 0x3041f483fc88cf)) (q (w 0x1184233836f0933 0x19ec239854d08aa 0x1aac110828a88c3 0x1a1416f81650176) (w 0x12e41ed8461087a 0x21c17a82f70102 0x11a43a68a090d0e 0x65413b800b040e))) (q (q (w 0x20617482130c8a 0x2041d284630c35 0xba41098645032a 0xf9c1d187a68103) (w 0x81e33d866b0a32 0xff41f185d5058d 0xa2c1548221040e 0x9dc33d866b0d56)) (q (w 0x2ec1fc8304840f 0x23c4ad817e8747 0xa621d2c20d0022 0x15dc0e483770e3a) (w 0x24423c818b0b42 0x9dc33583a3074a 0x3041cb82e9032a 0xe9c25c82070192))))) (q (q (q (q (w 0x188432287c70102 0xc8400880150016 0x11a404740818426 0x834008879302f6) (w 0x2060408680811f 0x97c25b8a77071d 0x65409e8057067e 0xe3a1cbc2130c8a)) (q (w 0x5bc20d43a38972 0x5e20a6c14d072e 0xe5e20c895307ae 0xe5c2288a0307b5) (w 0x12e4355828b0442 0xc3c3438a5f0dfa 0x71c13b814d011e 0x1f1c10981950c42))) (q (q (w 0x2c00a80110c8a 0x1a141878956811f 0x143c27484eb0c3e 0x1bf40f884b904be) (w 0x69404784230266 0x19141098621034e 0x23e008800b002a 0x1f642d288e10af9)) (q (w 0xd841ad835f0366 0x1aac14583050442 0x1bf425c83a3092a 0x25f409a842300ae) (w 0x72413b867b011e 0x6543108663038e 0x2c32287c70426 0x2412047c0150022)))) (q (q (q (w 0x14047809104ea 0x2043f686630392 0x20610986450cd6 0x184432287270425) (w 0x5431087c70102 0x20632280110016 0x19c404080ef0d09 0xf2c1c340818dae)) (q (w 0x188c18382a4811f 0x4400580150102 0x2061098645034e 0x29820a6c52d0cc9) (w 0x12cc3f940818102 0x149433885230c1e 0xdc4008800b002a 0x13b43bd42a58102))) (q (q (w 0x69c0d281f104be 0x1bf41d180570c1a 0x440058015054a 0x1a12040c08106e2) (w 0x158c34341a58a52 0xba422884e90a9a 0x19ec3358602854b 0x250440c8a64860b)) (q (w 0xc141de83bf0a0e 0x1a1c29585630ce2 0x11dc2158451041a 0xeb433182e9030e) (w 0x84c3fd84c10a16 0x540058a2b0642 0x248c39d43058022 0x1a121cbc67b0cd6)))))) (q (q (q (q (q (w 0x98c1d68397060a 0x11dc152850f0a16 0xc8410987fb030e 0x5400586fd0982) (w 0x29f409842a58022 0x238c0a643058256 0x53633d866b0bda 0x14ac30788190ce1)) (q (w 0x2c00a83bf034a 0x14ac30843978022 0x1a141cb814d0882 0x1fec21588c304c2) (w 0x2c00a832d08ee 0xc8410981870022 0xbc44898622829b 0x69c008800b002a))) (q (q (w 0x2634342421385d2 0xba4109868708d6 0x18321cbc14d054a 0x5433c8397044a) (w 0xa940d380110016 0x15943434225829a 0xba4152874b072f 0x8341128493029a)) (q (w 0x188410983968747 0x4400a800b0746 0x124c0a682e9054a 0x188a0a6c20d044a) (w 0x440058015073e 0x1fb2106c14d0cd2 0x18944e48497040e 0x13a41e084ab072a)))) (q (q (q (w 0x69c008800b002a 0x69e1b6867b0cd6 0x81e2dc85c704cd 0x27fc3438a0311a2) (w 0x143c26d84df0126 0x14b431981a70a16 0x10fc1c88685007a 0x19ec1af88190882)) (q (w 0x10f423b814d0cd2 0x540d2860f08e6 0x83426080110016 0x4400a800b14d6) (w 0x74517414d8d02 0x1f9440183e912c2 0x196c45e867b0cd6 0xe4440c803d029a))) (q (q (w 0x54307835f097a 0x1b5c33880110016 0x17c4818a8c834f 0x17bc2f2837d0102) (w 0xf40d384710882 0x22f440c865b0722 0xd7c52f86fd0052 0x2c00a860f097a)) (q (w 0x83433d866b0022 0x69436b8671029a 0x4635586328017 0xd1a00ac2611505) (w 0x12ac3124081823a 0xa6c27484eb038a 0x3ac08e86230aa2 0x5360058357083e))))) (q (q (q (q (w 0x98c31988e30655 0x1104469852d0bda 0x29042aa847309e6 0x187c308861d0f82) (w 0x1074228846b0842 0xd5c1a58607083e 0x61c4e587c70016 0x2c1cc839d0742)) (q (w 0x68c16941a5880a 0x136c30e86250a86 0x143c288843d09d6 0x1bf42b784c108e6) (w 0x11440c389cb0846 0x188c08e841f083a 0xd5c1d0861f05e2 0xc840058399073a))) (q (q (w 0x107a0d1c1a5064e 0x69e3e381a588d6 0x68c20281871396 0xe641ce83570742) (w 0x1f1c20f41a38016 0x84e499841e841b 0x1872112c00b06ae 0x1d3c308429b8a5a)) (q (w 0x18cc30e81a30a56 0xd5c0d280eb0536 0xd5c0d342a58016 0x189a0d3c00b080a) (w 0x84a0d3c1a7054a 0x68c0058357023a 0x1e840758212854b 0x181c178832f04c6)))) (q (q (q (w 0x68c00583570696 0x188a0d3c1a70c3e 0x11da0d3c1a7054a 0x8320d1c4510346) (w 0x272c0d1840506ae 0xe841ce8399034e 0x257c3d341a38016 0x8f428982b5043e)) (q (w 0x218c3bd886d0a16 0x23ca0d3c4c109d6 0x2014306420d832a 0x2441168793028a) (w 0x12ac1ca85a30316 0x83428784e909e2 0x187416f81a70c4a 0x11dc2398441087e))) (q (q (w 0x1bf430881950982 0x181c21184210826 0x68c46683570696 0x2c1cc83a1073a) (w 0x246228812105d2 0x10720c5c4050f8d 0x2440c5800b06ae 0x2c1ab818b083e)) (q (w 0x2fc062857e8123 0x202422d89be817f 0x170c2e3826712a2 0x143c285821f0b72) (w 0xdaa0d3c4eb0317 0x83625484a304aa 0x892109c1d30c19 0x9dc14c80eb0246))))))) (q (q (q (q (q (q (w 0x48c45c86328247 0xe740d188cd0176 0x48e00583990742 0x276c0c089870031) (w 0xb2c0084019867e 0x7a409180190582 0x233431181dd03ca 0xba41cc83a10346)) (q (w 0x151410680910c4e 0x7140058357073a 0x75c30640118426 0x4743dd40118022) (w 0x12ac1b582e90c1a 0xe742a283570022 0x181c0c540198016 0x8d427481a30696))) (q (q (w 0xbd400884ab06d6 0x83425680910c4e 0x2c1ab839d0a8a 0x2912008c0190c46) (w 0x2c43684510852 0x4600886250122 0x31c008851512d1 0x14a4295860f0c22)) (q (w 0x24431385350c3a 0x1872008c29b0c66 0xe84008866d0a42 0x460058399073a) (w 0x188a00cc08510b9 0x12ac0e287ed0f7a 0x1554319862509d2 0xd5c228829b0f6a)))) (q (q (q (w 0xe841ce81a3119a 0x53400580110732 0x11ac3c540118022 0x187c463861c8123) (w 0xe740d188cd0022 0x4600583990742 0x4448d8a2b0c39 0x2c1d08399073a)) (q (w 0x1adc01e89188247 0x110421f88190722 0x3240d9414d86be 0xb0c13c82870512) (w 0x6ae0d583fa8317 0x77605183d10139 0x14ac3a441e5833a 0x128c1ec841683d3))) (q (q (w 0x11140f2800c8427 0x3c409742258892 0x8e4287422d80b6 0xa6e50b8a2284ab) (w 0x2de05980b702b9 0x14f2152c187025d 0xaec0b242cb831a 0x21ec14b42bb82be)) (q (w 0x10e412486f48697 0xa32124c0830fa6 0x26721abc21d0436 0xe5e21b83cd0766) (w 0xe7608781050c65 0x1ac21cfc4471339 0x15c40043a19036 0x46c08a8a448747))))) (q (q (q (q (w 0x9bc0e143a58836 0x225c10d896c87b7 0x93c1a043fb89be 0x1c041a4424f8aba) (w 0x81401643498336 0x104e3ce86b8805b 0x15e221cc3d70af5 0x107a230c05f00b6)) (q (w 0xf2c1cb84678216 0x14ac2148416892b 0xf2c29a8397092a 0xe5e1d9839f1452) (w 0x6619f801902f9 0xdba1cbc3970d75 0xe5c209439f86e2 0x1256275882c872f))) (q (q (w 0x122452084f310a1 0x14f647b89448967 0x154623184691339 0x281a2aec8c70d79) (w 0xf041c5456588a2 0xdf22d0c45b0a9e 0x168e1c58391007a 0x11ca040c18f0101)) (q (w 0x2174345460788b6 0xf9c1cf46118cca 0xff4200849d07d2 0x26e450e439f9402) (w 0x1af443186eb08b6 0x110421f86bb0f56 0x2ec3d98891073e 0x1ad4354819b026a)))) (q (q (q (w 0x71403480370cca 0x104c0ec86b3009e 0x184413487fe873f 0x21bc015449d8cca) (w 0x13bc315830b0112 0x1c332820504d2 0x293c19f46118336 0x1844332885d0336)) (q (w 0x7c40dc876e8c23 0xe7c0348611066e 0x7da19bc665093a 0x18aa1edc1f907b6) (w 0x13241ed449d8f66 0x1a40038535066e 0x28fa003c413073e 0x16843ec43378986))) (q (q (w 0x1dd435e801f073f 0x1aec28a85190f56 0x200c4b48391075a 0x130433286b50b0a) (w 0xf6e40686b10826 0x43c09a80bb066e 0x104c260845d0d5e 0x1c0cd8069006e)) (q (w 0x17c2003c19b093a 0x1e9a055c4310156 0xfec24d88b30fd6 0x107219bc4eb08f6) (w 0x61c4c743fb8706 0x10c608b82a28827 0x11761ce806f0d11 0x112421085510835)))))) (q (q (q (q (q (w 0xe3420e449b88ba 0x126c3d9840306b2 0x15c21083f10982 0xd6429286b886b3) (w 0x1ecc09d435988ba 0x42c210835907e2 0xe3629586ba86b3 0x135c0e882fd02f1)) (q (w 0x7460c7811b0106 0x13ec0eb8439070d 0xcba17ec8a9060e 0xbc43d08413043a) (w 0x6143af4403830e 0x290419b8a1c883b 0x1acc35a86a90dd6 0x217440943378f82))) (q (q (w 0xeea21cc26d04e6 0x46c4cd43bb87c2 0x126e4e185ea88bb 0x142a15ec2bd1399) (w 0x9641b5449d897a 0x15460ca87b089f7 0x8a615c82291399 0x2104061801f0f31)) (q (w 0x9cc18084d88b0b 0x14741454301831e 0x14ac37444d987fe 0x10c400845f18dfe) (w 0x194407786528023 0x1ae401486ae8c23 0xd7c3f846198d5a 0xa5c2cb82988c43)))) (q (q (q (w 0x2fc1f489688b2f 0x17c2d285ab0ae6 0x5140be462580b6 0x19162b387048c4f) (w 0x18aa331c1991045 0x113439f462b832a 0x19ae25f89548cd3 0x138233cc46d0e99)) (q (w 0xdfc10944e1899e 0x10be005842e8427 0x6aa1a3c18f068d 0x67421c41ab86be) (w 0x19ee05e897e8873 0x1d8a340c18f13e5 0x2654002468587a2 0x1a1e25c8734800b))) (q (q (w 0x50c006c00d0245 0x3c41e3468b828e 0x25ca36bc131025e 0x17c02d888f1206) (w 0x61c2f783950dae 0x2a12380c441087e 0x17c02d8583078e 0x8ac01a46d78dae)) (q (w 0xecc1d882bb02ca 0x8ae13187a0806b 0xaee36c88a50db5 0xa5a06fc0df0cdd) (w 0x58a1d8c2ab0552 0xc2c3b7885d00ee 0x3bc295870a8e0b 0x1c9e270850a8e3b))))) (q (q (q (q (w 0x5fc1ee82590a09 0x5f2282c11b0702 0x215c0a1815d0452 0x1cfe4c186a08e77) (w 0x1d3611e8245093d 0x4f23afc991082d 0x22c41c847638216 0x1e4e0c286408f17)) (q (w 0x182a3c3c4970f0d 0x10dc227460b856a 0x1d12227c16302f2 0x1cf406547a1914a) (w 0x12f444c40cb8d42 0x1872065c0cb0f42 0x271230ec10f020a 0x1e861b9845912c6))) (q (q (w 0x130402b85310f15 0x1c843d285330e26 0x63429987130196 0x1e2c29387448f17) (w 0x1ec645884008f17 0xdbe1f383e906dd 0xff23c5c0db0f15 0x129a1b7c40106de)) (q (w 0x11e23d9c9950b0a 0x179c1be87bb9386 0x6842d885b50b7e 0x231415789f9102e) (w 0x1ecc10e87c1021a 0x23444ca840301e2 0x104c17888bb0f7e 0x12c448042af830e)))) (q (q (q (w 0x25a41d687d88807 0x24e2258c35f0802 0x166c12b43c7878e 0xf9c1f483951382) (w 0xb9c287459b8a3a 0x168438742e788e6 0x25a4258843d0a2a 0x136c1af86b50802)) (q (w 0x1ece13088c28e1f 0x1a9a3e9c4b7071d 0x115c23b47f19042 0x141e28385628fe7) (w 0x200609081250d75 0x20823c6c11d0f19 0xe3409084290aca 0x1e3440689490f36))) (q (q (w 0x130408e88a90d4e 0x2004357838d0d5a 0x1a240eb879b0d72 0x28a408889988acb) (w 0x1a242b286490d76 0x1e360eb87810acb 0x200613787910d4d 0x1e443538a1b0ac9)) (q (w 0x1bc03686490c5a 0x1aea3c8c78d01d6 0x192408888059452 0x7c4138862d1002) (w 0x20063c680eb03ae 0x200402287910b15 0x47c0d1458b8f1a 0x1a9a0d1c8050862)))))))) (q (q (q (q (q (q (q (w 0x162c0db81a31436 0xc4c2b2878d03ae 0x68e34485650cca 0x1e6c35c84b5139d) (w 0xc4e0d186eb0d66 0x12d408484510cf9 0x1e6c0d186b30d72 0x12d451886188863)) (q (w 0x1ae40d186b307e2 0xc4a218c4310f36 0x10c41b6849505d2 0x68c35986b9096a) (w 0x25ac31643138f36 0x103441f819309d2 0x186418986bd08d6 0x1acc3cd86b9096a))) (q (q (w 0x27a2189c3f10346 0xc4c32481870852 0x68c4488619023a 0xc4e3cd83f10d72) (w 0x1ab2218c31b13c5 0xc4e1898495871a 0x127e11b823b093d 0x1af407581c51351)) (q (w 0xc4c0c886a6896b 0x162e479850e8acb 0x1aec2fb87770dd6 0xc4c35383070522) (w 0x1e6c35c84b90aca 0x17de49981a30d66 0x107c02582fd03bd 0xc1c0bf829d113e)))) (q (q (q (w 0xc4c35381a3023a 0x20142b2895b0097 0x1d2c25a840e83bf 0xc4c35386c110ea) (w 0x1acc3cd86b90972 0x17dc0ef84710346 0x11ac33e86bc85fb 0xbf4357811d0096)) (q (w 0x1e6c35c84b90aca 0x77c23881a30d66 0xb2c319404b8bee 0x77e177857c8347) (w 0x166a17ec5290d75 0x1f9426f83910252 0x1ac4406880309ba 0x12c35286a90d6a))) (q (q (w 0x130430386ad080a 0x1e6c35c838d08f2 0x188452a431385fa 0x1ab435d83130982) (w 0xc4e3cd86b9071a 0x103e3cd84c10d71 0x1c3c28985a1078d 0x189402f86a7129a)) (q (w 0x10140a686bb055e 0xe4401e86b50d52 0x1a94189840f1032 0x5361c686ad0096) (w 0xf6e34489a707b5 0xcdc52084931231 0x1e6c35c86a90d6a 0xf6a19bc04b0d4a))))) (q (q (q (q (w 0x69c0a643db8216 0x1a9c0c883db0c92 0xcdc17882f505ee 0x20641c88057007a) (w 0x103c17e86b1101a 0x1ab41898441087e 0x1aa435a8405071a 0x536402804b0d4a)) (q (w 0x4d20d3c4051009 0x2d62778633016a 0x1e3c16580d90c65 0x40c235862d13f6) (w 0x10f435d87ab0d4e 0x199423b84730302 0x1abc0a686bd0d12 0x198c0d142fd834e))) (q (q (w 0x11cc17284d7087a 0x1a2433287f90606 0x40c316819905fa 0x42c0a686bd08d6) (w 0xbf635d81a70d5e 0xbf435388c70d75 0x69c357814d0d7a 0x1abc0a6855c85fb)) (q (w 0x1fc4189c6bb034e 0x174217ec2fd0c92 0x38c1e2835f04c6 0x130423c87010cb6) (w 0x125436b892d0c2a 0x1aa435a86a7030e 0x1ae432482fd0d4a 0x12e189804b0f36)))) (q (q (q (w 0xcde40e889b12d5 0x114429483a1083d 0x12c1ac86ad05fa 0x20621c6c1a70d5e) (w 0x38c1a643a1925e 0xd84031825f0b12 0x1341c5838f109a 0xdc090836d0702)) (q (w 0x11441ce841f0346 0x1e6c35c84c105fa 0xd64356843f087a 0x18b403881a70d5e) (w 0x158a026c04b0d12 0xb4c13587af04b6 0x1c4026866300ea 0x10f435d83370c5a))) (q (q (w 0x1a2433284c108f2 0xbf4228814d0d7a 0x1ae418986a70096 0x136025818d0f36) (w 0xf7c31980d90069 0x2741cb83d10596 0x10bc03b84d70146 0x23a4038879b0ae2)) (q (w 0x69c357810b1016 0x60417e84510096 0x624316814d0d7a 0x1a24332804d0d4e) (w 0x12c085838c806b 0xd60d386af006a 0xc3c09a80d90169 0x69c35784510216)))))) (q (q (q (q (q (w 0x60401a800705fa 0x53435e804b009a 0xe7449740078d12 0x1c02b806f071e) (w 0x12c2288689081e 0x1e17e81a70d5e 0x81a01ac0f10fb9 0x12e285850f043e)) (q (w 0x1a026c3d714f5 0x3b44a340b58a62 0x9f417a82b6829b 0x170c30541a38a76) (w 0x1c220d3c2b50a96 0x932103c52b114a 0x1d0a10fc85d0872 0x2e4307425b820e))) (q (q (w 0x183a13ec1770106 0x243a08cc7b90232 0xade17082b588da 0x1ca2103c2070e55) (w 0x252a103c2070a4a 0x81c38b82fd8236 0x55403a818f04fa 0x118c4874155829e)) (q (w 0x81c38b427d88d2 0xb044f7420784fa 0x96c32a86dd0627 0xc7c042820702f2) (w 0x1dbc0f383030572 0x19dc0a7815505d2 0x1d403c8077031e 0x26604c83dc82ab)))) (q (q (q (w 0xe04128825900aa 0x51c08d801302fe 0x63c42181610c1e 0x9f4042815500ea) (w 0xbf40bc420780f2 0x63c13e820702a2 0x546042807500f2 0xf72103c44b0e55)) (q (w 0x1cb4281825d0136 0x1954363810d0137 0x96c08c8051009e 0x210c307801302d2) (w 0x5540c78085040e 0x5a60a3807900ea 0x28204cc0490131 0x92c04c80550796))) (q (q (w 0x5a40bf825104b2 0x58430781470026 0x1e40c782071086 0x1c5c042815500ea) (w 0x1114427416982a2 0x25c023825c84b3 0x2140b7816b0492 0x25e1038160808f)) (q (w 0xf6415b8151008e 0x63c0aa8259121e 0x210a023c16900f2 0x63c023860f040e) (w 0x25a023c15500ea 0x19dc0238217028a 0x11e0c7815500ee 0x63c19f82750d2d))))) (q (q (q (q (w 0x1b743b7809782aa 0x11e33b8077008e 0x11402786850141 0x25c36e40458c1e) (w 0x46439686c71346 0x5f40bb82b701d6 0x1c0a58079031e 0x35c307808301d2)) (q (w 0x1c5a04bc075008e 0x5e2086c27d021a 0x1e40c7810d1146 0x1c06e86550296) (w 0x35c307808301d2 0x1b741748075008e 0x1b1c181872d0ede 0x1dc33b809703ce))) (q (q (w 0x25e077872a808f 0x9f438b80470e12 0x11448740e980f2 0x5fc0a3814304e6) (w 0x1e40c7817d0c4e 0x1dc3b780e900ea 0x217441240458cee 0x1dbc0228085042e)) (q (w 0x2092022c0770cee 0x85c307814902b6 0x21c0428083121e 0x1d403c80770cee) (w 0x276404d410d81d2 0x46c028804f0e2e 0x85c075890f0c1e 0x189c0bf81470286)))) (q (q (q (w 0x63c33b810d02fa 0x1c2403a807900ee 0x1c5a027c0e9008e 0x96c08d86550eda) (w 0x2841e580550137 0x289c128824b0132 0x1cb40f386c7042e 0x1fba04cc6770606)) (q (w 0x1b1c04c820f0136 0x19dc181872d03ce 0x46c04b87168133 0x264487814702f2) (w 0x1c2403a8079031e 0x13c02280e9008e 0x1db432a404580ee 0x45438b872d0d8e))) (q (q (w 0x183c0a1817904b6 0x11c384818f008a 0xc0c0f380e900ea 0x11633b8077009e) (w 0x183c05c81570875 0x21c041816d121e 0x3a4027804502e2 0x1caa022c07900ea)) (q (w 0x21c48789f1088e 0xb4c449404782ea 0x63c33b80470e56 0x11e0428143008a) (w 0x243a027c2d30e55 0x10dc04f83b3079a 0x19dc0ae815f0452 0x113c0778716812f))))))) (q (q (q (q (q (q (w 0x63c0bc804504fa 0x113439540998e12 0x25c0ac80990137 0x2660c7804502f2) (w 0x1b7404e80570999 0x2640b187050452 0x2ec06b80cf0caa 0x19dc0238179012e)) (q (w 0x11e0a18045031e 0x1b7204bc30b10b9 0x27402b8097054a 0x5cc05b86550e76) (w 0x11c075825b02e2 0x11e022818f0cee 0x1c2204bc4370569 0xb44170800710be))) (q (q (w 0x5f40438085121e 0x25e0c78677012e 0x1c228878305a1 0x1124384885f08ea) (w 0xc4c178872d012e 0x1c5c21e818f0cee 0x45432a86c702be 0x63c12d81130166)) (q (w 0x25e0238143008a 0x25c0bb8085009d 0x11c0a1818f0cee 0x10dc1d9890e809f) (w 0x27c05983cd02be 0x214136817d02ee 0x19dc02786dd10ba 0x11c0a18045031e)))) (q (q (q (w 0x21c04d890e809f 0x58c0bd8177086e 0x50c023804f016e 0xfea023c045031e) (w 0x404091404f821e 0x1c840658712812f 0x26e12881e08133 0x13e40e38253048d)) (q (w 0x223a04fc2f7047e 0x234412340b38b0a 0xec411e8364816f 0x222205cc299052e) (w 0x9dc3b28299047a 0x1544315809681af 0x3a614781bb012f 0x2532086c27b14cd))) (q (q (w 0x31c40341198b56 0x5262998006828f 0x1c620a8c78b0cbd 0xb0c3aa41558e3a) (w 0xa2405e8a3682af 0x56e232861a82b3 0x13ec20a85590a6d 0x12944cc83d51022)) (q (w 0x75c262829f0d22 0x267c421812282bb 0x5760ae86d082d3 0x5720b5c9231361) (w 0xedc1e7415d8a42 0x5ce29086a082e3 0xc1c4d6415d82ba 0x111c22689b482eb))))) (q (q (q (q (w 0x32e07780ca82fb 0x59a0ddc5210e91 0x1484372416788a6 0xbbc4d9829883c3) (w 0x61c07a89951492 0x124c06180bd04ee 0x2362103c1e102ba 0x81c4b9420f810e)) (q (w 0x1e740f0815d01ea 0x1cbc42e863c83c3 0x6ec00581e10ad2 0x81e262894e83c3) (w 0x1c4a114c46b0749 0x1211ec5250a42 0x1fd41458005807e 0x92613b82f11346))) (q (q (w 0xfc4125c5210131 0x148432f4251847a 0xa5c002829484b3 0x14a432f400584ee) (w 0x155c2ba841684b7 0x108c29b81bb129e 0x1284016426d898a 0x1292016c509137a)) (q (w 0x1c106802d10a6 0x5742a284c50a46 0x964211821304da 0x9b612884c50a4e) (w 0x253c3b9802d0419 0x9b429185370a4e 0x131412c84230426 0xbbc1f7402d84a2)))) (q (q (q (w 0xb40b9420d85e2 0x84e29486a0805b 0x17aa128c35f0d25 0x3212cc4770856) (w 0x28b4350400d8026 0x3600b800c8027 0x5e4928a3d0bdd 0x1242136c52d000d)) (q (w 0x11340064273942e 0xb0c248427d888e 0x1d3c0598016853f 0x200c21f8441132a) (w 0x137c2854017818e 0x2ce2f785bd09e2 0x2744059888f0e9d 0x10fc00b82f505ee))) (q (q (w 0x31c4ca88030882 0xd945434017897a 0xe42059c2f505ee 0x5c0598297024e) (w 0x9dc06384bd0516 0x2ce1618a86802f 0x9840598a8d0b79 0x12f424e84df0a1e)) (q (w 0x148410386a08167 0x81c27480b2840f 0x2654372818713a2 0xb4063873d02ba) (w 0x2ce290872b0f3a 0x6ea103c5690ef9 0x2cc1908091002e 0x1cf40ae872b1162)))))) (q (q (q (q (q (w 0x1e7401685210e26 0x1a0200bc5230a4a 0x18431840918176 0x2ce19081810262) (w 0x5e00b85210e41 0x7820ddc0bd0255 0xb40ae84c5057e 0x5e29086a1002e)) (q (w 0xb620b81bd0ebd 0x1a0aec2eb03bd 0x239c28741bd85ae 0x786085897c83bf) (w 0x28b2152c8d50ec9 0x20a215ac52b118e 0x644187846b022a 0xae647889dc856f))) (q (q (w 0xad635182b50d41 0xafe02f80c30259 0x146c28c8871103d 0xfdc4c142d1818e) (w 0x11cc50a85ea85af 0x11ca17ec69b0d1e 0x122426e82fd07ea 0x14b4003828905ae)) (q (w 0x154c15886a10a3e 0xad4278853b0dee 0x13c4239843f10a2 0x12ec347854f09e6) (w 0xac60b9869f056a 0x14ec29c85490965 0x50c03e860c85af 0xef42bf80370d16)))) (q (q (q (w 0x143c47587a70b82 0x3040b2816105ae 0xa2424381af0176 0x137434d868f050e) (w 0x14ec29c851709be 0x10f435082b105be 0x12ec23b818108e6 0xb5e0b9869f056a)) (q (w 0xbf627988eb0a1d 0xc8434d82d70406 0x12ec158853b09be 0x260c0b9869f056a) (w 0x12404742b18d42 0x13403b8847013a 0x23e014873e8093 0x1a16bc52b0d41))) (q (q (w 0x27dc23040db81b6 0x77e27981de8617 0x1c320edc1db065d 0x492189c73d0a56) (w 0x14ac338852d00ba 0x1eb202ec029011e 0x25c3b5888300d2 0xc84092819512e2)) (q (w 0x23c2028535084e 0x1dc204bc0290a56 0x3a43b585f500d2 0x25842f540df81be) (w 0x184407a840b02ce 0x212423b818101be 0xb6429487090786 0x17438a8459012e))))) (q (q (q (q (w 0x101429a808f084e 0xa429585f10626 0x23e0da800680bb 0x1a04bc1bf000d) (w 0xa040e140df851e 0x59e171800681d3 0x1a06ac0d5000d 0x70400341b59216)) (q (w 0x7061dc8006837f 0x4920e1c50d000d 0x54400341258502 0xd9c3e289ec800f) (w 0xffc28e881e82a3 0xa32140c021003e 0x32147c0c91076 0x15fa16cc4450892))) (q (q (w 0x25dc4df42e381da 0xcde04387ca863f 0x10921acc9d5025d 0x33c1cc436781d6) (w 0x574512438181b2 0xe3606480050fc2 0x1fb21cbc0bb1005 0x1c82122c241048a)) (q (w 0x1a5439186730f56 0x2563ec80948733 0x14ac1cec7930cbd 0x1ff43c3827e8763) (w 0x9fe22c80f5148e 0x219420443b78186 0xde622b84ed06f2 0x24d21dcc03d0b05)))) (q (q (q (w 0x17b44d843c38892 0xf3e1618434879b 0x1f821eac2f30dc1 0x31c00243d78436) (w 0xf6e2f185a287b3 0x13ac0ef8a171061 0x239c11b883087bb 0xfd654d80e287df)) (q (w 0x5fa1fbc4410c05 0xdc1b743fb809a 0x45e08b841e8813 0x6cc1f3835b0791) (w 0x51c1fe8401004e 0xfc3b243c9818e 0x8c4b443fd8fda 0x123c28c82d10362))) (q (q (w 0x94445e41b18912 0xb5c34982130d2e 0x214417987b28817 0xe6c52981b085e7) (w 0x19aa179c4bd05e6 0x6c431284a306da 0xe6e2df83da8363 0x13a434c81b109ba)) (q (w 0x14ec54782ed0eba 0x1014347869b05e6 0x1a5c25e82d70d26 0x98c28841b18426) (w 0x24ea176c4bd09be 0x196c2aa850f064e 0x102c17681b109e2 0x12f429a84cb04a2))))))))) (q (q (q (q (q (q (q (q (w 0x6c616b82130d2e 0x16f44b4807304d9 0xe2c1ea8a19007a 0x13c432d8a8f0722) (w 0x1a5c25e86a104a2 0x1a3c16b86930426 0x10ac2a742ed8d36 0x9844288539123a)) (q (w 0xbce547850b0a1e 0x13a427584a30d31 0x1a3c1c5836d05e6 0x1a5c25e82d70d26) (w 0x132c12882ed0426 0x84c34b82d70a6a 0x6a40d681c285db 0x191c17684df091e))) (q (q (w 0xb5c12886a10362 0x6c61098697097a 0x2ec0d481bd01bd 0xf8c1dc838a85db) (w 0x8c17680c10722 0x123c28c8a3912d2 0x1a3c34d84890c42 0x12f416b869304a2)) (q (w 0x6c434682130d2e 0x249403984b085db 0x120c00f82b108b6 0xb5c349868f0d36) (w 0xac6109869709ba 0x1cc28985a10bdd 0x1a6c15884d9091a 0xf445e84dd0d1e)))) (q (q (q (w 0x12f4128838b0722 0xb5c34982130d2e 0x6fc1e386468563 0x146421e85a112d2) (w 0x123420381ab0a26 0x1a5c12884050d1e 0x6ae16b86930426 0x189432380db01bd)) (q (w 0x6a4241801f129a 0xe2c01e82b10356 0xbb435082df0722 0x94434781b10d1a) (w 0x1a5c25e82d70d26 0x40c03140db8426 0x15dc2f785870cb6 0x143a031c0c100e6))) (q (q (w 0x22041e0893b0652 0x1ce25e838b0962 0x22f403980c700c5 0xe2c01e84dd097a) (w 0x3240a84073897a 0x6ae1c8807302a3 0x1a3c34d86a104da 0x12f416b869304a2)) (q (w 0xad434682130d2e 0xf403141b181b6 0x22f41c884410716 0x1a3c34d82d100c7) (w 0x188406d82b50d1a 0x122428c89690046 0x1a4c12881b1091e 0x84c34b84bd05ae))))) (q (q (q (q (w 0x1a840b380de81b7 0x6a44b480bb01b6 0x6c4244848f0a32 0x12f416b82510d26) (w 0x1a7a06dc2130d2e 0xb5c00980db02e6 0x25206dc2690027 0x6bc10589151212)) (q (w 0x205449f835f05a2 0x11ec29e835f150e 0xff424840df84ee 0x5ce1fe8a2282cf) (w 0x9dc00180a712c9 0x6c61f6888c835f 0x4c03680670df9 0x1d720dfc25f013a))) (q (q (w 0x4a105c4eb1062 0x75c00941b98372 0xe2c00e83b883af 0x3c42b942138722) (w 0xec2cb425181da 0x16bc1288839084a 0x1c8a01dc0fb0b4a 0x143a134c71501de)) (q (w 0x229436242b189d2 0x9dc01d42b58d86 0xb4603880128077 0x26da16ac08505a9) (w 0x7ec00941938326 0x23e047801283f7 0x4f4034c0690025 0x131c00942d7821e)))) (q (q (q (w 0xb5e0ca82d685db 0x1e920ecc1d90025 0x1ebc10b42f3832a 0x1c54445850e8773) (w 0x7c60f88012878f 0x4a0e9c1d30025 0x26ec01443db8f2e 0x41400743ed8e8e)) (q (w 0x4a007c423002e 0x40408381230cde 0x7de0fb80128203 0x27f2203c2a9122d) (w 0x1d941fe840b8046 0x10563d48012881f 0x4a212c1870c51 0x14ac13441d583aa))) (q (q (w 0x10d62958a4a885f 0x4a405a880f0721 0xd9c20d4437818e 0xdbc363805b016a) (w 0x114430384371006 0x11e446384730da6 0xa436286bf0d96 0x13043fd86d10d86)) (q (w 0x9841af872686cf 0xb0c071893b078a 0x1644509816b0c06 0x31c014818708ee) (w 0x17c1cf44378982 0xffc1c8851500b6 0x231c369898b0982 0x265406384370d7e)))))) (q (q (q (q (q (w 0x110401486c50d96 0x1b4413684c1087e 0x1b3c090842906ce 0xc40c543678d86) (w 0x17b43d385ad1392 0xe2c01e86b707c6 0x8ec21f84410722 0xc628882630a16)) (q (w 0xf8c3d385ad0315 0x1eba0c5c43f0882 0x57c169838100ca 0x1e40cc816f02c6) (w 0x514474801282df 0x194041809d02ee 0x5bc03c810b0332 0x199c3f384690592))) (q (q (w 0x1ae0cc806a82df 0x50c31141778216 0x5bc1c0815f02ee 0xb2403c81990cce) (w 0xee20afc7e708d2 0x5fc26b81450296 0x292c0af80130486 0x41c0cc866701ba)) (q (w 0x28ca0b7c08300ca 0x74416a84e700f2 0x1f9c0af80130f1e 0x5bc1bd80650332) (w 0xdea032c4350cce 0x1c406c807505aa 0x57c16580130c46 0x6643338065086a)))) (q (q (q (w 0x113422382c880cb 0x141fe836e80e3 0x57e225817c800b 0x28420b7c1f50025) (w 0x42c0d241778962 0x66606585f082fb 0x10920d2c0cb0625 0x44c3db41d18312)) (q (w 0x69e26a81a68227 0x2442004c009008d 0x12fc3104047802e 0x2ae1a880aa83eb) (w 0x8920b4c18f02d1 0x1344106422580ea 0x8ee11d83ee841b 0x6210fc197043d))) (q (q (w 0x133c2584019832e 0xb5604585048593 0x4a062c0c50501 0x9c4009426f84de) (w 0x6de0db801284e3 0x4a13ac2750025 0x9ac00942818986 0x1be037801284d7)) (q (w 0x4a036c06d0025 0x73c009406780ce 0x7ce0f98012839f 0x6ea009c1f90025) (w 0x8ac19741bb81da 0x8ae0eb84a883f3 0xa7419f81cf10b9 0xa4408e83070f92))))) (q (q (q (q (w 0xdcc15f8a22839f 0x1bc00842bf8086 0xc4e1b881768023 0x236a1a8c275039d) (w 0xe7e2d3857704f6 0xf8a1dcc2510171 0xfbe23c847708b6 0x3f42d280010365)) (q (w 0xb0c16285810afa 0x724144828b11c6 0x9dc14a83d9052e 0x634085893c8003) (w 0x7260eb888681fb 0xbfc1c280510541 0x13b4285422b8456 0xbfe4eb865e852f))) (q (q (w 0xe16202812502a9 0x1ee0eb807b114d 0xa721ffc0cf0245 0x2a6208fc1d5023e) (w 0x25641ff429d858a 0x21f4088813d0272 0xf4020812c884b 0x10e60eb8a5c807b)) (q (w 0x420b7c25f02dd 0x15840fb401183ae 0x21a4091443b83f6 0x5ec0bf8143028a) (w 0x9c0128798888b 0xbee2dc82fa804b 0x111e0eb82810951 0x1d62224c067126d)))) (q (q (q (w 0x187420d444f86c2 0x6a40f944638842 0x11d6137821688cb 0x25d429e893f0fb1) (w 0x9dc1af847b10e6 0x194432b864b0caa 0x5c404e44838cb2 0x274c3bd825f0142)) (q (w 0x11ac206417189d2 0x1dc1388232881b 0x14a42b8448d8372 0x6ac201448f8a6a) (w 0x1b0c247880f0d8e 0x6ae50284c10d7e 0x100e034806f0245 0x10344ca81ab0d91))) (q (q (w 0x22b421a41ab831a 0x9b429a85710356 0x192a0d5c5350ae2 0x1d421b3c53506ce) (w 0x25bc21b440d8afe 0x14d42148778891f 0x12560d58367023a 0x11dc49680c7091d)) (q (w 0x123e0c386ed0e0e 0x1fec1b984530935 0x3bc0cc837908ee 0x55446e8187091e) (w 0x12544f280ef8c22 0x6ac29a85710982 0x66629a857104da 0xcf431782d102e1))))))) (q (q (q (q (q (q (w 0x22fc3fb818d05d2 0x6ae0cc86bf0d92 0x2284102831b0629 0x66400581ab0222) (w 0xc5652686d88357 0x123e36180290d89 0x6ae26081ab115a 0x6ac1b3819911f9)) (q (w 0x26426080ee8333 0x664077c4c1062a 0x134c1ca41ab8356 0x9b40cc8098892b) (w 0xb0c35541998356 0xfd423d83f909c2 0x23ec49d84ed052e 0x11dc23c842b10c2))) (q (q (w 0x9dc4a1892d132a 0x424b88188357 0xca4192850f0fda 0x18a14bc2771286) (w 0x23740d5406387f2 0xa7c19643f58982 0xba414e87ed07fa 0x23741fa80e501fa)) (q (w 0x24fc0bb429f8982 0x250c000835f02a2 0x9cc000c3d904ee 0xf6410c86ab0586) (w 0xba418187ed07fa 0x11ac14f81810ff2 0x1014090800b0216 0x1fe20bbc4c111ba)))) (q (q (q (w 0xcc4174826514b2 0xe4c22f4273865a 0x180430483938886 0x11e4215827312ee) (w 0x1514493840508ee 0x220c34042738216 0x7140ee86f502be 0xb943f680770092)) (q (w 0xba418182d104e2 0x6040c487f90c6a 0x250c493810b04e6 0x2c2a281770e16) (w 0x5de26088dd04ee 0x9ce06083f90425 0x1b721fac21d0bf1 0x23d408583a10a52))) (q (q (w 0x6642a281770db2 0x1aac17483d882ef 0x48439a829701fa 0xa7c26088dd080a) (w 0x6640bb86e50e26 0x1e6400f839082ef 0x35a064c0c9004a 0x3ac175832714a2)) (q (w 0x1aac09c83d90182 0x60414b89970fc2 0xa438c81ab0192 0xc5413b8121132a) (w 0xcc2060c4c111ba 0x40c29f885b063e 0x250c2ef818904ca 0x304385870706f2))))) (q (q (q (q (w 0x9dc090899511ba 0x5dc21384c1062a 0x70a060c1990a6a 0x2c07e8303011e) (w 0x462047c121000e 0x22f41c885ed003e 0xd7c3ba84dd12be 0x2d438b847b1422)) (q (w 0x23744ca808f0e32 0x3040da84c10052 0x195c2158436811f 0x26540d5847708f2) (w 0xac42b140c1925a 0xf64174832701af 0x11ac32b82970d56 0x130446e80c1030e))) (q (q (w 0x129c42240c1880a 0x26541ac863501da 0x1fe41d181708233 0x22ec20641778ac6) (w 0xba40bb41ab932a 0x249c08c818f0356 0x61c11685851286 0x151406086510e16)) (q (w 0x30626088dd04ee 0x3ee07d83b90b49 0x1d5c40f80df0192 0x30436c86df0c9a) (w 0x23c4ca80ef11ba 0x3060cc84c104ee 0x151430183bd0ebd 0x237429a8429132a)))) (q (q (q (w 0x10ac228892d0052 0x1304047847908ee 0x466136809881df 0xc0a077c0c101de) (w 0x2c20c87f90092 0x61c327417788d6 0x6d404780c101de 0x15c401640ef8182)) (q (w 0x3bc18a88f504da 0x23c21484c10a8a 0x192016c0c10a6a 0xe32038c62f00e2) (w 0x1f8435583310436 0x56c006408f8052 0x16440a640c18cf2 0x17ac216821081df))) (q (q (w 0x24841c7414d84ee 0x1074030845101d6 0x4cc089415b92a2 0x2fc18241138806) (w 0x8b445a83e50b7a 0x265417783250646 0x66618780fc817f 0xb7c12741c3805a)) (q (w 0x84618485670c8a 0xd9a127c8c70cbd 0xa5e0e1802d0f7a 0x23fc20c830f07f5) (w 0x2cc07588c70a8a 0x130419088dd0172 0x9dc3ab8815018e 0x9bc06d81c08167)))))) (q (q (q (q (q (w 0x6f41878191067e 0x2c12780b3037b 0x70c214802d052e 0x2c0de40b38a6a) (w 0x9dc4ca80fa8383 0x35a07dc8150eae 0x1e6206bc33f04be 0x941c8801f003a)) (q (w 0x7e0368122803b 0x54c0a78449043e 0x67413a833f0032 0x1b40b885628033) (w 0xadc0bb811b0246 0x9d40ce8927061e 0x10a4328815b0c6a 0xb42a285350386))) (q (q (w 0x2ce059870b0972 0x2620a7c19b0f9d 0x54e059802d0422 0x3ea0b8c19b0731) (w 0x740b8865301be 0x1c6438d8153091e 0xc842a284c10052 0x220a06fc0b3005a)) (q (w 0x6543b8813f020e 0x12e41b9838f00ae 0x99c0948356820f 0xd341d4849f08f2) (w 0x114c2c185c91486 0x27d4030830b00b6 0x8408386510866 0xc841bc8833071e)))) (q (q (q (w 0x12e41b986e90e1a 0x109c06f870b0e0e 0x704059802d0a6a 0x98c53f4021805a) (w 0x27bc43586ab05d6 0x61c2c280e504ee 0x2ce271848c805b 0x14e0fb80530875)) (q (w 0x6a43f0830f105d 0x9d441a40df83f6 0x1cc01881f4820f 0x203c0a880318722) (w 0x265436586bf0d8e 0xb0c1e2872680e7 0x11e4072808f0316 0xf7a047c92d08ee))) (q (q (w 0x28c0ee8233076a 0x259c047415180ee 0x38c175820c811f 0x2941d0808e82a7) (w 0x23c1d086dc811f 0x85c10c8151011f 0x42c0c682d31016 0x5c623586cd08d6)) (q (w 0xc600e835f0061 0x5de052864d0caa 0x130403985290da1 0xb44160815080e7) (w 0xcf41ec86410d56 0x22540c682e90372 0x1b3429a85710abe 0x14a4372418b8a52))))) (q (q (q (q (w 0x15c4274855a8373 0x97c29a85290a1e 0x101423581b90316 0x96c010800b00e6) (w 0x6dc091418b8982 0x24022844902e2 0x8641d0808f05a2 0x42c0c6880b042e)) (q (w 0x130423586cd02ee 0x864047872b04e2 0xe840c6880b042e 0x1b340bb810b0016) (w 0x62c260802108d6 0x8a2004c073132a 0x11ac152401b8036 0x1d5c1108157017e))) (q (q (w 0x10a426080c70f32 0xe82022c5350242 0x11423580b901d6 0xec23f84c1014a) (w 0x1e6413b87570036 0x484063842906ce 0x124c00585350012 0x262004c9950042)) (q (w 0x1c5a00dc0090a52 0x130405280290062 0x2415a89950036 0x96a004c0090576) (w 0x4443c0401b8872 0xdb408e879e8063 0xc421486551032 0x840eb85350036)))) (q (q (q (w 0x6a40b7401b8012 0x15c07f867b0a1e 0x3141cf85930072 0x4c40958039132a) (w 0x11fc06384050522 0x75c14084a509d2 0xee26081870042 0xd1c0c7827102a1)) (q (w 0x60c4b484510c72 0x4c402b800b08ee 0xb040c3812b01d6 0xfa40d480c70512) (w 0x101445b827b0cf6 0xe406289950522 0x31c0c381310256 0x184c20d40398076))) (q (q (w 0x484214803911ea 0xa442a285350036 0x219c329401b8012 0xe60eb84c10052) (w 0x14a432d835f0e2d 0x130421f84410c06 0x1bb438d87fb08ee 0x15140c380cb0132)) (q (w 0x2400d82bb0072 0x100c09e40098042 0x2446386d08037 0xc240eb89128073) (w 0xe600480210072 0x255c1a084e914dd 0x1f8201dc56705ba 0x1160f881a9042a)))))))) (q (q (q (q (q (q (w 0xf0426e84df0ea5 0x143c2888217048a 0x11412f826f01b6 0x287c45e839100ae) (w 0x2c01d872b1162 0x11600489950042 0x1ce4ca801d0535 0xa6407588ff0741)) (q (w 0x11401d81c50e56 0x12b413b800b0a8a 0xc3c00480210502 0xee25688dd0012) (w 0x287c1b688ff082d 0x231c022c72b1162 0xec21482810a8a 0xe400480210a6a))) (q (q (w 0x37c15b84028077 0x35a047c1950676 0x11ac37c808f061e 0xe4260803b032a) (w 0x231c004403b8012 0x11423f80fa811f 0x7446e808f0cbe 0x2419085450982)) (q (w 0x14d401d84290072 0x254413a86368073 0xc3c46b8451068a 0x159c16e8a570ca6) (w 0x8400580cb0132 0x4e2004c0390012 0x2413640398202 0x196c05a88b08077)))) (q (q (q (w 0x11dc21f84410c06 0x1cf426081870ff6 0x151401d80070dca 0xee4ca84050012) (w 0x28a022c7e70019 0x23e0c7807704e2 0x70401d80090231 0x46c37a40098012)) (q (w 0xee1c181d900ce 0x29600485290e25 0xc601081d70061 0x2fe459859d1385) (w 0x142c23084870cf5 0xefc1e285fd071e 0x2fc2f584430cb6 0x61c3fd84770856))) (q (q (w 0x840eb80310ca2 0x1bc438486e90e1a 0x54c4b540318012 0x35e132833d0206) (w 0x57c06fc271041d 0xb44405837b042e 0x24005810b1106 0x4060c780210076)) (q (w 0x6ac1f281bb0afd 0x4043288187045a 0x249c36680d70c6a 0x1b0c13b801d0b1e) (w 0x8424985450062 0x1c2438986e90e1a 0x2436c80a50de2 0x103c0ae858c8063))))) (q (q (q (q (w 0x219a052c023019a 0x4fa066c02103ae 0x18d4168895d1106 0x14a4384858f01ae) (w 0x14d421384c1031a 0xe1406686c304ee 0x1b6438380210926 0x220a066c0090062)) (q (w 0x6bc05241018892 0xc40668098814b 0x176260805c8063 0x162066ca570061) (w 0x167c2bc405986ea 0x33438941198b66 0x54410b40cd8012 0x1a040b18033028a))) (q (q (w 0xf7c04283b310ba 0x1b40f280a3013a 0x67401d822900ea 0x10a40ad863504ea) (w 0xc4010800b0a6a 0x130400480cd0ca2 0x1c1c09287128063 0x2401080cd0062)) (q (w 0x9ac12e403184da 0x13fc0e9831d010a 0x240188712819b 0xc63ed87268013) (w 0x192a09fc3f50bb1 0x54e075811d0ece 0x1b420abc11d0ef1 0x1da4004415d8636)))) (q (q (q (w 0x5be295800882bf 0x9dc4a180ef12e5 0x5bc2b840ef830e 0x19c00f41718a6a) (w 0x5de0b7865e803f 0x5bc368418382be 0x17f430283928317 0xfc42a288bb08c2)) (q (w 0x61c23b842b0012 0x1144498818b1156 0x265420287fb08ee 0x60c0c384c102e2) (w 0x5c40b786e482e3 0x14d40b7843082e3 0xb0c077417182e2 0x3be0c385850d56))) (q (q (w 0x1084231806f029d 0x5c400488c70cbe 0x100c0a7812280df 0xb5c20d8105029f) (w 0x141a0c1c0090842 0x212a0cec0db061e 0xc3c2bd4197832e 0x1461c38051009a)) (q (w 0x5a400f80a9043d 0x18bc08a811b05c2 0x2416c80eb083a 0x11943f040a98016) (w 0x14bc0b284c90582 0x48c00680e700fa 0x45408d819105c2 0xb640548839038a)))))) (q (q (q (q (q (w 0x14420f80eb0a6a 0x240378171033a 0x9d400f833680a3 0x3ac20e864100fb) (w 0x64415b86790246 0x14ac037845d061e 0x146004817100a2 0x3ac20e807d0c5d)) (q (w 0x64415b86790246 0x1be2a2877f08ba 0x1440b88309141d 0x1460058171037a) (w 0x1ca023c2e9008d 0x1f645d87ed07fa 0x62c0288493008e 0x13040b7815f0cbe))) (q (q (w 0x5a2073c183008f 0x18431780cd10ba 0x107c1b68383071e 0x192c03780a905b2) (w 0x39c0048051008e 0x14ac32f406f8016 0x3ac0f187648153 0x45627e837f083e)) (q (w 0xb8441e807f0019 0x2ec10b82db05b2 0x4fc17d86ab054e 0x13a454e850f0472) (w 0xc842a285630d9a 0x1f40058009061e 0x144249811511ba 0x39c023806f02ee)))) (q (q (q (w 0x96423c40478982 0x524494804680a3 0x223c41c40478012 0x386070812280df) (w 0x1fa2023c46b008d 0x11dc23c8451087a 0x33c06c861e81cf 0xe3c1b68116822b)) (q (w 0x1c5208bc0570806 0x10ac1de840507ee 0xe8450e411b808e 0x57e36f810b09d6) (w 0xf8418087d102f1 0x36409182d50116 0x42c165840305e6 0x11040b5818d02be))) (q (q (w 0x10f42158451077a 0x11dc23c88dd0236 0x17aa0b2c00b008e 0x59444589e7075a) (w 0x11e421588dd0236 0x46e1de899508ee 0xdfc23b845108cd 0x14ec241411b8236)) (q (w 0x97c428847f039e 0xf7428789e7143a 0x19844ca865709d6 0x19520b2c191008e) (w 0x124c2d1835f0a52 0x1794326816582ca 0x110432f892502d6 0x198423b84790856))))) (q (w 0x101408d86510cb2 0x341de8995008e 0xef4022411b81ce 0x24b421f86030e92) (w 0x1c0c38a847908ee 0x11646e8047080a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,144297005627724252969769744910572125880326),(2,2150163224949346994430907441913880),(3,16911859736),(4,17114497145),(5,163),(6,14631420108),(7,136903627317395),(8,8523364136589280223366),(9,127555161342088),(10,17613609744133712887069820607944384516),(11,2040039),(12,8191223667919600894097),(13,972865490711134354),(14,57178296066053),(15,9799082121),(16,140203169316985),(18,37936842579973),(20,66527433515093),(21,7121289985950399873177),(22,262474420603618679674343170073),(23,990895282853200005),(24,2109625644654332759035999896846380),(26,30238247649287),(28,118757994471572),(29,127008022601863),(30,39034340671495),(34,64987585142577172327497760),(35,17114521721),(36,8486398587000874860689),(37,33249371217555478240673808),(38,15436669071),(39,1040450275608043655),(40,3911088088881178361888),(41,8560325187529149284488),(44,57180443254791),(46,9335092938921948667959),(49,17614380545031454505710056908156739588),(50,9335043393280881598518),(51,9731907719),(52,10268778631),(53,84122707042437),(54,9731907717),(55,119988322814696794364256260),(56,9334980342886097666064),(57,31435834693498514471796742),(61,1040432127760121943),(62,3837382168582130409497),(64,8191322743263783567505),(70,127007955738767),(71,114360820310152),(72,66498742345048310990667797),(74,2150185507567564412943017328033796),(75,11610923060),(76,16913187028),(77,1035932929870848134),(79,4685941425712012869679),(82,17614339957923281460251873155527933973),(84,14295433240),(85,262472003489934794403223273493),(89,1139536612423999633),(90,1876020),(91,38387453335714109019439118),(92,32038895677778925147430934),(95,8523143416773339750477),(96,1148530067917504662),(98,382835107062423557),(100,468421094182133765),(101,712789),(102,140203236122769),(104,999917329071677590),(106,14429610036),(107,3837382170231397777425),(109,12953460911),(111,932340241360101512),(112,959350843269857414),(113,57180980633648),(114,35737819275296),(115,1794080),(116,1026915284114505781),(119,262474420603618676925429653524),(121,990895282853142668),(125,262473514610225737154884214788),(126,1148544363246633113),(128,53198639710279937079476308),(129,6308765713),(131,106115624304785),(134,549493036447866899),(137,119309293789321),(138,1143998427991949438),(139,8191322743262508294248),(140,119989651124392437494104068),(141,532378297487969668359453409304),(143,118210252169351),(145,9798992004),(146,1139537709519003701),(159,38085074496013995275165742),(160,3763527634444456501268),(163,414377898519330841),(164,1744948),(166,2150178082345401709839357187645493),(167,972883632652959878),(168,56826007555014423200538760),(169,64985371294575003183792181),(170,139103657705574),(171,140202229817527),(172,247607957346947703477348016134),(173,972895723991539729),(174,140204645539894),(175,21011561712023506475775734058552854352683051008064),(178,1998563522006504760487994214650999606976037594107195334680),(179,2150187976495581556580910224474151),(181,314468810017930061362248458272),(183,17114833017),(185,2068969206398035638029838209662980),(186,106115154362503),(190,140202162569369),(201,8191286718313780134033),(203,7600927849863172964488),(204,1148544363246657689),(207,32040223829836485148057604),(208,1324114368627269638),(209,571990141984759834),(210,876631),(211,553994985197125676),(216,56630687481875),(217,1315106069726666756),(218,688180),(223,614066621905435571060833452081),(228,140203236270263),(229,727941992397229697565156818950),(230,14351972260597132320786),(231,968380035039101088),(232,83572547919905),(233,15503581351),(234,12282290311),(235,15503646887),(236,15503515783),(237,4685941421314637430816),(238,7637744768020833730696),(239,69827176497199),(240,972895729965277332),(242,7637821338010592051336),(243,105015642783906),(244,17047396478),(245,869299194305052825),(246,130857454854279),(247,572008833883758630),(248,96768164659336),(249,127555161342116),(252,262463238002880242657853120534),(253,127555161325704),(257,3910998007541573992492),(259,9408974521601596334206),(261,572014334193418278),(265,15089905064043484454930),(267,102266259734690),(271,66498041373286456242569352),(274,66801010715975157009154181),(277,574474001590633503574113747106),(278,30238717452295),(279,67103500285672163697148052),(280,9445872501803636498580),(285,572014334193311791),(286,2039892),(287,30239925592079),(289,999883789940473998),(290,61026586763311),(292,314462765019847561098163421208),(293,16711860436),(294,6494042131851214160008),(296,14351864157159685283844),(297,468430989786751023),(298,60480119365679),(299,84023517582450822507331602),(308,1144053407936053374),(309,11879702673),(310,2072628),(311,12953460909),(312,11879686289),(313,123616502397244663719698453),(314,12953460881),(318,16980353230),(319,572004985123053572),(320,15638257893),(322,614084758006532751171349807224),(327,46733271146501),(329,4685941425714630418487),(334,35738289086509),(343,38387305950938543423938585),(345,69824827367449),(347,140202162528403),(348,468408999554179094),(349,963886881375723584),(350,860284847150874779),(351,1764745442952505436582666146332690),(356,32946955209650384962371588),(357,122060555886739),(358,140750441693329),(359,136354743648361),(360,10268844169),(361,139100905914530),(362,628943061382923777836328419463),(368,17114554581),(369,122406174453910658544091140),(371,1148522365564190768),(374,16712016101),(377,968380033025605768),(382,69825968455727),(383,10201235480),(384,7121240438656440869006),(385,140200551743650),(393,262474421894980842871523950596),(396,3099161102320341663748),(409,468430991934283783),(410,139104864895081),(412,391851654649405465),(414,4362584081),(420,9445881489758954471577),(421,311992928795593608199726792726),(422,15053011587991498956848),(423,67102135280663800927486102),(424,968380035038970001),(425,216060880781411),(426,125358554259588),(433,76472675441738631538278548),(434,3910998007541573992485),(435,954863186762211382),(436,2150192939741899187634674007064642),(437,139654017433774),(439,3911124121526621863942),(444,57181517570127),(445,9335043388883439091857),(446,12027736550504854511622),(448,923326994321678470),(450,1139494275454263349),(452,3910998008641286946853),(454,144296340668922915324862727999208439349269),(458,15053020595190753755202),(459,81920395018325),(460,963876433867817046),(461,2150192940346177625494353336631362),(462,138548666826785),(464,999917324843393109),(466,999917878961782916),(471,6979690533),(472,117108190085153),(475,4685864838129934082069),(477,8707854107422026236044),(481,7859236316688711581841),(483,9371981933913959989296),(484,2150183033803364289939448478924825),(486,2576128490155799620174094574985248),(487,35738087759892),(489,32946918338680239438708780),(490,69825297129519),(491,270246217769164845),(492,3173222820734921252885),(493,106115355779234),(494,69825968529455),(496,1712272),(497,15053020596840490975298),(501,25389656068923175989297158),(502,9372063008604333727829),(503,15053115179579491237920),(506,6979821613),(510,34088551882759),(511,84122639843460),(513,10268852361),(515,69826370838587),(516,4981098332045319979028),(517,3099219650765100589062),(520,262474118187664802384907116550),(521,571992890830938137),(522,14429905031),(526,1677901841),(530,7969961814378463568022),(535,139654957023358),(538,139102583701558),(540,127008022913177),(546,67102393526068135914029188),(547,127008962560183),(548,792721505079361671),(551,247613700076690809788850913286),(558,122060220784775),(560,1787965337627672585),(567,7121289977150145626175),(570,869296994543583394),(574,213861857525859),(584,32040297616812779986280454),(586,262470492037476332793661702193),(588,50583239565331),(635,69827176489039),(672,28412966872728175315566596),(675,122106193754026809466961970),(693,141295700869184),(699,1769950938648330244),(700,1787965337157812228),(702,1751958533056086060),(703,1823994134176776196),(705,1842008532686258180),(706,247727118711201797),(709,7121298999745918648424),(711,454899300049502253),(714,3252503),(716,16979525716),(719,1324114371378864147),(721,12027745566500739203140),(724,3252517),(726,3350821),(729,3252519),(731,3350823),(733,14352044320389790793794),(734,1783483730447679532),(736,1819512527466643500),(737,1842030525603495980),(742,3350833),(746,3350845),(748,38085074315869460290191404),(749,3350847),(750,3837193012449508696084),(751,3837386685925652889616),(752,3187015),(754,3252551),(755,3318087),(758,14942340130748496445506),(759,14610298737421724516418),(761,224307217989731),(767,262463237744553761983627837444),(769,311992929939422362203222278210),(771,8523579471),(813,57180980633668),(817,990895282383364229),(820,9445872489157440684194),(822,1117012568181407864),(826,314470321581096005162735452204),(828,1148531717184946326),(829,29139474259987),(830,6752183940747769995358),(831,9194766404),(833,141304291852501),(835,138553901129833),(846,106115154411670),(853,32989040254996),(870,140203236507823),(874,628940642424331268322118254734),(875,15089819494550314680345),(887,1144039658134085701),(888,1026937271394050132),(889,138553766912105),(890,7305658333200229924999),(891,69825297096763),(894,1116972980930379896),(911,139104865665144),(920,1139514621787897910),(933,8523669591),(934,468430990793498671),(935,382835107532316694),(938,382838957635182617),(939,382838957366747161),(941,549712177088217122676359151752),(942,69827176489022),(944,57181383270470),(945,972895727750684808),(946,34088551882774),(951,106115691282594),(959,106115690905654),(962,17114259606),(964,12282150975),(970,32946918338680238968946732),(972,30240126828564),(974,2039860),(976,824228557777330263),(977,69825297244211),(979,262470492037476332793191841836),(983,7047444454062500708488),(984,1135032456597643284),(986,69825901346878),(987,10067542163),(988,14295687315),(989,57179772600352),(990,14429986999),(991,571992890495336480),(992,8523571262),(993,32038895686787773938122796),(995,84122774044758),(998,571992890495352870),(1001,6912786440),(1002,414377898989232148),(1003,846764701211852893),(1004,32039670540121858879045636),(1005,33551491928950896100589612),(1007,91812912341014),(1008,32989040255012),(1009,8560329651539981877303),(1010,55531511914578),(1011,16980336855),(1013,69826370822199),(1014,34088551882790),(1015,628940642424331266672850813070),(1017,5839118368),(1018,571992890495377446),(1021,6174547993),(1023,140750441808034),(1025,55531511914516),(1029,1148539963320828054),(1031,1026920776303419446),(1033,990895284665188492),(1034,382836208453320729),(1036,6778691654),(1040,6308765721),(1042,12752224443),(1043,69825297104947),(1045,824249999797502003),(1051,1040437078246555702),(1052,30240126844950),(1066,118761685459092),(1068,12282331286),(1069,6174547985),(1070,106115557081250),(1075,140200014823577),(1078,69827176489054),(1081,454910295165779973),(1083,47832917008403),(1087,171519926963825246001728762837231802195990),(1090,14905446628855973863456),(1093,1035944471051493460),(1095,14647012062339038109700),(1098,9445881505701738938530),(1102,2576140874392338483305826174320684),(1103,999899734335553686),(1111,17046528094),(1113,60480119677005),(1115,25994340335139282386731012),(1120,4501460462632102674469),(1122,3910984495093021786156),(1123,140204712845505),(1124,1117015317564457080),(1125,69825968529475),(1127,468429891214639141),(1128,69822679752751),(1130,122060287959063),(1133,88255274473445787856699396),(1134,876648),(1135,837764099563724943),(1137,14905446628856040955950),(1138,1117010915222388856),(1142,1148538315932745878),(1143,11252991316006586122306),(1155,69825297129531),(1167,1139547059999326328),(1169,14942434715137905098818),(1170,14610393321811133169730),(1173,14027423943),(1174,5704884256),(1181,57179906801696),(1185,463906499438460975),(1187,144296838723706290810476723457673614475268),(1200,6778675277),(1204,55531042127892),(1207,52232909922324),(1211,15089914069593136472110),(1212,991299),(1213,972861642219094161),(1216,122106193731505510781763628),(1218,571992890830938160),(1219,17593863929873),(1220,7121289985950399873184),(1225,127008492937351),(1226,67),(1229,999917328668999815),(1231,8117526762517664243845),(1232,571992890495352854),(1233,571992890495377430),(1234,15905652784),(1237,972861642218995745),(1239,1144041864204501158),(1240,14905541226988472541216),(1247,15053034108739421585474),(1248,2576128490155799620174094440783916),(1249,57180846399558),(1251,69825901084731),(1256,29139205824517),(1263,12282282137),(1264,1010192321428087880139038900290),(1267,8121073772),(1269,77380587534779238151618708),(1270,454892702778163205),(1276,33539064520742),(1278,3099161103420054618116),(1281,69825297080375),(1282,107),(1285,47832447107091),(1286,13503584176538181550119),(1287,14429962423),(1289,25994340362177373765050388),(1290,745555),(1291,6979706919),(1294,33249297412579079886569538),(1296,1116976830227726456),(1306,999917878961954963),(1309,77380661164111952772087968),(1312,8523472958),(1313,14610298740171107565634),(1326,118209782268057),(1335,11879170152),(1336,126457663250599),(1344,1153027619761291424),(1349,57179772289032),(1358,7382827053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2711031 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x118404a81b30cf5 0x16b4062805b07ea 0xfbc0988a13124a 0x116c4bc80c7125a) (w 0x56c133409588ee 0x26fc1d685cd02d6 0x222c11d89e7153a 0x25e402383c70e16)) (q (w 0x25423b845b08f2 0x1cc41c40c5880a 0x4bc1b380bd00b6 0x1064075811d0256) (w 0x34062849306fe 0x10a423b845101ce 0x11446e85350242 0x14a437740458236))) (q (q (w 0xe9c20286031276 0x11e43a4843f0e82 0x11c38a8477008e 0x2872062c995008a) (w 0x39e27583dd0396 0x1b2408dc307023d 0x56e01b80e702be 0x1f641fa89690365)) (q (w 0x56c00e86ab0f32 0x57c1798381006e 0x2c1658403074e 0x160c01b838082b7) (w 0x28742a3827b026a 0x168c1d0836107e6 0xb2c201815b0926 0x1144202818d0216)))) (q (q (q (w 0x16a4491816b087a 0x9cc49285e50b66 0xe9c22a839508f2 0x2c4ca847708b6) (w 0x19340b2865e82b7 0x115422d840502b6 0x237449285e502d6 0xe9c0628477132a)) (q (w 0x16ec2fd8443008a 0x11e422d845511ba 0x1141d380c508ee 0x116c028415b932a) (w 0x25e423b80c5012a 0x237402283a7080a 0x364091404582b6 0x56e0888134818b))) (q (q (w 0x1aaa0afc2f10009 0x236a0b2c79906ca 0x88c1c64169814e 0xc9c19285110fc2) (w 0x2ec0ad86d3000a 0x10141f3896f0fca 0xb4423887410302 0x11c33081890c86)) (q (w 0x1824109840082e3 0x5c4301845f06b6 0x11c3a08995080a 0x1b4a0b8c4710932) (w 0x1f541c680bb02b6 0xefc19482631032 0x190c168817101c6 0x1d040c084050312))))) (q (q (q (q (w 0x5c623880470cc2 0x45c0ad811b0229 0x2ec204811482ef 0x5ec0a1840305e6) (w 0x5dc369800505d2 0x11443a084050216 0xaa0bbc0470cc2 0x15b432182df0166)) (q (w 0xe3c37787ff0126 0x38c1df865b04be 0x14d40b886e702ee 0x11c402386610302) (w 0x9c402440e38016 0x47c0ea805503ce 0x56c08a803b0106 0x12600582d10216))) (q (q (w 0xb0419489a50a85 0x20c03186aa8107 0x15bc00e8473087a 0x190c02486d30e92) (w 0x60429a83210312 0x11c3308741132a 0x4541b1404981c6 0x73c08d826f01b6)) (q (w 0xc4c2d141158016 0x27e41af8819007e 0xfd416380b90366 0x179413986ab0f32) (w 0xf8c2f785ad0baa 0x32413b8441087e 0x1fc27282328193 0x46e00582df0056)))) (q (q (q (w 0x85c27a82a70405 0x97c13780db0a1e 0x1e641fa81a90236 0xbca08dc00b0d56) (w 0x46c05d83f90cfe 0x1b4c06483bd001a 0x10f43a487e7022a 0x1b9c3a08181080a)) (q (w 0x38c0248473008e 0x1264ca80470cc2 0x18c0eb882b0511 0x1b44032862e8193) (w 0x12542ee898080cb 0x2972071c5ed0106 0xffc0ad411583aa 0x18ea035c2d100d6))) (q (q (w 0x20c33e828f0192 0x26540c0811500d6 0xc842b780650216 0x11c23888af0a6a) (w 0x1cd2064c189087a 0x190433e806b0076 0x60408580650192 0x1ae238843d0312)) (q (w 0x412284110d55 0xbc401f855507b2 0x9dc4d082490fea 0x11c4457806b120e) (w 0x1d6a000c047080a 0x19416880870daa 0x196368862f00e2 0x3641b780370245)))))) (q (q (q (q (q (w 0x192035c0bb019e 0x42c368807108d2 0x56c089813880cb 0x57c085806b00ca) (w 0xc840c08047080a 0x281400086070312 0xa243d180e28003 0x15bc041828f00c6)) (q (w 0x197c19089950a6a 0x241c220843f087a 0x4502804708e2 0x23c334892a80c7) (w 0x106400f82050412 0x11cc2288a350102 0x2c02385350ade 0x181c0af864b02a6))) (q (q (w 0x10a40e8865f00c6 0x14d41908a050002 0x60228049080a 0x287414084e903d9) (w 0x1b242d1835f101e 0xde202803701ce 0x100a031c0cf0189 0x19617981610286)) (q (w 0x17bc2db85e5006d 0xde220843f07c6 0xdc52084f108dd 0x1b44398806500c6) (w 0x19d201bc43d0d7e 0x154c2aa82190a76 0xdc15082e903ce 0x44ca81810216)))) (q (q (q (w 0x11c44578441087e 0x2c0228049008e 0x1e6411082c6806f 0x18e2ea82730d56) (w 0x59404983f90721 0x13c417b850f0096 0x1c62388a031482 0x20617b82450aa9)) (q (w 0x280c031807107c5 0x44ca803700c7 0x1240238471115e 0x45c0ad4037808a) (w 0x42c3db840280e3 0x114403886bf05e6 0x281403584730302 0xe42035c0490c0e))) (q (q (w 0x12c4e0809306b6 0xbd417b8a9d0a1e 0x1622a80050a9a 0x11cc3038995080a) (w 0x4d2035c04900d6 0x237403540718806 0xde0008045006e 0xcfc137811d0d39)) (q (w 0x19340c0864b060e 0x197c16f806300d7 0x193432c899508e2 0x20e16f865e80c7) (w 0x181c4ca800508e5 0x1934031808300d6 0x12400080370cb2 0x192000c045080a))))) (q (q (q (q (w 0x160b282df0176 0xde174854d0b15 0x164c20080250aed 0x26541fe825707b2) (w 0x1b4a012c49904ee 0x126373864306a2 0xa22031c6f70ea9 0x1e9c17c83f5104e)) (q (w 0x265406383e30bb6 0xbf40318441087e 0x18c17e804b09e2 0x6040248a0508e2) (w 0x18e0c38185008e 0x1f5440182210791 0x31c0318607028e 0x6140248a05132a))) (q (q (w 0x1140238181030e 0xd7c07d40498002 0x2e4093839106c2 0x20543ab8277030e) (w 0x1004401844e80c7 0x18a035c9950932 0x8840358471115e 0x1243ab8815006a)) (q (w 0x40638045008e 0x12618386d88003 0x1dc138810102b5 0x62431a81e705a2) (w 0xa84024800b0302 0xa7424840498222 0xbc401f87b500c7 0x9dc38689a10fea)))) (q (q (q (w 0x14389406b9406 0x20403586d90e1a 0x60421e84711406 0x1ca002c0470e2a) (w 0xb0c0d1875d015a 0x1fd401f82f10a76 0x5a2035c2771342 0x13ac2bf85a51166)) (q (w 0x12442e0857d0f4e 0x7414e8a1700d6 0x1fd4178803f0f82 0x9dc374870d1342) (w 0x1c5432880050c0e 0x12142d1403f808e 0x147c14585e70be6 0x2bc05385b50b6e))) (q (q (w 0x1fac27580730342 0x20e50b82770a76 0x285c04189fd02c9 0xdc1fe87650fda) (w 0x1c3438982df003a 0x11cc30381810db2 0x1243618005007e 0x1c5402284050ca2)) (q (w 0x242002c0470002 0x1c34389816505be 0x12c445803b0db2 0x280c21e86350e1a) (w 0x11c402387150102 0x18d413a81cf0d86 0x6040c386d9030a 0xfe275807c806f))))))) (q (q (q (q (q (q (w 0xfa024c7eb05ea 0x2344025403f8a9a 0x1c34024803f0a1e 0x18d413a81cf0d86) (w 0x6040c386d9030a 0xdc23980470e2a 0x13040228001000a 0x1641282168003)) (q (w 0xde14483890515 0x1e1408885210cb9 0x14842148156807f 0xfe1f8803f0242) (w 0xfe01f85210e8d 0xfe01f85210d9d 0x1b443a4815d141d 0x29041e6403f807e))) (q (q (w 0x143c10c889c808b 0xf3c520849510b2 0x148437d811d0f12 0x112025ca05018e) (w 0x25da022c441087e 0x12542aa832b09e6 0x110421f8a4107c6 0x266c510408188e2)) (q (w 0x19a44f588c90cda 0xc5c18882d30a52 0x2463f3818d0542 0x474290865d0ade) (w 0x10fc190843d0096 0xa4401f85450882 0x5ac23b404b8016 0x2c08880908127)))) (q (q (q (w 0x114446a812a8123 0x61c29084291042 0x29e1f88121018e 0x42c211800f0035) (w 0x28841bd401b831a 0x97c0df8449010a 0x9c415e40ad8016 0x48c01d844901fa)) (q (w 0xb2c160866302c6 0x1112062c00b08d6 0x2c03a80770606 0x2b4062832a8193) (w 0x11ac08582cb0192 0x10f419e863f031a 0x29c290865d0e8e 0xa144c98a20815b))) (q (q (w 0x202c33c82d3042e 0x63408580fd0d9a 0x197405682e908d6 0x10f405385210e8e) (w 0x61c04940a78016 0x6343b140ad932a 0x38e00d864a818b 0x1142388a030101)) (q (w 0x20607186ce808b 0x11040568995008a 0x1141788080808b 0x110405388dd015a) (w 0x1b5c1f140458096 0xcd4022404b88b6 0x1d3c4f6888e808b 0x112040c0c704ee))))) (q (q (q (q (w 0x1d14022c5990a42 0x1d3c1718884814f 0x143c00a874e815b 0x6b405682c30fb6) (w 0x1bfc39589d10516 0x8b406384b70e7a 0x984018401584ee 0xb1416187db0a1e)) (q (w 0x1bfc00a847f0eae 0x6c32f4015896e 0x54049803e8063 0x1cf437f8031030e) (w 0x110421f80170e6a 0x11405385250e26 0xc623586cc802b 0x54201fc2e50165))) (q (q (w 0x50c00f81230066 0x63c1bd81630892 0x1dc13882e5040a 0x44421240338016) (w 0x1de135824c808b 0x11da049c0150dc9 0x6440e78275073a 0x6041a8839c814f)) (q (w 0x227c137834e815b 0x114408e8191039e 0x26a053c00b014e 0x41c0f981fb00ce) (w 0x1d5c40a82c10352 0xbb423b839d04ea 0xddc1644067802e 0xd7c1c5848906e2)))) (q (q (q (w 0x12bc13b8873018e 0x1c4c033872b08f6 0x197c36880170e6a 0x11fc25b8a1c80cf) (w 0x26c040872a8137 0x1c4c39e8441124a 0x115400b873509d6 0x1b44033845b08e2)) (q (w 0x149432f80a7132a 0x1d2200bc5210126 0x5429086e5040e 0x12c23b4017802e) (w 0x2622025c6fb0e72 0x61431f803f04ea 0x1b8c0c882df0096 0x14ac388865d002a))) (q (q (w 0x1b3a01fc00b002e 0x54371803f0f7a 0x204492403f802e 0x110437d873908e2) (w 0x27042aa404b8e52 0x1f4a033c441087e 0xef41b8819700ae 0x15e13a84eb00ce)) (q (w 0x19b400f807901e5 0x74c12e8501032e 0x85c04280570e66 0x1dbc1458825035a) (w 0x1bec39c843d0066 0x64413b872905be 0x2c371863f04ea 0x1f9c0258477030a)))))) (q (q (q (q (q (w 0x11d2025c015018e 0x4740e78825113e 0xb7c2288191060e 0xd4431f40578016) (w 0x15c23b8181030a 0x1b8c388804b0d9e 0x20941ed404b802a 0xb7c0c88307039e)) (q (w 0xfc02540578016 0xfe00b852b0cba 0x1b8c01f88c70e8d 0x5c3a28017002a) (w 0x1d4036821e802f 0xfe0058191133e 0x3a2025c5290e89 0x29c40298013044e))) (q (q (w 0xeea009c41f08ba 0x12029c03300fe 0x14c015876f01b6 0x122426d80131192) (w 0x364510813306aa 0xfc4085805700ca 0xd7c167819b05be 0x10f400a86e30b32)) (q (w 0x1ccc23d80170992 0x12c3a2800b0e52 0x2241b584aa800b 0x7641c180550116) (w 0x194009ca210266 0xb7c21e88c70216 0x5c00a86e30336 0xd241378a3a8057)))) (q (q (q (w 0x1d1401580048097 0x7840348a20800b 0x15ac025402b818a 0x66c3a282df0e8e) (w 0xaa025c00b0dc6 0x543718017000a 0x2da002c0170036 0x5617b823f142e)) (q (w 0x79200bc00508f1 0x239400dc07500da 0x9d40c8808702fe 0x65c0a288de80a7) (w 0xe94029802f00da 0x2c3b782750322 0x11e40c2863f0066 0x11cc22882df0852))) (q (q (w 0xbe002865d0a56 0x61431f82750035 0xbc23c83a5123e 0x1423984510852) (w 0x6e005865d0a56 0x11e40c282cd0c7d 0x6c00285450ada 0x6200dc00b0cba)) (q (w 0x18fc235830f056e 0x6c3a38017030a 0x1fea00bc00b0cba 0x5c32e86e3000a) (w 0x66021838e802f 0x1dba00dc00b042d 0x2c3ff402f8016 0x10e00582d28067))))) (q (q (q (q (w 0x2252029c00b10b9 0x2c11740558016 0x19e00581e680af 0xdea036c00b0cd1) (w 0x2c181407f8016 0x21600583008103 0x19b2005c00b0455 0x28c02683b311da)) (q (w 0x1341214089813a 0x1360858143083e 0x5e4042814b03b9 0x288416a808b07c2) (w 0x11a4026840305e6 0x21600b810b0336 0x14a403283970e51 0x66c0028085123e))) (q (q (w 0xb7c00b84210e22 0xbe0178342810b 0xcc06d826f00a6 0x66c042808b8ada) (w 0x1b8c00b802b002e 0xf2c37a86fc810b 0x50c3d780a100ea 0x64c0bc87ef0daa)) (q (w 0x42c0c68469010e 0x10c409806c80eb 0x247c336807900ee 0x18fc3f382d100ea) (w 0x1fd419e8745038a 0xc843a386cf05e2 0x56a03ac017031a 0x266c0268a210806)))) (q (q (q (w 0x244036891f1192 0x42c15083170622 0x1d43a28017031a 0x1b604283210ade) (w 0x4f409c80cf0805 0x5c0cc86e280eb 0x5b402b407780da 0x1124044809d1442)) (q (w 0x18fc064827103ba 0x2040268403067a 0x3f4085846b05d2 0x1dc0368017031a) (w 0x1b8c0158016809b 0x19b41bf841e8057 0x19202bc04d1192 0x1ca402b844d072e))) (q (q (w 0x1416f87e70a52 0x108438886e30336 0x66c04580170056 0x5c08580170dc6) (w 0xac2a2804a8057 0xbc419e402b802e 0xb44008863f0d9e 0x12e026801700d2)) (q (w 0x63402680130269 0xac3a3804b002e 0xcf401d863e8027 0x4dc3678a2105e2) (w 0x4c0c6804b008a 0xac02680170e8e 0x28841c1817c8027 0x1160c680168077)))))))) (q (q (q (q (q (q (q (w 0x9c404e83d104f9 0x6c064807f011e 0x1134142404b9016 0x12a02bc0c10cf2) (w 0xba419e863f05a2 0x202c021801b00ae 0x13400b803108d6 0x5c009804d0076)) (q (w 0x42c3a2802b008a 0x9bc0174013802e 0x1ec200bc0330322 0x1484002823d018e) (w 0x148432f80130a46 0x42c4d5402b8026 0x3c201842308f2 0x16009802b000a))) (q (q (w 0x129410285010015 0x2e14081d7135e 0x3e002871f0e89 0x4e07a827710fd) (w 0xc240668053020d 0x5c06d80528057 0x38200bc56d0066 0x1ee4038402f81a6)) (q (w 0xc606e8109031a 0x3a019c44b00fd 0x63401c403b8a4a 0x3c002824a8073) (w 0x7540ba40058076 0x892007c7b90246 0x3c13a803f003e 0x32c38a400f8f72)))) (q (q (q (w 0xee2368054803f 0x14bc36e82310e55 0xfe13b82890176 0x1a0a021c52b0e41) (w 0x67a022c0050a6a 0x11401f404b85ee 0x15e400c8298807f 0xbdc2de888f08c2)) (q (w 0x265413b804900fa 0x14ac46e87490033 0x9dc14480bd0046 0x143f081ad0982) (w 0x12a01fc0a9007e 0x11603e801d0092 0x2f406183f50031 0xfd4022828a8033))) (q (q (w 0xedc0a040458032 0x1cb439280448097 0x1413b852f0982 0x8040d089f8808b) (w 0x173c2bb82c70b62 0x265405c825101da 0x1244037404d8442 0xa2c4f6804c80ab)) (q (w 0x237400c8277006a 0xd60028045097e 0x1f409f824504a9 0x11425f88dd006a) (w 0x1542de4035800a 0x91400a4045932a 0xd417f401584ee 0x9fa01ac3f1007e))))) (q (q (q (q (w 0xa2438387150046 0xfe13b87570fc2 0x1f400c8015006d 0x9dc025871b0982) (w 0x1c8a00cc0050002 0x401f8019003e 0x194a00cc035000a 0x130432880290002)) (q (w 0x6600280350032 0xbac3a0822d0089 0xcb410d823905e2 0x7e2c283310fc2) (w 0x28143df88d102cd 0xa60c382f10fea 0x1d0411680e50089 0x7c16282c30052))) (q (q (w 0x18a00fc1870b0a 0x1ac3fa801507fa 0x130432c866105e2 0x660028019003e) (w 0x1242758a9d128d 0x8c25c809f132a 0x9dc14480bd0fc2 0x1425c88dd000a)) (q (w 0x1241fa8202803f 0x1413b84b9013e 0x1425c88dd003e 0x1d5c2958714803f) (w 0x7a400040298e92 0xa41fa80130e46 0x1425c88dd003e 0x15fc471802c8027)))) (q (q (q (w 0x61c06180bd045a 0x237400980ef1286 0x1425c899504ee 0x2a400040138032) (w 0x198400fc74b0ca6 0x4e00280190026 0x4b41c7803d01fd 0x9ec413846108b2)) (q (w 0x165400289790512 0xa6133834c8033 0x11845458391030a 0x29042f68019017a) (w 0x15f43e185c50f82 0x25e42de85c10b86 0x99c2884019800a 0x168c45b8487083a))) (q (q (w 0xb62bb85e30b8e 0x1164368807b0e69 0xb40ac4035870a 0x2f4143802312f2) (w 0x73201fc0050512 0x169423e851f142a 0x285447740458366 0x1214288851f04ce)) (q (w 0x10420e835d090e 0xfc02d8391071e 0x8c05e804512f2 0x9e43aa82870512) (w 0xfe00280190a76 0x126278845b0a9d 0x14ec0248035007d 0x27840ac403f8032)))))) (q (q (q (q (q (w 0x2f414380230b06 0x121c3ca40238512 0xa1c011805b0722 0x279c22a845b0a2e) (w 0xfc27982fd03be 0x1eea01fc00512f2 0x1f041c783950252 0x175c2f182f906fa)) (q (w 0x1b92024c5770b06 0x12e29586d1015a 0x1c64362800b0e2d 0x12c000400b8db6) (w 0x122a025c0050016 0x104097804b09be 0xd4024805b071e 0xa1c146851b0186))) (q (q (w 0x2a7427883af0cf6 0x25e401f81ff03fa 0x17842d2403f800a 0x17c4e181b306fa) (w 0x25e4098847900a2 0x17c01383908083 0x61401485a2804f 0x16a402085e10b92)) (q (w 0x6cc00185a50b5a 0x2c00083f1008a 0xa2c01384f109e6 0x17342f44003800a) (w 0x1d84288837d04ce 0x2544c3805109ba 0x13c4279800512f2 0xe4405788c08017)))) (q (q (q (w 0x233c2d14029825a 0x17bc2e585e504ce 0x49c05889610bda 0xb400581850052) (w 0x9c27884f312f2 0xe3a005c0050516 0xa014c05b007a 0xaac15687c10016)) (q (w 0xd4101853b0552 0x13cc014803f07ea 0x16942f085a28007 0x2e1e981b30756) (w 0x2c45984870735 0x116c28b828b004e 0x80c17e81df08aa 0x279c1fa8979006a))) (q (q (w 0xfc0018005080e 0x14442e482668007 0x2a2c1d6806108c2 0x2e4bc847900a2) (w 0x147c13384810a21 0xd742f680ab0b96 0x4a40c2804b0722 0xaa437b87c10016)) (q (w 0x25e401a82030a76 0x2f4063800507ea 0x13cc01f80030506 0xeac2d1400389e2) (w 0x174c22d89230bc2 0x80c16382fd0b9e 0x141fa8979006a 0xfc00189e7080e))))) (q (q (q (q (w 0x130446e8013000a 0xea42d14003800a 0x26c40b5845b0bce 0x25e43fd82b308ee) (w 0x130446e8187000a 0x2001c0050006 0x494391800b8a56 0xc39b80050e92)) (q (w 0x9e02d838e8007 0x1154011402986ee 0x14ec13c886d09ee 0x13ac54e83dd0032) (w 0x6600284b90052 0x2a7400c84070405 0x1425c84eb07ba 0x1425c88cb11ba))) (q (q (w 0x279c1d6816a8033 0x1427587fb08ee 0x23744658019030e 0x1200cc0050972) (w 0x1d2421787490016 0xe00980030032 0x14092800b0ca5 0x7c00186570cbe)) (q (w 0xe00280030cc2 0xae403982bf004d 0x50407a80bd0532 0x1b44390827700fa) (w 0x25e426080470a56 0x5bc002400b800a 0xdb4223872a8027 0x1fcc02889c3017e)))) (q (q (q (w 0x144bc84c108f2 0xac372401983ae 0x1c8400c81870762 0xfc400580130e6a) (w 0x237400180470012 0x1cd2005c0050982 0x11c021401382aa 0x270c0284019800a)) (q (w 0x25e425c837306f2 0xfc400c800508f2 0x12e446e80030012 0xda00fc0050016) (w 0x1d341c782770252 0x14ac1b986d10672 0x6600284b90032 0x64295800f0dc9))) (q (q (w 0x2400f81870762 0x2c25c88dd0006 0x241f882ff000a 0x1c1a001c0050006) (w 0x1b4a005c0050002 0xa52007c6c5008e 0x1b6a00cc5d90922 0x1b4200fc6e7008e)) (q (w 0xf5c4c24023886a 0x5cc3f64027858a 0xbc40b387f48053 0xb60d2871a8057) (w 0x1d4082810f029d 0xde21c8002806b 0xa01ac0350005 0xc4362403d81ba))))))) (q (q (q (q (q (q (w 0x4409d403f8006 0x25ec31740118222 0x42c20d84510206 0x1084027802f0022) (w 0x8a008c003007e 0xa008c011080a 0x46008802f8062 0x48414380a50511)) (q (w 0xc613b858f0006 0xf0c00680df0075 0x35c32082d1019a 0xc8424985350ae2) (w 0x634008803d000a 0xc416082e10006 0x1d24379872b0b1e 0x124c295873d0a5e))) (q (q (w 0x4413b800507e2 0xa1c2058288801b 0xca018c0030242 0x1c84001863701ba) (w 0x15540c4845101a2 0x8d411b8241065e 0x281401882c30056 0x3ac01387cd07fa)) (q (w 0xfc424980030eca 0x3400882f104ee 0x7bc25680728057 0x11643f180f701f2) (w 0x34178802b1346 0xd2006c0110926 0xc0cd83990842 0x46002800d003e)))) (q (q (q (w 0x4d40f880eb0fbd 0xae00182d104ea 0x6419f824514dd 0xd2c07c8195061e) (w 0x140d282770982 0xb0400186e50e92 0x22cc1a9810c8033 0xae450685b1034e)) (q (w 0x185c50588770b3e 0xc6401884571486 0x190402c85410232 0xa240d483af0056) (w 0x740d28277050e 0xae0018121132a 0x3dc07c807313f1 0xac1fa834b0032))) (q (q (w 0x1b9406e819b0982 0x341f88003034a 0x124c008852b04ee 0x3e40184011800a) (w 0x219c35f401984ee 0x3400886e7106e 0x1f5c173402b8006 0x15b400d84c1028a)) (q (w 0xd0c12f80db04de 0x1429a877f03d6 0x4406e80030336 0xc6015852b0006) (w 0x74c186808d04b9 0xce20284ff01b6 0xcc369856d1501 0x66c018805301b6))))) (q (q (q (q (w 0x14ac00180110a6a 0x1c8a015c02b000a 0x3c00f81c9006e 0x3400280110056) (w 0x4629586e4801f 0x14ac2a28535002d 0x340078011000a 0x741ea8028801b)) (q (w 0x265422c88770982 0x1e9a007c2f1000a 0x29040418441002a 0x3c00580250982) (w 0x268c3e683fd0f82 0xb413482f1004e 0x4844ca82bb0132 0x124c13b80090006))) (q (q (w 0x340008005001a 0x3643e3400b800a 0x3e00180750072 0x109c04c805d0336) (w 0x34001800b0a6a 0x140068001000a 0x8c0eb89de8017 0x34000800b0006)) (q (w 0x11ec0a6400b800a 0xe2c42d83a906d2 0x4844ca84570bbe 0x177a006c3730006) (w 0x4c372800d0206 0xc090873d0d0e 0x1429583f10016 0x9143a68246801b)))) (q (q (q (w 0x9dc0e3823f04a6 0x5600587348023 0x48400c81b107d5 0x1425c83330006) (w 0x7415385fe8033 0x3dc06d826f0036 0x2654160834b067e 0xccc00c832104ee)) (q (w 0xc3c00181950022 0x62008c74906e6 0x1a1c016801107ea 0x14ac1f8800b002a) (w 0x36021800d000a 0x36006802f0045 0x8c008c4590525 0x3400586870026))) (q (q (w 0x3200ac0050a56 0x1a1c00980150f42 0x10c002800b0a56 0x561f68714801b) (w 0x4c01184b90021 0x8429a8015000a 0x46002800b001a 0x3401085350029)) (q (w 0x1e8200ac0050016 0x4400a80130972 0x3a005c0050016 0x2c29a818d084e) (w 0x2e0028003001a 0xc210803d10a9 0x400540038016 0x2d4000c003000a)))))) (q (q (q (q (w 0xabc4e388c48007 0x1600082f10826 0x9b2005c0010291 0x3e3a2800d8002) (w 0x24942d984eb0341 0x231450187eb13f2 0x11e4000821d0882 0x7e419688d101e2)) (q (w 0x61c1788a050f7e 0x4e00080968023 0x35200ac0010f39 0x40da40198002) (w 0x600080068037 0x14ac36840078a56 0x98c1308a05000a 0x61c260847703b6))) (q (q (w 0x14ac3a24005800e 0x343894005800a 0x2c36c4005800a 0x82c3854005800a) (w 0xa8c17481c503ae 0x1c44378811d0542 0xe00180050016 0xe001800b0e0d)) (q (w 0xd9a000c00d0001 0x4844ca83f10022 0x600780030002 0x6000800d0dc9) (w 0xa84091801300cd 0x420a811d0032 0xfc400680988003 0x5a000c0010006)))) (q (w 0x540008545001a 0x4065801a8003 0x400687488003 0x400580088003) (w 0x15001e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h44 h48 h56 h58 h59 h62 h64 h78 h79 h92 h100 h112 h120 h122 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2711031 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1050 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3749⟩,⟨(R Z296 u69 69),Z1288,Z2547,Z4012⟩,⟨(R u79 Z539 79),(R u79 Z1582 79),Z2851,(R Z4100 u62 62)⟩,⟨Z777,Z1809,Z3326,Z777⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1081 21),Z2253,Z3868⟩,⟨Z404,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2639,(R (R Z4032 u20 20) u62 62)⟩,⟨Z565,Z1606,(R u122 (R u121 Z2973 121) 122),(R Z4131 u62 62)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1898 101),Z3470,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1142 21),(R u48 Z2340 48),(R Z3916 u62 62)⟩,⟨Z469,Z1500,(R u56 (R u36 Z2664 36) 56),Z4052⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1654 u92 92),(R u122 Z3197 122),Z4160⟩,⟨Z932,(R u37 Z1970 37),Z3524,Z932⟩⟩,⟨⟨(R u36 Z159 36),(R u56 Z1191 56),Z2420,Z3939⟩,⟨Z500,(R u78 Z1543 78),(R Z2778 u62 62),Z4074⟩,⟨(R u78 Z720 78),(R u36 Z1727 36),(R Z3261 u125 125),(R u78 Z720 78)⟩,⟨Z988,(R (R (R Z2062 u100 100) u112 112) u120 120),Z3642,Z988⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1062 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3757⟩,⟨(R u79 Z343 79),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2562 u58 58) u178 178),(R Z4017 u20 20)⟩,⟨(R u79 Z544 79),Z1586,(R Z2856 u120 120),Z4116⟩,⟨(R u48 Z797 48),(R u36 Z1822 36),Z3359,(R u48 Z797 48)⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1104 85),(R (R Z2275 u100 100) u112 112),Z3895⟩,⟨(R u1 Z414 1),(R u21 Z1449 21),(R (R Z2644 u113 113) u123 123),Z4036⟩,⟨Z576,Z1620,(R u122 (R u121 Z2977 121) 122),Z4145⟩,⟨Z883,(R u37 Z1910 37),Z3491,Z883⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1156 85),(R u78 Z2373 78),Z3923⟩,⟨Z479,(R (R Z1525 u14 14) u62 62),(R (R Z2694 u100 100) u120 120),Z4058⟩,⟨(R u78 Z651 78),(R Z1658 u92 92),Z3226,(R Z4167 u62 62)⟩,⟨Z956,(R (R Z1983 u40 40) u167 167),Z3547,Z956⟩⟩,⟨⟨Z175,Z1213,(R u79 Z2426 79),Z3988⟩,⟨(R u78 Z504 78),Z1553,Z2806,Z4081⟩,⟨(R u79 Z762 79),Z1737,Z3297,(R u79 Z762 79)⟩,⟨Z1022,(R u57 Z2074 57),Z3651,Z1022⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1068 85),Z2201,Z3774⟩,⟨Z353,Z1341,(R Z2590 u113 113),(R Z4021 u20 20)⟩,⟨Z548,(R u79 Z1591 79),(R (R (R u56 (R Z2885 u40 40) 56) u64 64) u184 184),Z4121⟩,⟨(R u79 (R u78 Z806 78) 79),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u164 164),Z3420,(R u79 (R u78 Z806 78) 79)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1112 85),(R u37 Z2287 37),Z3903⟩,⟨(R Z429 u137 137),(R u21 Z1458 21),Z2649,Z4042⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u122 (R u121 Z2981 121) 122),Z4149⟩,⟨(R Z904 u20 20),(R u101 Z1932 101),Z3500,(R Z904 u20 20)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1166 85),Z2382,Z3929⟩,⟨Z488,(R u78 Z1532 78),(R u37 (R u21 Z2716 21) 37),(R Z4063 u62 62)⟩,⟨(R u78 Z706 78),(R u37 (R u1 Z1677 1) 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u78 Z706 78)⟩,⟨Z968,(R u101 Z1988 101),Z3602,Z968⟩⟩,⟨⟨Z184,Z1220,(R u48 Z2439 48),Z3996⟩,⟨Z520,Z1560,(R u56 Z2814 56),Z4088⟩,⟨(R u79 Z767 79),(R u36 Z1771 36),(R (R Z3316 u112 112) u120 120),(R u79 Z767 79)⟩,⟨(R Z1036 u92 92),Z2117,Z3666,(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1076,(R Z2218 u105 105),Z3823⟩,⟨Z392,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2615 u59 59) u179 179),(R Z4027 u20 20)⟩,⟨(R u79 Z555 79),Z1597,(R u57 Z2926 57),Z4126⟩,⟨(R u78 Z814 78),(R u101 Z1890 101),Z3428,(R u78 Z814 78)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1131 21),(R u101 Z2317 101),Z3910⟩,⟨(R (R Z455 u89 89) u105 105),(R u85 Z1475 85),(R u36 Z2655 36),Z4047⟩,⟨(R Z614 u92 92),Z1646,(R u57 Z3117 57),Z4156⟩,⟨Z922,(R u101 Z1941 101),Z3517,Z922⟩⟩,⟨⟨(R u36 Z148 36),(R u85 Z1170 85),(R u48 Z2388 48),Z3934⟩,⟨(R u78 Z496 78),Z1539,(R u101 (R u85 Z2742 85) 101),Z4068⟩,⟨(R u78 Z716 78),Z1712,Z3246,(R u78 Z716 78)⟩,⟨Z972,(R u101 Z1998 101),Z3610,Z972⟩⟩,⟨⟨(R u78 Z288 78),(R u57 Z1242 57),(R (R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64) u176 176),Z4004⟩,⟨Z532,(R Z1574 u15 15),Z2824,Z4094⟩,⟨(R u79 Z772 79),Z1782,Z3321,(R u79 Z772 79)⟩,⟨(R Z1040 u92 92),Z2135,Z3703,(R Z1040 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 (R Z1059 u5 5) 21),(R Z2165 u105 105),Z3752⟩,⟨(R u79 Z331 79),Z1294,Z2548,(R Z4013 u62 62)⟩,⟨Z541,Z1583,Z2852,Z4101⟩,⟨Z794,Z1811,Z3327,Z794⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1083 21),Z2259,Z3870⟩,⟨Z405,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z2641 u113 113) u123 123),(R Z4033 u20 20)⟩,⟨Z566,Z1608,(R u122 (R u121 Z2974 121) 122),Z4132⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1901 101),Z3475,(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1143 21),(R (R Z2354 u14 14) u62 62),Z3917⟩,⟨Z473,Z1501,Z2677,Z4054⟩,⟨(R u79 (R u78 Z645 78) 79),(R Z1655 u92 92),(R Z3208 u125 125),Z4161⟩,⟨Z934,(R u37 Z1971 37),Z3525,Z934⟩⟩,⟨⟨(R Z162 u20 20),(R u56 Z1197 56),(R u79 Z2421 79),(R Z3982 u20 20)⟩,⟨Z501,(R u78 Z1545 78),Z2797,Z4076⟩,⟨(R u78 Z721 78),Z1729,(R (R Z3263 u123 123) u125 125),(R u78 Z721 78)⟩,⟨Z1016,(R (R (R Z2063 u100 100) u112 112) u120 120),Z3644,Z1016⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1064 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3765⟩,⟨(R u79 Z344 79),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2563 u58 58) u178 178),(R Z4018 u20 20)⟩,⟨(R u79 Z545 79),(R u79 Z1587 79),(R (R (R u56 (R Z2880 u40 40) 56) u64 64) u184 184),Z4117⟩,⟨(R (R Z798 u14 14) u15 15),(R (R (R (R u36 Z1839 36) u40 40) u44 44) u164 164),Z3372,(R (R Z798 u14 14) u15 15)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1107 85),(R u37 Z2278 37),Z3899⟩,⟨(R u1 Z415 1),(R u21 Z1452 21),(R (R Z2646 u113 113) u123 123),Z4037⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u122 (R u121 Z2978 121) 122),(R Z4146 u62 62)⟩,⟨Z900,(R u37 Z1911 37),Z3495,Z900⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1157 85),(R u78 Z2374 78),Z3924⟩,⟨(R Z480 u14 14),Z1527,(R (R Z2699 u100 100) u120 120),Z4059⟩,⟨(R u78 Z702 78),Z1659,Z3227,(R u78 Z702 78)⟩,⟨(R Z957 u20 20),(R u101 Z1985 101),Z3550,(R Z957 u20 20)⟩⟩,⟨⟨Z178,Z1214,(R u79 Z2427 79),Z3991⟩,⟨Z512,Z1554,(R u56 Z2811 56),Z4082⟩,⟨(R u79 Z763 79),(R Z1762 u100 100),Z3303,(R u79 Z763 79)⟩,⟨Z1025,(R u57 Z2076 57),Z3661,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1069 85),Z2203,Z3816⟩,⟨Z370,Z1358,Z2594,(R Z4023 u20 20)⟩,⟨(R u79 Z550 79),Z1592,(R u57 Z2923 57),(R Z4122 u62 62)⟩,⟨(R u79 Z808 79),(R u37 Z1873 37),Z3424,(R u79 Z808 79)⟩⟩,⟨⟨(R u65 Z69 65),Z1128,(R u37 Z2290 37),Z3905⟩,⟨(R u65 Z434 65),(R u21 Z1461 21),(R u36 Z2650 36),Z4043⟩,⟨Z606,Z1634,(R u122 (R u121 Z2982 121) 122),Z4151⟩,⟨(R Z906 u20 20),(R u101 Z1933 101),Z3501,(R Z906 u20 20)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1167 85),(R u48 Z2383 48),Z3930⟩,⟨Z489,(R u78 Z1536 78),(R u37 (R u21 Z2719 21) 37),Z4064⟩,⟨(R u78 Z707 78),(R u37 (R u1 Z1678 1) 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u78 Z707 78)⟩,⟨Z969,(R u101 Z1995 101),Z3603,Z969⟩⟩,⟨⟨(R (R Z268 u5 5) u14 14),Z1222,(R (R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64) u176 176),Z3998⟩,⟨Z521,Z1562,(R u56 Z2815 56),Z4090⟩,⟨(R u79 Z769 79),(R u36 Z1773 36),Z3317,(R u79 Z769 79)⟩,⟨(R Z1037 u92 92),Z2122,Z3668,(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1077 21),(R (R Z2219 u105 105) u123 123),Z3825⟩,⟨Z395,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2616 u59 59) u179 179),(R Z4028 u20 20)⟩,⟨(R u79 Z556 79),(R u79 Z1598 79),(R u57 Z2927 57),Z4127⟩,⟨(R u78 Z815 78),(R u101 Z1892 101),Z3430,(R u78 Z815 78)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1133 21),(R (R Z2325 u105 105) u125 125),Z3911⟩,⟨Z459,(R u85 Z1481 85),(R u56 Z2658 56),(R Z4048 u62 62)⟩,⟨(R Z615 u92 92),Z1647,(R u57 Z3118 57),Z4157⟩,⟨Z923,Z1957,Z3519,Z923⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1171 85),(R u48 Z2390 48),Z3935⟩,⟨(R u78 Z497 78),(R u78 Z1540 78),Z2753,Z4069⟩,⟨(R u78 Z717 78),(R u36 Z1723 36),(R (R Z3258 u123 123) u125 125),(R u78 Z717 78)⟩,⟨Z980,(R u101 Z2000 101),Z3612,Z980⟩⟩,⟨⟨(R u78 Z290 78),(R u57 Z1245 57),(R u57 Z2490 57),Z4007⟩,⟨(R Z533 u15 15),(R Z1577 u15 15),Z2832,Z4097⟩,⟨(R u79 Z773 79),Z1785,Z3322,(R u79 Z773 79)⟩,⟨(R Z1041 u92 92),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3742,(R Z1041 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1060 85),Z2170,Z3753⟩,⟨(R u79 Z334 79),Z1305,Z2551,(R Z4014 u62 62)⟩,⟨Z542,Z1584,(R Z2854 u120 120),Z4102⟩,⟨(R u48 Z795 48),(R Z1813 u100 100),Z3328,(R u48 Z795 48)⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1085 21),Z2265,Z3871⟩,⟨Z406,(R (R Z1393 u89 89) u123 123),(R (R Z2642 u113 113) u123 123),Z4034⟩,⟨Z567,Z1609,(R u122 (R u121 Z2975 121) 122),Z4142⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R Z1904 u69 69) 101),Z3488,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1144 21),(R u78 Z2362 78),Z3921⟩,⟨Z474,Z1511,Z2682,Z4055⟩,⟨(R u79 (R u78 Z647 78) 79),Z1656,Z3211,(R Z4165 u62 62)⟩,⟨Z936,(R u37 Z1972 37),Z3545,Z936⟩⟩,⟨⟨Z172,(R u56 Z1202 56),(R u79 Z2424 79),Z3984⟩,⟨(R u78 Z502 78),(R u78 Z1546 78),Z2799,(R Z4077 u62 62)⟩,⟨(R u78 Z723 78),Z1730,Z3291,(R u78 Z723 78)⟩,⟨Z1019,(R u57 Z2067 57),Z3645,Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1065 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3767⟩,⟨(R u79 Z346 79),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2565 u58 58) u178 178),(R Z4019 u20 20)⟩,⟨Z546,Z1588,(R (R (R u56 Z2881 56) u64 64) u184 184),Z4118⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R (R u36 Z1842 36) u44 44) u164 164),Z3412,(R u79 (R u78 Z804 78) 79)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1108 85),(R u37 Z2281 37),Z3901⟩,⟨(R u1 Z417 1),(R u21 Z1455 21),Z2647,Z4039⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u122 (R u121 Z2979 121) 122),Z4147⟩,⟨Z901,(R u37 Z1913 37),Z3496,Z901⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1158 85),(R u78 Z2375 78),Z3925⟩,⟨(R Z481 u14 14),(R u78 Z1529 78),Z2700,Z4060⟩,⟨(R u78 Z703 78),(R u37 (R u1 Z1666 1) 37),Z3231,(R u78 Z703 78)⟩,⟨(R Z959 u20 20),(R u101 Z1986 101),Z3551,(R Z959 u20 20)⟩⟩,⟨⟨Z179,Z1216,(R u79 Z2428 79),Z3992⟩,⟨Z515,Z1557,(R u56 Z2812 56),Z4083⟩,⟨(R u79 Z764 79),Z1765,(R (R Z3311 u112 112) u120 120),(R u79 Z764 79)⟩,⟨Z1028,(R u57 Z2080 57),Z3663,Z1028⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1073 85),Z2205,Z3817⟩,⟨Z385,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2610,(R Z4024 u20 20)⟩,⟨(R u79 Z551 79),(R u79 Z1595 79),(R u57 Z2924 57),Z4123⟩,⟨(R u79 Z809 79),(R u37 (R Z1888 u5 5) 37),Z3425,(R u79 Z809 79)⟩⟩,⟨⟨Z87,Z1129,(R u37 Z2291 37),Z3907⟩,⟨(R u65 Z437 65),(R u21 Z1462 21),(R u56 Z2652 56),Z4044⟩,⟨(R Z612 u92 92),Z1640,Z3052,(R Z4152 u62 62)⟩,⟨Z920,(R u101 Z1934 101),Z3505,Z920⟩⟩,⟨⟨Z139,(R u85 Z1168 85),(R u48 Z2385 48),Z3932⟩,⟨(R u78 Z491 78),Z1537,(R u37 (R u21 Z2720 21) 37),Z4065⟩,⟨(R u78 Z714 78),(R u101 (R u65 Z1692 65) 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u78 Z714 78)⟩,⟨Z970,(R u101 Z1996 101),Z3604,Z970⟩⟩,⟨⟨(R u78 Z284 78),Z1225,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z4001⟩,⟨Z522,Z1566,(R u56 Z2816 56),Z4092⟩,⟨(R u79 Z770 79),(R u36 Z1774 36),Z3318,(R u79 Z770 79)⟩,⟨Z1038,Z2124,Z3670,Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1078 21),(R (R Z2220 u105 105) u123 123),Z3854⟩,⟨Z400,(R (R Z1388 u89 89) u92 92),(R (R Z2618 u59 59) u179 179),(R Z4029 u20 20)⟩,⟨(R u79 Z557 79),(R u79 Z1599 79),(R u57 Z2928 57),Z4128⟩,⟨(R u78 Z817 78),(R u101 Z1894 101),Z3443,(R u78 Z817 78)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1140 21),Z2329,Z3913⟩,⟨Z462,(R u85 Z1487 85),(R u56 (R u36 Z2659 36) 56),Z4049⟩,⟨(R Z616 u92 92),Z1652,(R u57 Z3124 57),(R Z4158 u62 62)⟩,⟨Z924,Z1958,Z3521,Z924⟩⟩,⟨⟨(R u36 Z154 36),Z1180,Z2399,Z3937⟩,⟨(R u78 Z498 78),Z1541,(R u56 Z2765 56),Z4071⟩,⟨(R u78 Z718 78),(R u36 Z1724 36),(R (R Z3259 u123 123) u125 125),(R u78 Z718 78)⟩,⟨Z983,Z2009,Z3613,Z983⟩⟩,⟨⟨(R u78 Z291 78),(R u57 Z1248 57),Z2511,Z4008⟩,⟨(R Z534 u15 15),(R Z1579 u15 15),Z2849,Z4098⟩,⟨(R u79 Z774 79),Z1791,Z3323,(R u79 Z774 79)⟩,⟨(R u21 Z1044 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3745,(R u21 Z1044 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1061 85),Z2188,Z3756⟩,⟨(R u79 Z335 79),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2560,Z4016⟩,⟨(R u79 Z543 79),(R u79 Z1585 79),(R Z2855 u120 120),Z4114⟩,⟨(R u48 Z796 48),(R Z1814 u100 100),Z3352,(R u48 Z796 48)⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1103 85),(R (R Z2270 u100 100) u112 112),Z3872⟩,⟨(R u1 Z408 1),Z1447,(R Z2643 u113 113),Z4035⟩,⟨Z570,Z1614,(R u122 (R u121 Z2976 121) 122),Z4143⟩,⟨(R u85 (R u65 Z868 65) 85),Z1905,Z3489,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1154 u151 151),(R u78 Z2365 78),(R Z3922 u20 20)⟩,⟨Z475,(R (R Z1524 u14 14) u62 62),Z2688,Z4057⟩,⟨(R u79 (R u78 Z648 78) 79),(R Z1657 u92 92),Z3225,Z4166⟩,⟨Z954,(R u37 Z1974 37),Z3546,Z954⟩⟩,⟨⟨Z173,(R Z1203 u20 20),Z2425,Z3986⟩,⟨(R u78 Z503 78),Z1548,(R Z2802 u120 120),Z4078⟩,⟨(R u79 Z751 79),Z1732,Z3294,(R u79 Z751 79)⟩,⟨Z1021,(R u57 Z2070 57),Z3649,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1066 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3773⟩,⟨(R Z349 u69 69),(R (R Z1335 u89 89) u92 92),(R (R Z2567 u58 58) u178 178),(R Z4020 u20 20)⟩,⟨Z547,(R u79 Z1589 79),(R (R (R u56 (R Z2884 u40 40) 56) u64 64) u184 184),Z4119⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R (R (R u36 Z1843 36) u40 40) u44 44) u164 164),Z3415,(R u79 (R u78 Z805 78) 79)⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1110 85),(R u37 Z2284 37),Z3902⟩,⟨(R u1 Z421 1),(R u21 Z1456 21),(R u56 Z2648 56),Z4040⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u122 (R u121 Z2980 121) 122),Z4148⟩,⟨Z903,(R (R Z1931 u40 40) u166 166),Z3498,Z903⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1159 85),(R Z2376 u112 112),Z3927⟩,⟨(R u78 Z486 78),Z1530,(R u37 (R u21 Z2710 21) 37),Z4062⟩,⟨(R u78 Z705 78),(R u37 (R u1 Z1672 1) 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u78 Z705 78)⟩,⟨Z967,(R u101 Z1987 101),Z3598,Z967⟩⟩,⟨⟨Z181,Z1219,(R Z2429 u112 112),Z3995⟩,⟨Z516,Z1558,(R u56 Z2813 56),Z4084⟩,⟨(R u79 Z766 79),(R u36 Z1770 36),(R (R Z3315 u112 112) u120 120),(R u79 Z766 79)⟩,⟨Z1034,Z2086,Z3665,Z1034⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 (R Z1075 u69 69) 85),(R (R Z2217 u105 105) u123 123),Z3821⟩,⟨Z391,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2613,(R Z4026 u20 20)⟩,⟨Z554,(R u79 Z1596 79),(R u57 Z2925 57),Z4125⟩,⟨(R u79 Z811 79),(R u101 Z1889 101),Z3427,(R u79 Z811 79)⟩⟩,⟨⟨Z88,(R u21 Z1130 21),(R u101 Z2304 101),Z3908⟩,⟨(R u65 Z443 65),(R Z1470 u157 157),(R u56 (R u36 Z2653 36) 56),Z4045⟩,⟨Z613,Z1641,(R (R Z3103 u92 92) u123 123),Z4153⟩,⟨Z921,(R u101 Z1935 101),Z3506,Z921⟩⟩,⟨⟨Z141,(R u85 Z1169 85),(R u48 Z2387 48),Z3933⟩,⟨(R u78 Z492 78),(R u78 Z1538 78),(R u101 (R u85 Z2736 85) 101),Z4066⟩,⟨(R u78 Z715 78),(R u101 (R u65 Z1698 65) 101),Z3245,(R u78 Z715 78)⟩,⟨Z971,(R u101 Z1997 101),Z3608,Z971⟩⟩,⟨⟨(R u78 Z287 78),(R u57 Z1239 57),(R (R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64) u176 176),Z4002⟩,⟨Z528,Z1571,Z2823,Z4093⟩,⟨(R u79 Z771 79),(R u36 Z1775 36),Z3319,(R u79 Z771 79)⟩,⟨(R Z1039 u92 92),Z2126,Z3697,(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1080 21),(R (R Z2222 u105 105) u123 123),Z3866⟩,⟨Z403,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2619 u59 59) u179 179),(R Z4031 u20 20)⟩,⟨Z558,Z1601,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4130⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1896 101),Z3449,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1141 21),(R u48 Z2330 48),Z3915⟩,⟨Z463,(R (R Z1496 u89 89) u125 125),(R u36 Z2661 36),Z4050⟩,⟨(R Z617 u92 92),(R Z1653 u92 92),(R Z3129 u62 62),(R Z4159 u62 62)⟩,⟨Z926,(R u37 Z1969 37),Z3522,Z926⟩⟩,⟨⟨(R u36 Z156 36),Z1182,(R Z2408 u15 15),(R Z3938 u62 62)⟩,⟨Z499,(R u78 Z1542 78),(R u56 Z2766 56),Z4072⟩,⟨(R u78 Z719 78),(R u36 Z1726 36),(R (R Z3260 u123 123) u125 125),(R u78 Z719 78)⟩,⟨Z985,(R (R (R Z2058 u100 100) u112 112) u120 120),Z3635,Z985⟩⟩,⟨⟨(R u78 Z293 78),(R u57 Z1251 57),Z2541,Z4011⟩,⟨(R Z538 u15 15),Z1580,Z2850,(R Z4099 u62 62)⟩,⟨(R u79 Z775 79),Z1808,Z3325,(R u79 Z775 79)⟩,⟨(R u21 Z1046 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3746,(R u21 Z1046 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
