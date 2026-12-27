import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s2715732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (lf 7449485359) (lf 51132995510293) (lf 8892402629997261095088)) (node (node (lf 95118293049477) (lf 17046683683) (lf 95118293049477) (lf 95118293049477)) (lf 2031796) (lf 68725987057741) (lf 14020088513050138345532)) (node (node (lf 2293768) (lf 131955757547606) (lf 2293768) (lf 2293768)) (lf 5167947781) (lf 15101304993) (lf 3178789)) (node (lf 99517145063557) (lf 14832738501) (lf 1007723) (lf 3473749))) (node (node (node (lf 2483200005) (lf 116557896908816) (lf 2483200005) (lf 2483200005)) (lf 16040452239) (lf 9003002017000365523092) (lf 2023603)) (node (node (lf 6493974569610265067656) (lf 12080144436) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094074909) (lf 139103053766813) (lf 17114816735)) (node (node (lf 121506572230797) (lf 16644866148) (lf 121506572230797) (lf 121506572230797)) (lf 6912860231) (lf 130307766132933) (lf 3309873)) (node (lf 127004935774343) (lf 100949364644900102929432590) (lf 110016824868412175078228012) (lf 3293535))) (node (node (node (lf 4764803079) (lf 123155772080156) (lf 4764803079) (lf 4764803079)) (lf 1080961229026328744) (lf 9076798002144061571222) (lf 16443547829)) (node (node (lf 7748434236364146507923) (lf 14362894422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1135011022429913260) (lf 69825498701911) (lf 139654890127584)) (node (node (lf 12819062935) (lf 17047576702) (lf 12819062935) (lf 12819062935)) (lf 7047012361) (lf 13208364209916567142438) (lf 3309885)) (node (lf 10994736881380318609442) (lf 6510223437) (lf 69826572574799) (lf 3539301))) (node (node (node (lf 73735) (lf 14227767331) (lf 73735) (lf 73735)) (lf 1387141674136125460) (lf 14967087323) (lf 8523833435)) (node (node (lf 99516339626131) (lf 17047249022) (lf 99516339626131) (lf 99516339626131)) (lf 175926021685296) (lf 17114587355) (lf 3482023)) (node (lf 417827) (lf 1794255) (lf 7584161893) (lf 3424585)) (node (lf 4094009381) (lf 1080987069898670284) (lf 9372026984762365821102) (lf 3408241)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (lf 4228243471) (lf 12544200348022960848916) (lf 811091)) (node (node (lf 918828892453707908) (lf 1597608) (lf 918828892453707908) (lf 918828892453707908)) (lf 94905178124558541550665754) (lf 51132995575837) (lf 139105067180221)) (node (node (lf 12550643867) (lf 125359358771296) (lf 12550643867) (lf 12550643867)) (lf 55531042086981) (lf 6913040483) (lf 3227943)) (node (lf 125906229502117) (lf 14832738445) (lf 2056427) (lf 3408215))) (node (node (node (lf 9463472261) (lf 131951059927056) (lf 9463472261) (lf 9463472261)) (lf 7583703087) (lf 1540282755446358086) (lf 1859795)) (node (node (lf 7674638256168252850312) (lf 123157382692916) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8389107741) (lf 123709890863261) (lf 17114833145)) (node (node (lf 6936696433977169445004) (lf 15772467302) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 56630687948871) (lf 8707908163813707907236) (lf 3424565)) (node (lf 1035923583015338118) (lf 14027448463) (lf 132507057627309) (lf 3408225))) (node (node (node (lf 11208302727) (lf 15771861020) (lf 11208302727) (lf 11208302727)) (lf 3557187603) (lf 123709622509781) (lf 16712130775)) (node (node (lf 5704425491) (lf 15302418532) (lf 5704425491) (lf 5704425491)) (lf 516155) (lf 12913153249393756520526) (lf 3187075)) (node (node (lf 999903581619568790) (lf 16913465468) (lf 999903581619568790) (lf 999903581619568790)) (lf 1477237857751449668) (lf 127008828350631) (lf 3440961)) (node (lf 1925293) (lf 7584096337) (lf 69826438094895) (lf 3457383))) (node (node (node (lf 92918464454791) (lf 15033172003) (lf 92918464454791) (lf 92918464454791)) (lf 12148170901) (lf 14698569883) (lf 16980599003)) (node (node (lf 117108525670533) (lf 126458065109076) (lf 117108525670533) (lf 117108525670533)) (lf 1597507) (lf 17114587343) (lf 3293453)) (node (lf 1466531) (lf 1679437) (lf 136905372803303) (lf 3162443)) (node (lf 90673421238059478307602444) (lf 6107603027) (lf 62129856716849) (lf 3506545)))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (lf 12819243183) (lf 121510599237829) (lf 2023669)) (node (node (lf 13892722831) (lf 15302197348) (lf 13892722831) (lf 13892722831)) (lf 16845856923) (lf 105181121531399715726983196) (lf 2089087)) (node (node (lf 120409073885339) (lf 131956428636256) (lf 120409073885339) (lf 120409073885339)) (lf 117111747289221) (lf 1876069) (lf 3244331)) (node (lf 8412490009117514285188) (lf 5436465223) (lf 62129722662957) (lf 3539287))) (node (node (node (lf 11074117765) (lf 10469269532) (lf 11074117765) (lf 11074117765)) (lf 11216124826914795126800) (lf 1540282755446358086) (lf 16980582645)) (node (node (lf 10134659219) (lf 15772057652) (lf 10134659219) (lf 10134659219)) (lf 95509714816837451367415836) (lf 139103053717661) (lf 17114800353)) (node (node (lf 8117414155484147122316) (lf 139653412798566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 118211393151111) (lf 1892455) (lf 3359031)) (node (lf 11879653541) (lf 16040845519) (lf 139104127393965) (lf 3514795))) (node (node (node (lf 13355835527) (lf 139648446742556) (lf 13355835527) (lf 13355835527)) (lf 12148170899) (lf 136354006221012) (lf 2040055)) (node (node (lf 5704491029) (lf 1597547) (lf 5704491029) (lf 5704491029)) (lf 8523341871) (lf 15101321435) (lf 3260675)) (node (lf 10805813393) (lf 1477237857751433224) (lf 8781695141208057757862) (lf 3547567)) (node (lf 1532067) (lf 101553901350691461298487312) (lf 132507192058063) (lf 3309933))) (node (node (node (lf 92368641532036) (lf 1335403) (lf 92368641532036) (lf 92368641532036)) (lf 9002857884217955877012) (lf 68725987057755) (lf 16846119099)) (node (node (lf 954862087519248530) (lf 16644735060) (lf 954862087519248530) (lf 954862087519248530)) (lf 811075) (lf 193520556818524) (lf 3408153)) (node (lf 55528894275589) (lf 5436448781) (lf 132506789388457) (lf 3293515)) (node (lf 11611185293) (lf 14430150867) (lf 13577312605488510992432) (lf 3539315)))) (node (node (node (node (lf 873787397950718084) (lf 10939924496) (lf 873787397950718084) (lf 873787397950718084)) (lf 11745419407) (lf 9003002018649834406084) (lf 2007219)) (node (node (lf 1187857) (lf 16107503728) (lf 1187857) (lf 1187857)) (lf 4094124061) (lf 123709890978005) (lf 1720444884832075838)) (node (node (lf 51131384569877) (lf 126459138850916) (lf 51131384569877) (lf 51131384569877)) (lf 1026932878448541828) (lf 13134568226422340206660) (lf 3391789)) (node (lf 6912598055) (lf 7449731143) (lf 68726792429613) (lf 3293533))) (node (node (node (lf 13221798021) (lf 10469531676) (lf 13221798021) (lf 13221798021)) (lf 97318390276241) (lf 118211661586583) (lf 16980549861)) (node (node (lf 10403111059) (lf 139650057355316) (lf 10403111059) (lf 10403111059)) (lf 103915996946589) (lf 1826911) (lf 16980517089)) (node (node (lf 12819112091) (lf 2031851) (lf 12819112091) (lf 12819112091)) (lf 1035941177349128326) (lf 61029808136231) (lf 3506487)) (node (lf 8560081976655523119240) (lf 6510223439) (lf 1957999) (lf 3391845))) (node (node (node (lf 7305658333200028598407) (lf 12080930868) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 33538661834789) (lf 6376104027) (lf 2056315)) (node (node (lf 46731190509573) (lf 2031811) (lf 46731190509573) (lf 46731190509573)) (lf 17114325167) (lf 15101321423) (lf 3375365)) (node (lf 123156108116112) (lf 1679555) (lf 1908841) (lf 3227975)) (node (lf 3288703013) (lf 132506252353741) (lf 140203773452463) (lf 3285391))) (node (node (node (lf 95117487743109) (lf 2031651) (lf 95117487743109) (lf 95117487743109)) (lf 20804255782) (lf 68725718605853) (lf 68726792364093)) (node (node (lf 117657878806662) (lf 125358687682646) (lf 117657878806662) (lf 117657878806662)) (lf 1859779) (lf 15101321433) (lf 3522841)) (node (lf 10773348927598900822020) (lf 100344827939109294114897932) (lf 1925227) (lf 3342673)) (node (lf 8707709976289488437388) (lf 14430134419) (lf 16175194349) (lf 3219847))))) (node (node (node (node (node (lf 155655) (lf 3441021) (lf 155655) (lf 155655)) (lf 4228243495) (lf 1531274456545771588) (lf 1007715)) (node (node (lf 112711552835717) (lf 17046986878) (lf 112711552835717) (lf 112711552835717)) (lf 1531963) (lf 53332555702301) (lf 1711436585126035516)) (node (node (lf 18790645768) (lf 16644751446) (lf 18790645768) (lf 18790645768)) (lf 6778691653) (lf 15101272273) (lf 3227941)) (node (lf 125906229469349) (lf 15906480325) (lf 1941739) (lf 3490133))) (node (node (node (lf 4630683653) (lf 117657408552976) (lf 4630683653) (lf 4630683653)) (lf 8781505959783715618958) (lf 9003002018649834291348) (lf 2056419)) (node (node (lf 7674566190327676371080) (lf 13087703092) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8389107765) (lf 123709890928845) (lf 17114783983)) (node (node (lf 121508719730843) (lf 138553766936676) (lf 121508719730843) (lf 121508719730843)) (lf 6912925767) (lf 130307497435301) (lf 3326257)) (node (lf 127005338427527) (lf 14027448519) (lf 139104396091621) (lf 3318163))) (node (node (node (lf 2617368583) (lf 125354795368476) (lf 2617368583) (lf 2617368583)) (lf 1466419) (lf 9076770979996205891734) (lf 16443416757)) (node (node (lf 1220629) (lf 15033172035) (lf 1220629) (lf 1220629)) (lf 1135011022429913244) (lf 69825498701903) (lf 139654621692128)) (node (node (lf 14966841487) (lf 16644964464) (lf 14966841487) (lf 14966841487)) (lf 5436383241) (lf 13208364209366475784230) (lf 3350935)) (node (lf 1433773) (lf 7583965261) (lf 69826572574767) (lf 3359079))) (node (node (node (lf 1140924421) (lf 14228414548) (lf 1140924421) (lf 1140924421)) (lf 1387137825643986964) (lf 14832853203) (lf 8523833403)) (node (node (lf 117108525670547) (lf 117661971955796) (lf 117108525670547) (lf 117108525670547)) (lf 21475344444) (lf 140202699579599) (lf 3514795)) (node (lf 811043) (lf 1925327) (lf 132506789404901) (lf 3457353)) (node (lf 7315234853) (lf 1080978823360118928) (lf 9372022478413690945710) (lf 3441009)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (lf 7449600047) (lf 1531274456545656852) (lf 811059)) (node (node (lf 9731956871) (lf 14228455508) (lf 9731956871) (lf 9731956871)) (lf 12685107355) (lf 68725718556701) (lf 16980484317)) (node (node (lf 14698127515) (lf 126458870415456) (lf 14698127515) (lf 14698127515)) (lf 55531042021381) (lf 106993846205060452603936802) (lf 3309863)) (node (lf 125906229436549) (lf 15906480269) (lf 1941613) (lf 3424599))) (node (node (node (lf 10000343173) (lf 16644177936) (lf 10000343173) (lf 10000343173)) (lf 3288702993) (lf 188022797295698) (lf 1859763)) (node (node (lf 7674638256168252833928) (lf 125356405981236) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723570810925) (lf 139103322218653) (lf 17114833137)) (node (node (lf 8117288054694580748428) (lf 131956831289446) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 56630687883271) (lf 9003056068993060733092) (lf 3473717)) (node (lf 11342766245) (lf 14966972615) (lf 139104127590605) (lf 3440993))) (node (node (node (lf 13355786375) (lf 131951865233436) (lf 13355786375) (lf 13355786375)) (lf 483379) (lf 136903762043093) (lf 17114783975)) (node (node (lf 46731190509587) (lf 15435874371) (lf 46731190509587) (lf 46731190509587)) (lf 8523341883) (lf 12913288357932669026382) (lf 3195139)) (node (node (lf 999903581619568782) (lf 17047683198) (lf 999903581619568782) (lf 999903581619568782)) (lf 1477224662940811272) (lf 131407143297191) (lf 3473729)) (node (lf 1433763) (lf 6510223377) (lf 110620845065368920025317422) (lf 3506535))) (node (node (node (lf 92918464454789) (lf 15033720928) (lf 92918464454789) (lf 92918464454789)) (lf 12685058213) (lf 9224371956933029675162) (lf 16980598971)) (node (node (lf 117110136348821) (lf 14227955796) (lf 117110136348821) (lf 117110136348821)) (lf 565315) (lf 1843297) (lf 3457297)) (node (lf 1859747) (lf 5436448837) (lf 132506789404841) (lf 3195211)) (node (lf 11879686309) (lf 5704933395) (lf 62129722695729) (lf 3539313)))) (node (node (node (node (lf 1597575) (lf 3473791) (lf 1597575) (lf 1597575)) (lf 11879702671) (lf 121510599237781) (lf 2056437)) (node (node (lf 113811198713999) (lf 15436415078) (lf 113811198713999) (lf 113811198713999)) (lf 9224227824150620029082) (lf 105181121531399715726917660) (lf 69827243663455)) (node (node (lf 14698111123) (lf 16644833376) (lf 14698111123) (lf 14698111123)) (lf 125907840311429) (lf 59930162520101) (lf 3260715)) (node (lf 8412526040113556504708) (lf 6376005711) (lf 68727060930637) (lf 3391835))) (node (node (node (lf 13221601413) (lf 10940022812) (lf 13221601413) (lf 13221601413)) (lf 97318524493969) (lf 122610110881991) (lf 16712114405)) (node (node (lf 10403094675) (lf 131953475846196) (lf 10403094675) (lf 10403094675)) (lf 103916399665309) (lf 139103053652125) (lf 17114734817)) (node (node (lf 8117414157133615890572) (lf 16107044971) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 127007486173319) (lf 61029942616135) (lf 3408183)) (node (lf 11342749833) (lf 16040714383) (lf 8855504637150434525356) (lf 3539297))) (node (node (node (lf 11208417415) (lf 1376291) (lf 11208417415) (lf 11208417415)) (lf 12550824083) (lf 136354476007638) (lf 2040053)) (node (node (lf 3556941829) (lf 16107044931) (lf 3556941829) (lf 3556941829)) (lf 8523341883) (lf 123710025162959) (lf 3293443)) (node (lf 15100813469) (lf 745549) (lf 9076843046387410583718) (lf 3227973)) (node (lf 1925307) (lf 132506252353743) (lf 132507192058031) (lf 3342701))) (node (node (node (lf 1155085) (lf 1925283) (lf 1155085) (lf 1155085)) (lf 170428463464486) (lf 53332555816989) (lf 9372081034554964132026)) (node (node (lf 954862087049461892) (lf 138552693194836) (lf 954862087049461892) (lf 954862087049461892)) (lf 1614019) (lf 193520556818512) (lf 3424537)) (node (lf 10773132750418740527108) (lf 6241755205) (lf 136904835899561) (lf 3342667)) (node (lf 15906218149) (lf 14698586323) (lf 13577312605488510795824) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 11275468816) (lf 1089541) (lf 1089541)) (lf 16040452263) (lf 8117540287063797563540) (lf 2056439)) (node (node (lf 44533509398537) (lf 2031784) (lf 44533509398537) (lf 44533509398537)) (lf 8389107771) (lf 123709890977949) (lf 1720444884831944766)) (node (node (lf 10478164998020038557708) (lf 15301697636) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 1026937276495052932) (lf 13134568226422340206628) (lf 3457327)) (node (lf 6912532487) (lf 5302181903) (lf 68726792233005) (lf 3342685))) (node (node (node (lf 7231862348606289805445) (lf 13087506460) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132503030833321) (lf 122609976533143) (lf 16980549845)) (node (node (lf 12013723795) (lf 14227767363) (lf 12013723795) (lf 12013723795)) (lf 139100905971885) (lf 53332690034775) (lf 16712081633)) (node (node (lf 10805764239) (lf 16912449643) (lf 10805764239) (lf 10805764239)) (lf 5436399685) (lf 13208364209916567371846) (lf 3522871)) (node (lf 385069) (lf 7583965263) (lf 69826572574823) (lf 3424613))) (node (node (node (lf 1122313) (lf 1597475) (lf 1122313) (lf 1122313)) (lf 29140480991253) (lf 6376087635) (lf 8523849851)) (node (node (lf 46732801187861) (lf 16912449603) (lf 46732801187861) (lf 46732801187861)) (lf 139650796044462) (lf 17114603743) (lf 3416479)) (node (lf 1335331) (lf 1794253) (lf 62129454243941) (lf 3342663)) (node (lf 4094042157) (lf 123709085556881) (lf 131407143362735) (lf 3309935))) (node (node (node (lf 112709673787525) (lf 2031779) (lf 112709673787525) (lf 112709673787525)) (lf 170428463464486) (lf 53332555767885) (lf 1711436586065690716)) (node (node (lf 18790645768) (lf 126458199326806) (lf 18790645768) (lf 18790645768)) (lf 1613893) (lf 15101321425) (lf 3293467)) (node (lf 99517413531813) (lf 14027432133) (lf 893035) (lf 3375445)) (node (lf 1433647) (lf 14698569875) (lf 16175194321) (lf 3309947))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473789) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3154436111) (lf 1531274456545771540) (lf 1007699)) (node (node (lf 112711552966797) (lf 12080971828) (lf 112711552966797) (lf 112711552966797)) (lf 4228358203) (lf 68725987057693) (lf 16980599021)) (node (node (lf 1270046982634954770) (lf 138552827412566) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 5704818693) (lf 8302034753247350751392) (lf 3309861)) (node (lf 125905424130181) (lf 13758931085) (lf 1958123) (lf 3539285))) (node (node (node (lf 4630814725) (lf 123154966773776) (lf 4630814725) (lf 4630814725)) (lf 1450033) (lf 1761367) (lf 2056403)) (node (node (lf 7674638247921714299016) (lf 116560312827956) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094009373) (lf 139103322218709) (lf 17114718431)) (node (node (lf 121508719763613) (lf 139653278580836) (lf 121508719763613) (lf 121508719763613)) (lf 5839052807) (lf 9003074085041039229124) (lf 3375413)) (node (lf 783718705347707014) (lf 14966989007) (lf 132507057823949) (lf 3342687))) (node (node (node (lf 4765048839) (lf 126454307012636) (lf 4765048839) (lf 4765048839)) (lf 434227) (lf 9076798002144061472918) (lf 17114800375)) (node (node (lf 1946329107) (lf 15033983072) (lf 1946329107) (lf 1946329107)) (lf 1135011022429847708) (lf 69825364451415) (lf 138555110064352)) (node (node (lf 855771900466610318) (lf 138554572243056) (lf 855771900466610318) (lf 855771900466610318)) (lf 7046995977) (lf 131407277777095) (lf 3375425)) (node (lf 1417379) (lf 62128917192781) (lf 69826438291535) (lf 3408231))) (node (node (node (lf 73733) (lf 14362001443) (lf 73733) (lf 73733)) (lf 1387141674136010772) (lf 16846135515) (lf 114248139091603012690067514)) (node (node (lf 117110136283283) (lf 123159530176596) (lf 117110136283283) (lf 117110136283283)) (lf 21475344432) (lf 14967038159) (lf 3547567)) (node (lf 1351843) (lf 1794243) (lf 136904835916005) (lf 3490121)) (node (lf 7315365933) (lf 1728595) (lf 1974385) (lf 3457393)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (lf 91277957943850287122137102) (lf 121510330785989) (lf 679987)) (node (node (lf 113809185431687) (lf 14362673238) (lf 113809185431687) (lf 113809185431687)) (lf 12819325083) (lf 68725718491165) (lf 16980484285)) (node (node (lf 102814874558611) (lf 15033262176) (lf 102814874558611) (lf 102814874558611)) (lf 97926681115943859833552900) (lf 15504023779) (lf 3162411)) (node (lf 6641602578041397330052) (lf 8707854109071898083468) (lf 68727060930661) (lf 3473751))) (node (node (node (lf 11074084997) (lf 138548129792016) (lf 11074084997) (lf 11074084997)) (lf 7583703085) (lf 188022327492678) (lf 1728691)) (node (node (lf 1204243) (lf 126455917625396) (lf 1204243) (lf 1204243)) (lf 68723570810909) (lf 139103053717709) (lf 17114833121)) (node (node (lf 8117414157133615939732) (lf 16644882534) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 98531217821735768159698950) (lf 9003074083391570215076) (lf 3506485)) (node (lf 11879653543) (lf 16040714439) (lf 139104127590573) (lf 3473761))) (node (node (node (lf 10134610055) (lf 16644276252) (lf 10134610055) (lf 10134610055)) (lf 417811) (lf 136904298930391) (lf 17114783959)) (node (node (lf 1946329093) (lf 15436636262) (lf 1946329093) (lf 1946329093)) (lf 516143) (lf 12913288357382577635406) (lf 3227907)) (node (node (lf 999903581619536014) (lf 139654889193596) (lf 999903581619536014) (lf 999903581619536014)) (lf 1477237857080344584) (lf 9076870068535266394310) (lf 3506497)) (node (lf 1532079) (lf 7583965201) (lf 110621361578709332567638062) (lf 3539303))) (node (node (node (lf 92368171745412) (lf 15302156388) (lf 92368171745412) (lf 92368171745412)) (lf 12685058197) (lf 1810525) (lf 17114816731)) (node (node (lf 117110136283269) (lf 15772319828) (lf 117110136283269) (lf 117110136283269)) (lf 581699) (lf 53332690051153) (lf 3277077)) (node (lf 1351717) (lf 6241787981) (lf 136904835915945) (lf 3244363)) (node (lf 15906250925) (lf 6107619411) (lf 62129722499121) (lf 3359091)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (lf 16040468655) (lf 119311307415701) (lf 2007267)) (node (node (lf 11745222791) (lf 1376363) (lf 11745222791) (lf 11745222791)) (lf 1548349) (lf 105181121517887267174711324) (lf 69826438225983)) (node (node (lf 1286173) (lf 138553498501216) (lf 1286173) (lf 1286173)) (lf 125908377182341) (lf 59930430971941) (lf 3309867)) (node (lf 1368103) (lf 7449747535) (lf 68727060930605) (lf 3178845))) (node (node (node (lf 11074183301) (lf 11275567132) (lf 11074183301) (lf 11074183301)) (lf 132503030849705) (lf 122610110881943) (lf 16712114389)) (node (node (lf 12013707411) (lf 16644472884) (lf 12013707411) (lf 12013707411)) (lf 139100906021045) (lf 9298167940976811344076) (lf 16980582641)) (node (node (lf 10805797015) (lf 16108052592) (lf 10805797015) (lf 10805797015)) (lf 127008023044231) (lf 61029942616103) (lf 3424567)) (node (lf 15637815465) (lf 8781650092566125265038) (lf 9298240007368015970476) (lf 3309923))) (node (node (node (lf 13355901063) (lf 1376419) (lf 13355901063) (lf 13355901063)) (lf 837768498751226002) (lf 136354476007636) (lf 2040041)) (node (node (lf 5704425477) (lf 16107724912) (lf 5704425477) (lf 5704425477)) (lf 8523341871) (lf 140202833862871) (lf 3326211)) (node (lf 15100813457) (lf 12175328519692063703106) (lf 9076870068535266164902) (lf 3293509)) (node (lf 1053944579064430754) (lf 123709085573265) (lf 140203907735727) (lf 3211631))) (node (node (node (lf 9887652997286160605188) (lf 16107044899) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 20804255794) (lf 68725718605909) (lf 2072701)) (node (node (lf 14429642899) (lf 139652204838996) (lf 14429642899) (lf 14429642899)) (lf 1630403) (lf 193520556802128) (lf 3473689)) (node (lf 10773348927599370608674) (lf 7315497029) (lf 136905372803241) (lf 3457357)) (node (lf 15906349229) (lf 14295916691) (lf 13577312605488242360368) (lf 3449251)))) (node (node (node (node (lf 1409359877) (lf 98965710602256) (lf 1409359877) (lf 1409359877)) (lf 12819226767) (lf 9003002018649834406036) (lf 2023651)) (node (node (lf 10035389090457605750792) (lf 16912810108) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 68723570860085) (lf 139103053766869) (lf 1720444884026638398)) (node (node (lf 88521223397525) (lf 15772450916) (lf 88521223397525) (lf 88521223397525)) (lf 1630279) (lf 13134550210374361710628) (lf 3178801)) (node (lf 10847144907794593103878) (lf 7449862223) (lf 110016382146554406048989228) (lf 3211615))) (node (node (node (lf 1105927) (lf 116558702215196) (lf 1105927) (lf 1105927)) (lf 132503030833297) (lf 9076798002144061571270) (lf 16980549813)) (node (node (lf 12013756563) (lf 14228676692) (lf 12013756563) (lf 12013756563)) (lf 139100905971869) (lf 69825498701915) (lf 139654890193136)) (node (node (lf 12819112087) (lf 16913358972) (lf 12819112087) (lf 12819112087)) (lf 4765294601) (lf 13208364209916567371814) (lf 3359035)) (node (lf 483375) (lf 62128917192783) (lf 62129856897103) (lf 3457381))) (node (node (node (lf 1140924423) (lf 1335363) (lf 1140924423) (lf 1140924423)) (lf 33538661720085) (lf 6376087579) (lf 8389615707)) (node (node (lf 46732801122309) (lf 16913031292) (lf 46732801122309) (lf 46732801122309)) (lf 4228358193) (lf 140202699612375) (lf 3449251)) (node (lf 303139) (lf 1925325) (lf 7047274597) (lf 3375433)) (node (lf 3288702989) (lf 132505178579089) (lf 140203773255855) (lf 3342703))) (node (node (node (lf 95118293082253) (lf 16912449571) (lf 95118293082253) (lf 95118293082253)) (lf 16711590057) (lf 68725987057749) (lf 1711436586065690684)) (node (node (lf 2293780) (lf 14362173526) (lf 2293780) (lf 2293780)) (lf 5704884293) (lf 15101321377) (lf 3391773)) (node (lf 95119098552453) (lf 15906513101) (lf 909419) (lf 3391829)) (node (lf 3288719399) (lf 8043744303020015894674) (lf 16175177937) (lf 3375485))))) (node (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (lf 7449468967) (lf 1531270608053633044) (lf 1007667)) (node (node (lf 918828891648401540) (lf 1376323) (lf 918828891648401540) (lf 918828891648401540)) (lf 4094124083) (lf 68725718556749) (lf 16980599005)) (node (node (lf 10537361555) (lf 139652339056726) (lf 10537361555) (lf 10537361555)) (lf 6778560517) (lf 1859683) (lf 3211559)) (node (lf 99517413499013) (lf 15906611405) (lf 1925347) (lf 3359063))) (node (node (node (lf 78582687194285503361908741) (lf 126453501706256) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3288719377) (lf 52232641470535) (lf 2056371)) (node (node (lf 7674638256168252850316) (lf 117659824472116) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8389107757) (lf 123709890928797) (lf 9408965512754617893054)) (node (node (lf 121508719730829) (lf 15435915366) (lf 121508719730829) (lf 121508719730829)) (lf 6912794631) (lf 9003074085041039229092) (lf 3391797)) (node (lf 1035920284480454790) (lf 16040730831) (lf 132507057823917) (lf 3375457))) (node (node (node (lf 10134560903) (lf 10469859356) (lf 10134560903) (lf 10134560903)) (lf 3959857203) (lf 9076798001593970114710) (lf 16712130791)) (node (node (lf 3556941843) (lf 15301640259) (lf 3556941843) (lf 3556941843)) (lf 1564735) (lf 69825364418639) (lf 3162371)) (node (node (lf 999887088542466190) (lf 139654083887216) (lf 999887088542466190) (lf 999887088542466190)) (lf 7047094281) (lf 128108608413863) (lf 3408193)) (node (lf 1532077) (lf 53331750395921) (lf 69826438291503) (lf 3424615))) (node (node (node (lf 139273) (lf 14362632278) (lf 139273) (lf 139273)) (lf 12148170917) (lf 16846151899) (lf 17114833147)) (node (node (lf 99516339626117) (lf 125358553464916) (lf 99516339626117) (lf 99516339626117)) (lf 21475328048) (lf 17114587351) (lf 3383707)) (node (lf 1368227) (lf 1053962173398220994) (lf 128108608659625) (lf 3539273)) (node (lf 7315234829) (lf 5839167571) (lf 62129856946225) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (lf 11879702695) (lf 117112149942421) (lf 1666398938913718322)) (node (node (lf 11745239183) (lf 15033761888) (lf 11745239183) (lf 11745239183)) (lf 12550824091) (lf 105180088500219139439820828) (lf 9335178535360133824700)) (node (node (lf 120407060603027) (lf 15772418144) (lf 120407060603027) (lf 120407060603027)) (lf 125908377247941) (lf 8634112179769926238370) (lf 3195179)) (node (lf 8412526040113757855906) (lf 1695823) (lf 62129722662989) (lf 3490135))) (node (node (node (lf 13221568645) (lf 139647641436176) (lf 13221568645) (lf 13221568645)) (lf 7583703057) (lf 188022797295686) (lf 9224480056518695862450)) (node (node (lf 1812111379) (lf 12080472116) (lf 1812111379) (lf 1812111379)) (lf 68723570745373) (lf 121510330736797) (lf 17114800369)) (node (node (lf 8117414157133615939724) (lf 138553901154406) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 127008023109831) (lf 9003074085041038983332) (lf 3522869)) (node (lf 11342766217) (lf 13893165199) (lf 130307497500845) (lf 3490145))) (node (node (node (lf 11208351879) (lf 138548935098396) (lf 11208351879) (lf 11208351879)) (lf 12550840499) (lf 136904298930389) (lf 16577781975)) (node (node (lf 3557007381) (lf 1925187) (lf 3557007381) (lf 3557007381)) (lf 1040447) (lf 123710025195735) (lf 3252619)) (node (lf 999903581216882830) (lf 1477237857751449608) (lf 9076870068535266394278) (lf 3522881)) (node (lf 1925295) (lf 62128917192721) (lf 140203907735783) (lf 3178861))) (node (node (node (lf 92368641532038) (lf 15436374118) (lf 92368641532038) (lf 92368641532038)) (lf 12148056213) (lf 53332555817045) (lf 17114816699)) (node (node (lf 810733704834072708) (lf 131955623329876) (lf 810733704834072708) (lf 810733704834072708)) (lf 680003) (lf 1585320401457348688) (lf 3375385)) (node (lf 55528894341157) (lf 7315529805) (lf 136905372803301) (lf 3260747)) (node (lf 12684992677) (lf 5839151123) (lf 13577312605488510992464) (lf 3391859)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (lf 12819226791) (lf 121510330671253) (lf 2007251)) (node (node (lf 927837190414786694) (lf 1925288) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094124085) (lf 105181121531399715324264476) (lf 1720444884832075870)) (node (node (lf 51129237020685) (lf 139653010145376) (lf 51129237020685) (lf 51129237020685)) (lf 954875284410613892) (lf 59930162274341) (lf 3326251)) (node (lf 3154436103) (lf 6375989319) (lf 68726792429645) (lf 3277149))) (node (node (node (lf 13221666949) (lf 98966515908636) (lf 13221666949) (lf 13221666949)) (lf 132503030849681) (lf 135804250415303) (lf 16712114357)) (node (node (lf 14161191059) (lf 138550545711156) (lf 14161191059) (lf 14161191059)) (lf 139100906021021) (lf 9298167940976811278492) (lf 16980582625)) (node (node (lf 10805797007) (lf 2031723) (lf 10805797007) (lf 10805797007)) (lf 963883583311200390) (lf 57731273252903) (lf 3473719)) (node (lf 15637749897) (lf 1712209) (lf 9298226494919463764140) (lf 3375461))) (node (node (node (lf 13356032135) (lf 12080021539) (lf 13356032135) (lf 13356032135)) (lf 1482805) (lf 1794139) (lf 2040025)) (node (node (lf 5704687637) (lf 2031683) (lf 5704687637) (lf 5704687637)) (lf 17114325179) (lf 15101321431) (lf 3350935)) (node (lf 123705863938193) (lf 1695949) (lf 9076870067985174806694) (lf 3342661)) (node (lf 1417261) (lf 132505178595473) (lf 140203773452495) (lf 3244399))) (node (node (node (lf 86321394720901) (lf 16107462768) (lf 86321394720901) (lf 86321394720901)) (lf 20804157478) (lf 51133398294557) (lf 68727732019293)) (node (node (lf 14429642887) (lf 123159664394326) (lf 14429642887) (lf 14429642887)) (lf 1728707) (lf 15101321437) (lf 3490073)) (node (lf 10773348923200854310916) (lf 7315628109) (lf 1117024664621465828) (lf 3359055)) (node (lf 15906218125) (lf 14698602707) (lf 13577312604388730732592) (lf 3187075)))) (node (node (node (node (lf 4630585349) (lf 13087408144) (lf 4630585349) (lf 4630585349)) (lf 16040583343) (lf 9002984002601856041108) (lf 2023635)) (node (node (lf 114910844559503) (lf 17047027838) (lf 114910844559503) (lf 114910844559503)) (lf 4094074925) (lf 121510733455517) (lf 17114816751)) (node (node (lf 86322065875085) (lf 131956697071716) (lf 86322065875085) (lf 86322065875085)) (lf 5839118407) (lf 13134568226422339960868) (lf 3211569)) (node (lf 127005338443943) (lf 7449731087) (lf 110016824881924623630434348) (lf 3277151))) (node (node (node (lf 2617319431) (lf 117658213859356) (lf 2617319431) (lf 2617319431)) (lf 132503030800529) (lf 8191327264458147414166) (lf 16443547861)) (node (node (lf 14161240211) (lf 14362001475) (lf 14161240211) (lf 14161240211)) (lf 139100905906333) (lf 53332690001999) (lf 139654890193120)) (node (node (lf 10403111055) (lf 17046683755) (lf 10403111055) (lf 10403111055)) (lf 5436399625) (lf 13208337187768711561254) (lf 3277117)) (node (lf 876591) (lf 53331750412305) (lf 62129856897071) (lf 3506533))) (node (node (node (lf 1140924423) (lf 1597603) (lf 1140924423) (lf 1140924423)) (lf 1387141674136125476) (lf 104576584825608357357961242) (lf 8389615675)) (node (node (lf 83418980840616371454885892) (lf 17046683715) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 175926021685296) (lf 14967070935) (lf 3457285)) (node (lf 319523) (lf 1695939) (lf 7584161895) (lf 3408201)) (node (lf 7315267629) (lf 132506252353681) (lf 8855513644349823500462) (lf 3375473))) (node (node (node (lf 112710479126669) (lf 16912769148) (lf 112710479126669) (lf 112710479126669)) (lf 1474728) (lf 53332555767837) (lf 1711436586065559612)) (node (node (lf 18790645768) (lf 15772336214) (lf 18790645768) (lf 18790645768)) (lf 6778626117) (lf 15101305041) (lf 3522845)) (node (lf 125905692598437) (lf 14027432077) (lf 876643) (lf 3424597)) (node (lf 4228259887) (lf 1744981) (lf 16174948529) (lf 3391869))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10a2332c5810cc9 0x12fc214494f8646 0x1fd43d549518652 0x196c34d49538de6) (w 0x255e1f3842a92ab 0x256633d86050805 0xed24adc6050d35 0x85426c814d00aa)) (q (w 0x20043dc43b58422 0x10ba4afc7e112bb 0x258637786e70f0e 0x35c13049638202) (w 0x10f24b3c24512cb 0x1e1a4b4c64d09c6 0x25b63ae896b901a 0x1bbc4b7c80d0e61))) (q (q (w 0x91407e827512e3 0x1ffa4bac0d712e7 0x25e63d489779002 0x25f6278897b8cf6) (w 0x25fe1c283810261 0x14a629486150a5d 0x1b1c364870102ed 0x16ec34c452f800a)) (q (w 0x22404680a49303 0x25ac377498386ce 0x19c080842b130b 0x26263038274930f) (w 0x204439c898b8d36 0x1e2c3c786dd0dc6 0x13642688366931b 0x2646306842a931f)))) (q (q (q (w 0x107401b80e30031 0x185c20d49938832 0x91413a441b8846 0x185e1f384048847) (w 0x202a4cac64d0881 0x26663fe8997901a 0x10fe21f861f0889 0x982222c9770fc1)) (q (w 0x1834150899b819e 0x267e35488b8933b 0x268631b863d1291 0x1bf24d1c5090a75) (w 0x20343bd46fd9002 0x1fb430749a58f0e 0x20043a347ed8dce 0x26a63fc876a934f))) (q (q (w 0x202c4d5c80d0f4d 0x101a4d7c4f3135b 0x1fd439449b1934a 0x26d63fc870e9367) (w 0x26524dbc7a709e5 0x229445c83f109ce 0x1ebc27949b9914e 0x1e324ddc74d0dc6)) (q (w 0x14724dec7c90fce 0x20043be49bf8c12 0x98a4e1c7a91383 0x1e1a4e2c6db0e4e) (w 0x1ea427a49ab9356 0x27263be86db138f 0x1eba4e5c6e70e49 0x273e3a689cd8f62))))) (q (q (q (q (w 0xb7c4e8c9a70e4d 0x274e3fa877e85bf 0x1e0c371872d04c5 0x275e302869693ab) (w 0x20043d449d98852 0x277632d869893b7 0x277e371874d05c9 0x1eba4f0c74705cd)) (q (w 0x1a6a4efc4f513be 0x279632d89e3859e 0x1d124f3c1a100b1 0x1d1417249e9901a) (w 0x27b640586e713d7 0x9ca4f7c96f0e89 0x98a102c209040a 0x20343ef4209848a))) (q (q (w 0x22da4f9c7c313e3 0xb924fac6370c62 0x1e8c3b849f793de 0x27e60e083550e2a) (w 0x27624fdc0e50031 0x1c5a1cdc39b073e 0x10721cfc1c10dae 0x256c214471787e2)) (q (w 0x27f6305851c93b3 0x10724ffc5bb0d39 0xd9a500c4b10c76 0x1c9a501c49f095e) (w 0x236400c4a059002 0x1ec439648d990f6 0x27564ea8406940f 0x1f9c3c04a09848a)))) (q (q (q (w 0x41c00c4a0b8f7a 0x27a64f4880a941b 0x102a507c9ed0d39 0x1ec43c149c99392) (w 0x1f0e40687c29423 0x11aa509c6610d35 0x12841b34a158cd2 0x28663068406942f)) (q (w 0x202a38ac7150381 0xe041b349f193e2 0x43c2354a1b88c2 0x27b44c0410f87f6) (w 0x28764ad842a93db 0x9da4f7c9ef05c5 0x200a50fc6e70e62 0x288613089b39366))) (q (q (w 0x33c24282ad0cfe 0x280e50189929447 0x19fa512c7f51005 0x3b44fd4a279366) (w 0x28a6242867e93f7 0x282515c9d104c1 0x119425b4a2d80ee 0x107c20e8a030622)) (q (w 0x107c50d841c945f 0x119c35086729437 0x1ff2350c1cf039a 0x19fc1398a3192de) (w 0x9e2519c65b059e 0x1d1451ac6e70e62 0x28e61678a3785ca 0xb8a51dc2cf04e5)))))) (q (q (q (q (q (w 0x27bc1394a3d8e8a 0x269c3ff4a3f859e 0x1072520c2e3134f 0x18ba521c62f0d0e) (w 0x18341304a458ce2 0xd544d487d4948f 0x292e1688a498b96 0xbd419b83f11405)) (q (w 0x2762526c05702ce 0x1b7437188110f1e 0x130413987350e72 0x11b420c49d9859e) (w 0x1e2e3fa878a949f 0x278c528c4291022 0x13044ec86070c1a 0x294e3fa876093b3))) (q (q (w 0x295e1a78a558f56 0x204439ac7f50e69 0x296e34d827314b3 0x1c4452ec7f30d99) (w 0x7cc2da4a5f800a 0x4c2530c5250a56 0xaec0ea410d821a 0x29743b64a63856a)) (q (w 0x19fa52ec355000a 0x299e27a8a6592f2 0x97a534c31514c1 0x180c28d4a6b848a) (w 0x1df4400875e94db 0x42c250846a94df 0x29ce16782e494e3 0x18ba53ac5ab0a4d)))) (q (q (q (w 0x75453bc2530cd6 0x149c189817f0032 0x9ca53cc5ab0a4a 0x9141394a7b8c16) (w 0xadc15f81d494fb 0x285e2598a1694ff 0x642d880370719 0x424059836703aa)) (q (w 0x29fc099812f0216 0x19a40874a81942e 0x1fc03b83670032 0x544087ca171502) (w 0x6401a81f89503 0x4bc33580b303aa 0xdfc04f868f0266 0x29fc08783e106fa))) (q (q (w 0x285c0b38219012e 0x27e4d6869a812f 0x5340a3828d05b5 0xa3636b86d4821f) (w 0x1b0412a866d0c5d 0xc5c00485b5038e 0x9f41b38a6107ee 0x1b56304851885b7)) (q (w 0x1b6c3be87b90806 0x1ee64b587fc8daf 0x1ce4541c7b10f1d 0x2a1e133827e950b) (w 0x13c2544c0b901f1 0x1e1c3738a8b8f4e 0x412547c429151b 0xb3c53e40af815e))))) (q (q (q (q (w 0x2a4632d867e820b 0x13ca4edc9db0e4d 0x25e427a4a938792 0x2a5e4e782e2952b) (w 0x98254cc2f5066d 0x290433f49db93b6 0x27464e882e29537 0x9141518a9d84c2)) (q (w 0xf2427a4a9f81ae 0x22aa551c7a91543 0x162c2c685250546 0x13c2552c67b0cfe) (w 0x1cc453e4a6594ca 0x2a9e17187450dce 0x5440544aa98546 0x2ab613e888a9557))) (q (q (w 0x2abe10781ad0349 0x19f2558c66f03a9 0xa8c1738ab3934e 0x9141518a3e956b) (w 0x2ae65428276956f 0x130455dc245085e 0x2afe3728766957b 0x1d92560c5950cf9)) (q (w 0x179c33e4ac38f62 0x9f455b88a4958b 0x1b9437c4ac7832a 0x2b2e181840a9593) (w 0x20da566c3030805 0x274c4014acf81a2 0xbec33d840b15a3 0x2b4e293852b0b16)))) (q (q (q (w 0x2b5633f86050809 0x1b7437188030f06 0x259c56bc7290e5a 0x1b3c366800495b3) (w 0x1b743bf84048d9b 0x19fc13088030c1a 0x18cc29246cf95ae 0x2b76084814895b7)) (q (w 0x291256fc2950cfd 0xc0c4554ae187ee 0x35c15186ce95c7 0x2b962c586008d9f) (w 0x2b9e27a867b076e 0x1b6c36e87a91006 0x1dfe23e877d0efe 0x1b9c574c6ef01f9))) (q (q (w 0x1ff45734aeb8e62 0x9e2573c47d0f4e 0x2b9c3738731059e 0x6540b381a5041e) (w 0x196c2a5854700ae 0x13ac34886750d82 0xbec2958ae295db 0x1cc4139860d0806)) (q (w 0x1dfc57382cf0dce 0x2bb413e81ab035a 0x151c0ca86530d9e 0x11f432d85490a96) (w 0x13ac34886750d82 0x2b9e1ba867a8eff 0x1cea576c0c30815 0x2bc61398aef8dca))))))) (q (q (q (q (q (q (w 0x2bce27a8a550695 0x82257ac19f03a9 0x183413b420981ae 0x1cbe372872e95ef) (w 0x19ea52fca5f0381 0x7340d24af98b16 0x9441ad862f0ce6 0xe400c831707f2)) (q (w 0x59c17a8adb0a4e 0x13d257dc63300ae 0x19c5794afd94aa 0x29444c881b0792) (w 0x1abc0ea8219041e 0xe143178afb0cde 0xfe4128835d06f6 0x62400c831700da))) (q (q (w 0x149c17d80390306 0x59c18e82f515b6 0x2262579c63300ae 0x1abc27a8afb8792) (w 0x1ffc36d87a9113e 0x94431786590cf6 0xbd40c5801907f2 0x162c319805702ce)) (q (w 0x16d4357889e95ff 0x14ac1c181a50386 0x2bcc2c1827d15fe 0x18cc33a805702ce) (w 0x2b5e56b826095e7 0x1b3c15180d70c0e 0x2bfe23e88850d9f 0x2a92580c47d0d9d)))) (q (q (q (w 0x272420282fb0c0a 0x1ea436d87ff0efa 0x432552c47d09ea 0x1a0c0ea8019052a) (w 0x7cc0c283870716 0x2b6c2958a610b16 0x100a086c6330cea 0x20dc08682fb15ee)) (q (w 0x1ffc55280c301a2 0x1b9c36d87310efa 0xf2427a87a70f52 0x22c445c86af1166) (w 0x15c0b382f51602 0x65457f863308fa 0x1dfc5798aff033e 0xffc2a485470c8e))) (q (q (w 0xf241a4410d88fa 0x2bce1e488b2954b 0x1012388c7110381 0x2c0e33d8aff95a2) (w 0xd52582c6030a31 0xacc0ea476d8eda 0x269c3414b078572 0x2c2e302867e9613)) (q (w 0x1b6c3be87ff0806 0x1f963f387e4961b 0x13d42fb8b0f8f5a 0x2c4e52a83489623) (w 0x2c5e2b08b1589ea 0x224458cc3c90606 0x11f435788991637 0x2c7618e827d113e))))) (q (q (q (q (w 0x1abc45983c9162d 0x2c7445c88ab15c6 0x11f40868b010efe 0x15841a4410d863a) (w 0x1aa4492477f8606 0x1abc4a24b179246 0x1ad44a34b1d8d52 0x227a58ecb1d129a)) (q (w 0x2c8645c8b1f84fa 0x19b4270810b08d5 0x2c9613e889c9647 0x1bd407e80d7116e) (w 0x40a593c7630dc2 0x2c9c3bf4b2980b6 0x2c9e18e8b1d0792 0x35c595c27d1171))) (q (q (w 0x1aa444f80fd165b 0x1d8c37086f5164e 0x2c7418e83c90efe 0xe0c16d46e1962e) (w 0x59c0d585270a56 0x1abc44e82db8c66 0x191c17a893d129a 0xcbc2a4854709d6)) (q (w 0x7541fc8a76962f 0x29de0c2817f0032 0x4c4428847f1391 0xdc019862f051e) (w 0x7541b3831707ee 0x16b42d582fb165a 0x14ac346868b0d0a 0x227c0cf8a770a4e)))) (q (q (q (w 0x2c7435489410792 0x15c0b3864705ea 0x18cc19785490a8e 0x1a361ff86e1162e) (w 0x1bc2370c3c91391 0x2a1a53bc7271002 0x25743af4a878356 0x63a593c51f162f)) (q (w 0x98a0c7c26b03de 0x5440554b2d9432 0xe1403680a4965f 0x20d2598c03906f6) (w 0x2c64050847f02a2 0x644448802d0062 0x8bc40d8b3115b6 0x86410788991472))) (q (q (w 0x19a41b381a50386 0x191c17a862f0b12 0x15242a3805702ce 0x18c4086868d065e) (w 0x65435a81ab150e 0xc7458d4b31863a 0x63c347889908da 0xfe400c803915b6)) (q (w 0x59c17a8b310c4a 0x18c42a4854700ae 0x1dfa0c7c6b50356 0xf241818561164e) (w 0x1b943f54b279122 0x2262372c74f0bee 0xfdc1b385ab164e 0x160c2c586850c5e)))))) (q (q (q (q (q (w 0xbd40d58a87031e 0xcbc2a48647063a 0x63e35a816d0c62 0x98a016c02d00d9) (w 0xb3c4ba406d81ae 0x2c9e086868d150f 0x2c9c598c6b51165 0x27dc51d4b2784fa)) (q (w 0x25c0874b33859e 0x1d8e3f38762812f 0x54404b4b358dea 0x2b3e06b8ace812f) (w 0x75205ec0bd04a9 0x16b4235862f051e 0x149c1b3868b0d0a 0x1d843bf4a7994f2))) (q (q (w 0x9143a488ab0dba 0x2cde1678b3305ca 0x1dfa59ccb350205 0x22ac39d83c9157e) (w 0x1cee167897504f2 0x1cec293858314f1 0x3c239dc31d05ea 0xffc275803b012e)) (q (w 0x59c00c85e50d22 0x25e45882f500ae 0x54458c847f106d 0xdec18980ab1156) (w 0x6418e807b012e 0x1ee17a805702ce 0x20741178a75166d 0x22c41b383c900f6)))) (q (q (q (w 0xbd40ca831d150e 0x1cec1fc83f70872 0x151c02b819502ce 0x1ee0cf832f0a92) (w 0x22aa04bc4b909e5 0x1cc43b0877f020a 0x1e9c3d586e70dba 0x278a04bc3c9012e)) (q (w 0x1cc44058a3b0c0e 0x1e9c36ec6e701e3 0xc7404b473b89e6 0x137c1b34097832a) (w 0x25c2938a750b06 0x6b40d7827d00f6 0x18c4197854905ea 0x2c9c3238547031e))) (q (q (w 0x2cca03dc10d0d1a 0x206c138822f0486 0x5340a78151023a 0x54403b8132812f) (w 0x6411780e71036 0xaf404b80f51472 0x18c417a8a87110a 0x102a04bc2f5142e)) (q (w 0x1ea417d86db0efa 0x34458d84f50a56 0x1df61e4883508fe 0xa4a50bc74905c9) (w 0x12e404b42938212 0x69410c82170e76 0x59c18e877d112e 0x15242a38057032a))))) (q (q (q (q (w 0x1a341e48631065e 0x25e03d818f021a 0x13d20c7c0671035 0x28e6081877d92a6) (w 0x226253cc5ad0a4d 0x25c40814abf8d6a 0x2c9e303869a9637 0x1ee03d8097157d)) (q (w 0x100a04bc9c10de1 0x1b1c0024abf88f6 0x25d445b46c78d92 0x1ec34682cf164a) (w 0x25ac392407b821a 0x3f44c2842c821b 0xc7459bc3e70d1b 0x2c9445b8b3b81ae))) (q (q (w 0x10b2592c07b120a 0x2cfe1228b3d9572 0x7944fc4b4187ce 0xb3433d867f0af6) (w 0xdac0b086070496 0x9e417584bf0976 0x100c27884f504ee 0x1dec3d387fd0e72)) (q (w 0x1e1c3c786e70dc6 0x2d0e1f3847d085a 0x2d0a558c5891561 0x3f25a1c195063a) (w 0x2d1e2028b45812e 0x2d260ae816100d9 0x2d0c580827d114d 0x2d0c446807b164a)))) (q (q (q (w 0x10b2592c07b164a 0x1dec5a1c6e70f0e 0x2a240964b4b880a 0x2d3608583669513) (w 0x1d24379c7f50de5 0xb945a8c0fd169f 0x2cec543890696a7 0x276445c4b3b8d52)) (q (w 0x2d560ca831d114e 0x4025abc0c301f9 0xc744ec4b5980b6 0x2d540ca827d113e) (w 0x1ec59286a91676 0x102c1a184f496b7 0x9f44464b5d8206 0x1aa459d8b5516b6))) (q (q (w 0x2aba03dc07b164a 0x1e9c5494aaf82ce 0x2cee0328102964b 0x59c0d24b5581a6) (w 0xf825afc05716b7 0x1e5424a8a8106d2 0x13d436484b9097a 0xf243d3870d0e76)) (q (w 0x1b9c41e81c11042 0xa8414b822f0452 0x2ccc1978731053e 0x67c4718273147e) (w 0x9fc4ec82cf048a 0x59c275831d05ea 0x218433a8057032a 0x1aa447a88ed11d6)))))))) (q (q (q (q (q (q (q (w 0x1ec45286b511de 0x2a2364c07b155a 0x208c377815116b2 0x89411786e7107e) (w 0x28fc59987310542 0xe8c167824514fa 0xcdc4538901075e 0x130402b819505ea)) (q (w 0x2d66236841c9503 0x3f427a8b618186 0xd9a5b1c6ef0f4e 0x12745b2c25503a6) (w 0x290c20e83810176 0x2d943174a43883e 0x106434384ad093a 0x290c0588019006e))) (q (q (w 0xcbc22583f10882 0x15c0b3864705ea 0x2a04521c6310a92 0x402540c4b90d6a) (w 0x5440994985930a 0x17a42794b6580fa 0x2d9e1e4873a8bd3 0xa845794b699096)) (q (w 0x1cec373874505c6 0x2a045b482cf01e2 0x2402078c1950d6a 0x264c1f88af396ce) (w 0x59c17a80f10962 0x2a0435a8057032a 0x65418e89d90c62 0xf2448040f18d92)))) (q (q (q (w 0xc744ec8af296d3 0x65454080f10896 0x13ca078c6c90d6a 0xa8412283c913b6) (w 0x293442889db819e 0x2aec483832f0896 0x2a064a08195063a 0x54453f8a89021d)) (q (w 0xebc44f882f033e 0x2144258833700ce 0x3f4080899d0186 0x1cc437386ef0e4a) (w 0x290c4838b3f04ee 0xbd41228a810972 0x15c0ca8167063a 0x22e458e86c90c62))) (q (q (w 0x19d407886a91282 0x290e3548b1e81e3 0x10741c0849d06cd 0xcdc22583f1083e) (w 0x1cea540c63105ea 0xf24197888d0982 0x65444b88991502 0xbd40b3805713f6)) (q (w 0x1b240788a4304fa 0x2aac40d40f18d6a 0x1b9c377810100ce 0x2bdc21646c98f0e) (w 0x1b9c36487310e77 0x9c45b184b7005a 0x189431383c9083a 0x227c35786a71132))))) (q (q (q (q (w 0xd5c1b083a30756 0xbd4446833713b2 0xb631b84eb063a 0x1a9c1218a3f113d) (w 0xaa41b384650c5e 0x107420f88350702 0xcbc1f88a031436 0x15c0ca816705ea)) (q (w 0x1b2644b85490a96 0x107409281230295 0xb1444f86a70c4a 0xcdc01689d90756) (w 0x86410b86c9111a 0x69455781c3039a 0x191c18e889d0cae 0x27ec31b854b032a))) (q (q (w 0x9f417a816700ae 0xc54295402d81e2 0x496306842c8247 0x85e39887870e75) (w 0x8661738b4f0201 0x1b2632d82cf1535 0x1d3437187af1541 0x1ec0168aac8dc7)) (q (w 0x1b6c3ff867a805b 0x27ee31985268f0f 0x162c2c6816d11ce 0x1ff4477867d04be) (w 0x1b9c35782a30e4a 0x2af4302821711ea 0x40a50dc245167e 0xc7450d4a4381a6)))) (q (q (q (w 0x22942a48547032a 0x3c403d88f3005a 0x1abc55b88f49437 0x13ac17a82da9513) (w 0x6544798a8911da 0x1a9c1638aa685b7 0x1e72553c65909ce 0xe7426681c1136a)) (q (w 0x13d42f782c908b2 0x1ea43f082e309e6 0x8a43ff86db0e8e 0x2a9c55a867d045a) (w 0x23ac43088f50546 0x2b1c54488ef11c6 0xb6c473858d0ac2 0x222c54488ef0792))) (q (q (w 0x229450d88e3065e 0x151c0ca864711e6 0x3c403d85490a96 0x280c42742db805a) (w 0x2adc51f893d0542 0x6540b382f5048a 0xfc4225863500ae 0x26d616d80f1065e)) (q (w 0x2a62501cabd1209 0x41c0964a1b80ae 0x26d455b8a029513 0x26d618e819501e2) (w 0x280e033822f0431 0x19fa553c07d014d 0x1c9c3ff82610c0e 0x112c5264aab8db6)))))) (q (q (q (q (q (w 0x107a50dc6351436 0x149c00480e30632 0xfc431781ab04aa 0x59c17a83370896) (w 0x16240d2863500ae 0x73c0e9835d0b06 0x15c0b386471436 0x2da20d2c5490a8e)) (q (w 0x1ea427a8217065e 0x1ff43ff86e70db6 0x264a0e7c31d0cfe 0x19640e7846d0cae) (w 0x2aa416386a70c4a 0x59c32382f50d5e 0x18d42a58057032a 0x73e1d582a305b6))) (q (q (w 0xb9c33e822515c9 0x85c37387450ffa 0x241c3608b3f0c0a 0x6941d1832f039e) (w 0x151c0ca84eb063a 0xb6c01680f10a96 0x2d8a0d2c2a3136a 0xf9410b86e70cae)) (q (w 0x20fc0e7cb3f0792 0x18d40ca831d065e 0xcda1aec84b05b6 0x2d8a36dc2f5084a) (w 0xe1c20c47ff87e2 0xb0c041831103f2 0x19bc558801906ce 0x110435380f50cda)))) (q (q (q (w 0x1cc413c82c709ce 0x67c0d587ff0dce 0xfc41e48aaf04fe 0xd7436d883f0896) (w 0x212442886af1096 0x6540b3864705ea 0xb4078854b00ae 0x6944da82db0c6a)) (q (w 0x69650f87248107 0xa8c04180cf04c2 0x982041c245032a 0xb0e07e86f7140e) (w 0x1b6e150835d819e 0xb6c1978a1b109e 0x1b9e078893d048a 0x2c7437381cf1209))) (q (q (w 0x3c40ca831d0106 0x20e4da82db0c6a 0x4cc09680771419 0x13ca0e7c4150822) (w 0x1cc621786e79356 0x106a3ffcb350201 0x130444f4993862a 0x20c44249ab911a)) (q (w 0xb5c35349b5805a 0x1f455881d5140f 0x121441b81510146 0x207445983c909ea) (w 0x22e402d80670d5e 0x1bbc3d389d90202 0x229c45b8217101a 0x6544da819f0106))))) (q (q (q (q (w 0x152c18e864702ce 0xeac1b1802d01e2 0xd8e19783af0746 0x3f400c80c3145d) (w 0x26e427380f50d4e 0x1d3437c82e3058e 0x1ebc3d987b10ea2 0x1abc45983c909ea)) (q (w 0x59c15486c91172 0xfc4212863509d6 0x22dc24288b10896 0x20c4588a1b106e) (w 0x3c42a582f5066e 0xb6c1b1807b005a 0x13d2016c64700ae 0xf24398407b939e))) (q (q (w 0x3c61e486e68107 0x2a4050837f07c1 0xcde085812c85b7 0xd8e15680db15ad) (w 0x97a373c0b3028d 0x163433d46f993a2 0x26e61f88440936b 0xa46148828f0c5d)) (q (w 0x273e2ca82ab0cf9 0x1ec41e587af09e9 0xd544d4879c93b3 0xb02506c4cd1353) (w 0x19bc503428b8516 0x1ec43a682e68583 0x10b23d7c4f50f5e 0x9ee13d8a07950a)))) (q (q (q (w 0x162c2c685271211 0x85c40687fd0cfa 0x28be47b88a90546 0x113c4838b4111e9) (w 0xebc5a64a4d889a 0xbd44c7814d0292 0xf9459f8906931f 0x129c50d841d065e)) (q (w 0x30c06788f510a2 0xc740ca826112ce 0x1adc4a682a31282 0x694122802d122e) (w 0x101a0d2c245032a 0x200c3c1867d0c0a 0x1ca439687f50f62 0x163406b89670606))) (q (q (w 0x18cc31a892511ea 0xc740ca8a4d034a 0x253415186bb128e 0x69601689170d6e) (w 0x14ac394c3830a4d 0x293625388508f07 0x100a0d2c1a51641 0x2aa6181868315a2)) (q (w 0x35c4208a1b11c9 0x286e016890f019e 0x107a556cb5105cd 0xaa41734aaf87e2) (w 0xd8e2458362956b 0x97c302816d145d 0x22a41518245167e 0x23dc10b880d0e4a))))))) (q (q (q (q (q (q (w 0x151c18e819504fa 0x245435789110a92 0x694358888f0d52 0x9f44474217805a) (w 0xb40d286b10a8f 0x28be37880fc8a93 0xb0a393c7271002 0x22a415182451436)) (q (w 0xcbc35489150a92 0xb40d286b1042e 0x182c28d41a58ca6 0x152621e88a6842f) (w 0x286e21686090a75 0x2a255bc3cd069d 0x16ec34b4abb811e 0x2b1e2458404957b))) (q (q (w 0x154a56bc7f51021 0x2b9632385650a1a 0x752579c07d0265 0x29bc1a84af78bb2) (w 0x289651287ba966b 0x10f25a0c4d30879 0x10125a6c3f7099e 0x1f2a5b1c957134a)) (q (w 0xbec2964b698f62 0x122c57f867e96d7 0x2da43b24aff8cb6 0x2bfe0688afe96d3) (w 0x17825b6cb39069d 0x171c4fc4b6f875a 0x182429f4b718b8a 0x2dd64b6834c96e7)))) (q (q (q (w 0x17c45bbc7f50fc5 0x2d2a5bcc53d0f8e 0x17c25a5c3e70646 0x1f2c29f4b7b92be) (w 0x1e3e3c7860b0f62 0x9ea5bec6030a75 0x1a023c7c42d0f1e 0x1eea5bfc40915a2)) (q (w 0x282c28c47bb8fea 0x202e4e5880a9417 0x1f224e5cad70f8d 0x2b8c20347c98fce) (w 0x163433e4ad787ce 0x2e0e1a1851e9703 0x1d823dec7e70f79 0x2dcc216476196ee))) (q (q (w 0x26e622489b896e7 0x4b25bbc5b90a99 0x16ec4744b858212 0xc8c4804b8791de) (w 0x2e2e02585529713 0x1d963d88765069d 0x2225c6c3cd06a1 0xa340024b8f8716)) (q (w 0x2e46325854e851b 0x19fa5c9c4d5087d 0x7341624b958916 0x2e5e284853c858b) (w 0x17da3a7c7510e9d 0xf7c0554b99879a 0xc8c284853e9737 0x2e7e1f38afe973b))))) (q (q (q (q (w 0x1f1a5d0c9cb0d39 0x129420e47c78fea 0x2e8e286854c8feb 0x149a5b1c3e716c5) (w 0x188c2964ba583da 0x2ea61818922974f 0x9520d3c167034d 0x1624339425582d2)) (q (w 0x178e2c285e28ce7 0xce22efc5850bbd 0xbe4287433985ea 0xff617b83fc8a1f) (w 0xc6218bc2f3062d 0xbcc18d431985e6 0x6a60b381a88637 0x16ca2f0c5850bc1))) (q (q (w 0x160c2da45b38b06 0x16de2c185b68b6b 0x6320c8c1650321 0x5940c9418d82ca) (w 0x2f614780bc8327 0x1682147c58516dd 0x15ec2cf45a18af6 0x16762bd859c8b3f)) (q (w 0xc320cec15f0339 0xbb4196430d85d6 0x5ce0ae8172865b 0x172a2e6c57d0b99) (w 0x15fc28545cb8afa 0x5de0ae81768a17 0x5d20bcc15d02f1 0x18e453a417582ba)))) (q (q (q (w 0x29e631c8a7894eb 0x2e72091c63f0245 0x54c4c74b6f8aba 0xe6e263839a931f) (w 0x2dc2534c63f14d1 0x84c1da4b718afa 0x73e17981ce8427 0x14ba1dac0131305)) (q (w 0x1b4c002452f82ba 0x1b2e36580048da7 0x9a002c6d10009 0x1b6401346d18dbe) (w 0x1b6638681c0804f 0x70236fc70f0381 0x1c640f441c18e26 0x83638d820c83d3))) (q (q (w 0xd52144c73d0511 0x1dac1aa470d8ed2 0x1c4e3b783548e1f 0xd5238cc77106a9) (w 0x1dd41bc43558ee6 0xe863bb83a086f3 0x142a22fc79308bd 0x1fbc307450b8f6a)) (q (w 0x183e3f8860e8e37 0xa22332c7fb0cc9 0x20341d04289901a 0x7a640081e88743) (w 0x1c6a22fc80108bd 0x1f9c375471b9002 0x1b463f386d08dd7 0xde2106c7e70419)))))) (q (q (q (q (q (w 0x1ec437b43798fce 0x1bfe3a886fe8def 0x1c3236cc7f70db1 0x1fe4365470d8fee) (w 0x1b7e3fc86de8d97 0x1c0a387c7f90e1d 0x1fcc38447038fe6 0x1cf63f987528e13)) (q (w 0x123a8c7f30eb1 0x1f640e040058fb2 0x1c4e3ec87128383 0x1bea374c7a30dd1) (w 0x1e8c3aa46fb8f46 0x1d563d187988ea7 0x1b4a3acc7a30f41 0x1e8c38c46d38f46))) (q (q (w 0x1c8e3a187228e33 0x621afc35f0031 0xbcc00c42f785ee 0x1d0e42d801885e7) (w 0x623b4c8d10031 0xbd400c42e985d2 0xbe617c801885eb 0x621acc3590031)) (q (w 0x222400c436586ca 0x1dbe46480188ed7 0x623b8c8bd0031 0x238400c477391ba) (w 0x1dde46a80188eeb 0x623c9c8c10031 0x231400c4799919a 0x1e8e45180188f43)))) (q (q (q (w 0x623d8c81f0031 0x5c1b340199076 0x1ed642f8366802f 0xd9a006c00d06cd) (w 0x21cc3da40138026 0x143e0b5850e86cf 0x1d0a05ec1690179 0x21c43b4415b82b6)) (q (w 0xba642e82e88e87 0x142a17cc16b05f1 0x21543b5416382c6 0x1da6436876e8a17) (w 0x1dca3b5c8630ee1 0x220c3ba476f90fe 0x1dce43b87768ee3 0x1e623bac8670f25))) (q (q (w 0x21ac3d0477790de 0x1e6642c87a28f27 0x623d0c8190f61 0x5440e740199066) (w 0xed600383b4839f 0x213a3d1c58b0a59 0x297a3d8c2a10546 0x2362124c249048e)) (q (w 0x24e40068013002e 0x1f6657782748f6b 0x16345cc47e7902e 0xc8c45647ef845e) (w 0xfbc19286cc8fe3 0x22b23f9c42b085e 0x24923fbc8b30b76 0xaa441b47f98606))))) (q (q (q (q (w 0x26344ab47fb8546 0x84410e80a09003 0x146c301867a843b 0x2972406c95d12ee) (w 0x102a40cc3eb07d2 0xf241a8481f81a2 0x11fc06889c89077 0x25e04b840a90b7)) (q (w 0x98242fcafd06a1 0x219e50289c11432 0xd52439c4bd1425 0xa4a444c3bd078a) (w 0x92c52f4293849e 0x15ec2be85f09147 0x137c1fb8a70917b 0x2b243f548c18cd2))) (q (q (w 0xfe407a80c0918b 0x306070810704a2 0x232638c87d10b41 0x21cc466c9ad09e1) (w 0x9d2468c46f097a 0x11bc20148d5849a 0x238625e84f091bb 0x256c202498388de)) (q (w 0x1ea43d389c1132e 0x13743da4a1389e2 0x297630682749433 0x1cfe15881c10e7d) (w 0x1bb252fc08b05e5 0x11cc4704005800a 0x29c61c2808891c3 0x107257ec4e70879)))) (q (q (q (w 0x18f42588b9981d6 0x2eae3b08350973b 0x1b4a5d6c0ed0839 0x16ec29d4baf818a) (w 0x1dc0554bb18a12 0x2ed630382729767 0x250400680130ee1 0x2ee62c585ee976f)) (q (w 0x22c5ddc07d0141 0x2efe1e284f4977b 0x1bba5e0c39d0bdd 0x265c4c54bc3932e) (w 0x1ecc3d38aef1317 0x2f1e2c68518978b 0xbac17888c711b6 0x2f2e23e84f49793))) (q (q (w 0x15ec2c0867d1275 0x2f3e32d8b80979b 0xc625e8c0c30839 0x4cc21083850066) (w 0x19ea5e9c64301d6 0x17b427a4bd58b02 0x2f6632f867e97af 0x23625edc64d0d4d)) (q (w 0x1a625eec0f501ee 0x100a5efc1ff0402 0x1a725f0c2ef05d6 0x40a5f1c1ff0402) (w 0x1f3c2cf4be58186 0x2f7a5f3c57b0e1a 0x2ed60ff81fd176a 0x146a5f4c1df0b3d))))))))) (q (q (q (q (q (q (q (q (w 0x86c5314beb8afe 0xd525f6c1670b0a 0x7f413c47238e46 0x15ec5ea4bef83fe) (w 0x2fc60ed868297ab 0xa6c5ec4bf38b32 0x1600280de97eb 0x2fde1cb839d0a75)) (q (w 0x25325fcc60b04e9 0x142428c4bfb89ce 0x2ffe1dc876c97fb 0x1e5c06480c50929) (w 0x30063b687130d9a 0x300e2c0857d0d2d 0x1082602c3770a31 0xe5434b4c0787e2))) (q (q (w 0x2faa604c4c309e6 0x76c33e4beb8af6 0xb2c1714c0b8b32 0x303e582867c981b) (w 0x302a608c03905e5 0x1da2605c59914da 0x304e00680170026 0x2fc260ac59d0cf5)) (q (w 0x173c3624bf183be 0x1bdc07e4c178d4e 0xfc407584209833 0x30460b28c109837) (w 0x146260ec4c30d35 0x1a6260fc57b0afe 0xe0425b4c218cc6 0x1f442ce4c23883e)))) (q (q (q (w 0x1f742e54c258e32 0xcb43a8876c8fbb 0x303614d8c0c8ea3 0x5c00680130ee9) (w 0x29541a84c2791fe 0xa545484c2989e6 0x30b631186a69857 0x111a617c2a91099)) (q (w 0x295c27a4c3187e2 0x2b245f28c0694af 0x13cc61487b305f6 0x30a61f4840297cb) (w 0x30ce379874905c5 0x1a3a61acb4f0205 0x25bc4c54c378cd6 0x1bd43b183509317))) (q (q (w 0x30ee08083cb1873 0x146234dc9970d35 0x4ec0524c3d944a 0xe0418c413b8156) (w 0x39461fc41d083e 0x5440514c418012 0xd8404883d7096e 0x29065208a909887)) (q (w 0x2992466c8cd12a9 0x3418c4c458cb6 0x107420f8381188f 0x312e57787cc9893) (w 0xaa454d4c4d84e6 0x2acc1714a9b890a 0x130c25e87189567 0x4044b88278989f))))) (q (q (q (q (w 0x130c25e876c98a3 0x11fc0688a1298a7 0x133622c84cc98ab 0x2eda46ec3e911b9) (w 0x23d25dbc941002e 0x112c20e4c5789ce 0x205c34e4c5987e2 0x31761d183e098b7)) (q (w 0x13c262fc3c709e9 0x254c2794c61890a 0x163436b4c638206 0x3b400c4c6588fa) (w 0x25bc13a4c6781d6 0x39417a4c698e8a 0x31b632e867a98d7 0xa9c2ca8b0905cd))) (q (q (w 0x31be272843c9613 0x13d2638c24f04e1 0x3946334c738f66 0x262e167898a98cf) (w 0x154c2a6821b16b5 0x285e3798a1698eb 0x10f425c8bc509e5 0x143e2c3850e98ef)) (q (w 0x27ae167898b13d5 0x31e627889c30809 0x19ca4f6c65b13d9 0xfe417b4c7b88ca) (w 0x13c44d6869698fb 0x31fe03f8132935b 0x29a640c4711419 0x22c0504c83811e)))) (q (q (q (w 0x321e1288270990b 0x13ca644c3a70bc1 0x322e1dc8349072e 0x1472646c0610201) (w 0xcfc0804c8f82e6 0xbfc2cb85189923 0x325627386a69927 0xd2264bc3830631)) (q (w 0xcb264cc2ed05d6 0x13ca196c34900c2 0xcb41a84c9b97ee 0x165c1848958865b) (w 0x9ca64ec9771382 0x9da64fc2cd0332 0x1c543698ca18336 0xe541c8853a9947))) (q (q (w 0x173264dcc9b194b 0xa405347d58faa 0x8ac1734ca78152 0x32a626e843c8457) (w 0x153a655c1e302e5 0x1a442a68cad834a 0xa8c33e4caf8c8a 0x15141d683389963)) (q (w 0x2c400682f48a8b 0x106420f84a30932 0xf242774cb380aa 0x32de1e584f2996b) (w 0x107a65cc71b101d 0x12e42144cbb8c6a 0x1e343f285ee8853 0xf345d587ee997b)))))) (q (q (q (q (q (w 0x32fe2c68c0e9757 0x2dfe301860916fd 0x18143df8a110811 0x10265bf86810a32) (w 0x2dfe54188150d31 0x2e2a340c5970d01 0x25ac21540498092 0xa8c65f4b8b8f4e)) (q (w 0x3306302842a997f 0xa8c2c68c3d0d05 0x2e2e5c584f09987 0x1c62662c96b12ad) (w 0xeac19c4cc78b7a 0xfe42218cc98882 0xc8429d4ccb8c92 0x2c3c27a4ccd8b7a))) (q (q (w 0x28943414b0f8bea 0x29943028b8a999f 0x2a5654a868299a3 0x1a3a669c07d0155) (w 0x6242934cd58b5a 0xb42a74cd78b4e 0x14342934cd98a9a 0x15942868ada99b7)) (q (w 0x337e1f8844299bb 0x142a670c0e10a15 0x207a671c0ed01ca 0x8942f8481f8606) (w 0x27e04f84f099cb 0x191c2b2850d19b1 0x33a62e0869699cf 0x170418f839b0741)))) (q (q (q (w 0x14ea1cdc99712d6 0x33ae21783a1937a 0x14fa5e3c509178d 0x27c42f749bd937a) (w 0x1c5e224871699db 0x286a5c6c0671719 0x1bba50dc96b0f86 0x272c34c4cc5998a)) (q (w 0x1b5636a840699df 0x33c6284855b0a35 0x2e2a670c0e719c1 0x11c425d8cf387da) (w 0x2a844bc868299eb 0xb9a67bc4810b26 0x33e61538bf197e2 0x9d446a81991145))) (q (q (w 0x116c20248a384f2 0x14343174cfb88b2 0x98267fc63319fb 0xdc20e4d01848a) (w 0x341631a8d038832 0x2284683c27d110d 0x25e04b80fc9a13 0x1b22685c0d108fe)) (q (w 0x15b419c4d0d8916 0x2a844e18be09a1f 0x33c07e49c388fa 0x34423f840a97c3) (w 0x1304167898c9a23 0x10b435488df1a27 0x1a6268ac2ed05de 0x203c3fe82e1158a))))) (q (q (q (q (w 0xa8c38d87ed0e8e 0x196c17882ef048a 0x16e46734d17859e 0x274e4e984029a33) (w 0x346e13a82451a11 0x141256fcadf04e1 0x1fb451e4d1d82aa 0x8b414f82e69a3f)) (q (w 0x348e1d4814c9a43 0x110a06dc0db04c1 0x12c43474d258c9e 0x1c0c0bb4d278c76) (w 0x34ae31d87f49a53 0x89444386550371 0xb3c08282e5032a 0x40c02d86a911be))) (q (q (w 0x5b43a78aef1592 0x35c2038a090f0a 0x1f02504c2eb05de 0xeac2214d2d8e5e) (w 0x112c2204d2f8882 0xe0420f4d318c92 0x308c20e4d33883a 0x5b411281b89847)) (q (w 0x97c17381951a6b 0x1d3c12282a3167e 0x2b24080805b0e5e 0xbb4177842d0f22) (w 0x2cfe4438d071142 0x341e3578aa111a5 0xb8a69bc55f0a75 0x2b0c64c4d3998d2)))) (q (q (q (w 0x14ea69dc53b0f96 0x11b42824d3d9396 0xbb42184d3f876e 0x128c20d443185de) (w 0x2f242b988869a83 0x10f402a84409793 0x35161c185b29a87 0x351e07b8331087d)) (q (w 0x19241f8844b1a85 0x352e02584429a93 0x15340d183b10bc1 0x3dc2234d4d8aa6) (w 0x10fc35d8d4c9a9f 0x154c029844d1726 0x149a5c9c649066a 0x14c2214d518b46))) (q (q (w 0x14644af85ee9aa7 0x2cfe59f88da92bf 0x32ba6aac5af0319 0x19c0804d578c46) (w 0x356e19884469ab3 0x350a6aec2130151 0xb8a30dc61b0c4a 0xfd420e4d5f8552)) (q (w 0x358e0fb85b49ac3 0x237c46d8d1711a5 0x345e35886b70d76 0x1412560c2a71581) (w 0x9d26b2c4a902a6 0x35a61228d67859e 0x35ae11783cd0be9 0x34226b6c1f50b69))))))) (q (q (q (q (q (q (w 0x350a684c8d71a2e 0x157c69d4d1787ee 0x34ee2dd82f105da 0x17ca6b7ca530e91) (w 0x34543604d718fca 0x342446185e50d22 0x237c3548b3e9a2b 0xa8c12f4b3f9a2a)) (q (w 0x1d7c4ae8bc89ae7 0x2cfc5e4c5591932 0x345446f86a90792 0x22ea59fcd091186) (w 0xba268ac44b1386 0x350c62c8d030162 0x341c25c846d0882 0xfc431a864909e6))) (q (q (w 0x97c0168d349a0f 0x914151843d05ce 0x9f467388a10d4a 0x16c44388cb118e) (w 0xd241a5855f0ac2 0x1eac3a7872f14a6 0x22ec1f88d070f66 0x192417582ed1386)) (q (w 0x179433a86c11792 0x230c59f88bf1a2a 0x342446183c91a12 0x2f265778c5a9387) (w 0x32643b38aef1a35 0x342446183c9059e 0x270c46d86a911be 0x30c1978a8098b7)))) (q (q (q (w 0x12e407e843d1a86 0x2bbc37b88170d3a 0xb3c32482750e72 0x1a72540c3f10896) (w 0x2a0445d4c99935e 0x9f445082451412 0x221c4638ce70b72 0x34ec4658c5b0ac2)) (q (w 0x236c35488df0792 0x342446188cf1386 0x333a463cb3f117e 0x1fc05549c38b1a) (w 0xa8c68f43dd87ba 0x2284167865b048a 0x1abc13e88db11be 0x221c17882ef0d6a))) (q (q (w 0x10f2463c8c711a6 0x231c46b4a098672 0xfdc26f8440918f 0x2cfe1fb84409503) (w 0x1c6a62dc68b096d 0x18ec20c425b84b6 0xa8c1714ccf894a 0x342606b80fc9a0f)) (q (w 0xa4a68ac99104ed 0x2ac4583829385ae 0x8f611e823703aa 0x10fc220833518f9) (w 0x22c4f34c7d8c9e 0x8542f049e7866a 0x347e325854c9a37 0x153c2a8864f1531))))) (q (q (q (q (w 0xddc22c83549a6b 0xb4c16a89f89a77 0x35de01c818c9aeb 0x35e623e865b1359) (w 0x30da666c55f1999 0x2c3261bc1d514fe 0x2c43734d7b88fa 0x25bc4c882748dcf)) (q (w 0x12c44774d7d92d6 0x35fe06780d71096 0x360605a826904a9 0x32a2124c24904c1) (w 0x28a2654c64d07ee 0x1c42514c65b055a 0xecc2ef4d299a52 0x9f44294d838442))) (q (q (w 0x5740b08d7290a7 0x215c15189d11ae7 0x12141548a6493a3 0x30ce61980fc9b0b) (w 0x14a26c3c3c914ad 0xc0c28e4d8985f6 0x275e4eb842a9b17 0x10aa6c6c18b062d)) (q (w 0x62453c4ab99572 0x279e03489e69b1f 0x28ea6c8c18b14e9 0x2e8429e4d9395de) (w 0xb3c52c86989743 0x365e1c183169b2b 0x36660b0815f04ed 0x366e32d84c10d2d)))) (q (q (q (w 0x19f230bc47d0c2d 0x214c43c4d9d8b3a 0x367e2d2831690a7 0x34d26d0c3cb09e9) (w 0x2a6269ac5510746 0x36962a78da3875a 0x28144298d7310ad 0x35cc3998d989ae7)) (q (w 0x369e2e78cae9b33 0x36a61c581f70b65 0x215a5dfc47b177d 0x21f25a4c8531692) (w 0x2d9a6d5cd990d6e 0x130435a887502be 0x366443e86a91102 0x1cca5b3cdab10d2))) (q (q (w 0x5840af8a3b138a 0x576429885702ba 0x12524e2c2331575 0x2d9c43c4d9986da) (w 0x369e2b48da696cf 0xb3c43e885313a1 0x274635786b51102 0x12c462c80c302b9)) (q (w 0x21f451f82a11062 0x57c08287331ae6 0x18d4429885702c2 0x56a0aecb6710ca) (w 0x2a8407a846d1a06 0x1ea42738d490882 0x1ac443e88691ae6 0x19240ae88810d52)))))) (q (q (q (q (q (w 0x18d41f889d110ea 0x56e5b388650896 0x21a4151847d15b1 0x220435486b110fa) (w 0x215c0af810501ae 0x25bc0ad886110a6 0x2d24430415d8e4a 0x56e43c815d02b6)) (q (w 0xfc431d84490fe9 0x42c339862e82bb 0x58a05ec291017a 0xe2c6b1415f85e2) (w 0x58e31a8c5882c3 0x306a178c3f11a61 0x191c66c47f58c86 0x214e3238cfe9063))) (q (q (w 0x279a42bc6431759 0x15ec69d486181ee 0x21a62ad8bb090cb 0x31023f7c5610fdd) (w 0x121c64e48758c86 0x21f60078cca90f3 0x302a440c57b1191 0xd5c62148c983b2)) (q (w 0x279e1168b0893a3 0xe6a584c5611755 0x192c60b439b898e 0x1bc00380709693) (w 0x154430e855480df 0x15461fa887480e3 0xd521cdc3bb0735 0x2eba2aac46f08f6)))) (q (q (q (w 0x4ca43ac15b019a 0x16442e64b679b52 0x56c3eb857d0e22 0x2eae0b882628faf) (w 0x345259acb350805 0x10b25d6c96f12d6 0x14725d7c32307de 0x3f25d8c2631a5a)) (q (w 0xa1c1394c0b998a 0x29ec29e4c17850a 0x306e10081ff14f7 0x31061e4858d1529) (w 0x1424621c3230a75 0x304e48e8c1298b3 0x1634550880d0f51 0x1c3c3ce84ca901b))) (q (q (w 0x3316191842c993b 0x14624b6c96d0859 0x332e30482ff0b1e 0x33665b78c4b04ed) (w 0x9da635c0ed18d5 0x2b9c2014cff849a 0x2b9e4bb89c1090e 0x1a7e351869f0c5d)) (q (w 0x1a8e1e483cb1051 0x2e0268ac5d90d4d 0x161457b4d2d94da 0x1a3a57bc64b0aae) (w 0x13542234d318956 0x81c2fa4d3b8c9a 0x18146744d6383fa 0x35ce2248cce99d3))))) (q (q (q (q (w 0x17bc2fa81df1101 0x26be4d78abc9103 0xb826d5c2a70cfd 0x31a6167824518d2) (w 0x36b60298057087d 0x36be023804b087d 0x2426b80f518f9 0x16444fc4009802a)) (q (w 0x56c28e851b06ea 0x198426286969b63 0x131426389f89b67 0x91c4b24db582b6) (w 0xf6c1ea800c92cb 0x185431484209b6f 0x13cc1b684f09b73 0x2dc60ad8b709b77))) (q (q (w 0x1b2a363c15b0d8d 0x56c40c46cb82b6 0xa360ad828c9033 0x1b4a366c15b0d99) (w 0x56c38a46d382b6 0xe7e0ad839e8e2b 0x1b62388c15b0e21 0x56c36f46d982b6)) (q (w 0x7060ad81c08dbf 0x27e23f9c15b0fe5 0x56c39f49f982b6 0x30060ad8c008e7f) (w 0x328a002c15b0009 0x56c4514ca382b6 0x35d60ad8d749147 0x34a2124c15b0491)))) (q (q (q (w 0xee44fc415b82b6 0x27e417f85189a53 0x1b4c385819c9b7b 0x370638987969b7f) (w 0x1b4c38a4d999b32 0x371638081769b87 0x18026e3c0d71539 0x1d3c1714dc98bc6)) (q (w 0xf242fa4dcb902e 0x12ec2378c789b9b 0x191432389309b9f 0x3400987929ba3) (w 0xd526e9c90f002e 0x33c41e4dd5851a 0x7d40994dd781ae 0x59c57a4dd983ee))) (q (q (w 0x123a6edc07115eb 0x10fa247c70d0f2a 0x14ba6eecc7d0672 0x377e12f82610042) (w 0x193c0d083350aa5 0x12fc25d876c9bc3 0xe1c1be85049bc7 0x36e15080da9bcb)) (q (w 0x27e26f3c2fd1ba9 0x158c2a74de9853a 0x153c02b854c9bd7 0x353e19a8d4e9bdb) (w 0x26026f7c9c11599 0xfc45044df18cb6 0x27e2504c6491a92 0x182c6214df38b2a)))))))) (q (q (q (q (q (q (q (w 0x37de06788489beb 0x21226fcc3230691 0xc5a424c93d1a4e 0x35dc2924dfb806e) (w 0x160c0e48d778a4e 0x13044f541c98b0e 0x1304689842e93d7 0x37fe18e877e9bfb)) (q (w 0x35ca52eca5d0859 0xfc46814d7387e2 0x310a700c4a50c76 0xa8c4244e038c06) (w 0x160c2c482950542 0x381616689f89093 0x32561678c951281 0x3252703c02102e5))) (q (q (w 0x32562c28589058e 0x38260f081e50a35 0x3254167864d1281 0xa5c14f839e992b) (w 0x265c4ad894e9c17 0x18fc2934e0d92d6 0x384615389f89c1f 0x106a5b9c32b16e5)) (q (w 0x25ac6624e1381d6 0x354e02b8d529c2b 0x27e270bc0570671 0x160c4fd4e198b7e) (w 0x27bc21145838b0e 0x180c3e18c4293df 0x157c27989af0f4e 0x27ee26085bb0792)))) (q (q (q (w 0x344c4c887e70d39 0x24a270dc4c1059e 0x161c2c2883113f6 0x1aa44a086b5126a) (w 0x225a70ec6b7121e 0x37dc54e489784fa 0x74c6c082cf1402 0x18bc32b88490486)) (q (w 0x162470e88ff07e2 0x250431886510b0e 0x212644b88b10d52 0x22c26fbc9c11545) (w 0x2504167889712ea 0x212642488ed0d52 0x205c70ecaef0845 0x41270fc2cf1be2))) (q (q (w 0x161c2c2854f032a 0x264429c8a5a9c43 0x386c2608d131bfa 0x360420e4a5b859e) (w 0xf944be862f08da 0x161c0e985890c0a 0x388c078842a9c47 0x27bc16386a70972)) (q (w 0xa8c2c685850b12 0x328a078cb0111da 0x5bc063896f193e 0x2a7432f874502e2) (w 0x325455982e30df2 0xa8c12280f111fe 0x15e42c688971162 0x1944424893d119e))))) (q (q (q (q (w 0x32bc49486570ca6 0x1abc49a85870b0a 0x2a4a078c6b1121e 0xb1c4e686a70972) (w 0x91412f86f90e5a 0x5b444b88b10546 0x24d4078891d0b06 0x162435886af121e)) (q (w 0x1944424893d0b0a 0x24a432d8a5a81e3 0x3c44a085871062 0x15e6424893d0b0a) (w 0x74c6c08b590d91 0x15e447f83f10c5e 0x22c41518b0111da 0x194c3288589112e))) (q (q (w 0x25042c3893d0cae 0x24a20e9c0f11092 0x2bbc71085799c3e 0x22c41518b811012) (w 0x250432d8651112e 0x24d4424893d01e2 0x16260e9890f0d76 0x7240d5854f0af1)) (q (w 0x24742c188971162 0x243c35d89350b12 0x194c078894103a6 0x1614424893d0ca2) (w 0xb744c040f18b0e 0x1f7c4098b810be2 0x1f143e187c912ee 0x72632d85bb0b1a)))) (q (q (q (w 0x74e28c8b170691 0x9ca2bcc33b0bdd 0x163c4fc42738486 0x286c37745838b22) (w 0x161e61a82e68b0b 0x27944c689910fcd 0x2b445664589859e 0x2af23f3c67b0ca7)) (q (w 0x1f1c621484994a2 0x2af442488110c12 0x3c2424c3230b76 0x14419c40f18caa) (w 0x22c61818406912f 0x10ba467c0c71945 0x32ac28c48ed8982 0xc0c43348ff8a3a))) (q (q (w 0x1124282486781ae 0x11d4614490f89ae 0x1f3a494c303123b 0x1b2c38f49358db2) (w 0x24f6118806500c2 0x19ea4a0c2cb1841 0x116433d4a51890e 0x11c44444a938cba)) (q (w 0x19f258bc4f109e6 0x74a5acc65f053a 0x196c55e4c2985fe 0xa9c11682e0986b) (w 0x32560ef85ee9887 0x11ec4fc4cab8bea 0x388619286cc9b03 0x2832711c47b09e9)))))) (q (q (q (q (q (w 0xfc39d4e25873a 0x5cc28f473b8082 0x38a636f87069c4f 0x38ae1c983970691) (w 0x38a40ce4e2d85f6 0xb4416587149c53 0x2df65be89809c5f 0xf9c5734e318b76)) (q (w 0x264e07489929c67 0x38d634c82071b69 0x14f271bc98317cd 0x120462f4e398c06) (w 0x2dce0cd8b7298bf 0x82e101820b0a79 0x17da71dc02f062d 0xc0c4df4e3d83ca))) (q (q (w 0x38fe0288146937f 0x17d2078c0f11271 0x2e5249cc39d0726 0x30142014b958552) (w 0x1e5c2494c058612 0xf9c45847978e26 0x390e2cc867c9c83 0x36763e7865f1b39)) (q (w 0x24ca722c65f0cf9 0xb3c34c4e478bde 0x199633287ec9c93 0x101c216833d01fd) (w 0x8bc2fb433d87ce 0xd54192828c8fdb 0x39367108de29c97 0x131c32d8e3306a9)))) (q (q (q (w 0x5bc1324e4f898a 0xa9c7214e51853e 0xc1418f8dd49c87 0xe441cc85ee9ca7) (w 0x16604580588723 0x158c2e7850d1a3d 0x1e5418f870c8733 0x57a249c3730926)) (q (w 0x57e18f83230e32 0xc7c0af87190cc9 0x16861bb85a082bf 0x199624384750ed9) (w 0x1e5617e83251ca5 0x22241aa83750bed 0x14342e78dea9ca7 0x158c2924deb8c96))) (q (q (w 0x22b46f588b29cab 0xb8a72bc8ab1172 0x143472a4e598232 0x75607881d49cab) (w 0x29a21dac0f10769 0x3c453f4a6981e2 0x2c1e0788b0694ff 0x263a530c0f114c1)) (q (w 0x3c4531498f81e2 0x36078800c94c7 0x5a009c0f10025 0x3c4624401781e2) (w 0x311e0788c469893 0x8f2659c0f11965 0x3c461b423d81e2 0x36de0788db6986f))))) (q (q (q (q (w 0x2bd26edc0f11bb5 0x343cc40f181e2 0x396e166871495eb 0x16ca72ecd751939) (w 0x1a3c1c585b39bb2 0x1dba72fc1330d56 0x7043cf4e61802e 0x199c31e8e5e8f3f)) (q (w 0x4c3bb4e5f857a 0x3312731c00d002e 0x4c57a4e65934a 0x169c2934af5802e) (w 0x142a733c57102fe 0x752734c00d002e 0xa8c3414e6b85b2 0x39be303825e9cdb))) (q (q (w 0x3982738c2fd0805 0xb82730c00d0026 0x39ce12f8ddf03b2 0x39d614b829f0e29) (w 0x22a273bc2a91069 0x39bc33f4e7981ae 0x39f6192842c9cf7 0x345273fc5090a39)) (q (w 0x327268ac64b05b2 0x3a0622c847d090e 0x402741c08f0141 0x4240ea405d80ba) (w 0x4cc096807d1d0b 0x4c00c4e8794fe 0x117a744c00d002e 0x159c2a6445f8cba)))) (q (q (q (w 0x16c62d8868e9d17 0x3a3614f816f04bd 0x3c468a862315ed 0x4c7344af783aa) (w 0x9414f852e9cd3 0x3a3e23f88508a5f 0x2e1653f8b8503a9 0x2354748c2030339)) (q (w 0x39f41464e9399fe 0x1e6274ac0c901aa 0x27044584e978162 0x379e1828de69d33) (w 0x3a6e06480d50519 0xd2274ec2eb1bcd 0x170c34c4e9f86da 0x3a8e5ef82e09d43))) (q (q (w 0x154a752c6cd0cc9 0x3a9e2b68da59b4a 0x2132754c28f0a9d 0x19c5844eab81a2) (w 0x2040944b098606 0x1a5c68c88ac9d5b 0x5fc53c4abd957a 0x3abe033882a9a33)) (q (w 0x393c5418e95080d 0xf9c39987391382 0x3ace2e9854e9d63 0x3ad61ea83db0f69) (w 0x11b40a585050216 0x2c1c55482d9011e 0x250c2c6887b052a 0x2aa60a984db0d66))))))) (q (q (q (q (q (q (w 0xa4e0ea8ab10525 0x3ade1f38b45080d 0xe4c1ce8cbd0859 0x13d265ecc9d072e) (w 0x10b2648c42d1922 0x2d1456349bd937a 0x2b1e42683e71d56 0x252275cc19913f1)) (q (w 0x3aac5a34ebb8d72 0x250c6fb8acc9d7b 0x138627087b49bef 0x3afe2608d1312ad) (w 0xa5415e8eab1865 0xf9c7328acc9d83 0x1bdc541833c9ccb 0x3b0e39987391382))) (q (q (w 0x3af25dec0691779 0x532762c84d08fe 0xb3c61942118422 0xa5415e8eab1867) (w 0xc8c57b892c9d8f 0x19fa57bc4b9063a 0x2c144da46538ca6 0x3b265838292960b)) (q (w 0x28443de88071609 0x3b2e566858d0f02 0xc8c1a48e150eb9 0x1d3c3f54ecd87ce) (w 0x3b4674d83549d9f 0x1f663c2860b0fb1 0x1a6403285c31b7d 0x25ac4cb80ff1cfa)))) (q (q (q (w 0x3b4e3c2877b1592 0x11d41dd80611da1 0x100c1a4834d090e 0x3b5e0688eb69dab) (w 0x9d413c86071da5 0x1e1457782cf11aa 0x3b660ec85f09da7 0x14ac29380371b2d)) (q (w 0xcac0cd878e806f 0x92c65c8c208f1f 0x312c5cb4cb98cc6 0x1e4c01e86d29b2f) (w 0x2ef611c8bbc9db7 0x1cc276ec73b0201 0x3b7e25f83bd0652 0x10b2770c47d168d))) (q (q (w 0x66429e4ee3863a 0x164c6f9453d8b7e 0x162475882788b7f 0x16646da4df3859e) (w 0x1fc45ba8cc49dcb 0x12a400b4ee7915a 0xa347274ee98936 0x33143c780650f12)) (q (w 0x23541f388ad1dce 0x3b9e16785891d62 0x1e446f38aef11a9 0x3bae1f38cc50f1e) (w 0xb92505ca0b0805 0x16e45dc4eed9d9e 0x3b325dccce719ba 0x11441818e651a7e))))) (q (q (q (q (w 0x54c69fc42507fe 0xb3c40084b9158e 0x38fa766c27d1d76 0x1c40858a9900aa) (w 0xf4c2fd83d90f6a 0x265c71a43d382a6 0x282c3bd82a70b2e 0x14142368acd0ca6)) (q (w 0x9d4305824b07a6 0x196c6f98eb1032a 0x21340a986b91292 0xffc22883031dae) (w 0x200425c83e7084a 0x19e471345fb859e 0x65c51a4653854e 0x81c2cb8db4946b))) (q (q (w 0x1a6433d8bf51b56 0x2bbc4cb880704f2 0xb3c3c2877b1422 0x15ac2fd4e278cb6) (w 0x9f44638ecd125a 0x38d633a86bc8bf7 0x9c431385b31a61 0xf9c76984068b67)) (q (w 0x1ed41ea80869c7f 0x16cc085803102f6 0x38fc061812d0266 0x54c1b48d3f0a0a) (w 0xc0c76b884d0f2e 0x131c46383ff08a2 0x3b1c4d08943098a 0x17ec2368e351292)))) (q (q (q (w 0xb3c21288010972 0x9f449089130d22 0xf9c7138acc8063 0x36fa043c2cf1002) (w 0x9e473e817b9ac6 0x354577896b0fca 0x1dec3c083b70192 0x2b342828e3f0f0a)) (q (w 0xffc2288d3f0606 0x54c40084b9084a 0x12ac16783e71d7a 0xc475e80871292) (w 0x231c1f385fb1286 0xc613e89131242 0x21e4a586b31225 0x42c3da45b384fa))) (q (q (w 0x4b4099837f07aa 0x55c26d8aa90a0a 0x255c06189b08bf7 0x2c244158cbd0bf6) (w 0x10941ff84510606 0x2b1c4a5891307ce 0x11d4243846d0b1a 0xf9c1818eca8bf7)) (q (w 0x17ee13e88c70bf6 0x250c2fd86ad1291 0x244c018894b0b66 0x39f2018c27d1242) (w 0x16ce1f38acd134a 0x17ee20187d90a39 0x3246f185b30d99 0x11f45c58ee101aa)))))) (q (q (q (q (q (w 0x201c33d47d987ce 0x100c5058a110c06 0x1f624d2c5970612 0xc423e89a5118e) (w 0x1f661f3827d1242 0x261673e80611309 0xc0c75b80d51802 0x11bc23d84bf07ce)) (q (w 0x5441e7882a934b 0x30c3d38e5f09e6 0x26944ab8c0b12d6 0x231c23686ab1286) (w 0x1f644a48ebf1296 0x9f449080311d8a 0x1aac6fb49a587ce 0x252c3ec8949134a))) (q (q (w 0xf9c49080311d7e 0xf4c496403184fa 0x54c36685050f1e 0x131c6f98665032a) (w 0x12e42368ac707ce 0x114420080d50192 0x252a1e9c3ff084a 0x15c41e9878f8d66)) (q (w 0x1a4435e43d384fa 0x25b471547d98cea 0x269664e896d863e 0x11d424383e70fb2) (w 0x9f4489840107a6 0x14a471d81b887a7 0x14142fe85ff07b2 0x2cda2ffc4510ae2)))) (q (q (q (w 0x11d4554ceb70f2a 0x26961f389a49a7f 0xf4c76188d51a7d 0x10044b643d3918e) (w 0x10b43c88ac901fa 0xf4c1678c9d072e 0x11d424388c707ce 0xc9418f8ea487a7)) (q (w 0x32406a84011daa 0x1e244e08c0b07ce 0x250c4ab878d0ec6 0xf4c2c4894b0d66) (w 0xf4e13e8913118e 0x6542fe8d891be5 0x1acc2ff85051296 0x15c41ff842508a2))) (q (q (w 0x49c64388d88bfb 0x2a40538ca700d2 0x3a52093c23f0122 0x1bc43778e4f12d6) (w 0x49c41580670202 0x24b2093c3e70186 0x49c5698b4b0a1a 0x126c254865b0f6a)) (q (w 0x1acc2fe894b09fe 0x60c320857102a6 0x1e8a093c4b9158e 0x115c5918cbd0c52) (w 0x5ec13c45fd8f6a 0x18457787e51146 0x100c59a87850f02 0x4022ffc0d50192))))) (q (q (q (q (w 0x1e8e033822f142e 0x20ac1ea83db0bf9 0x17fc17d82fd0f46 0x54c28283b713ce) (w 0x252c25c891307ce 0x250c0c186410fb2 0x6dc0da80a88bfb 0x16d415c82709147)) (q (w 0x285e29585290c56 0x327417285ed1525 0x28441e1874f100e 0x279c20185ff0f0a) (w 0x17fc17d8a168bff 0x20ac1ea80911146 0x60c32081530f46 0x9f44a189130cea))) (q (q (w 0x1ed43ec838f0186 0xf9c2fe849b0952 0x2b4a2fec27d1226 0x24b430385670a1a) (w 0x17f47618b4b04ea 0x2b1c0c18641024e 0x9f421284511226 0x2614369412787fe)) (q (w 0x3542fec9e70e2a 0x250c46383e70192 0x2d1c489894b0d66 0x49c16782c9059a) (w 0xf4c13e88c707ce 0x90c3038ade824f 0x9d416685fc8bff 0x1acc5fa89430bfe)))) (q (q (q (w 0x32406a8aef12ee 0x1e443c4894b0186 0x49c4ab858916c6 0x60c32088c707ce) (w 0x49e1e9827d1226 0x2b244b587a91921 0xf4e3c2877b1382 0xf4c20189851bcd)) (q (w 0x3241f38b8b097e 0x33d42fecee107a7 0x231c1f3812708fa 0x24b42dc8e8a824f) (w 0x17fe66285ef063a 0x1f9454183b70692 0x162c0a985050ec6 0x34c425c87370e72))) (q (q (w 0x189c315880104ea 0x9c44a586210486 0x1ae415e89430d5a 0xf9c0618eab0802) (w 0x109422881830c82 0x2aa23ecc46d07fe 0x1164451cec311aa 0x244c4a487d91816)) (q (w 0xedc2ff842c8fb3 0x54c28287e51506 0x12e439b87390b16 0x18ac40082751a62) (w 0x252c31082430c4e 0x12ac4a186ad04e2 0x30c75586b9057a 0x11440c1864107ce)))))))))) (q (q (q (q (w 0x9c22ffc3ff084a 0x90c2b3850d006e 0x2d2c13a82bd125a 0xf9c1ff8ec31d7a) (w 0x17fc4c2c1830c82 0x17fe48989490fb2 0xb3c3ecc6ad1295 0x17fe48989490bfe)) (q (w 0x255a50bc22905c9 0x1d8c54183491c9a 0x90c13a87370e72 0x32406a840104e2) (w 0x2dda554c47b0186 0x22042b3850d0c96 0xc8c18f87e5125a 0x3f459b86f5063a))) (q (q (w 0x1aac4a183c91552 0x1904288847b08de 0x3afc4a589490306 0x2e2c25d83d29553) (w 0x2aa44c283d387ce 0x26164a485ff1d82 0x13a4554c5dd0d4d 0x18843168b230f6a)) (q (w 0x2cdc57b8c0a958f 0x73456382710186 0x1a3c2d685ab0526 0x11b423f884d057a) (w 0x199c0c1864110f6 0x2b2419d8c728527 0xf4c07e8b37012e 0xb1c75f894b0526)))) (q (q (q (w 0x49c4a485ff130a 0xc6463827d0062 0x49e73e832516e9 0xd5418f8b750859) (w 0x49e1f381271d36 0x1d143db865305c5 0xd54382896d1afa 0x49c0308e9b0da6)) (q (w 0x32423a848707ce 0x36fa149c40101aa 0x231c14943d3807e 0x25b40328ea48527) (w 0x35f446a80ff1cfa 0x1dec5778ac912d6 0xf9c1818ad70f0a 0x22ac46382931156))) (q (w 0x6ec0b942938062 0x1c2c13c85fb033a 0x1b4c57787bd0e0a 0x2b342d987850f02) (w 0x16ce1f383031cca 0x17ee46380c901aa 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,207993875794555023565875363844),(4,1040455223477985427),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(19,124521868339641412000743429),(22,1121523314164293729),(24,6678482521300979605589),(27,73753035317191154599231637),(36,9076843046387410083975),(44,7305658333200229924999),(46,18790621191),(54,1387155418031472676),(55,11275468937),(56,1071984270166769830),(61,176478126571600),(65,508960090515759174),(67,136355616112736),(75,50583239688212),(79,4686022487209388245054),(87,1270046982634954773),(94,5152356035465265054677792078405787),(96,118209647976595),(109,1387155418031472669),(120,1040433780048076967),(130,170432825565222),(134,2810165),(135,9371945884229978734734),(145,8560320698775009263749),(146,188022327394355),(147,17614380537604419433933405219369164808),(157,7674638251220450508936),(173,32040223829836485148057604),(174,1139534415213011092),(175,37726416129349107297583975377290608824438042869810),(176,138554573168781),(177,1121517267924459668),(185,1315079681447600132),(186,1315106070263595045),(187,1315106069726666756),(188,1315106070263537668),(189,61146779975913701523868611845883478020),(198,810742502202318980),(199,11275468809),(200,1026915284316102788),(201,1026919682631049348),(206,1324114368627269638),(210,1121523314164293758),(211,126455112851590),(212,126455515504774),(224,1806001728584532012),(228,108505778346419773464436837),(231,537330359618613449152261136518),(233,32644834507279763107266628),(234,102266259734690),(244,126034501461787381667758092),(258,170427658133519),(260,169330495365156),(261,13208337187768711503919),(262,128452426897000134244352014),(264,8191151602079091572878),(265,68009752131199995640807559),(267,13134568226422339821604),(268,4026925064),(270,7047444454062500708488),(277,175925887344657),(286,77077913146324988097437841),(292,51177427936563469212387987540404125700),(298,102266662445202),(301,126035018141776923609833493),(313,170436315299878),(317,3210102802481974493222),(324,124826092160020613624643610),(325,1135011022027194523),(326,1842008532686258180),(327,1144046262788087982),(328,9076897086833086128283),(329,37886425916610169702966654632760688692),(352,1148553160883421371),(353,32988906012692),(354,1135011021691650204),(365,594278926303732231058777817224),(367,169878707732528),(372,80273342496835),(376,1121518367436087446),(377,887298196832829572),(378,896305396087570564),(379,950348591616016516),(380,124804368744580),(390,11953940565911115702276),(395,116561924366468),(396,125358017388676),(397,125358554259588),(406,812187197062890234389511913540),(411,8117553784115428565140),(412,126457663250566),(414,12619104324228106330132),(426,15053020595190753755202),(428,923326993851793540),(430,32988906012701),(431,932334193106534532),(433,562996686222671901),(434,986377388634980484),(435,119860593524899),(444,128452353245149422426816524),(456,13577312604388730724423),(460,1148550411634647238),(461,1860056472676393039),(463,1842030525603495980),(464,12654961887705280823366),(474,4422080338314117699579800034803847),(489,30830043577577798159638532),(494,72845344589573134576918664),(510,981902380739747986),(516,63140865368410444705342629295335899156),(525,990910679573102740),(529,20804255797),(532,1540353673946349638),(536,188022797295683),(543,999917878962077846),(546,3121521),(559,126035128804232467466305562),(583,2150173130585465956269840052797468),(585,20605184107796781495978786224519790620),(614,12913288357382778961998),(624,1148554259388285132),(645,92368775725188),(647,15436906723),(660,1062977070777794724),(663,247608864262709373779560251398),(670,13208377720715449483311),(674,131407277514886),(675,136904231526496),(676,609133602681335011797570863156),(680,1026939476591943827),(682,123314344747336099095494722),(700,111225344864161882050191429),(705,2292182188181463838263381710028846),(706,10367565622565296332870),(707,32988570222600),(708,69827377741911),(718,13429734148748914294828),(719,13429788193594314162220),(720,13429788191944442880044),(728,76473782561661419192287405),(729,17282012696381139667792663416393580548),(730,1135039063399170220),(731,1135037413527748780),(735,2535581007852476998544656895000622),(741,13503521126143398363182),(742,13503584177088541343790),(751,1080995317645164718),(752,1144046262788145326),(753,1144045712428351662),(756,12987016795678822875185),(765,257522056942897136029223256085),(766,2535563673064633035547805993287746),(775,1945622115810689074),(779,12544348973408069525524),(781,1130525566757953671),(818,119688268305299409180672066),(825,1144052860663316666),(832,114852565098902885036040252),(838,47834259308564),(845,1860056473280430142),(847,9408938487307757568178),(848,138555311251631),(849,131951059804241),(867,1751936540138848260),(868,69827377725500),(869,1769950938648330244),(870,1787965337157812228),(871,68725651447861),(872,128450877253388956818538501),(873,1823994134176776196),(874,881516070650823149021578166292),(875,126034501659974905484714052),(876,1751958533056086060),(877,3557179421),(878,227057674731558),(879,1769972931565568044),(880,4169401060405453291540),(881,176479200354396),(882,11843318661460032880688),(883,999887088206897294),(884,3318029),(885,3481873),(889,3449113),(891,3514649),(892,279256165802983460),(893,3318043),(894,3416349),(895,3547421),(897,3252517),(900,3252519),(902,14352044320389790793794),(903,14499618272979467206722),(904,1783483730447679532),(905,14794766178158820032578),(906,1819512527466643500),(907,9003024538847128756372),(908,14942340130748496445506),(909,1878068121400131634),(913,11252991316006586122306),(915,2531348),(916,73753035317191154129739940),(919,3547445),(920,436900846740570182),(922,3449143),(925,1540401502701559815),(926,3252549),(927,307041168527758110209454997532),(929,80273342496875),(935,3547457),(936,2150187984959095415146879673450502),(937,3318085),(938,3318109),(940,3318111),(944,3023177),(945,3481929),(946,1932101420115869704),(948,1026900988382969956),(949,954843394345042004),(950,14610298737421724516418),(951,1134987379439861884),(952,1143994578694602878),(953,1080944183911415920),(954,963850593599782998),(955,1035908187637710950),(958,154487894016080),(959,12101573074642400837702),(961,9003056068993060806820),(963,1878069772278399068),(965,3449175),(967,136355616923774),(969,1008886589873487968),(970,262470492369558261266127536146),(971,2515281263158786803703400460992540),(972,810728206269186100),(975,1580821747216007212),(976,657604719426961424),(977,7583809553),(983,436899746759016496),(984,138548934582325),(986,136354073264332),(988,3121495),(989,3449189),(990,3481957),(993,3383655),(995,3449191),(996,3481959),(1002,14462814868921438027822),(1003,980486596373007170792585642030),(1004,139104865755262),(1006,15053047628335000698926),(1010,3481969),(1011,37783433354955438108090450),(1014,13577312604388730732561),(1015,1657393389933207569),(1016,1035926876180766772),(1017,14648255077280830210052),(1018,8117535783463230546077),(1019,8855473082259450224692),(1020,1144039658134085701),(1021,98966516506685),(1023,2695176),(1024,572008835561726014),(1029,3137845),(1030,37783101295547713162280996),(1036,262468981064678267941168398340),(1039,1531279404817883165),(1048,9187550532977523703905),(1053,12101573076292473487368),(1060,38387896287282400838008919),(1065,9224493560170953719986),(1067,8117540287063797440645),(1069,436895898468384797),(1071,3837359667078345818120),(1072,1040449722765156487),(1074,15053034108739421585474),(1075,1878056575655444533),(1076,13208440776058035019846),(1081,1720444883154198590),(1082,1823994134915096582),(1084,1878069770868924493),(1086,9187514495383337353363),(1088,500916249433740747871160036878566971506754),(1092,123314603042287727034376258),(1099,126457663250575),(1105,32039855025580842104111124),(1112,1531279404348096532),(1118,1657386792460812336),(1120,139102919516317),(1122,3023129),(1123,67),(1124,114861087508177387602190381),(1126,4686035998008270356542),(1127,421967749342159459622588177011004198264836),(1128,572010485097603134),(1130,20804255763),(1132,136349240836228),(1134,1531277205727518788),(1136,1585336894333083677),(1142,1540300898059345990),(1151,881501563393400308432514744324),(1159,8302025743299115614368),(1166,1531292598890307652),(1172,1531292599561445461),(1178,1643872141999194156),(1180,13577312602189103489072),(1182,277318517883936931955645480969),(1184,210015244632123),(1191,1540287703718486098),(1192,12618036870511105556559),(1193,2892057),(1194,1720444885033271358),(1195,188022797295701),(1196,114860497212369227316109380),(1197,1720444882952806462),(1198,3416421),(1199,279807698323500494243930701892),(1200,154487692648518),(1201,51682885550088),(1202,1387155418501308469),(1203,169330495422517),(1204,9408812373322977894598),(1205,3383639),(1206,3837350657130446315588),(1207,3383607),(1208,2547993),(1209,4161183764),(1210,5704761397),(1211,3416445),(1212,3121505),(1213,1589839396126687324),(1214,4612235516962065334364),(1215,7564052382712138514580),(1216,14093884496544566927422),(1217,1585336894333083733),(1219,51682885648401),(1220,20804755518),(1221,27717001310),(1222,188574767759422),(1223,8301953676907440742550),(1224,188022797295667),(1225,8449599696438547423365),(1226,9408839395470833500310),(1227,3383679),(1228,3137917),(1229,1387141674136125469),(1230,169330361147421),(1231,1139547607003021364),(1232,16443154556),(1233,13208364209916567396422),(1234,171519927308705447703482316333067203543106),(1235,3121473),(1236,12950091770787864870978),(1237,1144031964371361887),(1238,4686022494356415168604),(1239,38387896287281850679541840),(1240,1544781406935744532),(1241,3121461),(1242,14020088513050473963612),(1243,226505905651792),(1244,9076811516241478590614),(1245,176478126587984),(1246,31435871780660140451610662),(1247,13134550210373489418276),(1248,3416405),(1249,13171538280711226884156),(1250,7674633757517434462344),(1251,228704928890960),(1252,3579082728199984545812),(1253,3137895),(1254,3514721),(1255,14020088513050473570349),(1256,623994625845600194305648066696),(1257,1896066026362781764),(1258,25692699239112873404039188),(1259,14094852773213029253207),(1260,235851754471441),(1261,508960090515480605),(1262,1720444885033402430),(1263,436899746759032880),(1264,27917778992),(1265,210015244730462),(1266,210015244755038),(1267,68727060791341),(1268,3137857),(1269,69825498636336),(1270,4686036006804967112752),(1271,4161241141),(1272,3137905),(1273,3023207),(1274,136905640345652),(1275,20871364656),(1276,262470492037476332793191841836),(1277,572019281996030039),(1278,13134550210372348305444),(1279,14093884491596093440062),(1280,9335025395928627650708),(1281,7583793169),(1282,3416373),(1283,170979897262150),(1284,75264118773202451481403598),(1285,267426484283635825972804730948),(1286,311992929939422362203222278210),(1287,572017632124321840),(1288,3514709),(1289,38386973864503724162400276),(1290,9335052421375286984858),(1291,175929444253743),(1292,9408956492909435797708),(1293,15237506058024617959494),(1294,14094852773211955454014),(1295,27716370470),(1296,1715904446934171668),(1297,4612235510911798231069),(1298,3121509),(1299,1391681012522254396),(1300,14020097521897922011165),(1301,1445688469291941908),(1302,53198639728292136364343429),(1303,3407892),(1304,3121463),(1305,4686035995257209241638),(1306,227053312270343),(1307,4161142822),(1308,436899746758688776),(1309,170432825540646),(1310,27649359932),(1311,69823015305254),(1312,572025878327312444),(1313,153935184723973),(1314,74357940935341590908985522),(1315,1387154318989631508),(1316,2271904730338006202848682145497134),(1317,21103766337815877488550785764095967295),(1318,9371959420870940672028),(1319,9002984002601856041053),(1320,14020088513050138288205),(1321,3449161),(1322,2892105),(1323,3837359667078345834504),(1324,3137847),(1325,572024229798355031),(1326,1540401502702059582),(1327,7268746828455278141572),(1328,623995533130310267332200071364),(1329,1139514621721690274),(1330,4612235510914550038588),(1331,4612235510914415722556),(1332,623994323909329235074650570885),(1333,169328817643556),(1334,13134635782615975370788),(1335,2793801),(1336,887303695062114436),(1337,21475876912),(1338,9335097462319832735908),(1339,2531609),(1340,9335097462319832473764),(1341,108210298332288151586324518),(1342,170428463489062),(1343,1139514621251829917),(1344,1108005919353659542),(1345,3514711),(1346,2810167),(1347,8523522101),(1348,8117414157133615890579),(1349,226505905651804),(1350,188572754493532),(1351,3579091739247999860806),(1352,1711437685778513980),(1353,1711436585126060123),(1354,4612172460519632535612),(1355,23689936956),(1356,117661570228358),(1357,563017030140674077),(1358,279256165802983444),(1359,68725181497397),(1360,193521630584924),(1361,228706002673756),(1362,12101573076292473503812),(1363,62870636653085369849487502),(1364,77078245480477032680243375),(1365,15385147558008749203476),(1366,4026925076),(1367,9002984003701568995476),(1368,1148555905367113890),(1369,563017030878871612),(1370,175930249445405),(1371,12101573076290661130248),(1372,423386199231971366),(1373,7674638264415596716168),(1374,63475687685751986537701670216299954228),(1375,12544222866021097775172),(1376,1711436586065731629),(1377,3514697),(1378,114852565098909483380736049),(1379,5172633493912336950582229276680349),(1380,3547417),(1381,1531279404817883156),(1382,1531279404817883218),(1383,98966516178965),(1384,3121493),(1386,114860497212360430753120276),(1388,4612100396326377136148),(1389,9187541525778134745284),(1390,8191210155471317213334),(1392,74357940935341591244529842),(1393,1026919676791791668),(1394,1121523316177813670),(1395,15385147574503101579341),(1396,3375124),(1397,2547732),(1398,1531305793096949828),(1399,3547447),(1400,238048428572710),(1401,66497856833787026402869393),(1402,981897982156111924),(1404,1711498158918287452),(1405,131952670416977),(1406,9408947481861890392262),(1407,4686035991410395021341),(1408,68725986992181),(1409,37783433354950489835978772),(1410,7708197100478707265419444872773700),(1411,851279847053607069),(1412,563012082606972945),(1413,1711436584052219964),(1414,15385147558010427047996),(1415,34156213156237184021954608),(1416,34156139369260889183748144),(1417,1589827848435712068),(1418,3837359667078345834564),(1419,1010265462141191375150966882370),(1420,4169419077553211744326),(1421,20871020552),(1422,136897654390896),(1423,139654688317566),(1424,139654687866932),(1425,1148538865957093533),(1426,226506979418206),(1427,1720444882952634419),(1428,18791604244),(1429,1144051205892194356),(1430,102770058244436240212721684),(1431,7674638254518985392264),(1432,1139547607002906676),(1433,69822344200230),(1435,47834460635156),(1436,22078980104),(1437,18790645765),(1438,391858252256002086),(1439,9076798003793396162710),(1440,74357239914028594649227462),(1441,227054990278726),(1442,2793492),(1443,50583239802900),(1444,631425591586668718407550746814),(1446,9076811514592278274246),(1447,2629913),(1448,2629652),(1449,4161142804),(1450,18790916101),(1451,2293909),(1452,1711436585125765173),(1453,95668787273862),(1454,106398017173118718021640212),(1455,109413085282471),(1456,9002984002601855197205),(1458,8117414164280441471121),(1459,594282856124500891624589729940),(1460,2941257),(1461,9003074083391569952837),(1462,468418346409426952),(1463,1612345298226176038),(1464,314470321470415540720478142508),(1465,13209409045030117236743),(1468,279807698323500495343442067494),(1469,13171484235866900856880),(1470,7748766872050630666602952947974206),(1471,1544804499364626494),(1472,14020088513050473963580),(1473,107598382910851809831845897),(1474,626464157218722869561577939092),(1475,8855473099851636269140),(1476,1080981565830127687),(1477,436900847076171858),(1478,1477242807164370961),(1479,1067447680156934276),(1480,9408911461862038323366),(1481,75264192600716641195188359),(1482,1711436586065502237),(1483,13208364209916567396390),(1484,73752592536779443454517405),(1485,72846082459336082153635976),(1486,9335025395928627847325),(1487,4686035992510107975709),(1488,314470019275912684102266372134),(1489,9076870068535266418886),(1490,73753035317191152250495140),(1491,9261364533069014925476),(1492,1135032458745126981),(1493,11363649242107861958661),(1494,227055460081702),(1495,188023401275411),(1496,257522057164172478927826354196),(1497,62870636594536924620849285),(1498,1720545490481061935),(1499,1144034165945630846),(1500,7464543298107294409687738402742352),(1501,53199119357155448965939336),(1502,6383334645811997974663),(1503,1585329197751640141),(1504,111225344855152483168288847),(1505,3137817),(1506,194072325898302),(1507,107599010140684363347304516),(1508,1400689310483333182),(1509,1585335794821406800),(1510,208924121587772),(1511,14020097521898996146236),(1512,9003002018649834405909),(1513,564567156693471044646867304605),(1514,208915598762076),(1515,12987016794579311231025),(1516,1711436584052031547),(1517,9408965508355497582782),(1518,136353871487108),(1519,1720444884831576111),(1520,18790916125),(1521,1720444882952527919),(1522,4949452701895914736453497207259144),(1523,307042983687519092713074475052),(1524,13429788193594314162225),(1525,1603340298196131876),(1526,1139542110049312935),(1527,20804149295),(1528,14020966716625669029933),(1529,14020088501504192159789),(1530,208915598639163),(1531,13208337187768711766095),(1532,20804558910),(1533,1135029716073300092),(1534,13134568226422474448964),(1535,119687567288490562035482690),(1536,20605184100368234123130393486312914948),(1537,210015244607582),(1538,881516070503235683983752314957),(1539,9003002018100078477460),(1540,14094897809210108289103),(1541,51682885672980),(1542,175930384293947),(1543,940942028867007175288410374204),(1544,108312969494662),(1545,1026940575633997924),(1546,7708216907519667890909368912805932),(1547,170428396429350),(1548,3514388),(1549,108210298305266000442286118),(1550,14093884496543492988990),(1551,1603340298196131908),(1552,1720444884026376251),(1553,5111771402567281864138860839272596),(1554,2271899778577775274351287710793772),(1555,981902380337037398),(1556,32644834507279763107323974),(1557,1711471770773463132),(1558,9408947493957323702462),(1559,136349911851069),(1560,9076798001594171441302),(1561,8523317268),(1562,14093884498193834369118),(1563,626471413061253001856599474333),(1564,1265568675265019912),(1565,468427692124020744),(1566,14056905430107817787460),(1567,73752887684684622807072900),(1568,4612194980717128286268),(1569,1441220607819104301),(1570,4686035998008270356540),(1571,1026940575633998021),(1572,604183655986736918782690312340),(1573,2941239),(1574,197366498344998),(1575,122408425186410819356295234),(1576,4161060872),(1577,119688342092277903713206338),(1578,4685909895568832315421),(1579,1004420928631717972),(1580,13208364209916567396439),(1581,8744765618765524730012),(1582,1080987069898653895),(1583,1585335794821341201),(1584,1585335794821480477),(1585,436900846270316552),(1586,1032479775865302696979031826500),(1587,959366236432547868),(1588,69823015329840),(1589,7859209291242790887558),(1590,1711436585126035547),(1591,9076770979996205965510),(1592,9002857887516692086932),(1594,74357498236005667501834374),(1595,4990007617582793537149608108097598),(1596,3579091739247865643028),(1597,1144052860663341242),(1598,69823657410009289765077124),(1599,66498484090639526938181777),(1600,20937876497285489741964483696322510914),(1601,7674638264415596716172),(1602,6493974569610130817159),(1604,1144046262788169902),(1605,12987985065750416711748),(1606,2293767),(1607,7221260807318735326679160785829892),(1609,13134644787616005505101),(1610,111225344864159681416142893),(1611,130307430326404),(1612,4685968444013859700798),(1613,108211847831768195333365839),(1614,311992929976338370547801489474),(1615,170431214927919),(1616,170431214927879),(1617,51509735027119074660946957828498800644),(1618,13208337187768711651407),(1620,1148538315999994054),(1621,13577312605488242360365),(1622,616568497283720817802066059390),(1623,9408961004756541432034),(1624,1711436586065690677),(1625,40546017948455235769150623125876261015),(1626,1585329197751713884),(1627,193520556818449),(1628,4685968444562810060859),(1629,9187451443338951557268),(1631,940942028867029693286547226677),(1632,188024743510103),(1633,309519165813126866775161995317),(1634,188023401275474),(1635,1002765588071216758497387053122),(1636,609136020532996765652402487430),(1637,13134590744420476936269),(1638,1612350795918622799),(1639,9335065929974743187652),(1640,4612122919274464075836),(1641,62870636653085369849487496),(1642,76473782561666368001245357),(1643,73753367372096930460377261),(1644,463926292795244582),(1645,9003074085041173471396),(1646,1121526065091354820),(1647,9076770979996407218326),(1648,815243902068105350),(1649,959366237707739270),(1650,13577600837514064396392),(1651,1121527164602982497),(1652,14093884491595489370191),(1653,33249297426094277889024070),(1654,14130714927699797540944),(1655,1616862093402554430),(1656,13134590746619634556964),(1657,436900847076204631),(1658,68725987041367),(1659,563012082338471996),(1660,1711543788650594349),(1661,1531276106215890964),(1662,75566940623003906559590578),(1663,20804059155),(1664,169328817643540),(1665,9003002018649834406021),(1666,9187469459386929922181),(1667,175930249560117),(1668,18791178293),(1669,53332018757661),(1670,572025877857533981),(1671,9187528000683587739782),(1672,1531277205324726301),(1673,188574767784023),(1674,1148555359436914863),(1675,9076798003793396162695),(1676,9335097462319832473769),(1677,1144046262788145329),(1678,8302034753247350751377),(1679,9408911461862038323398),(1680,175929444180013),(1681,8191295734861366821014),(1682,8523368657784919343254),(1683,9335178530960543547549),(1684,2150175605558518084890695901233196),(1685,9335065929974743187604),(1686,7708197100478707265419444872511524),(1687,9076770979996205965462),(1688,76473782561670216627486877),(1689,9002984002601856114836),(1690,71939646596776409890603142),(1691,13208377724013984366662),(1692,4161241138),(1693,9408852905719624155286),(1694,14130701413602044952646),(1696,8302007727800557535380),(1697,9076798002144061571207),(1698,1080994217999245484),(1699,999917878962151559),(1700,1121518367436087431),(1701,74356907868128915443753095),(1702,5152341178370962201361577613508743),(1703,9076838537839242788999),(1704,76473561187228334476247204),(1705,9076770979996205637767),(1706,71637304344289428509073540),(1707,9408970018003512787175),(1708,2293777),(1709,74357129229057803783684231),(1710,4564057206446336809721012212007047),(1711,175930249560093),(1712,9003002018649833898131),(1713,13577312602188096593959),(1714,8302034751047790600349),(1715,20804788274),(1716,20804788277),(1717,1657386792662138897),(1718,1135039063399170237),(1719,2695489),(1720,15680241429891399680048),(1721,1139534415213011140),(1722,314468809833471633322033012780),(1723,604186074354943536044875022504),(1724,4686036005155297280085),(1725,15385147560759206117436),(1726,227055460081726),(1727,9335133486711153532949),(1728,17614238568165740802326436309092384812),(1729,131957436235919),(1730,563017030140936221),(1731,4169432588352093732872),(1733,13134550210374361849892),(1734,8449563661043385147557),(1735,9335097462319832539309),(1736,76473118411324069772697733),(1737,238052790648870),(1738,170982581944430),(1739,11474370266987869544486),(1740,20605184100368234344513846969725632540),(1741,14093884498193632993367),(1742,7870515798429769397531877688434732),(1743,8892398122548000759940),(1744,193520556802065),(1745,131406002446470),(1746,74357498236005668575559814),(1747,1148554810352263394),(1748,131957302001805),(1749,1711436586065559597),(1750,999917878961823879),(1751,999917878961578119),(1752,3969686470582679748221268326546125840978395172),(1753,1720444884026613847),(1754,2576128491667288936085707345477676),(1755,1013429776952729733),(1756,1022438075987951764),(1757,193520556818509),(1758,3969679664935341329451999059053977205614166060),(1759,30830043577577798159613956),(1760,12876304794493026664514),(1761,262463237744553761983627837444),(1762,1747451633954234372),(1763,382840057213919282),(1764,5152328797761643523430703074508974),(1765,25703202876),(1766,13577312605488242499632),(1767,3579078225700204462100),(1768,136905774579814),(1769,1008926177124515936),(1770,262470492037476332790507159556),(1771,116558701961237),(1772,8744747577974843482260),(1773,71939646596761015184359593),(1774,549710667369995814319500083332),(1775,6247229765882061438279230744051718),(1776,8560329705974398263431),(1777,119687567288493311217205314),(1778,8744770122914773704864),(1779,262470492295739758674184388614),(1780,20771337592410081520240228794185924652),(1781,1148550411634647206),(1782,9076870068535266394247),(1783,1878056576125411410),(1784,14093884498193834369086),(1785,314474552821451150513901420582),(1786,13208364209916567281715),(1788,12101532543345400348740),(1789,116561924366485),(1790,69825498636358),(1791,12101960390808498249808),(1792,9335065929974877429893),(1793,13208422760010325221463),(1794,262470492037476332793527484460),(1795,1315079681447600149),(1796,13134550210374361653293),(1797,1842030525804879918),(1798,15237582618667923464254),(1799,8707908163813708046500),(1800,2535563670948496279326199804018734),(1801,8117540287062857916573),(1802,227056064061522),(1803,126457663250599),(1804,18777597050402363529304283675741339692),(1805,69826371133527),(1806,29058646069),(1807,572025879736934453),(1808,14647106646730057334788),(1809,1585320400853270605),(1810,311994441502547770308997775426),(1812,32040297616812779986280454),(1813,1477237858758156356),(1814,1477288986652958799),(1815,1819524075560099884),(1816,945894393560867997995703517246),(1817,15385147574503235821645),(1818,139654621692029),(1819,479138676634410564464328488649847200038956),(1820,13208422760010325221414),(1822,111225344837124888237309997),(1824,1531279404482338836),(1825,1711436586065633325),(1826,1711436585125773371),(1827,111230030337156604477898832),(1828,210015244730478),(1829,2150158273491163044394182490865668),(1832,1387164214124453908),(1833,555401969594952438438998576675246869856304),(1834,9003096605238333579460),(1835,54407786769205916978675764),(1836,1441203012210237461),(1837,1819512527802286124),(1838,2150173131189928839054456693186604),(1839,631425893006340754539971584148),(1840,1135026966690889852),(1841,1035947774888738918),(1842,463926293131092053),(1843,9003096601389706879145),(1844,119860593524904),(1845,1148522920823586978),(1846,1711436585126035509),(1847,1387176309222187044),(1848,1531274456545771597),(1849,53175367061162517051409064783857729542),(1850,1819512527668027438),(1851,92369446740029),(1852,1008905279020638229),(1853,114859316620739711664037924),(1854,188022327492615),(1855,13134550211474074664996),(1856,311998672742916423160309596226),(1857,6494042131851214160008),(1858,783720904035377307),(1859,626464157218677832465591206033),(1860,981897982155915292),(1862,1387164214124494893),(1863,9371648620262064889941),(1864,1324114369768120326),(1865,1396277519539396614),(1867,6641507992001781465140),(1868,1878056575655624724),(1869,1842018981268070406),(1870,32039855016569794759639046),(1871,12101532537847171039300),(1872,14093884496544566591535),(1873,115464222261428487344062511),(1874,2535563671855448907461399987404804),(1875,616568497025439369822693802118),(1876,5152341178370962201361576002699430),(1877,136349911523349),(1878,56825896815999337094086789),(1879,16644177929),(1881,74357830281905344559308966),(1882,1117016417277452433),(1883,47834460618772),(1884,2150190460838878828989552433397799),(1885,136355616923772),(1887,69825498636373),(1889,170979897286676),(1892,9408654724793481052317),(1895,3023169),(1896,262470492295739762522475110406),(1898,3791573154987085814224382742841488116881571861),(1900,111225344864161882049978405),(1901,1002799137054100239357063610372),(1902,1540401515654209543),(1903,508963389251969103),(1904,563003285440184340),(1905,188029843726418),(1906,172884213794315999365151217887529065201710),(1907,313089687773344083707399997821014862479412),(1908,1013431426018943123),(1909,17614380569791767223545517527871799358),(1910,24763678768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715732,get4 s2715732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x235407f80650b65 0x10143c28aef1592 0x231c1f382930bf6 0x402149c0311156) (w 0x1adc45b45b39872 0xc445a88a90bf7 0x1ac445c42938526 0xa4c329c2cf0bff)) (q (w 0xa4e01888a9116a 0x3b545f781db0461 0x1dec57782e505c6 0x35f43c887450eba) (w 0x1c8418f896d085a 0x18474d86d306aa 0x354200812700ce 0x11d424383e70192))) (q (q (w 0x2b944b58ee2824f 0x101c773877b0803 0x25b645a83e7134a 0x131c5fb817b1cad) (w 0x3fc03083431bce 0x1e3456487c90fca 0xc143ca842d0f22 0x65428883e712da)) (q (w 0x9e413a860b1816 0x121c0938ec311aa 0xc5c530412788ea 0x22a4329812682f7) (w 0x22a446385fb116a 0x49e01888b50526 0x3b9c3bd81950801 0x22d41f384031be6)))) (q (q (q (w 0x3a9c01e8e9a8803 0x162c0d586471606 0x22b42868cdd0a56 0xbec17e8eeb06aa) (w 0x231c1f3865b0802 0x22d414986330ae6 0x200426284c7024e 0xd3a093c4250062)) (q (w 0x49c2fd42938ec6 0x49e01888b51152 0x22a409385ff1169 0x22d445486530062) (w 0x1aa445b41278062 0x3afc45c847d0803 0x17ee01888b5024e 0x12ec35485fd116d))) (q (q (w 0x3afc45c83e71716 0x22d409388c70bf6 0x93c0ea40318062 0x138627484e0824f) (w 0x9d22fdc3031415 0x1e3457787c91bea 0x3a8a2feccc50f22 0x95c14045ff85a2)) (q (w 0x3fa4b6c0310f2b 0x16e4038498580c2 0x282e1918868934b 0x2b4e263832919d5) (w 0x32c256bca871299 0x175c54c4adf8bce 0x5346c186a695ef 0x5fc5d281b8966b))))) (q (q (q (q (w 0x2d8e4c882609697 0x2dd63a7872f1ce5 0x25ac37b8a110679 0x35c4b387250e5a) (w 0xc45bbc2a3067b 0xc44b686b115ae 0x184430e852a974b 0x30e63af877e8c23)) (q (w 0x3a025cbccef172d 0x255c21682cf072e 0x1c944b7896b0846 0xf9c46186cf12ce) (w 0x2c0401882a3174a 0x39444fc4c738062 0xe5c16482cd140a 0x25d45a386f106e6))) (q (q (w 0x342475b8b371816 0x35c6e7892311b6 0x31cc48a803107ce 0x7b42da4c87974a) (w 0x2dd65ba88169923 0x1bbc164847b02bd 0x373c75f8975168e 0x91406b8d09166e)) (q (w 0x1444639891511b6 0x2e9401883e7190e 0x2e962e089f882bf 0x31ce243847513f1) (w 0x1672643cac91a11 0x180c1d04935926a 0xe864248323129e 0x161a56ec2d715b9)))) (q (q (q (w 0x4aa2c3c067045e 0xb346c04ca78216 0xe5c25d829f052e 0x302c19e8975168e) (w 0x1c246f1433d966e 0x32f63238ea6966f 0x33ae19583291ba9 0x2692677c9cb13fd)) (q (w 0x8bc17249a5863a 0x1b9637282e09a7f 0x1e5a6c0c0910151 0x1e5e203840505fa) (w 0x101c20284930859 0x28144e08a8301b6 0xf9c13a87330e72 0x26ec69f40db848a))) (q (q (w 0x2b2407e4493879e 0x984297806c9377 0x3a64378452f81ae 0x373e06b8c0a9b13) (w 0x36a6f3c2c91cb5 0x259a06dc4c5059e 0xb34502839f053e 0x2d1c37885550592)) (q (w 0x3f425f8df392ea 0xc406b80da9beb 0x1aa448b88c30cea 0x373c4b6815f0d6e) (w 0x37cc07e4df78062 0x130425f88df01ae 0x57c354803107ce 0xc46e78df712da)))))) (q (q (q (q (q (w 0xe862dd83a082bf 0x35c46383e71be9 0xb1c4ba4df39b9e 0x65418e8b3c9beb) (w 0x43a6fbc54f0a9a 0x389e2ed83b10766 0x302a6d1cda318e9 0x4d40984c0b8982)) (q (w 0x38fe04a81d49c77 0x393649085611285 0x3542727c0530aa5 0x17642a74d518c72) (w 0x395e3d484ee9ca3 0x394272dcea90aa5 0x3c632581d501e2 0x39462e785d1176d))) (q (q (w 0x2c9a11bc2371575 0x1c0c649e993d2 0x26960ca89a4964f 0x336a16bc2d71cd5) (w 0x2dec6784cdb8ac6 0x39ae3698e7496f7 0x22aa5d2c5c31749 0x368a739c5b919ce)) (q (w 0xc140134e81800e 0x3a2e76782e0804f 0x386274ac2291ce9 0x27a454e4e198b7a) (w 0x2fc23483fc93d3 0xb3c16f8260817f 0xcc53842df848a 0x11a62248e0087fb)))) (q (q (q (w 0x2062538c5611995 0x156c0e4481985de 0x28262258a088393 0x16fa665c5d71c4d) (w 0x15ec2c145bf8af6 0xbb61768cea8b07 0x306a675c57d1c31 0x157c4244c1b8332)) (q (w 0x38060018e929093 0x32e21d0c55f0741 0x156c5bd42d385a6 0x20362b0880c96f7) (w 0x394a563c627158d 0x2fac6d84cb985d6 0x31662ae8c5897d7 0x2b1a5dec1511779))) (q (q (w 0x22f465c4ac785b2 0x32e6354889e917b 0x2e8440b860b15e1 0x223a578c5bb13fe) (w 0x2e8665c86b71816 0x24fc45c8df3122d 0x15fc3074c0b8d52 0x108c06d8aef0b02)) (q (w 0xb3c1f382451b9e 0x302a06dcebf118e 0x19c081457f8d6e 0x302e35b88a88c1f) (w 0x15fc33a80db1d7e 0x227a2bfcba104fa 0x1ab44894ba18d62 0x37cc6d8c94b1973))))) (q (q (q (q (w 0x15fc49b867501b6 0xde206dc57f116a 0x188c347407580ea 0x373e33a8eba86f3) (w 0x20026f9c57f1135 0x38662bf894b059e 0x24dc70c84c51145 0x15fc4a582cf11ae)) (q (w 0x3866625853e9147 0x15fc45186ab1285 0x394e50f86ee9c4f 0xdc07882b518e1) (w 0x24b40c1850d14f2 0x15642b0855f1242 0xffc7138df312da 0x18f42bf887b126e))) (q (q (w 0x3c206dc8a301b6 0x27a4171457f849e 0x228e33089f88c7b 0x227a4f4c0d11069) (w 0x182c59e4c719d7e 0x31c444749bd937a 0x1ec69f4c718d52 0xb64554407b879e)) (q (w 0x31c444d43cf89d2 0x15942eb8cae9553 0x1adc5544c718a1a 0x43e108810e9553) (w 0x1cda108c3d50f69 0x2aa444d4df38fca 0x25ac3798edc9553 0x1d143a48e2792de)))) (q (q (q (w 0x171c5e48c9e9d27 0x3afc45c4bc9859e 0x36c73c86a901ae 0x3a8e554827d0d6e) (w 0x3afc753c6ab1295 0x8a41cf4ea99226 0x3a8c7544eb1845a 0x36c06b88b49d53)) (q (w 0x15fc1384eb79d46 0x3aac75f82bd1296 0x143468c8eb70306 0x157c490892d0c72) (w 0x244c75489430ac2 0x156443d80db0186 0x3a8c49b8aa912da 0x20ac1bf82108aff))) (q (q (w 0x42c22887a30a0a 0x54c4a1812d0266 0xb3c40084b91b9e 0xaf425586ad1296) (w 0x30c1ff84251d56 0x3adc2bf8ea301b6 0x8461038dbe81b7 0x5ac44185cf1721)) (q (w 0x1d4c6f3457f82ce 0x25b635a889a9003 0x256c34b8c091495 0x1ecc40b8dbb1806) (w 0x98a34bc2ef0c0a 0x258407e4a4b8e4e 0x2aa671782e292c3 0x2e4624e84ad1cd1))))))) (q (q (q (q (q (q (w 0x300e07183f51401 0x106a604c95301f9 0xc540918dcf806a 0xb8c74a82e49d47) (w 0x4ca754ce2f1d2b 0x28a75bc07701d2 0x4fe085813f1b6e 0x13646dbc0910299)) (q (w 0x16ac187852c9d7b 0x12b43da463b8c76 0xf2434b4ebf893a 0x130421584f307da) (w 0x2b244b586978f66 0xf0c2f74ec18dde 0xf3414986f49d8b 0x38ba149c60f00ce))) (q (q (w 0x6140914ec7845a 0x54c09f4ecb8a1a 0xa9438a413f80ee 0x3b1c1734ecd8532) (w 0x163c7624ec785c6 0x27f26d9cdb306aa 0x29c43b649fd860e 0x3b1621587f307da)) (q (w 0x3b4e4b584c10736 0x147276ac37b0631 0x6ec73a4ed7803e 0xb920ddcea91d8e) (w 0xfbc6df4ea9844e 0x2eb44d289d69d8f 0x38c3cc4ee391da 0x2a260718a889dcf)))) (q (q (q (w 0x1bbc775c96f1ad1 0xb547634eef81fa 0x25ac6be8bad0856 0x1adc3ec4ec7918e) (w 0x3bce35489169de3 0x13d419283730695 0x27e438483c1033a 0x3bd625d84bf0e22)) (q (w 0xa7c13281d905cd 0x1cec77a87f29def 0x1c44384819d0002 0x1aa449f47f3918e) (w 0x14c477b87f31deb 0xb34164824504ee 0x1ecc1408ef30846 0x25bc4b587630e9a))) (q (q (w 0x1bd437b8ac9140a 0x3bc407e86f10dde 0x265c7714ef19dde 0x52a771c4c112d6) (w 0xe9c1d282231d0a 0x267a742c3e1074b 0x22a407e86ef1dc6 0x3bc445a856d0d6e)) (q (w 0x8b416f4ef184fe 0x1c247004ef9853e 0x106277dc7110da6 0x5c1794efd87ea) (w 0xc5418783670026 0xd3c17f8e4a9dff 0x1843694e4b86a2 0x18419289629e03))))) (q (q (q (q (w 0x3b1c02288ec9e07 0x23b6260896b175a 0x2eb66df803f0201 0x3b6a545c4c11515) (w 0xa5473a8eb71512 0x7ec4f78151121a 0x1e8c41281511d0e 0x231c06380d30186)) (q (w 0x33c42084b110d6 0x1adc4888ef1059e 0x2bbc34b4ec78502 0x1a5e2988d691a26) (w 0x344c76dca591439 0x3c1626082cf1ad2 0xa0435a86971d8d 0x3b1e35b88e48d2f))) (q (q (w 0x3c1434b80db0502 0x22ac2b0883a8d2f 0x1455e8023003a 0x10ac192860507de) (w 0x265c4b588a10e62 0x13cc3d58a530f4e 0x275a55ec4c10792 0x22844578ed31ce6)) (q (w 0x275e4cb896b0982 0x36c35b8abd1151 0x1e9c4ae89d6957b 0x13041e484f30f52) (w 0x1adc4548abd019a 0x1a5c1408ef11662 0x252a34bcdb10503 0x33c42649d78502)))) (q (q (q (w 0x23c16c8222957b 0x3a1c2ec819f0466 0x175c77f4db182a2 0x12e42b086a71242) (w 0x1e8c4c385b3058e 0x261e17d864b00ce 0x261c4158db11135 0xfcc43d89430792)) (q (w 0x114c500841b07ca 0x199c27580c3084a 0x3bc434b8abd0962 0x1a5e06d88f113ae) (w 0x1a5e34b82811d4d 0x27bc03f82c71d09 0x27140cf8e750142 0x23c0e181fb0466))) (q (q (w 0x1b4c41781511d0e 0x220c02d806100ce 0x1fca4c3c8df127e 0x9dc16482cd1a42) (w 0x1d8c3a687b30846 0x1bdc564896f12d6 0x261c08086ef0dea 0x251c122893f0a62)) (q (w 0x227c25886b7122e 0x30c34b80c701a6 0xa0477880cf10a2 0x1a5c35486970d6a) (w 0x261e35488f48fe7 0x1a5c14080db0fe6 0x2bd23f9c8b50d2f 0x1fca4ebc49d095a)))))) (q (q (q (q (q (w 0xa061408697133e 0x1fce26283ed0855 0x3a1a4cfc3ef0855 0x23845ff4abd82a2) (w 0x206a5ffcdbb09e6 0x36c644c8d21845e 0x4a739c08b0145 0x1f72742c37b074e)) (q (w 0x162c5b547dd873e 0x3a1e31c8cda96d7 0x3b4e07e8a771a01 0x2d8a1aec24506b9) (w 0x1bc43778a0512d6 0xfcc3174b6381fa 0x1ffe3ff834e9de3 0x386236dc2450db5))) (q (q (w 0x386659e82770c12 0x21ba783c067105d 0x3862784c16b1b4e 0x370a4dec9bd0c1a) (w 0xccc2ab4dc38496 0x375270cc5db0346 0x33145d78ccd07da 0x3c3605880ee9e17)) (q (w 0x224a1b3c36705ed 0x2972787c8990abe 0x1c44b7896b063a 0x314408081950dde) (w 0x3c4e24184f49e23 0x3346004f158782 0x3c6606286cc9e2f 0xe8642486050741)))) (q (q (q (w 0xb9c171822d1bcd 0x3c4e1e28f129093 0x397e25880eb1cbd 0x349a6e0cdc10929) (w 0x268a5b3c4b116ce 0x222278dc5bd0652 0x3c7627984f108e6 0x285a78fc3c106a9)) (q (w 0x3c864248ecd059a 0xc7c7624f238e32 0x3c9601f86cc9d8b 0x3c9e2be8c59124d) (w 0x391e2bd857d1c8d 0x2dbc38782070fa9 0x21223eacf2718b2 0x7c1864b6f9d9a))) (q (q (w 0x2122793c34f0692 0x3c8a794c7191cea 0x31c1464f2b9e26 0x25ac5d74f2d81a6) (w 0x1824213853a9e5f 0x290c0b88ed6884f 0x3cc601285189daf 0xf841be837b0a49)) (q (w 0x3cd643a8ecc9e67 0x1b4a591c3f31645 0xd32650cde71942 0xcac21740238046) (w 0x3f443a8b6e9e6f 0x3ce61768a1a96df 0x1f0c4cb8e030d31 0x1941a64e038b76))))) (q (q (q (q (w 0x32743ce86cb0602 0xfb42be839d0996 0x10b44638a1b085e 0x2ebc19187c316e6) (w 0x3b745b74b7392d6 0x3b16762842e9dbb 0x2cee43a8b3b0da5 0x9c279dc3830d1d)) (q (w 0xe8444f45238a46 0x224c4d588991e7b 0x1c7279fc425111e 0x3d0e1188f418db2) (w 0x3cfe44d86a91e7d 0x9d27a2c6b71135 0x109e30684271896 0x3c8a625c96d1e7d))) (q (q (w 0x344c6604f3f8e9a 0x312a52dc4c114b6 0x3b040804c4b9e8a 0x3b06167889e9983) (w 0x26da660ccc1113d 0x2bec44f89ab11da 0x14c42128cc100ca 0x25b444786a91896)) (q (w 0x23b644d86b71136 0x2bee2b0830318c9 0x312e49983c91c8d 0x31961f884490879) (w 0x307a660ccb1115d 0x17445d14c1f8606 0x291e52384049747 0x1a62723c6bb1289)))) (q (q (q (w 0x1cbc4cb880915be 0x91413082df0e4a 0x348c28242df8cb6 0x2cc52f4adf89b2) (w 0x5240a6841d07c6 0x3bfc26883f30a0a 0x297e18a830f15be 0x31021bac3750b39)) (q (w 0x5bc675459d890a 0x25743e48cf118b2 0x197421687890f1a 0x163433e8e450c0a) (w 0x1ff43db8c930646 0xb540cc8b9695bf 0x153c5af854c972f 0x348e76785f296bf))) (q (q (w 0x22aa722c3230ffd 0x18ba7a3cae30daa 0x20827a4c16902d6 0x25745fe4f4b80ce) (w 0x3d3e1818bfc9e9b 0x3d4644580db1119 0x1a727a9c3db1cd1 0x102a7aac4c30b82)) (q (w 0x2b2406a8103003e 0x7e3d489c10f66 0x37e2591c49f1645 0xab41ae4df98abe) (w 0x175c1978d1e9eaf 0x40400e80fc9eb3 0x66c19589bc803b 0xa9c14d8db49eb7)))))))) (q (q (q (q (q (q (q (w 0x235400e828c9ebb 0x1d143a4896f0de6 0x40404d84f29ebf 0x3d866be86ef0f4e) (w 0x9e400e8f250201 0x1ecc5778ac911aa 0x3d8425f835518be 0xa6c1138711073e)) (q (w 0x33d417182e5054e 0x317c01f8dd49e4b 0x9e425f801d0202 0x35f437989cd11aa) (w 0x1d143a4874d12de 0x1c4262fccf51e4a 0x1b0a6eaccf917ea 0x6e2792c68f0cce))) (q (q (w 0x3d860c2852b005e 0x191c28685650a99 0xe6402b8dea9ec7 0x3bfc25184189ecb) (w 0x1904635841c9ecf 0x3dae23883549ed3 0x25dc5868bf51c21 0x190c0758716961b)) (q (w 0x1884316843c8e2f 0xbd417b843c9c23 0x1dac3fa80189edb 0x3dbe236847d090a) (w 0x14aa34dc69b0e89 0x19742df4f718aca 0xc8c0414f738cbe 0x3dd667585ee8107)))) (q (q (q (w 0x2b7e2ae850915bd 0x324c662845b0fa9 0xe4c4ae896b0f86 0x4043ff86f10dde) (w 0x1574284853112c6 0xaac6f4445b8646 0xd5c1bd8dc89bd3 0x25ac4ce8cc49b93)) (q (w 0x3f437886ef140a 0x5ac2a94f77819e 0x137457a4f7982ce 0x15b42854f7b89c6) (w 0x3dfe2b9850a9efb 0x3a1a0afc15f0a15 0xf6c6b24e878b46 0x59c0088da49acb))) (q (q (w 0xdcc74f4da582d6 0x3e061bb848e9d3f 0x14124d4c9a90991 0x5947074f8387b6) (w 0xc841a44e0f82d6 0x1502652cca51f0b 0x10127c3c19b064e 0x1d943e54f8987d6)) (q (w 0x3e2e1d183388ecb 0x1e0e0b581650f05 0x272e66689cb1ea9 0x3cac39f8b551945) (w 0x30846f8822d0c0e 0xb8c46a898110e6 0x1bd440987ad05ca 0x21c442e874b0e6e))))) (q (q (q (q (w 0x15cc43d4f8d859e 0x21fc43686390a4e 0x21cc6108df10b06 0x16ec42e816b02ca) (w 0x9f442c4f8f8b16 0xddc22c8f291f23 0x273455084f310f6 0x3e3c40b88150e9e)) (q (w 0x21747c687e50bde 0x16ec42a82cf10e2 0x37327c6c55f0792 0x180c4d74eed9dda) (w 0x8a47c684c31396 0xf2416785bb1dda 0x1e0c2da49af8abe 0x15cc35489cb8a4e))) (q (q (w 0x5ac0b281c50c66 0x5400588d89f1b 0x2f044fc4f8f8022 0x3e4e35488829783) (w 0x3e4c43d4f958982 0x540058777135e 0x3df42a749af8022 0x59c008800b002a)) (q (w 0x547be4f9782d6 0xa3a7ccc0110016 0x3e5c7cc8f790d52 0x3e543ba8649135e) (w 0x4400580150bca 0x3e4a4d7c87b0396 0x191c7cb85b90d3a 0x1ddc4ff8f929f2b)))) (q (q (q (w 0x13cc3d389971f2a 0x440058015135e 0x142a4d7c87b0792 0x2c00a8f9384fa) (w 0x3e5e42c8f958022 0x341c3a2896f0845 0x26be4d7887f1f37 0x2c4d78f9310b1)) (q (w 0x26be43d8011002a 0x5ac0b4869f1061 0x3de414783f10c6a 0x191c0e5816b1062) (w 0x2c00a85e51efa 0x21b27cec86f0022 0xc7431b8b191396 0x11f45808f7910b2))) (q (q (w 0x220c354887f1f32 0x17947ce8863059e 0x191c0b58165038a 0x7164d78f8f10de) (w 0x21bc0e28cbd0a15 0x59c008800b002a 0x1b320e2cf8f02d6 0x378c03287451e5e)) (q (w 0x1cc476f87ff1e52 0x21741668f5b19ea 0x33dc19183c910e2 0x21fc2af8f970546) (w 0x3e3c4fd88830d52 0x32ea42ec1c5135e 0xc64051814b023e 0x21543d08f8d02a2)))))) (q (q (q (q (q (w 0xebc3ff805b00ce 0x10f41ab831d1f16 0x288c27388331412 0xfc47a48659048a) (w 0x2c043b586350896 0x1aa443f855f0792 0x1dd432482cf1106 0x4400a800b10ba)) (q (w 0x17944d782c71f1e 0x3e3c7c881c50a62 0x4400a800b0a16 0x11f457d8e56823f) (w 0x3bc65d41c58792 0x216463382709067 0xbf42c9895890bb 0x21be2388c6c90db))) (q (q (w 0x28144ae82171755 0x27dc13a421782e2 0x436086842c90e3 0xa3a4d7c4d51371) (w 0x2b942a789cb8d62 0x154a511c6470aca 0x59c2f2854f1396 0x21ac32381cb02d6)) (q (w 0x2c00a8f7d023e 0x1eec7a7416b8022 0x387c3bb47bb9006 0x44005801502d6) (w 0x5ac358888282d7 0x3e543cc811f10d6 0x44005801510fe 0xa8c154885c82d7)))) (q (q (q (w 0x5940088169052a 0x47c35b886a82d3 0x8bc173411f82d6 0x1c5e253871682d7) (w 0x2c008811f11b1 0x113421e411f802a 0x155c3bb485d8c92 0x217446c4557832a)) (q (w 0xa9c6f349cb89aa 0xbd44e54c679092 0x1ed24e5c11f05ee 0xd941ac835f0d52) (w 0x193457e4c6d823e 0x3cbe7bf8a609caf 0x2a843d48afb1826 0xd7c17c844b0ed6))) (q (q (w 0x3dbc2f2836506b2 0x18dc3b7811f05e6 0x374c17b82f51cae 0xd7c3da8c6d1396) (w 0x304e08f835906ca 0x31b62258b010ed5 0x2bf272bc6a911b1 0x2bf632682f705ea)) (q (w 0x31b446c4f6f823e 0xd7c4e58dd31ede 0x1e6408f836506b2 0x395c3b749cb9826) (w 0x16e42ab49cb9396 0xbe450786dd13fe 0x1d144cb811f05ea 0xf4a2abc2cf05ca))))) (q (q (q (q (w 0x3a8413c8101003a 0x25bc4cb86f31302 0x1d143a48607049a 0x93616782e510e2) (w 0x235413a80611b85 0x1bcc39a8101003a 0x25d413e879887a7 0x12e47b6844b0ed6)) (q (w 0x1dc41678649023e 0x1532609c50b1396 0x27fc2dc87770ada 0x47c17a82f90d3a) (w 0x370e1e9881098db 0x155c116822918da 0x1924167850b1826 0x272c3b882e90e86))) (q (q (w 0x121c436455791b2 0x32406a86d290db 0x153410d85e09397 0x112c65d421b8aa6) (w 0x31b622484189827 0x106272bc07d0251 0x27e2750c635094e 0x3dbe2408471097e)) (q (w 0x273c155816f1cdd 0x3de616e83d29cdf 0x3c2e4b587c31e15 0x3cba7bec57314c1) (w 0xbcc17c85e50c66 0xd7c2ab8c2701b6 0x3cbe08f836506b2 0x30e61e48afb1871)))) (q (q (q (w 0x155c613874302bd 0x47c1b2835906be 0x57e79787690ac2 0x1c6c67882590cf9) (w 0x282c3e2895d12ee 0x966284858d0cb6 0x25dc3f28579197d 0x2cf4399873712ba)) (q (w 0x153412285b904ee 0xbd465e856d032a 0xd941af8557184e 0x16342b08f930f32) (w 0x18d433a8f7d0ed2 0xbcc1ac815f0ed6 0x15e62f282f9023e 0x15e43bb8e1515bd))) (q (q (w 0x155c61382e90c8a 0x3df43b4836506be 0x57c3b586350cea 0xbe408f82f306b2) (w 0x3e4c3cc82a30bca 0x1ddc32385788e37 0x1da438d877104b2 0xbe42f286751efa)) (q (w 0xd7c2ab8c2705e6 0x1e6408f836506b2 0x57c3b586351f26 0x15e6354877084b3) (w 0x10b43c88aef1ad2 0xa043bb83230f32 0x309c7c982590ede 0xd941ac835f0aae))))))) (q (q (q (q (q (q (w 0x113c6674259823e 0x3a84419471b9ba6 0x1845b64833889e 0xbfc1f78de30d9a) (w 0x20c30481d3060e 0xf24191858d0ac2 0x1842368a569417 0xd54061828d0842)) (q (w 0xbfc1838edf1416 0x1824174874303a6 0x16342b083ed07de 0xf242ab8c270646) (w 0x3df43b488331ba6 0x1dbc2f282f90c6a 0x3e4c0af876b04b2 0xd641af82f305ee))) (q (q (w 0x17ba0e9c11f06ca 0x374c1e482771be6 0x6542a685b91066 0x1ddc3238cbd0ada) (w 0x1da42b0858d03a6 0xbe42f2876f1efa 0x155c17b82f505e6 0x47c1b2835906be)) (q (w 0x57c3b586351f26 0x15e20e9c2590c1a 0x74c140877713f6 0xd7c2ab8c271f26) (w 0x1c6c08f836506b2 0xd7c179836503a6 0x1dac08f82f706b2 0x10820afc50b02be)))) (q (q (q (w 0x57c46c41d3894e 0x9662698d4282bf 0x10b21f7c4cf1a85 0x19b477845798c0a) (w 0x1d3c5648b6e8e37 0x181430185fa9067 0x282e31488308bf7 0x185431183811e75)) (q (w 0x2b7e2fd867a8c2b 0x20ec1c880410ea1 0x11ec23783c90efe 0x31c36547518606) (w 0x235421180048d97 0x384c45c4b6d918e 0x4344b34cbf91ea 0x25dc73d410d87ce))) (q (q (w 0xf6c5db4ccf940a 0xb247b74df387aa 0xb8c27a84f303fe 0x2cdc4cf4e1385ce) (w 0x163c6144b379c02 0x20c36684bb0eda 0xc8c72280611dbe 0x1a5c06989310a12)) (q (w 0x241c1e48561018e 0x2c7446f893f0896 0x22e435b89170cea 0x163c06b88f48b1f) (w 0x26fc201458f9172 0x252a4dfc9c112ba 0x120427a4b2b9656 0x2e8a700c3c11853))))) (q (q (q (q (w 0x2cac44f4e15865e 0x373e01c8dce9657 0x391605583a90141 0x39ee5508ccf0f51) (w 0x3a865358a770201 0x3bc62b785a50a49 0x33c2797c2a30df1 0x273464d85cd0fae)) (q (w 0x1cb43e18a1b0f7a 0x29ac16487250e56 0x1b3473a87db13de 0x33647ad81990da6) (w 0xc8c122855d0a12 0x12fc1dc87308b9b 0x66c72981008faf 0x8042a14cd980c2))) (q (q (w 0x1cdc43886090f92 0x66464f82cd04f6 0x150e2af8b7284f7 0x271402a83db131d) (w 0x14345728a23197a 0x251c48b85431262 0x241c0a18543884a 0x129c48780a90a0a)) (q (w 0x241a0a1c917089e 0x3c343b8854307de 0x106420e8a5f0162 0x220c27f8df307e6) (w 0x55435d844f0c6a 0xe2477e4543922e 0x22c04483fd0ee2 0x150c05480ab0286)))) (q (q (q (w 0x1aec22786350326 0x11aa0a1c91702aa 0x19643b883f30226 0x22c27f84fb1be6) (w 0x249405080ab1702 0x5540a1817f03e2 0x1d1c404816b105e 0x281439782c70ec6)) (q (w 0x29ac37c87250e56 0x6cc0d88651048a 0x251c12b816d0356 0x1adc4a682a30d76) (w 0x20247364113922e 0x2494236872f0b1a 0x44c0c28dcf14d6 0x1adc4a3894d0546))) (q (q (w 0x5b448b844f0d76 0x3f446789308227 0x1c944b782570502 0x24fc122872d0dee) (w 0xfc4609414391be 0x33c42f38c5883e3 0x241c1c4c2811262 0x5b401c803503e2)) (q (w 0x1ef439287c304ae 0x13ac2f286c10e56 0x252c595889f0226 0x95c1c444fb91ea) (w 0x1cac3de87250f86 0xbec52784f48713 0x156c678851d0bda 0x273439587bd0a12)))))) (q (q (q (q (q (w 0x12e478e44ff8e5a 0x3d41cf885105e2 0x21843b882c91806 0x237c49f84ff1262) (w 0x8a439689cd0c6a 0x241c1f8844b045a 0x5ac41784fb0712 0x1d1c0b682e705c6)) (q (w 0x13ac2f286c1140a 0x252c595889f0226 0x183c41744fb91ea 0x30c0c98771177a) (w 0x112c0b18dcf1806 0x3b5c0a144ff8962 0xb94284855b0416 0x241c14083891262))) (q (q (w 0xa5c14f885109fe 0x179436084fb0542 0x44c275825702da 0x249447a894b113e) (w 0x1ef439287c31656 0x1d1c39686f70e56 0x31c2e64143940a 0x237c49f80fd003a)) (q (w 0xe260638dbe8417 0x3f413b801d0e76 0x241c10582451d42 0xa8c4b5896f11be) (w 0x3d407b87708417 0xbc425c8cb689f7 0x1b7c38f823109f6 0x13fe49f819303ae)))) (q (q (q (w 0xfc401c80351825 0x82c16484ff0a3b 0x7fc492825702da 0x2c741518d0705ce) (w 0x1bdc4e687470286 0x44c392872d140a 0x23d44a58b2b113e 0x21442c78a008227)) (q (w 0xa8c15080c3129a 0x95c1228a6b04c6 0x349c428414382da 0x29ac15182a1129a) (w 0x7cc0f781430c4a 0x249412b816d0326 0x163c258841a8287 0xa8c150894d10a2))) (q (q (w 0x95c1228a6b04c6 0x44c0a18039006a 0x252c595816d124a 0x1814662411391ea) (w 0x21240ef8b1d1962 0x1cec6df86d31942 0x741738143818e 0x202413b80fd0202)) (q (w 0x25bc4b586f70e8e 0x1c943968a050e5e 0x241c4f782cd14d6 0x91446f893f09f6) (w 0x40400e81428327 0x25bc122827701fa 0x1cb437b872512d6 0xb9c0ff872f1012))))) (q (q (q (q (w 0x50e502874705c6 0x34cc23084e5176d 0x112c1f8816305e2 0x50c53541ef8c6a) (w 0x21f20a1c8df127e 0x12bc1c380ef19ba 0x137c5db8eff0832 0xfc417881ef09ca)) (q (w 0x64c0a189070896 0x61412b863502da 0x23d4595889f0226 0x139477f41439296) (w 0xbc446084190327 0x18d422583f109f6 0x34c73541ef8962 0x3364525827b018e))) (q (q (w 0xa0449882450646 0x253442881ef120e 0x6140a182a30542 0x5b446f893f0226) (w 0x2cac44f82571296 0xeac77f411391ea 0xfc463e844308c2 0xec421e41438c9e)) (q (w 0x31d20f7c64f0a9a 0x127c00641f39c9e 0xcbc5a0420b895e 0x29441742638c9e) (w 0xabc2ca86828757 0x8c41648f40855f 0x1c7c02e82308763 0x7fc38a86df0da6)))) (q (q (q (w 0x4ca02ec2e705c6 0xc32145c12b0516 0x133c59f430d86d6 0x18cc2868f7086d7) (w 0x150e26f8efe89ff 0x10722c7c49f0839 0x173632183f501ca 0x19460ed81d904c9)) (q (w 0x14346e88cad1ec5 0x9140678a9c90c3 0x237e15482cf10e3 0x14a2487c4d71bb9) (w 0x22604483fd0716 0x12de1ab8361096d 0xbc24c7c4c11889 0xb3c64c84b901ea))) (q (q (w 0x378435487991172 0x3b2c14085b9114e 0x22d44568ce70a1a 0x15842af88ab110a) (w 0x48a527c5590792 0x157c45588ad0a1a 0x147628e85590ac2 0x13dc230838718b5)) (q (w 0x7c420c8cdd01c6 0x297e22583f10c6a 0x34bc42984671dfd 0xfc432380b1016a) (w 0x10ec0f74b2b8896 0x1074230814315ea 0x1e6452f830f1656 0x21641f8844b1bc2))))))))) (q (q (q (q (q (q (q (q (w 0x10ee765850d0c6a 0x162445c86a510c1 0xa0445b88ad0972 0x2214456843b114e) (w 0x15642b0855f1156 0x297e1878d408877 0x2bd2595c49915e9 0x1f9a5a0c3db07aa)) (q (w 0x181c69c45fb8bf6 0x21a2609cab3177b 0x27343df41c98392 0x316e76785f0988b) (w 0x22dc1408a5b1159 0x1eca656c4011172 0x20dc11480611066 0x12c412687ff1542))) (q (q (w 0xc7417a8d0508da 0x350c178843d01ea 0x228442c8c990972 0x100445c88b7115e) (w 0x229c1f8844b0c92 0x1fdc678c3c9195a 0x157c29884011172 0xb3c45b86b51166)) (q (w 0x22e26a0c4011172 0x30826e8c401059e 0x8b411487151b86 0x11ec627855f1dda) (w 0x22841e485bb1932 0x100445c8dd1115e 0x27e26e1cd41114a 0x260461086051ce2)))) (q (q (q (w 0x1ea43d389c1132e 0x2c3c27a822d0452 0x326426188d10abe 0x370c587c3c90b76) (w 0x100445c88af1142 0x35066e88d41114a 0x1df61e5877d0c1d 0x2cc645b8d411661)) (q (w 0x339c0388dff1155 0x2ee26a0c8a50792 0x344417d8ae3068a 0x2b244e087e50206) (w 0x2a843d987a90f5a 0x2cc44568acf08fe 0x31ba5dcc8370792 0x22dc20c89d7065e))) (q (q (w 0xfc4225864913ea 0x1eb44398f2a93af 0x1d743b1874f132e 0x31dc18e83490ece) (w 0x33c42e089d705f6 0x112c1f88a4f059e 0x22bc4508bb9114a 0x22b420088b90c92)) (q (w 0x32b445388b71662 0x1d7645988370792 0x13d45df8f551801 0x1bdc4e6881701fa) (w 0x1ce4577806100ca 0x23441e4827918a2 0x8a439f49d7859e 0xb941718c17045a))))) (q (q (q (q (w 0x275a527c74f15de 0x36fa4ebc8af1142 0x23546468229003a 0x2bbc5648a4f05ca) (w 0x22cc45788a10e9e 0x2cc4167875d022a 0x155a527c4011172 0xfc46018d491a06)) (q (w 0x3dc07a8f6c9773 0x1cfc69c4bbf98fa 0xb3c61086990c0e 0x6542dc8d40982f) (w 0x9341168229182e 0x11b45dc88a513ae 0x205c27984f50972 0x195c52787670f66))) (q (q (w 0x22bc450875d022a 0x22dc20088b90ada 0x32b44538b31115a 0x1ad445983c913ea) (w 0x1c077424d916e 0x2bbc3e38a7a8803 0x302c12688848ebb 0xc9c1a6424d916e)) (q (w 0x16342ad8bfc93af 0x2fe05f8290949f 0x2042148cafb1545 0x1d7634c88170eba) (w 0x152625c84c10a91 0x52a3ddc7bb15bd 0x182461e4a7b8216 0x16342b08acd136a)))) (q (q (q (w 0x2bd2551c8ab15c6 0x18ba57dc63f1ece 0x2c405a844108ce 0x50c05d862e88cf) (w 0x119c20e841f08ca 0x1434327863f07e2 0x11963278e148287 0x119e77f85a51ca9)) (q (w 0x3a5a598cc0909e9 0xdac1f7841d1a06 0xfc41318afb0932 0x2ee6224864f0c7e) (w 0xce2605cf7b1329 0x1b3260bcca91a2e 0x2efa61ec06500c2 0x2a62628c64f030a))) (q (q (w 0x3922637c3991eca 0x13042c44c778b72 0x112c1f8843c995b 0x25444fc4cf18c92) (w 0x127c3fd86c892a3 0xf4c10082e49a23 0x22bc45082cf1c92 0x1ecc3a787ab0cb6)) (q (w 0x93427a87a7132e 0x1f0c4cb8b7c9a2f 0x139457a4b7d8b76 0x3d43cc4d4189be) (w 0x13cc2378a0c9b87 0x10f418e853a9ba3 0x392270ac3e50c12 0x139c45c49899312)))))) (q (q (q (q (q (w 0x2afe17e8abe9c9f 0x13ba232c56308c9 0x2eca277c4c30772 0x159c6f04bb380d6) (w 0xcd46924e538a1a 0x19347bd8d429a4b 0x14fc2cc8eb89cab 0x1f0c5fe8c9317ea)) (q (w 0x1ea43d3895d12ee 0x1f8229fc5090aba 0x135c3604e6b9e9a 0x39c612686910cea) (w 0x58c18c80b106b1 0x2caa74bc3f11a0a 0xbc46598e970702 0x98c738885d1a92))) (q (q (w 0x18d41f888591772 0x1a4412686750d82 0x9d43058d369657 0x205c4088aef0f8e) (w 0x217418e82cf1c92 0x1b04459865b07e2 0x1fdc348824d0cea 0x2f1a305cb2b115a)) (q (w 0x10ec45582fb12ba 0x30d457d8419101e 0x12e426784d309ee 0x1b0459588ad0c16) (w 0x18d434883f11166 0x39ca21dc24d0cea 0xe1407b81511a96 0x106407183190f32)))) (q (q (q (w 0xedc2368d0502c6 0x13cc278881d106e 0x9341f88cb718c2 0x22a425c86490c6a) (w 0x1e9c4cb89e48c17 0x10ec35d824d0c16 0x3a4773460b8972 0x25743818c8e90bb)) (q (w 0x171c3d4829b0e22 0x26b42788a6503ca 0x25f6284865b12fa 0x274440e853f1b41) (w 0xbc019897d097a 0x2bd41c78c3f0036 0x93433a88af1142 0x22ac21d86bb1152))) (q (q (w 0x107c17d8d33063a 0xfc431a841d08da 0x14fc1b08a088a7f 0x14fe3058cf1115a) (w 0x3c3468184b71411 0x3524178853f10ba 0x19d431a83f10c16 0x157421d86bb049a)) (q (w 0xbd229fc8ad1156 0x33c46a482f10162 0x1e9c4cb89e28c17 0x25f6126865b09e2) (w 0x3524504885d096d 0x93433a897d0972 0x11b421d86bb1152 0xbc407a82f4935b))))) (q (q (q (q (w 0x350442c8cf11a92 0x26b4699841f062a 0x26b629f863507e2 0x1064305830f1a81) (w 0x14fc4d68d0502c6 0x14fe31a83f110b2 0xfc44d6c0f71a49 0x20dc242897c95f7)) (q (w 0x22a41268afb10ba 0x12e421d853f0d76 0x1fec23686c88877 0x3524305885d1a06) (w 0x9341f888590876 0x344457a443b8c6a 0x11b41268cf1065e 0x10ec699841d1a82))) (q (q (w 0x10ee1f886350a7e 0x100229fc0f71b85 0x10ec45a4401801e 0x217624f8ca68877) (w 0x29a4becc5317fd 0x112c45a40a78116 0x19c3ff443b8876 0x18fc18a8c069657)) (q (w 0x2f1e21d8e4e9773 0x58a5e0c2291781 0xfc42258d050c16 0x323e0ab850497ff) (w 0x11b45e38bff1169 0x5445d94bc790b2 0x3dc6ad4bb3847e 0x344661e876c994f)))) (q (q (q (w 0x339c28680bb0d3d 0x147445588ad0f32 0xbec1a485610abe 0x294c07e80c303e2) (w 0xf243d987ab1592 0xfc435788b31542 0x18d45e3843b1172 0xbc418e86b11152)) (q (w 0x22e445a8cf11a92 0x10dc353451d8876 0x25dc60744338866 0x39ac2f8443792ba) (w 0x35aa3ccc5bb0ab6 0x159c68c4d378ac2 0xe1418b4d198a1a 0x16347a34d418066))) (q (q (w 0x352e4ae89c11156 0x2704181858d0da9 0x17e464846d592ba 0x1b2a648c54f0372) (w 0x33c41f46cb81a6 0x1f5629887d49ab7 0x12426e1c6091761 0x29121a9c49706a6)) (q (w 0x7d413843fb87f6 0x7d632081890a4e 0xbca248c64119ad 0x1dca24bc52b0246) (w 0x125c0c5877382be 0x47c43b44978c82 0x159c2b2889a823f 0x2916073803a90ef))))))) (q (q (q (q (q (q (w 0x1c6e2eb871b0025 0x335e07080e70ee5 0x39ae31f8eff0a49 0x39c647880db1205) (w 0x3bfc7358d5509fd 0x33726aac5650a1a 0x19ca74bc38b070a 0x117a75cc28f039a)) (q (w 0x27e222fc3e908ea 0xb8c34181ff06de 0xdbe67c8bf505ce 0x2162430c56510c1) (w 0x5a60b482a30c86 0x26ba67ec63f19f9 0x11c469449af8c9a 0x34a66dd84f109e6))) (q (q (w 0x3a4613a8e9104ed 0x1b1c4e583eb1161 0x18403287010e0a 0xb840ef867c8d8f) (w 0x128c3da4ecf854e 0x269c5484ed78932 0x269e16782a905c2 0x281e1f38a0704f1)) (q (w 0x47a773c1090295 0x15fc08f4efd9e12 0x159e2b38eca8aff 0x3af2430c53110c1) (w 0x158c5d14ebd82aa 0xfbe1fb83ee9747 0x7ba765c6331de1 0x193c5df41ef865e)))) (q (q (q (w 0x1f762be87dc977f 0x380a569c5c515a5 0x14345114e038abe 0x37261c18dc89447) (w 0x26fa18fc31f0fad 0xdb46cc47d78606 0xe961d483a4937f 0x37521d4c2eb0a5d)) (q (w 0x10c4762452f97aa 0x36662b08db28863 0xa2a1b7cbd506dd 0x33025eac1611bb2) (w 0x83c5af4cc18af6 0x3672107c6010a9e 0x15f43868b711eba 0xa9c1154d9d8b8e))) (q (q (w 0x36ce00687728457 0xb126eac10b020e 0x116433f42c58386 0x3b3c60a4dd98cba) (w 0x205c3a7847d0cb6 0x40260ac80f12ee 0x3bc66298ec5987a 0x3f2711c3c11c45)) (q (w 0x40403280611802 0x300623d846f08fa 0x4040308e9b01f9 0x11f41f38b8a9e13) (w 0x3cee0ec851a9e57 0x266a4dac65b1369 0xa1413a499b855a 0xccc5d14285850e))))) (q (q (q (q (w 0x191c2868ecb0026 0x193426a8d42850f 0xb3c6e58e489747 0x35860718d609b97) (w 0x108c21583971cb9 0x10ae4b7896b085a 0x14dc29a8b7f0859 0x33ee67d89a896ff)) (q (w 0x39761ea84d30a09 0x14aa765c6b71259 0x367e7b085271b3e 0xc361a7830d0699) (w 0x1ce454184b91db5 0x3b6e45b8d69059e 0x1db440c8c3d13ad 0x275e1f483eb194a))) (q (q (w 0x26c61f389b11989 0x23cc4fa86b115ad 0x5b410449f58c6a 0xb3c21385fc95af) (w 0x2bbc4098988884f 0x262616787cd0f92 0x2ffc25387b11a71 0x22dc26b824510fe)) (q (w 0x1ac44a682cf04fa 0x25d44794f41913a 0xb3c13e88b71e82 0x3d0644e86b1129a) (w 0x3f27a3c22f14e5 0xf5473083f317a2 0x55c227850507b6 0x34243d888f3094e)))) (q (q (q (w 0x22dc12289f51a72 0x3d1c416889d04fa 0x1ce437b896f0e8a 0x9f476d88b71ad2) (w 0x22741678f41120a 0x1ec4358894c8f63 0x18a469247b19c8e 0x126c23548b79726)) (q (w 0x1ec44a449f58216 0xd5c003817a97a3 0x3426286821b18ea 0x149c6a0817f0515) (w 0x14343198bd519ba 0x35c1f3833c9c8f 0x2f4448a88db1276 0xcf413e824c867b))) (q (q (w 0x3a7219ec949113a 0x102c20283e907d6 0x1fd625887f497a3 0x102c45883771031) (w 0x324c7684e9d8606 0xb8a768c509064e 0x20243a78edb8592 0x30a27a0c29b17ea)) (q (w 0x12fc25d83551112 0xe2c2db4889962e 0xce45a6438b83ee 0x2f1c4524b1795ea) (w 0x121c3f34bc788fa 0x2fbc17247e78b2e 0x3d3635788b89853 0x3d9e14d824b1a71)))))) (q (q (q (q (q (w 0x3dbe4e68f5f1111 0xb9451b874d032e 0x3dbc3a64f718452 0x22241e987aa9edf) (w 0x3dc47b38c43073e 0x3dee45788a1049a 0x1d143a48e271edd 0x93445088af1ef6)) (q (w 0x10450380de9c4f 0xc08080fd007e 0x11409240018002 0x25bc4b5827904ea) (w 0x70437680010dde 0xb9417182290552 0x67b38e931886 0x1c240ce85310fe1))) (q (q (w 0x1834114842d0e22 0x9e413a8c4305ca 0x1bdc4b7896b0e9a 0x9347b388af0dde) (w 0x1c24191819c8083 0xc2092c2290e22 0x1d144b78b6d0682 0x3d9c442812505ca)) (q (w 0x10400e80fd0202 0xa9c15488af0002 0x25ac52e4125849a 0x2a1446a41c192de) (w 0x1c24366819d175e 0x1d1417282290e22 0x3d9c45081250382 0x22bc0008041003a)))) (q (q (q (w 0x2d02092c24d054e 0x129c20e850507e6 0x229425c8635089e 0x55c36689cb133e) (w 0x207438887151506 0x9e411782290e72 0x1fec1538125146e 0x30c00e8f671142)) (q (w 0x22bc000804101fa 0x1061268e271152 0x164c1cb8dd906a9 0x2acc6be81c112ee) (w 0x181c3a287471ebe 0x40208d3905c6 0x612688a1115e 0x2020c3110835))) (q (q (w 0x272c20240018ca6 0x6761e687fe824b 0x600086bb1165 0x2bbc29988171c91) (w 0xf9c5bf8279140e 0xf944e947f1859e 0x4a433d80bd1006 0xc4c2c58d6d08da)) (q (w 0x149c72382fb1a82 0x2efc0c2803709fe 0x15cc324867502a6 0x2f62868633089a) (w 0x22b2094c48b134d 0x135c41b80bd13da 0x1aec45988590252 0x10ec452824d0cb6))))) (q (q (q (q (w 0x445388850ca6 0x2c5a094c6b11172 0x2d041ed83d507de 0x274e4e58714934f) (w 0x14142368bf5080a 0x25dc3e38e15134e 0x203c408819b1382 0x1fdc2af8df10eba)) (q (w 0x216426b80bd115a 0x196c32488a1115e 0x22e421d88a5049a 0x113444286530d62) (w 0x8b41148001114e 0x4a4117881d02ae 0x343205ec6bb1166 0x229405e88370ff6))) (q (q (w 0x229c35888b90876 0x26d205ec24d0002 0x22ac32d8aa315a2 0x1d7c0618d4a8253) (w 0xc7403b877f0256 0x269c5a6810b177e 0x55428283b71682 0x22ac2b0885909ae)) (q (w 0x4a4236848b106e 0x2f44558b09103a 0x1aec459844d0c92 0x22e421d88a5049a) (w 0x600088a70d62 0x207205ec4b9013d 0x345c1db83cb1766 0x2a6c5208837054e)))) (q (q (q (w 0x10ec16788a508fa 0x93435788b90cb6 0x2f2094c0011152 0x14fc4528b3f08fa) (w 0x93432d843b059e 0x2f600088a90c92 0x2292094c1291e9a 0x147423688ab1632)) (q (w 0x2e405d846b10a6 0x395418e85570672 0x32a426e866d1816 0xd6c1b080bd1172) (w 0x2e600088a907ee 0x13fc293802f1921 0x2f631981850a1a 0x22ac61c851d1149))) (q (q (w 0x343c19c802d017a 0x19d465484dd063a 0x192400088a9049a 0x1b04003835b06c2) (w 0x19d409488b30172 0x1b0205cc001049a 0x93434886750bca 0x27643a640bd8002)) (q (w 0x89411f82e5103a 0xa2a094c0011152 0xac0148d2f1c76 0x6146cf81b90c52) (w 0x65457782788053 0x169c33d80291012 0x34ba014c6750b16 0x18a40998131026a)))))))) (q (q (q (q (q (q (q (w 0x14a42938d411bf6 0x19d457a84b50052 0x2a6c41b81850172 0x4a432d8a41052a) (w 0x2f445985750c66 0x934452847d0c92 0xb3c00088a90876 0x169418985288053)) (q (w 0x22cc2ba81850052 0x2dc45cb4029817a 0x3d0426182a713f2 0x22bc468809f1482) (w 0x11f4167865b1142 0x229400088a9049a 0x271a094c55d0876 0x22ac09483c110f2))) (q (q (w 0x229423e88ad0052 0x4454824d0876 0x174450585488053 0x192400088a9065e) (w 0x1e145648f0888d7 0x3a6c51a8b0c896b 0x3c2404b86f10dde 0x22a4126847d15c6)) (q (w 0x228445783550002 0x16941898cdc8a93 0x11ac00683690a92 0x2e4468809f0986) (w 0x11f405e88b30aea 0x196c167843b114a 0xa400088a9049a 0x14bc6338a168053)))) (q (q (q (w 0x3240308c3d0da6 0x2b244bb80fd0202 0x2a843d987a90e9e 0x2f435788b2817b) (w 0x22bc273851d114a 0x4454824d1142 0xa601488b90036 0x44548bc70499)) (q (w 0x30fa014c0290877 0x2f2235c3f10c16 0x22bc2a4caa1003e 0x4454843b1142) (w 0x194e126851d114a 0xd546128e9b1605 0xf400983690252 0x22b41f282f70662))) (q (q (w 0x21f421f82a70986 0x27c4688c7d0882 0x196c167853f0d92 0x194c45986af1172) (w 0x22bc42c851d114a 0x10ec324824d1142 0x445480b90052 0x265c4f28e4e8053)) (q (w 0xa425c84f10f4e 0x4454843b049a 0x117c0578c788053 0x38bc5b886fb07d2) (w 0x35e43d4829b054e 0x13c45328d85013e 0xa444240af8cb6 0x11f418280bc8053))))) (q (q (q (q (w 0xd1416e8b108173 0x2b244bb81010d06 0xf2455087b30f52 0x8b41538aac817b) (w 0x120420d89f90186 0x2e445280bd08da 0x389c16482cd0b7e 0x33d445c86af1166)) (q (w 0x22844578cad063e 0x229c00088a9049a 0x1d205cc2fb0052 0x1a0c3748719054e) (w 0x1d3c419897718ce 0x2a843d987a90f5a 0xb3416485bf0792 0x404030801d1ab2))) (q (q (w 0x11f459b800480eb 0x18403a8481090a 0x1cd407e8101003a 0x2284457878b0de6) (w 0x22a41268cf5063e 0x120438c40758002 0x1d243d58c671542 0x294c6fc8074817b)) (q (w 0x389c18f8cf5017a 0x93445088af0792 0xa445380011152 0x22e203ac8b30172) (w 0x22a412686af195a 0x1d401488a70002 0xa6154859c8003 0x1d615484850f5d)))) (q (q (q (w 0x388a05ccc7118dd 0x3c241aa41298f52 0x25dc6d58e2e849b 0x1f4432d880f182a) (w 0x632b80008877 0x2c52094c8790251 0x2a3a22fc3b90642 0x1ffa28ec4bb07da)) (q (w 0xa3461e8f0309da 0x194e31c8cd48a7f 0xb9c2fb81e11705 0x23fa0f0c22d0b22) (w 0x22c403286c70c12 0x10a435346e98206 0x13d2214c62507ca 0x199c36246fb890a))) (q (q (w 0x1ebe6a081f88eff 0x1a3a3fbc3b909e5 0x13146ce46198c32 0x171432d89551d9e) (w 0xaa41b784f48ff7 0x8042a0481d890a 0x74176454183fa 0xb3436c4833885e)) (q (w 0x21666458c00906f 0x9d433d82cd0b7d 0x2fd4306860507da 0x7de0fb8b8e8cf7) (w 0x5ca1a8c06506a1 0x3a6c3d246c78d8e 0x30f414287108f4b 0x445a487d91aa)))))) (q (q (q (q (q (w 0xebe1d788968003 0x9661f782590025 0x1242442ccff0009 0x34e22b1c50d0ac6) (w 0x225e68984c11322 0xcda450c3d51ab9 0x8a46124337893e 0x179c61248a593f2)) (q (w 0x1a641708cb1073a 0x265c3a3880912aa 0x229e3928a050e5e 0x35d2454ca971541) (w 0x2862455c95b19d2 0x128c02048ad89c6 0x241419e88f28083 0x22ce23e8404915f))) (q (q (w 0x22d607480e30ee5 0x27d245ccb710fb9 0x306c10644d189a2 0xb5410285c70332) (w 0x6645da820c92b7 0x81616a82050b8e 0x83632684dd167d 0x27e216ac3870b6d)) (q (w 0x18fc60345b796b2 0x269e06b88e89323 0x13fc293830f0b69 0x26d62b2850d0c66) (w 0xecc553418d831a 0x271e0e18c890bc2 0x276619a81f31a49 0xc5c293818b1aed)))) (q (q (q (w 0x2a641ab8a610b6a 0x153c2a681c30346 0x5324f6c50d16be 0x348c17349f580aa) (w 0x285e537840a9417 0x5a4b2c29712c9 0xe1c66e43fb87f6 0x14347518a69062a)) (q (w 0x2c044454a198aca 0x251458088ee946b 0x29a61d383e094bb 0x32c2189c3130019) (w 0x1ac44474a6f8c0e 0xa0435b88f69547 0x214c0e38672954f 0x2bd63d8891495c7))) (q (q (w 0xa2a581c9b31961 0x118c4294b0d82a6 0x2a3421744638ce2 0x3adc544815e8ce3) (w 0x2b465688ade951b 0x17ee2c685610bf5 0x14fa56fc2a31881 0x14fe06980c71c42)) (q (w 0x34c10b875f1075 0x85e2b08065060e 0x10f2183cc4f0375 0x17ec18e84b907ca) (w 0x71623e8c39038a 0x7ca534c37f14d1 0x134c131843f0c52 0x33b46cd4b15865e))))) (q (q (q (q (w 0x1ef44038c0e962f 0xe7a58cc7811422 0x2c0c1304b3f854e 0x2c0e151860d0c0a) (w 0x15841818b191161 0x29bc1304b198b1a 0x35c5818b1894df 0x207a581c58d0546)) (q (w 0x2b462c6848b15a2 0x255c3028d850009 0x2b245c5801d01fa 0x1e9c4b5899f0f66) (w 0xc7c3b6400589e2 0x22224abc0c7187a 0x12c40b14b19851a 0xcbc27284469683))) (q (q (w 0x2e3e014883496ff 0x34b2148c47d0521 0x2ece2c6895d12ee 0x2ca25e3c20b1a05) (w 0x1243b84b298186 0x36c5bb833c9803 0x301e483827d0002 0x149c05f897f1b19)) (q (w 0x17e40ea8b0715b6 0x18dc32384910ba6 0x185c19e40bf8a1a 0x301c44f449181b6) (w 0xdc26b8c508c2f 0x18cc28681571c8e 0x24942368851105e 0x2c0c36783630b0e)))) (q (q (q (w 0x35c35b87b10546 0x185c1ff8883089a 0x227c2b6824504ae 0x2c044a6497f8bca) (w 0x2162603c97f122e 0x1fa45648a53139a 0x1fa646387eb0fc6 0x1faa42cc587105d)) (q (w 0x17ce1e485f31376 0x1bdc110860f0755 0x2b94396837b051e 0x6ac0d98209062e) (w 0x35040b681850362 0xffc2868cdd0a4e 0x6c644f80d70ada 0x15844e487e90be9))) (q (q (w 0x16e40d889250ff2 0x35c2f283c9127e 0x301c318897f122e 0xa5443389e08367) (w 0x188c4e4846d0d1e 0x339c41889250ff2 0x35c1e4856d0366 0x301c4bf89170c62)) (q (w 0x1fa42fb41b3913e 0x24943fc85611392 0x162c2f985b919ce 0x245c1e480d70366) (w 0x1d420d9c93f12fe 0x14643f487bf1586 0x1fe428385611392 0x14c46738831124a))))))) (q (q (q (w 0x185c212893f118e 0x35c1e4889f0ada 0x27243f485ee8757 0x14661e483030ac2) (w 0x29d40d28f61062d 0xe3c0b6821b09fe 0x1d343968f290412 0x191c23d846f1832)) (q (w 0x227c2b683ff118e 0x6cc11482250bca 0x1434580894d0c62 0xeac2dc8519124a) (w 0x13fa0d2c93f01ae 0x1ecc17d872f15ae 0x24940d28aa11392 0x24fc1d585b90a32))) (w 0xd2c0d70792 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(2,309514329740872988338566889478),(4,1040455223477985427),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,2293765),(15,194069977014277),(17,12101532525199028715525),(19,124522495528939918125498373),(20,563012082607071261),(22,1121523314164293729),(24,6235476935654773530676),(27,73753035317191154599231637),(32,8302007727800557142149),(36,9076843046387410083975),(44,7305658333200229924999),(46,53174799183416265153256422488200593412),(54,1387155418031472676),(55,11275468937),(56,1071984270166769830),(58,563003285104361501),(61,508960090381336593),(65,508963389252026455),(67,136355616112736),(68,70126146921143557438939268),(75,50583239688212),(79,4686022487209388245054),(83,7674638256168252833927),(87,21104029996760417688598364716089835586),(92,9408961006405741748438),(94,8518921552699588473882118044794943),(95,2776770849134166830899901557785827629237248148),(96,118209647976595),(109,16979255381),(120,631419546256495266526410383522),(130,170432825565222),(134,391859901523525685),(135,9371945885879246176398),(137,139649050722388),(143,1966243),(145,8560320698775009263749),(146,122416283436329226899832838),(147,815249950523097250),(148,563005485268770893),(157,7674638251220450508936),(159,68007870329103000978653317),(161,4685803661178187157829537433280644),(173,32040223829836485148057604),(174,1139534415213011092),(175,80273342496881),(176,138554573168781),(177,1121517267924459668),(180,117108928127037),(181,175929444237329),(185,1315079681447600132),(186,1315106070263595045),(187,1315106069726666756),(188,1315106070263537668),(189,5111771407403501709985383521550468),(198,41875732781497202035038913498015137924),(199,11275468809),(200,1026915284316102788),(201,8449613208337075839173),(206,508963937195270152),(210,5152348603287203578277049267822645),(211,126455112851590),(212,126455515504774),(216,345768261962544511137222923754809179414581),(217,628948804112207468049853751344),(221,14906410433264648798261),(224,227054990180414),(226,609131789255329249003517517909),(228,4686036006804967432262),(231,537330359618613449152261136518),(233,73752776990707731460759700),(234,102266259734690),(240,911231475118410755435693187081),(244,126034501461787381667758092),(247,70126220951342823417462991),(248,1121514519011033236),(249,74357498236005667501834391),(250,70126147164347284642439316),(251,130302598029444),(258,128462463042712374295805999),(260,169330495365156),(261,995412629462950021),(262,1148538315999994006),(263,4990069521537040652818874308886696),(264,33551454927356013437829124),(265,68009752131199995640807559),(267,4169450604949961875461),(268,4026925064),(269,628947897750361596845895565510),(270,7047444454062500708488),(277,175930249420817),(283,8892267488468502978696),(286,77077913146324988097437841),(292,51177427936563469212387987540404125700),(294,84628718488138369597014082),(298,102266662445202),(300,74357239914028594649202823),(301,126035018141776923609833493),(305,8523409190731657134287),(313,170436315299878),(317,463918595072999471),(320,139103724535895),(322,20804247611),(323,75264524642111616764641415),(324,124826092160020613624643610),(325,623988277361513036796581281932),(326,1842008532686258180),(327,1144046262788087982),(328,563012082607071317),(329,508963937195294737),(343,14020088508101261893661),(352,1148553160883421371),(353,32988906012692),(354,138551150108828),(361,572017632392921147),(362,1135037413527888044),(363,140200551743650),(365,594278926303732231058777817224),(367,38388006967723750465118228),(372,80273342496835),(374,262474421489161483201370275844),(376,1121518367436087446),(377,887298196832829572),(378,896305396087570564),(379,950348591616016516),(380,124804368744580),(387,6490685544094578573011241157541941),(390,812186592599971418775486529540),(393,1031444175261311109),(395,116561924366468),(396,125358017388676),(397,125358554259588),(399,6510272591),(406,812187197062890234389511913540),(411,8080633274370245238932),(412,126457663250566),(414,138546787311701),(424,1477237857751433221),(425,12839492374438441811996),(426,15053020595190753755202),(428,923326993851793540),(430,4026966045),(431,932334193106534532),(433,562996686222671901),(434,986377388634980484),(435,65894242622850078675615876),(437,9076811514592278274198),(439,7708107968795103873711117114556476),(442,13429734148748914237484),(444,9335151509363719110844),(452,252559717245803276298761584644),(453,138554371768461),(456,13577312604388730724423),(460,1148550411634647238),(461,1860056472676393039),(463,1842030525603495980),(464,572019281996005463),(466,4239536171769933726358021562695837),(468,762601290481541885112554242054),(471,15436669071),(472,33853833942706960963305488),(474,4422080338314117699579800034803847),(487,1148555360443424943),(489,15532635927911988576300),(494,72845344589573134576918664),(503,9076811514592278274183),(509,609140252142259762632718696595),(510,108313439338637),(512,98966516703367),(516,63140865368410444705342629295335899156),(525,990910679573102740),(529,20804255797),(531,4685968447862754500695),(532,846828064969070597628530188358),(533,68623545455525960599561125613449682988),(536,881516675298209404273119911940),(537,77078245444445487419154622),(539,126035128867289459990233148),(541,549959944310710298331646233649312588013644),(543,999917878962077846),(546,3121521),(557,311998672964313385240023810056),(559,3837386691425694507076),(561,75264155698218545339392178),(562,1085494519158989007),(563,604187585475324561788092661965),(564,1139534415213011077),(565,5050924174965400246435337649537156),(583,2150173130585465956269840052797468),(584,1531277205459083284),(585,508960090515554321),(587,4868352778273971378819967776604294),(602,224873012699202),(603,1135030266232430748),(614,12913288357382778961998),(616,1126023616599310493),(624,140204377366732),(631,1585336894333091919),(637,1144032512986611838),(639,1121523316177797284),(645,92368775725188),(647,15436906723),(654,436899747497435206),(657,604186376475573839181181763732),(660,1062977070777794724),(663,14611532850166615474222),(670,13208377720715449483311),(671,8296488483720376192545952406872085),(672,13208337187766832341039),(673,8449613206687674122437),(674,131407277514886),(675,136904231526496),(676,37783101304552713058164802),(680,1026939476591943827),(682,123314344747336099095494722),(683,968354193227153521),(689,1085494519158710445),(691,1040457422299537541),(700,188024743452742),(703,127558852305022),(705,279807395833728110513388732462),(706,10367565622565296332870),(707,62126433665041),(708,69827377741911),(711,73752555643291296035217556),(718,4612194980717128024093),(719,13429788193594314162220),(720,13429788191944442880044),(728,76473782561661419192287405),(729,57179973910536),(730,1135039063399170220),(731,517249969098023311461261407400700556984364),(735,309519165997544756919495245870),(741,13503521126143398363182),(742,990910679572979859),(751,1080995317645164718),(752,1144046262788145326),(753,1144045712428351662),(756,12987016795678822875185),(765,4612194980716792684626),(766,4058752127208035860542),(767,14094753694022032130095),(773,75263823593770421912248452),(775,18790645777),(776,1112516666678870180),(778,1139535514053419196),(779,1144051208912093269),(780,9335178530961013309619),(781,1130525566757953671),(797,9335083949870810767524),(798,4685896367176086364180),(808,1387137825576951828),(809,9335178527112722612397),(818,119688268305299409180672066),(824,436900847076171846),(825,1144052860663316666),(829,7708083209995092938367213058506818),(832,114852565098902885036040252),(838,47834259308564),(843,1139537711398051893),(845,1445725307562344510),(847,9408938487307757568178),(848,138555311251631),(849,131951059804241),(867,6896269354821612462197567045836804),(868,69827377725500),(869,1769950940997263366),(870,1787965337157812228),(871,68725651447861),(872,128450877253388956818538501),(873,1823994134176776196),(874,126035128889807458127224852),(875,126034501659974905484714052),(876,1751958533056086060),(877,434205),(878,227057674731558),(879,1769972931565568044),(880,4169401060405453291540),(881,176479200354396),(882,34156139369251541321482288),(883,999887088206897294),(884,59157542524971855709911636795445379092),(885,3481873),(889,3449113),(891,3514649),(892,279256165802983460),(893,1585335794821365789),(894,3416349),(895,3547421),(897,3252517),(900,3252519),(902,14352044320389790793794),(903,14499618272979467206722),(904,1783483730447679532),(905,14794766178158820032578),(906,1819512527466643500),(907,1013428127954018461),(908,14942340130748496445506),(909,42374132442593672772134381995492262023),(913,11252991316006586122306),(915,2531348),(916,73753035317191154129739940),(919,3547445),(920,436900846740570182),(922,3449143),(925,1540401502701559815),(926,3252549),(927,307041168527758110209454997532),(929,80273342496875),(935,3547457),(937,3318085),(938,3318109),(940,3318111),(942,38387896273771601955635238),(944,3023177),(945,3481929),(946,1616849446199934984),(948,1026900988382969956),(949,954843394345042004),(950,14610298737421724516418),(951,1134987379439861884),(952,1143994578694602878),(953,131951194325124),(954,963850593599782998),(955,1035908187637710950),(958,53332488126481),(959,1148555910333726944),(961,1099005867796832419),(963,1878069772278399068),(965,3449175),(967,136355616923774),(969,1008886589873487968),(970,2031669),(971,462804624196584106184806590227570263031828),(972,38387564223370526038982704),(975,1580821747216007212),(976,657604719426961424),(977,7583809553),(978,1580810202880581638),(983,71334445664062866655125668),(984,138555177050236),(986,136354073264332),(988,3121495),(989,37782916828108075846828117),(990,3481957),(993,3383655),(995,3449191),(996,3481959),(1002,59485508672314747789346716269643661378),(1003,15385052987366524493860),(1004,139104865755262),(1006,33854018585804027250196524),(1010,3481969),(1011,4612235513112969232461),(1012,111527318037620861593886788),(1014,13577312604388730732561),(1015,1657393389933207569),(1016,4686022491608038694997),(1017,188025011920983),(1018,9335020892328060952733),(1019,193520556818511),(1020,1144039658134085701),(1021,34897589168445561679322718516925607900640960856126),(1023,57179973926920),(1024,178677753569324),(1029,3137845),(1030,4612194980717128286244),(1036,32039670540121858879045636),(1038,7708187255893969360900892949757981),(1039,1531279404817883165),(1048,9187550532977523703905),(1049,6937277362911205770398609581899794),(1051,1751958533391728684),(1053,12101573076292473487368),(1060,1819630178902294588),(1065,9224493560170953719986),(1067,8117540287063797440645),(1068,9371594577067609915412),(1069,436895898468384797),(1070,8080633258976881049740),(1071,3837359667078345818120),(1072,1121527164602982526),(1074,15053034108739421585474),(1075,1878056575655444533),(1076,13208440776058035019846),(1078,14021056788619625930829),(1079,1711436585126076507),(1080,34088887427101),(1081,1720444883154198590),(1082,1823994134915096582),(1083,15638257893),(1084,1878069770868924493),(1086,767554863326405032555336531977),(1088,500916249433740747871160036878566971506754),(1090,6287754971007812431487058539757572),(1092,1010265462141191375150966825026),(1099,572010484828979260),(1104,557135586046667262227242877063),(1105,2576170584952838601561957374214188),(1106,18112881625602677411431079099358388268),(1107,28226666638434625639966135747261900455027245752364),(1108,508960090381336636),(1109,63473212944555885574409613688323981356),(1110,1148554259388358860),(1111,138552828133500),(1112,1531279404348096532),(1113,12544348973407935283220),(1114,1080981019094589574),(1115,616564265785066216123553464455),(1116,21103766337811040899765554716277588012),(1118,8276134276314787336632057165553712),(1120,139102919516317),(1122,3023129),(1123,67),(1124,114861087508177387602190381),(1126,4686035998008270356542),(1127,421967749342159459622588177011004198264836),(1128,572010485097603134),(1130,20804255763),(1132,136349240836228),(1134,1531277205727518788),(1135,69827377405981),(1136,1585336894333083677),(1142,16979918935),(1151,881501563393400308432514744324),(1159,557138307605708095968894828676),(1166,1531292598890307652),(1172,1531292599561445461),(1178,277331515939669825596911108140),(1180,13577312602189103489072),(1182,277318517883936931955645480969),(1184,210015244632123),(1191,1540287703718486098),(1192,3813571725788089097428966604677465285943738412),(1193,2892057),(1194,1720444885033271358),(1195,2150175605558739445819580080103433),(1196,114860497212369227316109380),(1197,1052357243690982083009507115055),(1198,3416421),(1199,279807698323500494243930701892),(1200,51682885550100),(1201,51682885550088),(1202,169330495414325),(1203,169330495422517),(1204,9408812373322977894598),(1205,3383639),(1206,16980517032),(1207,3383607),(1208,2547993),(1209,4161183764),(1210,5704761397),(1211,3416445),(1212,3121505),(1213,1589839396126687324),(1214,980554901272097694701622673437),(1216,14093884496544566927422),(1217,1585336894333083733),(1218,18790645767),(1219,1139547609150505044),(1220,24093122670),(1221,27717001310),(1222,188574767759422),(1223,4686035998008136097852),(1224,8449599695888791928980),(1225,8449599696438547423365),(1226,9408839395470833500310),(1227,3383679),(1228,3137917),(1229,1387177408264028189),(1230,169330361147421),(1231,188022797295635),(1232,16443154556),(1233,13208364209916567396422),(1234,1044962114592628775),(1235,1035944469373296661),(1236,262472306053458114634320543810),(1237,1144031964371361887),(1238,1040450275608510599),(1239,1148541614467752086),(1240,463918596079779860),(1241,3121461),(1242,623997044287580282018168406180),(1243,226505905651792),(1244,9076811516241478590614),(1245,3547156),(1246,468430991934406694),(1247,2515281262251981731508037960089628),(1248,3416405),(1249,13171538280711226884156),(1250,7674633757517434462344),(1251,628946084324486453285314863249),(1252,3579082728199984545812),(1253,1824004582758588422),(1254,3514721),(1255,14020088513050473570349),(1256,623994625845600194305648066696),(1257,262468980437398880948345544710),(1258,25692699239112873404039188),(1259,3992279858616762383393142519677769382013452292),(1260,4990047236500344324700459672862855),(1261,508960090515480605),(1262,1720444885033402430),(1263,436899746759032880),(1265,210015244730462),(1266,210015244755038),(1267,68727060791341),(1268,92369446412309),(1269,69825498636336),(1270,343045504566678583783684559111466365124776),(1271,4161241141),(1272,3137905),(1273,3023207),(1274,8191250689517230866567),(1275,20871364656),(1276,262470492037476332793191841836),(1277,572019281996030039),(1278,13134550210371207331845),(1279,14093884491596093440062),(1280,9335025395928627650708),(1281,7583793169),(1282,3416373),(1283,391859901523542054),(1284,9187514498681872752846),(1285,4169459615996366520368),(1286,311992929939422362203222278210),(1287,572017632124321840),(1288,3514709),(1289,38386973864503724162400276),(1290,9335052421375286984858),(1291,1481734860644581396),(1292,623997044287580282018370068613),(1293,15237506058024617959494),(1294,14094852773211955454014),(1295,27716370470),(1296,1715904446934171668),(1297,75264487748623469815120038),(1298,3121509),(1299,1391681012522254396),(1300,14020097521897922011165),(1301,1445688469291941908),(1302,53198639728292136364343429),(1303,3407892),(1304,3121463),(1305,4686035995257209241638),(1306,954855488368681013),(1307,4161142822),(1308,436899746758688776),(1309,170432825540646),(1310,27649359932),(1311,69823015305254),(1312,572025878327312444),(1313,153935184723973),(1314,59244043621148172366184581),(1315,102770058275970783923052564),(1316,2271904730338006202848682145497134),(1317,29140413874196),(1318,9371959420870940672028),(1319,13134644792563942072388),(1320,14020088513050138288205),(1321,3449161),(1322,2892105),(1323,3837359667078345834504),(1324,3137847),(1325,69825901371479),(1326,9298239993615932465205),(1327,8449622214436684669076),(1328,623995533130310267332200071364),(1329,1139514621721690274),(1330,4612235510914550038588),(1331,4612235510914415722556),(1332,1080995317242536077),(1333,169328817643556),(1334,13134635782615975370788),(1335,114859316620748507757060116),(1336,1603343596529541197),(1337,21475876912),(1338,9335097462319832735908),(1339,2531609),(1340,9335097462319832473764),(1341,8191340761509778399374),(1342,170428463489062),(1343,1139514621251829917),(1344,1108005919353659542),(1345,3514711),(1346,2810167),(1347,8523522101),(1348,8117526762517664342163),(1349,1855552871975321687),(1350,544757999522158233935733112945),(1351,3579091739247999860806),(1352,1711437685778513980),(1353,1711436585126060123),(1354,4612172460519632535612),(1355,23689936956),(1356,117661570228358),(1357,563017030140674077),(1358,279256165802983444),(1359,68725181497397),(1360,193521630584924),(1361,140204444024928),(1362,12101573076292473503812),(1363,9335174024612204150880),(1364,14906410433264178659372),(1365,15385147558008749203476),(1366,4026925076),(1367,9002984003701568995476),(1368,1148555905367113890),(1369,563017030878871612),(1370,175930249445405),(1371,12101573076290661130248),(1372,423386199231971366),(1373,7674638264415596716168),(1374,76472675441733133644497041),(1375,1531277205324841037),(1376,1711436586065731629),(1377,3514697),(1378,114852565098909483380736049),(1379,77078171576397250046582941),(1380,3547417),(1381,1531279404817883156),(1382,1531279404817883218),(1383,98966516178965),(1384,4612194982366664106013),(1385,4685941425714898853967),(1386,114860497212360430753120276),(1388,4612100396326377136148),(1389,9187541525778134745284),(1390,9408839379524223475862),(1391,4612194980717128286261),(1392,74357940935341591244529842),(1393,5152356036371479817558046453153965),(1394,1121523316177813670),(1395,15385147574503101579341),(1396,3375124),(1397,2547732),(1398,1531305793096949828),(1399,3547447),(1400,38387564205356127059689510),(1401,66497856833787026402869393),(1402,138555176222816),(1403,9408915964910768808070),(1404,1711498158918287452),(1405,1040450275608535175),(1406,77076990962235442539315332),(1407,4686035991410395021341),(1408,68725986992181),(1409,563012082606972981),(1410,7708197100478707265419444872773700),(1411,851279847053607069),(1412,563012082606972945),(1413,1711436584052219964),(1414,623989789994563116373902524556),(1415,2576145826152975325750032507355198),(1416,34156139369260889183748144),(1417,1589827848435712068),(1418,609136625549353934474159186088),(1419,2576175538829796663165456852115536),(1420,58488567395543243858346433611403673604),(1421,20871020552),(1422,136897654390896),(1423,139654688317566),(1424,139654687866932),(1425,140202431127709),(1426,226506979418206),(1427,810742502202318983),(1428,18791702665),(1429,57179973926929),(1430,102770058244436240212721684),(1431,7674638254518985392264),(1432,53332488618004),(1433,69822344200230),(1434,5172633493308612027649046307143830),(1435,6937351639313526013236104986640403),(1436,22078980104),(1437,14943123743886230568966),(1438,391858252256002086),(1439,15089999660526044921902),(1440,9335174015816043831444),(1441,227054990278726),(1442,2793492),(1443,50583239802900),(1444,631425591586668718407550746814),(1445,604184865318429917036764512392),(1446,9076811514592278274246),(1447,2629913),(1448,2629652),(1449,4161142804),(1450,18790916101),(1451,2293909),(1452,1711436585125765173),(1453,95668787273862),(1454,106398017173118718021640212),(1455,74357719601440902301991080),(1456,9002984002601855197205),(1457,423386197755600916),(1458,8117414164280441471121),(1459,5132068672287477158941551637012628),(1460,2941257),(1461,9003042556540749717573),(1462,93694850352376715713495044),(1463,792366254119457978483499835398),(1464,314470321470415540720478142508),(1465,124833692506833550320599127),(1466,7768410486156010538578416490397702),(1467,68725315903541),(1468,279807698323500495343442067494),(1469,34156213174254881670037540),(1470,124826276857169123924820030),(1471,9076838533990616522902),(1472,14020088513050473963580),(1473,107598382910851809831845897),(1474,626464157218722869561577939092),(1475,8855473099851636269140),(1476,1080981565830127687),(1477,436900847076171858),(1478,1477242807164370961),(1479,6198808639035340005473),(1480,1139532216055480488),(1481,75264192600716641195188359),(1482,1711436586065502237),(1483,38387896273771601955954735),(1484,73752592536779443454517405),(1485,72846082459336082153635976),(1486,9335025395928627847325),(1487,4686035992510107975709),(1488,136904298528894),(1489,9408852906269715611783),(1490,2576145827664243249198766473297964),(1491,9261364533069014925476),(1492,1135032458745126981),(1493,11363649242107861958661),(1494,84628570806077945769246724),(1495,188023401275411),(1496,257522057164172478927826354196),(1497,126035128889807458127020068),(1498,1720545490481061935),(1499,1144034165945630846),(1500,8449599695888791535749),(1501,53199119357155448965939336),(1502,8254898236),(1503,8523395679932774629508),(1504,33615797797734080989287648863071428972138501382188),(1505,3137817),(1506,194072325898302),(1507,73752444949314405359919237),(1508,572013783833526319),(1509,1585335794821406800),(1510,208924121587772),(1511,14020097521898996146236),(1512,102762605791365006471888902),(1513,564567156693471044646867304605),(1514,623994324093756118122775158932),(1515,12987016794579311231025),(1516,1711436584052031547),(1517,9408965508355497582782),(1518,136353871487108),(1519,1720444884831576111),(1520,18790916125),(1521,1720444882952527919),(1522,4949452701895914736453497207259144),(1523,307042983687519092713074475052),(1524,13429788193594314162225),(1525,484580867950477526198262923972349360717860),(1526,1139542110049312935),(1527,20804149295),(1528,14020966716625669029933),(1529,14020088501504192159789),(1530,208915598639163),(1531,13208337187768711766095),(1532,20804558910),(1533,1135029716073300092),(1534,13134568226422474448964),(1535,9187478468785342161058),(1536,5152341175953073646082187471126654),(1537,1139529467276009619),(1538,881516070503235683983752314957),(1540,2891796),(1542,175930384293947),(1544,108312969494662),(1545,68726725001276),(1547,631423777459952433327488295118),(1548,3514388),(1550,14093884496543492988990),(1551,1603340298196131925),(1552,1720444884026376251),(1553,5111771402567281864138860839272596),(1554,2271899778577775274351287710793772),(1555,981902380337037398),(1556,175942664699951),(1557,1711471770773463132),(1558,9408947493957323702462),(1559,136349911851069),(1560,9076798001594171441302),(1561,8523317268),(1562,14093884498193834369118),(1563,626471413061253001856599474333),(1565,468427692124020744),(1566,218257487446025),(1567,73752887684684622807072900),(1568,4612194980717128286268),(1569,1441220607819104301),(1570,2924897),(1571,1026940575633998021),(1572,604183655986736918782690312340),(1573,1657456611449176161),(1574,197366498344998),(1575,122408425186410819356295234),(1577,119688342092277903713206338),(1578,4685909895568832315421),(1579,1004420928631717972),(1580,1612349146651205719),(1581,11843318662559813140528),(1582,1080987069898653895),(1583,37782843009597785174949905),(1584,1585335794821480477),(1585,436900846270316552),(1586,9076811516241478590662),(1587,14906410432165137170495),(1588,69823015329840),(1589,7859209291242790887558),(1590,73752777022235678772707524),(1592,1148554809681158351),(1593,2535563671855448907461402672087084),(1594,74357498236005667501834374),(1595,210022760964218),(1597,1144052860663341242),(1598,69823657410009289765077124),(1599,66498484090639526938181777),(1600,20937876497285489741964483696322510914),(1601,7674638264415596716172),(1602,6493974569610130817159),(1603,29058834485),(1604,1144046262788169902),(1605,12987985065750416711748),(1606,2293767),(1607,68010268698602297355378833),(1608,343045504424681907401652633174773140324488),(1609,13134644787616005505101),(1610,111225344864159681416142893),(1611,130307430326404),(1612,4685968444013859700798),(1613,108211847831768195333365839),(1614,311992929976338370547801489474),(1615,170431214927919),(1616,6287809451552621441090624690470916),(1617,51509735027119074660946957828498800644),(1618,108210962388052657274740804),(1619,9076798001593970188423),(1620,1148538315999994054),(1621,13577312605488242360365),(1622,69827377766487),(1623,9408961004756541432034),(1624,1711436586065690677),(1625,40546017948455235769150623125876261015),(1626,1585329197751713884),(1627,193520556818449),(1628,140204713115744),(1629,9187451443338951557268),(1630,75264155684703894810968198),(1631,628940038846928215942974046260),(1632,1711466822836895851),(1633,309519165813126866775161995317),(1634,188023401275474),(1635,1002765588071216758497387053122),(1636,609136020532996765652402487430),(1637,1076487318427402390),(1638,1612350795918622799),(1639,15385147558008749203492),(1640,4612122919274464075836),(1641,62870636653085369849487496),(1643,1080963426908545158),(1644,6912622599),(1645,9003096605238333579428),(1646,1121526065091354820),(1647,9076770979996407218326),(1648,815243902068105350),(1649,959366237707739270),(1650,13577600837514064396392),(1651,1121527164602982497),(1653,279808000370424893023302664236),(1654,14130714927699797540944),(1655,13245334264205454065726),(1656,1121518367436087494),(1657,436900847076204631),(1658,68725987041367),(1659,563012082338471996),(1660,1711543788650594349),(1661,56494339993990114379708428226505752596),(1662,75566940564456010818404530),(1664,169328817643540),(1665,9003002018649834406021),(1666,9187469459386929922181),(1667,175930249560117),(1668,345768760463617653510376767523623869661352),(1669,53332018757661),(1670,572025877857533981),(1672,32039854985043497655091209),(1674,1148555359436914863),(1676,1139537714687090857),(1677,1144046262788145329),(1678,8302034753247350751377),(1679,9408911461862038323398),(1680,92368641335345),(1683,9335178530960543547549),(1684,7139717697535322645810782765695020),(1685,9335065929974743187604),(1687,9076770979996205965462),(1688,76473782561670216627486877),(1689,9002984002601856114836),(1690,71939646596776409890603142),(1691,1657386792662114321),(1692,4161241138),(1693,9408852905719624155286),(1694,14130701413602044952646),(1695,175929444253713),(1696,14228693133),(1697,9076798002144061571207),(1698,1080994217999245484),(1699,999917878962151559),(1700,1121518367436087431),(1702,5152341178370962201361577613508743),(1703,9076838537839242788999),(1704,9335137996365948010660),(1705,9076770979996205637767),(1706,41376907172466382389112919395623305348),(1707,9408970018003512787175),(1708,2293777),(1709,963856087936049173),(1711,175930249560093),(1712,9003002018649833971859),(1713,13577312602188096593959),(1714,8302034751047588880529),(1715,20804788274),(1716,20804788277),(1717,1657386792662138897),(1718,1135039063399170237),(1719,2695489),(1720,15680241429891399680048),(1721,1139534415213011140),(1724,4686036005155297280085),(1725,15385147560759206117436),(1726,227055460081726),(1727,9335133486711153532949),(1728,7674777876553801015432),(1729,131957436235919),(1730,563017030140936221),(1731,4169432588352093732872),(1732,1265567026333237268),(1733,13134550210374361849892),(1735,9335097462319832539309),(1736,76473118411324069772697733),(1737,238052790648870),(1738,170982581944430),(1739,11474370266987869544486),(1740,555404300916011507175164883964768922746946),(1744,193520556802065),(1745,609138741206458775317888958598),(1746,1108013067185864867),(1747,1148554810352263394),(1748,131957302001805),(1750,999917878961823879),(1751,999917878961578119),(1752,131952670801969),(1753,8855419053362740609158),(1754,2576128491667288936085707345477676),(1755,8191286718314249896081),(1756,1022438075987951764),(1757,193520556818509),(1758,3969679664935341329451999059053977205614166060),(1759,30830043577577798159613956),(1760,2515281262251981731506388558430236),(1761,257522056610770156716539805716),(1762,1747451633954234372),(1763,382840057213919282),(1764,628946386297930151885222052014),(1765,69827176546364),(1766,13577312605488242499632),(1767,990910679572848773),(1768,479138510115790575446826639807628505088066),(1769,1008926177124515936),(1770,8855365009064546492550),(1771,116558701961237),(1772,1711436584253612092),(1773,71939646596761015184359593),(1774,549710667369995814319500083332),(1775,6247229765882061438279230744051718),(1776,8560329705974398263431),(1777,119687567288493311217205314),(1778,8744770122914773704864),(1779,222108462866476),(1780,2535563670948496279326199803977774),(1781,1148550411634647206),(1782,9076870068535266394247),(1783,1878056576125411410),(1784,14093884498193834369086),(1785,9371959419221404950654),(1786,12818489397),(1787,609138438975003871652071751730),(1788,12101573075742046683204),(1789,116561924366485),(1790,69825498636358),(1791,12101960390808498249808),(1792,193522435891277),(1793,15237582624166085582910),(1794,262470492037476332793527484460),(1795,1315079681447600149),(1796,13134550210374361653293),(1797,1842030525804879918),(1798,15237582618667923464254),(1799,1062977070777933987),(1800,999917878962077875),(1801,58492522495126516876928237622786490412),(1802,7261711771709979369254528056352851),(1803,126457663250599),(1804,9076838540037728886919),(1805,69826371133527),(1806,29058646069),(1807,572025879736934453),(1809,193520556744781),(1810,311994441502547770308997775426),(1812,32040297616812779986280454),(1813,1477237858758156356),(1814,1477288986652958799),(1815,1819524075560099884),(1816,945894393560867997995703517246),(1817,15385147574503235821645),(1818,139654621692029),(1819,479138676634410564464328488649847200038956),(1820,13208422760010325221414),(1822,111225344837124888237309997),(1823,837764099563708551),(1824,1531279404482338836),(1825,1711436586065633325),(1826,7637744768020833730696),(1827,23021427557448562566071506277631116950262747734164),(1828,210015244730478),(1829,3657466509564609364549745593785629328673931268),(1830,136355549839465),(1832,8892407130847169839230),(1833,1040457422433755271),(1835,56825896815999337094086801),(1836,1441203012210237461),(1837,628947897750361596845895303334),(1838,68010194893611054184792209),(1839,77078356079871732097482909),(1840,1135026966690889852),(1841,1035947774888738918),(1842,463926293131092053),(1843,9003096601389706879145),(1844,119860593524904),(1845,71335183677961896652873934),(1846,1711436585126035509),(1847,114859316620751259287593005),(1848,139104865665236),(1849,7674566190327542120583),(1850,1819512527668027438),(1851,92369446740029),(1852,1008905279020638229),(1853,37783101264017565485015076),(1854,188022327492615),(1855,13134550211474074664996),(1856,609138741206458775317888958597),(1857,6494042131851214160008),(1858,1076480171736342663),(1859,1139543212379906212),(1860,981897982155915292),(1861,202864056565808),(1862,1387164214124494893),(1863,9371648620262064889941),(1864,1396277519539650566),(1865,21542658055),(1866,14906410425567597281333),(1867,1121523316177870989),(1868,1878056575655624724),(1869,1842018981268070406),(1870,6896289168210393001981406527668228),(1871,1477237858623922246),(1872,32988905897992),(1874,2535563671855448907461399987404804),(1875,139104865886334),(1876,175926021578769),(1877,136349911523349),(1878,56825896815999337094086789),(1879,16644177929),(1880,1842034377115516977),(1881,74357830281905344559308966),(1882,1117016417277452433),(1884,76776087835077566113988807),(1885,136355616923772),(1886,1013423728363749521),(1887,1139547059999383758),(1888,17047027775),(1889,170979897286676),(1890,218271849136146),(1891,1139547609150259284),(1892,9408654724793481052317),(1893,139103657795686),(1894,1819512527667970077),(1895,14020966716627682312237),(1896,3969702804136291958220181420065046432664010773),(1897,4026966036),(1898,125358352932996),(1899,1117016417478811854),(1900,111225344864161882049978405),(1901,21475328059),(1902,56830987958485775434923799479128014877),(1903,508963389251969103),(1904,563003285440184340),(1905,15238055566999756218455),(1906,172884213794315999365151217887529065201710),(1907,8191210155471317213326),(1908,1013431426018943123),(1909,27717001269),(1910,4169459613798484131888),(1911,8523259924),(1912,693284809305732363441989500946),(1913,1139547609955811424),(1914,139104932053099),(1915,1441321209106374676),(1916,572019278640160788),(1917,67298455096062616455718899196929032196),(1918,140204443983974),(1919,1031444175731146949),(1920,1823994134176800772),(1921,6308945927),(1922,69825498636341),(1923,139647641436169),(1924,224868919058498),(1925,68623687457155916361726333906755567620),(1926,810733704968315012),(1927,131956831748201),(1928,8781695141198728511496),(1929,1585329197751574557),(1930,193520556679197),(1931,20605184100368234123130393486849908742),(1932,14647012048045118373892),(1933,108203030288100962368938063),(1934,1010265461698437987236542169117),(1935,123314344747334449559617602),(1936,1819630178902294557),(1937,792315781208162599688567537693),(1938,626472622282310627746025013436),(1939,812186592599971418776158175302),(1940,6490650879657268016648745268977710),(1941,563003286044205141),(1942,1842008535035191302),(1943,562984041838952484),(1944,107598382910851810972704773),(1945,604187283280763150677002821838),(1946,32038969464750270773895174),(1947,1540287703718486023),(1948,68623626609927407822650923306258153476),(1949,107598382910851810972803117),(1950,9371702656311170416727),(1951,1059710829693804739066778370077),(1953,33853833920188962826453008),(1954,16980385960),(1955,175930384195601),(1956,1126035163149123747),(1957,116557896908809),(1959,13134568226422474448981),(1960,139102583947432),(1961,8302016732800855900305),(1962,14093884491595690663998),(1963,8389042205),(1964,9408884439714182652111),(1965,57181517570055),(1966,2576175536713622981926657091674158),(1967,1842148723640483846),(1968,604184865318429918686031954053),(1969,1121527164602982598),(1970,1148550411634647175),(1971,8389115963),(1972,4645216558143371612435587165077638),(1973,1010196854899879905402200621122),(1974,609133602681357510002217107588),(1975,6510963001938073101909690094698502),(1976,309519165886895822622431887407),(1977,37783470270965980770877486),(1978,500914421643819640010504582637496452988972),(1979,56630687735837),(1980,127243353521454460862578732),(1984,2211045119104011747347490360803356),(1985,68010268698602297154076817),(1986,12101532543344930578500),(1987,1612349146718330887),(1988,1531274456545263635),(1989,126457864577158),(1993,1121495822816559236),(1997,8389115957)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeae17d8cdd0ff1 0x67c0dc805b0b65 0x8241c7816d0bc2 0x30643a6872d1e52) (w 0x11ec2f2893f118e 0xf2406b89c908de 0x376c3af8dfe8a33 0xa5415b82bf10ce)) (q (w 0x20c449286230d1e 0x11b4428851919ce 0x17ac1d589c910b6 0x253431881a50b16) (w 0x227c2b680d71602 0xf240d98229044a 0x16d426b8de4834b 0x21840ab89c70362))) (q (q (w 0xd8c49288510c66 0x113435b87b11606 0x8bc41781a5122e 0x8942f282450c2e) (w 0x67c75941a58366 0x6945808b1c8363 0x6cc35d89168367 0x69659081a5128e)) (q (w 0x9c20d9c27d0001 0x3b4a15bc25101ca 0x9f400083638546 0x12e460484f28757) (w 0x1a5c1e4890717fe 0x41d5894d163a 0x220c061889f04fa 0x146648b81a511ea)))) (q (q (q (w 0x89411f8f070431 0x185e0178c008be7 0x2ab44a38cf712ad 0x231c11285f30432) (w 0x17ce67a82a3127e 0xb9c06381d900b9 0x2f4680825f003a 0x1cd450286f70e8a)) (q (w 0x231c399873912de 0x34e41648cf5063e 0x384a3a8c2450546 0x1d343d989f90782) (w 0x3a8437b8ac903b2 0x6e402d81010432 0x17cc3a88277032a 0x33d469c82cd0592))) (q (q (w 0xa04122894d0546 0x15b418f827d0002 0x44c49f88c7113e 0x23d428c8163120e) (w 0xb0a28cc917034a 0x30c35b894d0546 0x2c7c00082450a32 0x271426c85e090b7)) (q (w 0x13666f981550a0a 0x37dc26c8a03105d 0x251c323856d0c2e 0xf940b18907048a) (w 0x10741f983f50c52 0x253458f80010546 0x113c35d885b0d6e 0x69447a86350a32))))) (q (q (q (q (w 0x98c6244519913e 0x139467846178932 0x1274624885b865e 0x105c31a86170d82) (w 0x23d428c8411081a 0x28843414617834a 0x9144a682a30b1a 0x11b413e80010502)) (q (w 0x25dc582497f8a32 0x29324e2c58d12ba 0x271e4a686c10552 0x185c483897f113d) (w 0x216230bc947124a 0x227c0d789c7014a 0xa3c2f08ae50766 0x16d40e181ed1912))) (q (q (w 0x2184293868b02c2 0x44c30b850d0aca 0xe040d288f50c6a 0x227a1c0c9470a32) (w 0xe042f28b1d0756 0x21842fc85268703 0x23d431a81130a1a 0x34e21d5c569034a)) (q (w 0x165c32e87191bce 0x231c736867f0b32 0xec22ccc2a3048a 0xb9c7468da1059a) (w 0x1d3c39789cd1a0e 0xe3c2cc8809100e 0x91415188510416 0x227c13e8001019e)))) (q (q (q (w 0x2c741d58925187e 0x24fc2f286bb122e 0x1034208846d0c6a 0x69447a8519082e) (w 0x33c42843ab8702 0x19d436084a70763 0x253425883b08c2f 0x69447a85190c2e)) (q (w 0xe0659083ab0702 0x18d41f8844b0831 0x16642768e128757 0x25dc3a687b31a52) (w 0x1bc437b8ac902de 0x6e402d81011d42 0x9dc16682c9032a 0x1d4415185f30846))) (q (q (w 0x41408245129a 0x112c57d428184fa 0x266a1d8c1a511ea 0x13c44a687b30e5e) (w 0x21441228bb7095a 0x2c407180011a5e 0x245c1d887710aa2 0x11ac25c846109ee)) (q (w 0x13fc31a88830c8e 0xeac23683f10226 0x23d4225838103e2 0x1b6c42843b1834a) (w 0xec4076800101d2 0x69447a838103e2 0x1a0c4dd88088763 0x32ec23689c70186)))))) (q (q (q (q (q (w 0x1aec4a3858d0832 0x1adc4a688f50c6a 0x44c1c084ff124a 0xd7400044f7834a) (w 0x2534154889f04fa 0x13642a745198d6e 0x20bc03481a10ada 0xa8c2c382f7113e)) (q (w 0x106c65f80c301d2 0xfcc28c8851094e 0x253427b862907ea 0x191c35d86b7128e) (w 0x6941c088f51106 0x231c2b6828089b3 0xe0427f8925127e 0x245c18f81a50226))) (q (q (w 0x227c1d8890709b2 0x2cdc72541a58cae 0xbfc4b7896b0ec6 0x4042d986ef0dea) (w 0xa06463831f19ea 0x3a421c0cd570d4d 0x255c38580fd12e2 0xc7c12288c70e32)) (q (w 0x2f1c61f43b180c2 0xe7c444805c89b3 0x97c5e682e703b2 0x25dc37b89cd0e8a) (w 0x1ccc39c896f140a 0x13de15180d3018e 0xe7c65888650cfd 0x25dc4b58bcd0af2)))) (q (q (q (w 0x1bc437781d9097e 0x404750821912c6 0x9dc6df803f008a 0x27bc16682c909ee) (w 0x31c12288c70546 0x29c4216451981a6 0x1c644ae896b02b6 0x1bbc0ec84bf0976)) (q (w 0x8644b188490de2 0x11474981011d42 0x31c4638dbf007e 0xb3428c893b01a6) (w 0x212201fc9ef0592 0x1bdc3a281011e02 0xfc13b873912de 0x34c0638245118e))) (q (q (w 0x1a5c29885191276 0x1464357894504ae 0x95c34b8531034a 0x9dc021809c807f) (w 0x1bd4369896f0dd6 0x1e8c6ac8de70dde 0x10e1e488c700ce 0x1b4c0a8803d1519)) (q (w 0x27649d88c71bce 0x20b20adc9f70845 0x10e49d809d0086 0x191c2eb84e90701) (w 0x25142578042813b 0x2c8c04e86af1cc2 0x22bc122815b058e 0x10e21282570d2e))))) (q (q (q (q (w 0x12bc416815118fd 0x2744a28e61045e 0x4c20adcb230d5e 0x12bc04281330272) (w 0x5440488bba810b 0x1abc4a2822f105a 0x56c16b80851cc2 0x8942988efd1646)) (q (w 0x1ce437b810100b6 0xa7c02182dd0846 0x30c2b6803f052a 0x109445780d3018e) (w 0x14c40d28519109e 0xfe12b8697019e 0x213c1b48b231cc1 0x12fc25d899d0e32))) (q (q (w 0x3a440228961085a 0x379c36f809d0e0e 0x231c298893b115e 0x95c34b84250ada) (w 0x9dc4b586f1140a 0xb2416682c7048a 0x3f4377896f0846 0x2161518d008087)) (q (w 0x28143a68ef70086 0xfc07e86f10dee 0xb347b8403f834a 0x10e4638889073e) (w 0x1bdc4bb874d17e1 0x356204ec2a70de2 0x10a09cc22b169e 0x3a4c7b789cd0592)))) (q (q (q (w 0x3d9a0adc8c70e9a 0x21f417141d98592 0x4040ad88c71ee2 0x10c3d98aef1592) (w 0x3bec6f3415b83b2 0x7439d815b059a 0x2bbc564896b0202 0x231c02187b30f4e)) (q (w 0xfc0d9438183b2 0x300c074815e807f 0x2efa0afc9ad1682 0x31dc2a7451989ce) (w 0x28cc3fe8195132e 0x16da2ccc65b1522 0xb3c16f45b7939e 0x185e14f8ba48be7))) (q (q (w 0x12e434e8a591ad1 0x3922375c2cf087a 0x180c3ef870b932e 0x214a3a8c95f0bde) (w 0x2d7a42cc66b04a6 0x36f2430c1c30bc2 0x3484170487d9c12 0x292422e82889113)) (q (w 0x3552144c39d0fba 0x163a22ec71b06b6 0x175c26c458f87e6 0x1366315862d195e) (w 0x1a7a4bfc6af0349 0x13fa093c5d9024e 0x29b465847298e52 0x2676181888a9337))))))) (q (q (q (q (q (q (w 0x52a2f4cbc50bd1 0x395a4e3c08f05b2 0x41c4e38ec9160e 0xaa45cf40e181c2) (w 0xb3c6d88a36939f 0x27de1548dca93c3 0x15fa1b3c00d06cd 0xbd43c987751bfa)) (q (w 0x39dc44e457f863a 0x225442488989407 0x28ce7718a8a9443 0x18a41f98e850a99) (w 0x20c252cc41d0836 0x2a641d6888f0caa 0x3e4c42b862907e2 0x31d2536c5cd04fa))) (q (q (w 0x191c42b86290caa 0x31d2545ca6d04fa 0x2a2c17c87730ad2 0x173413e864714da) (w 0x22445c7889894db 0x2a364478a8b913a 0x223444c83811139 0x32b44bf4381912a)) (q (w 0x2234476889d1516 0x381462f4a8b84fa 0x206c0ec831f19ea 0x2b5e4638895113a) (w 0x6440f581d7014a 0x13c58381eb84e2 0x154c02483690346 0x18b43148319070a)))) (q (q (q (w 0x3ac61f841b14b2 0x151c44688ed1516 0x29b4003801104fa 0x2bec31b86550c8e) (w 0x17e4360404f94da 0x1a7c42985270d0a 0x18dc20e826904de 0x3bfc14345478a1a)) (q (w 0x103c29142878ba2 0x9bc27f45238c5a 0x148c34746858836 0x1c6c0ea86c1056a) (w 0x1a14207830f03ea 0x189431683f3050e 0x3d8c57281a30a8e 0x191c32a804f0a1a))) (q (q (w 0x13e53680110c6e 0x1b020d1ceff0d09 0x7ac5838eb30bb2 0x44323854f1516) (w 0x18a402b804b00a2 0x4c1c2837b06d2 0x18dc003862d081e 0x68c447888d11da)) (q (w 0x29b419a833307e6 0x7ae32a827d009e 0x3ac143ca8b111d 0xfcc0d181eb0836) (w 0x13c19a833304fa 0x9f414341a394da 0x3ac536804f066a 0x7ae31b81a3083a))))) (q (q (q (q (w 0x14342b285470a9d 0x13c02b81a303d6 0x26d2027c64714da 0xfcc0e1841d04de) (w 0xccc02b8eff1446 0x47c2e6850d092e 0x1adc34286370d76 0x2b8c4da41a38aca)) (q (w 0x18dc20e826f04d2 0x196c4fb883e83d7 0x54c1da89e084d3 0x18b420781f50482) (w 0xe9c0ca850503d6 0x2b946a683611c32 0x6940d1821b1ec6 0xc3c02486b70d62))) (q (q (w 0x14342b284970d0a 0x47c13e85cd0c8e 0x22620d1c04f0d76 0xb3c40b874f1112) (w 0x64413882951c92 0x16e468d81c3014a 0x14402b854f1cb6 0x191c32a80490436)) (q (w 0xe1400381a50c6e 0x18a418c835706f6 0x3ac61f841b0c5a 0x196c0d186370d76) (w 0x9f435b8af5034a 0x146003804f09d6 0x22444bb8b811131 0x196c15482e30e8e)))) (q (q (q (w 0x7ae41a8191859e 0x1adc57a81910349 0x14441a86bb09d6 0x4027827d0346) (w 0xddc2df8a4880a3 0x2f345598dd91c92 0x1d1c4cb898b12ee 0xb8c36481d90e8a)) (q (w 0x7ec167865b118e 0x7ac1c78295160e 0x1aec08f827d0a62 0xd9c0d284eb15ea) (w 0x18b41f9804104e2 0x1dcc42b80ed1b9e 0x18dc35d85cd00a2 0x402786b70346))) (q (q (w 0x104358804e8083 0x163455940418002 0x22447608899009f 0x1aec13e80519406) (w 0x1ac40d2865b094e 0x64627584a515ea 0x2d7c42981cd18f5 0x191c3b98da304a2)) (q (w 0x332a0d1c5650a1a 0x68c6f6833303e6 0x29842068eff04c6 0x64428685651432) (w 0x9f432386b10a02 0x128c24c86370d76 0x196c0284191894a 0x36ca028caf5034a)))))) (q (q (q (q (q (w 0x223442d81a38026 0x2a34476849d095a 0x7ae13e81910aa2 0x149c206826719f9) (w 0x191c343868b19ba 0x9062b2850d0c6e 0x1d411685190701 0x227444c88350792)) (q (w 0x9043608a19111e 0x644298811f03d6 0x99c23141eb84fa 0x383c66d8e6b03aa) (w 0x15a431b85d30bf2 0x1b22120c5630a1a 0x1abc0d2889d1406 0x10423681eb0d6a))) (q (q (w 0x33c20f5c00104fa 0x196c197809f0972 0x28cc446889d1cd2 0x6942b4827d059e) (w 0xb5410742878d5e 0x15345af83a30386 0xe465d420f8ba2 0x18ac3148271187e)) (q (w 0x374c3648295041e 0x644236828715ea 0x694323856904fa 0x902107c6370d5e) (w 0x83c4478ce70ba2 0x3bfa107c19104fa 0x159453086c118e2 0xf3c58342418a1a)))) (q (q (q (w 0x30fc65d803904e2 0x175c65786230c52 0x18dc32386c109b2 0x68c32a811f01d6) (w 0x83c31b82410aa2 0x12c4075849f095e 0x402081eb0322 0x22740e288988073)) (q (w 0x1b1a020c88b1122 0x25743eb87e503c2 0x7c42f874f1382 0xf243d987a90f5a) (w 0x222c44c899d1542 0x68a00fc8c7111e 0x6462548ee90936 0x323a0d1c0170345))) (q (q (w 0x316c53941c587b6 0x7ae35b8af483c3 0x1d7c1dd83910691 0x3d74559420f8fc2) (w 0x14141db87510b86 0x16342fd87e708da 0x196c1f388c70ac2 0x5ea120c5890972)) (q (w 0xa1e28689ed1d02 0xa1c44883030481 0x20d440d8d6502a2 0x16244e787a30972) (w 0x191c35881a51d82 0x223444e8899112a 0x1522120cf511116 0x904447828788fa))))) (q (q (q (q (w 0x222c44c8f51113a 0x9f401c88c7112a 0x90600086370caa 0x13fa0f9c1f3087d) (w 0x31f415ac18b0626 0xd2a16acc71041a 0x40437a87630d46 0x4ec199c18f111e)) (q (w 0x5840f682fb005e 0x94429384ff1eda 0x10e4093869f0312 0x7cc16a831d066a) (w 0x31c46578f330d4a 0x9f408f86470d62 0x2d7a093c50d0c6e 0xfe442986a11d72))) (q (q (w 0xad43b98ddd04a2 0x9f458a811f06d6 0x4ee2868b930c8e 0x3ae433981cd16bd) (w 0x5ec128835b10a6 0x18dc684850d0ee6 0x21842da42d58c8e 0x62c15a852706b6)) (q (w 0x2e4c09d843905aa 0x49c3608d09162a 0x18dc13e86470a1a 0x9f40208050824f) (w 0x1dc1f140518c8e 0x4ae0038dd50256 0x1bc099826b1489 0x4ac0e2837b06fe)))) (q (q (q (w 0x64466b81530a0a 0x1ac458a84d700a2 0x1c093864704fa 0x14426b8f6c80a3) (w 0x223c08f800901ee 0x191c13e81270082 0x4ae2b0889080df 0x1bc120413b9132)) (q (w 0x1be00080390caa 0x2c5445b8051121d 0x9f4323811f0d82 0x49c020806f1546) (w 0x195413e80390c8e 0x3262020c2410002 0x314c3b680518b82 0x32457588d480df))) (q (q (w 0x1bc46385b3187a 0x267423d846f0792 0x225444588991d82 0x231c09d801f111e) (w 0x1adc13e80391122 0x10435481a50002 0xd541dc8c98803f 0x23444638f091de2)) (q (w 0xbc052833280df 0x346c11082fb1a82 0xcbc14784ff18ba 0x7cc0c58d91063a) (w 0x16e464c84b9177e 0x226444783c919ce 0x90408f8647059e 0x1aa40d2801f0a1a)))))))) (q (q (q (q (q (q (q (w 0xe432a80410d6e 0x30a200fc00104fa 0x1bbc37b896f0e9a 0x130c4fc83551e12) (w 0x1b2404f82a70536 0x11f432d812911a2 0x2254445889d1d82 0xe44638891111e)) (q (w 0x69413e86b50d76 0x106000801f0d5e 0x336c0b2818b177d 0x12e431b8ce70bf2) (w 0x49e13e86bb111e 0x4ee13e86bb111d 0x16e44458d791139 0x1ad4093813b19ce))) (q (q (w 0x49e35781a504fa 0x9a466d826f017d 0x32b467385b90bf2 0x369431b86af034a) (w 0x49c45785690c8e 0x1ad401c80010082 0x7c35d888f003e 0x1ca200fc00104fa)) (q (w 0x7a01cc5650a1a 0x324752401f8cae 0x2fe35881a48083 0x1bc4093cc8d16dd) (w 0x310a09dc8c70e8e 0x1bcc4638043017a 0x2b243d986f70e9a 0x62e5ef8a7282cb)))) (q (q (q (w 0xd9a0c8c8c7050d 0x11cc67941f38026 0xc0c04b42418976 0x1bbc72c80fc84d3) (w 0x1584568426b8e8a 0x7542ec81a484df 0x9f62dc82831282 0x21c2141c2270e21)) (q (w 0x81c77642878542 0xa5c714828f83fa 0xb561b9832c856b 0x2b940d58b2716b5) (w 0x7c12b83ad0bb6 0xfcc3348cfc8357 0x39ac2d58c26865b 0x2162196c255065a))) (q (q (w 0x1c2c377433387ea 0x128425981a2866b 0xdae12b827e86cf 0xc1c7aa875b05a9) (w 0x205c1cf8aa109e6 0x8a43b189cd0e8a 0x25bc5778297053e 0x28fc59987370e72)) (q (w 0xf2412288c7020a 0xa5c71442d5859e 0x1d147468c8d05c6 0x1ce44b78a050dee) (w 0x29dc5d543738e66 0x1cca1bdc0651486 0x1b3474883eb1d32 0x27521bfc8c70e12))))) (q (q (q (q (w 0x172464c43819b86 0x314c3b687110772 0x35a40308b1a8723 0xdfe06b824506fe) (w 0x35a21bdc0d306f5 0xa3e16a828f06e6 0x14c435481a5059e 0x158447582570d2e)) (q (w 0x7c12286b511de 0x340c4d682f286e7 0x47c31883f10756 0xb521dac6570d6a) (w 0xed447e89010ac2 0x1a5c29886a9034a 0x300c35a801f04ae 0x2a7216ac4b10cae))) (q (q (w 0x3be41678561056a 0x30c15ac8fd1202 0x914298841b0756 0x195c35a82570d2e) (w 0xed635481a5003e 0xad21f1c2971539 0x189450080c315f6 0xf41da8c971a4e)) (q (w 0x1a5c12285310ee6 0x300c00f86b504ae 0x1aa40d284b10cae 0x223215ac51105aa) (w 0x341431483f1197a 0x7c12b8697000e 0xb3c69c43b58cae 0xad414a8245081b)))) (q (q (q (w 0x694258801f076a 0xdcc16a81950d52 0x127425681a2856b 0xdce167828685ab) (w 0xb3c1228561051d 0xb3c14388471096 0xad435481a50a62 0x7c12b86970d6a)) (q (w 0x210215acec7051f 0xfc4167828702be 0x1aa45538911034a 0x95c14782b50d6e) (w 0x57e32b86b5003e 0x1e4c147c1431dfd 0xb5472985670756 0x14342b281ef04fe))) (q (q (w 0x1adc553890907e2 0x1ad408f801f04ae 0xa1c00f42b58cae 0x30c4b94287859e) (w 0x23e414388431682 0xb3c00f82570d2e 0xcb2143c6a9034a 0x178454c81cd001e)) (q (w 0x1dd20e6c50d0436 0x396c0ea81a10666 0x1a5c32381cd0bb6 0x1ad408f801f04ae) (w 0x159c68c85650a1a 0x1dcc14783aa839b 0xfc40f78e5305aa 0x339c13f8567039a)))))) (q (q (q (q (q (w 0x1aa4143850d0aca 0x47c00f8257056a 0x2efa0e6c6570d6a 0x3d841e48c990972) (w 0x191c10d8d1b005a 0x1a5c471811f0c62 0x9fc28686b511de 0x694167801f04ae)) (q (w 0x239467385b90d52 0x239c32b85650d6e 0x402016c15f039a 0xcc37b80a51e96) (w 0x6bc0d687390ee6 0x2b946b483f909fe 0x7bc1d383b30356 0x3464729802d065e))) (q (q (w 0x23940d2827f19ce 0x14342b286b70d52 0x57c0e688e311ce 0x1ad400f82570d2e) (w 0x2a1c0d2402d8cae 0xb6016801f0d52 0x238a0afc25307f5 0x137c6e941ab9602)) (q (w 0x6be17d8cba835b 0x6920e6c02d1139 0x36546b4421b8d3e 0x120434042878cb6) (w 0x128c77f8c46851f 0x26e45ff8cb30932 0x1aec08f864718ca 0x135c1f882630c6a)))) (q (q (q (w 0xbc405d8556856b 0x339c34f86a51a92 0x18d4016850d1432 0x2ee2f283f10896) (w 0x39aa196c6db003d 0x394c3b785f90286 0x14342b38ce708ca 0x95c13f802d10fe)) (q (w 0xcce2258569003e 0x112c31a885b178d 0x26b43b743a787e2 0x18d40168c3f01c6) (w 0xece1d383f10896 0xccc4a280bb0d81 0x2ee275802d0766 0x1b02199c36b003d))) (q (q (w 0x1ba0d8c5d90362 0x19640d28335059e 0x94c1b488530d3e 0x1434319864702be) (w 0x1be0568ce70b72 0x399c0bf803902f5 0x1dbc0d8806f03aa 0x191c0f783331bc2)) (q (w 0x23cc49d887f09d6 0x15942868633005a 0x394c199406f99ce 0x21fc03783f905ee) (w 0x175c189406f805a 0x2d2c360854b1952 0x149c01785f90b6a 0x7340c284ff0072))))) (q (q (q (q (w 0x14342b28ce700de 0x1be01684eb0c66 0x10f407e83e51b11 0x89403581b90a96) (w 0x5b469b8dcd105a 0x1a944e483810fd2 0x251436083c90ac2 0x35c49d84eb048a)) (q (w 0xe42056c5b9113a 0x234423d8297053e 0xb3c1bf82691b8e 0x2b42f28b1d02bf) (w 0x91446386470a62 0x22742b680d71276 0x2b600d802d003e 0xdec06b88c702bd))) (q (q (w 0x14640d2415f848a 0x24ec43f853102be 0x2ea4056801f005a 0x1a9a056c02d1246) (w 0x57c0d28bfb1bea 0x15b405688310c46 0x14c40378923113a 0xb4479893b0c8e)) (q (w 0x213c05d8657003e 0x30245e5406f805a 0x1bc580801e815b 0x358425780168177) (w 0x1bac728415f8286 0x1dcc17a835906ca 0x57e1f885b902be 0x73608f85f91c1d)))) (q (q (q (w 0x3a2473583870755 0x57c00c81431dfe 0xfc42b381ef039a 0x18cc00f86470896) (w 0x6672985650a1a 0x16bc34f825301e1 0x14342fc817b0d82 0xb3c129821a81e3)) (q (w 0x5b40bf86f903aa 0x1dac1fc80f10a4e 0x394c319801f048a 0x14342b281b110c6) (w 0xc4a078c647005a 0x1b042a58c711952 0x149c01785f91922 0x3c40c284ff0072))) (q (q (w 0x1434319802d0c8e 0x13ac00c86570aca 0x1bc00f82a30176 0x7c12b827f19ce) (w 0x20244cd40f1865a 0x97c395872f0f7a 0x323474841438546 0x17bc3f58aef1592)) (q (w 0x5ee32c86a70b72 0x3f408080c71879 0x5ec5c088091592 0x50c0b787110e12) (w 0x23bc1e485610b1a 0xb340d28c570d5e 0x14c416382c9059e 0x91415188c70c8e))))))) (q (q (q (q (q (q (w 0x2f020a1c01f11d6 0x1b942798b5910de 0xa8c1e4858d19ee 0x1d2c3f2874712ee) (w 0x5ee683874d139a 0xa320d8c65b12fd 0x11c46458355191a 0x2acc147867f0a2e)) (q (w 0x231c0bd8a5d0362 0x5bc1bd88eb005a 0xa8c54e80c71e5e 0x294c3a38977048a) (w 0x1d344e687490de6 0x2aca0bdc01f1a0e 0x158428a8a5d0362 0xb41228f2f02f6))) (q (q (w 0x239c0a1801f0546 0x5ee1d385188287 0x1abc2988efd1096 0x139c5ff41b18896) (w 0x3bf400f8adf08da 0x5ec42141cd8a62 0x7342988efd0896 0x1bc16781a50362)) (q (w 0x1634357884a8363 0x1b243418843034a 0x58c61f846d074e 0x2a743a380c312ee) (w 0x112c1f881b11a0e 0xa8c07881430c6a 0xcb403782450176 0xa24724406f803e)))) (q (q (q (w 0x279424385ff1c86 0x3c61678f9a8177 0x23ba0a1c2cf153d 0xb3c0a188e7009e) (w 0x2bd432d86bb0546 0x13e05f801f005a 0x13a0a1c2a30be5 0x1b02027c44d056a)) (q (w 0x202c68041b1805a 0x30fc25c80c313c6 0x112c1f883a708d6 0x196c00f82a30c6a) (w 0x203c40480ba839b 0x1c943978ad90e8e 0x239406b896710ce 0xb3c0d885e5039a))) (q (q (w 0x231c29881a50cb6 0x2424486886b048a 0xb457a801f0546 0x6c635789108177) (w 0x2bd400f89091606 0x112c0bd41cd805a 0x210405d81cd11ca 0x57a027c04f10d6)) (q (w 0xfc41d3801913b2 0x18cc00f86470896 0xda00cc5650a1a 0x7c12b8e47030a) (w 0x15942868633005a 0x2dc05a869e8177 0x394c72380bb0ee6 0x20942368151111e))))) (q (q (q (q (w 0x239406b858715b2 0x369c65789110032 0x1434319825718e2 0x2104435804f0aca) (w 0xb457a801f0546 0x1d1c4048ece8033 0x11d4502872f114e 0xa8c4638967090e)) (q (w 0xbca05ac2cf0cb6 0xeac6b0827f1ca6 0x2d4472844b074e 0x640d2859908da) (w 0x21ac48688410546 0x2bd412282570c8e 0x18cc288801f005a 0x6602785650a1a))) (q (q (w 0x2e4c35d80090ee5 0x262b2844d0a1a 0x19f40ca8d931011 0x149c017858b1922) (w 0x240c284ff0072 0xb412286470546 0x69432d850d003e 0x9fc31985650d62)) (q (w 0x1bc57a804f0032 0xcb4016801f04ae 0x1b3c05a80be8013 0x7c016890511fa) (w 0x6600488e30a22 0x23e458186bb1201 0x241400f88e30032 0x2aca00cc02d0012)))) (q (q (q (w 0x694027c65b059e 0x7c151858d0d62 0xb448286bb1202 0x31c5ba406f8012) (w 0xb3c2dc82df0d32 0x69401e8ded0cb6 0x15944c986b10eea 0x240403788f90a1a)) (q (w 0x129c2278d610d76 0x191c15180190c6a 0xcb441f8245118e 0x7c0168009120a) (w 0x2ac5948bd48033 0x1cb441186f702a2 0x282c12f8225045e 0x3a5c257858b02da))) (q (q (w 0x2c8c6138e6b0072 0xcb441f824504ae 0x3ccc58088e30546 0x14342b2863318e2) (w 0x69405c89010792 0x241467385b9050e 0x6447b801f005a 0x3c40d2406f8012)) (q (w 0xb4482801f0d5e 0x26cc68040b58012 0x11450f40b78cfa 0x18408087ff0dde) (w 0x341c1ce80bc808b 0x1d1443785ef09e6 0x1cd44bb87e5139a 0x1ccc39b873912de)))))) (q (q (q (q (q (w 0x7c12288c704ee 0x16342b083c911fa 0x6447b80b51202 0x1bc47c802d120a) (w 0x80438a40b98012 0x39bc5ac85ef0bee 0x1cdc50289770fca 0x387205dc58d0e66)) (q (w 0x7c3f580b90406 0x25dc7378b591c52 0x14c43f587e10e5e 0xb4482858d11fa) (w 0x1bc47c8561008a 0x23dc05a89010792 0x7c12280090032 0x31c32840bf8172))) (q (q (w 0x1144638e291b7e 0x34020afc2450ac2 0x231c0af829d0712 0x57e1228561008a) (w 0x20245ac88c91c51 0x57c395872f0f7a 0x9142b080450b1a 0x2e405f85f71ac6)) (q (w 0x15841e488fd0a62 0xb4482858d042e 0x2d4480806f11f2 0x2400c88f7003e) (w 0xdec1d882808013 0xfa00cccf5048a 0x242be8895162e 0x2a844e287a880df)))) (q (q (q (w 0x2d62b0848105fe 0x7c298806f0031 0xf242b0858d0012 0xa8c00f4019816a) (w 0x2b245d6827680df 0x2dc40480c715de 0x16040df806f179a 0xb412288c70a62)) (q (w 0xd0c21b40b5803e 0x1c1c74887330176 0x3f403086cb0da6 0x15842c688c70202) (w 0x10aa05cc24506f6 0x2e0417f86050cba 0x28144bb84371cde 0x163446386f10dde))) (q (q (w 0x31c05c40bf8ac2 0x38a205cc0bf01fa 0x1bbc4b782770406 0xc063897301fa) (w 0xeec2db4003848a 0x39f4022857914e2 0x80c5498dbf064a 0x25ac21182770862)) (q (w 0x1bbc4ae897712de 0x15842c688c70de2 0x2e0a022c24506f6 0x3a4439980bb12ba) (w 0x97436586d30e0e 0x11408080fd00c2 0x2e4155829d0006 0x15841bd8019016a))))) (q (q (q (q (w 0x2412288c70a62 0x1172001c58d003e 0x18cc5728e5b075a 0x6340e382550386) (w 0x7c12b802d000e 0x10942b28da3001e 0x3e323850d0012 0xfc77184c1136d)) (q (w 0x255a00cc0090ada 0x40407e8aa10902 0x9dc39c86f7139a 0x222c673800f032a) (w 0x2c0400c8891112a 0x91446383c919ea 0x2400185e5003e 0x9f415586de801f))) (q (q (w 0x1bbc50289971a02 0x1c1c36580fd0de2 0xf40248e911696 0x6541018cbd0a9e) (w 0x191c298842304ee 0x109400f8245118e 0x1434319856d0012 0xe42da85268033)) (q (w 0x377c53581d702da 0x3f403080c700de 0x1ce450286f70202 0x91446380190e66) (w 0x15b42f2811f005a 0x18cc00f80030666 0x34c05b40198a1a 0x15ec2c080b500de)))) (q (q (q (w 0x10340d24039803e 0xa8c00f82450d62 0x3c01c80191212 0xfa001c003003e) (w 0x7c007c89d1e0a 0xb40018af50012 0x7c0078af48007 0x22007c009005a)) (q (w 0x243200cc00f195a 0xb600189330d76 0x292465883771521 0x1314263820112ee) (w 0x35a42c482870e66 0x196c46382a318d2 0xb4001801f0a62 0x2400781a50032))) (q (q (w 0x1a4401f8898801f 0x1abc0018009001e 0x1abc0074009801e 0x7e35889108033) (w 0x3c00180090032 0x30d44cc8bce8007 0x17dc1b68cea8013 0x3d4220400f8be2)) (q (w 0xb3c54e401987f2 0x5bc5bd402d848a 0x41201cc22d0b22 0x2e84447403f9b2e) (w 0x1261648836808b 0x2232037c6491699 0x12e426b80b58742 0x12e426d8f3c816f))))))))) (q (q (q (q (q (q (q (q (w 0x66c5b740b99132 0x8a411682850e7e 0xb941718d6904f2 0x2ee3a78aef1592) (w 0x39243018f0f0a75 0x3b044c480bb102e 0x16ec18e8895110e 0xc44986b51132)) (q (w 0x2ee44e86a9113e 0x2fe40b87cd1c61 0x57e40d818f1875 0x142a0bdc48514cd) (w 0x14c0d3418d9a0a 0x69e77f8418834b 0x6fe2c685931e4d 0x2ec20e3caef14f9))) (q (q (w 0x3f20b8c30b02e2 0x13a46db41cd8a7e 0x80e0cc827883df 0x85e0cc819b13a5) (w 0x86e2c88ed90a35 0x226a129cdd906dd 0x113c44d42558006 0x25ac66283e71116)) (q (w 0x3c2c74f89e684bf 0x2f400e8a531946 0x2fdc12f888f02ca 0x10bc306860907da) (w 0x2ebc1918cc51eb6 0x221c12a88931e1e 0x25bc4468899112a 0xb3416487c312d6)))) (q (q (q (w 0x1c6424089e682cb 0x1d343d98c670086 0x97e16486f71592 0x1f7c2fb822d0085) (w 0x22540b283c90f4e 0x33d476f85bf084a 0xb3444c82c9111e 0xf940d74165910e)) (q (w 0x294c21683491136 0xf2405e888b0f16 0x225444381910646 0x30c0b28edf19ea) (w 0x33d476f825f01fa 0x223c44388951132 0x59612a8892817b 0x19d441a8a031a19))) (q (q (w 0x9a638b8000835f 0xa8c13ec0eb0001 0x224a140c6751406 0x226435e85bb0006) (w 0xa8c0164287913e 0x30c44e86af113e 0x112c31a83f11a66 0x1c2a144c89d146a)) (q (w 0xa9c14d86ef16e2 0x130c1aa86c91e12 0x222c23e80af097a 0xc4498895110e) (w 0x3b0404f428f8cb6 0x12e40758835090a 0xa3c1f88a091a66 0x196c001836906ae))))) (q (q (q (q (w 0x431b86af113e 0x268c76880fc851f 0x2b244ae87c70aba 0x205c40788110876) (w 0xa9c14d8b710d32 0x3b0423e865b1482 0x2bc25e84c3189e 0x112c445847d015f)) (q (w 0x1abc44f8289051e 0x227444a88870bca 0xa261b480031126 0xa3e44c88950321) (w 0xa2414742b59116 0x92217ac88b113a 0x1cbc17386510452 0x1ecc03280610e9e))) (q (q (w 0xf2425c84f318c6 0xc44a88871412 0x34cc14080c306ae 0x926225863507e2) (w 0x1b8c17184e71d81 0x3ac3058835090a 0xa04124800101da 0x18d422583f11a66)) (q (w 0x2154144889905ea 0x12fc6304249913a 0x2b2404e89f90f66 0x7fc1648b570482) (w 0x12145a882e305ce 0x30c14080eb106a 0x44468895110e 0x16c11e8b2e8513)))) (q (q (q (w 0x215452d889f12c6 0x20d400080031126 0x32dc44c881b00fe 0x20d41db83230792) (w 0xc4498c6109e6 0x267c41942f5911a 0x1ecc3d38ac912d6 0xda467a889505ea)) (q (w 0xbd644680031126 0x288463382a702b5 0x1c644d586af1132 0x33d444a8887097e) (w 0x223444e836905ea 0x2ebc68842f58492 0x1bcc67a8101063e 0xbd43a2874912d6))) (q (q (w 0xda444e8895110e 0xc4498249111a 0x1ffc2ae889085eb 0x30f421084ed061e) (w 0x15e43b683e50cfe 0x221c18f8cc5085e 0x2ebc1918369112a 0x224c25782a30c6a)) (q (w 0x11c428e430b8006 0xcb625f87f68627 0xcb4199cec50ed9 0x20244038ac9139a) (w 0x22544438baf0616 0x224c191831306d2 0x255c080430b8006 0xc2c3c88ac901fa)))))) (q (q (q (q (q (w 0x225444383230626 0xc2e001889306d2 0x12140678aab145d 0x91c0ff8950865b) (w 0x11c468382e70c1a 0x25ac3a682611dee 0x1bbc37b8a051556 0x3f40ffc2a30de2)) (q (w 0xcb441a830b0186 0xc4498895110e 0x227417a82a306d2 0x3b12130c249111a) (w 0x378c21687911592 0x2e2c06a80c905da 0x22544438b4719ea 0xf9c001889306d2))) (q (q (w 0x984445889d08fa 0x124206ac249111a 0x39a2124c88d168a 0xa3a130cd2f09be) (w 0x33840d7428f8d5e 0x6ba176c0f7035f 0x39a4272843f0662 0xa3c44f82ed1502)) (q (w 0x35444e8b010002 0x98417841af8c92 0x2130c3f10c92 0x98407b8ce301e2) (w 0x3524671827e84c3 0x354130889f09ce 0x6be44e81af1116 0x4760a7811d0299)))) (q (q (q (w 0x46c27a83710511 0x222c1408485065a 0x1bc437e80c30492 0x2aaa130cac90f66) (w 0x9fe37881ff0902 0x407582611069 0x224c44a888704fe 0x222c140888d0006)) (q (w 0x30c07e80c30492 0x274612878681d7 0xfa44ce83b90de2 0x25c05680fd0c0a) (w 0x221c15a85e51dc2 0x222c23e80c3112a 0x227407581af0896 0xbf41e089c8815b))) (q (q (w 0x112c445847d015a 0x227406180eb035e 0x30f464f852e815b 0x11f40018893110e) (w 0x32455f860d0202 0x2bbc56489c112ee 0x1ecc3d489c90e9e 0x11f417e8e230782)) (q (w 0x1abc44c40eb913a 0x986147888a835f 0x11f444380af113d 0x22540c880031126) (w 0x222c075889d04c2 0xd8426e8c16815f 0x2a841e48b1281d7 0x98600188991e1e))))) (q (q (q (q (w 0xa0623084e51cd1 0x2744448855d02bd 0x98418a802f0066 0x282407a831d0a16) (w 0xa041788d4919e2 0x35427580031126 0x58c23681f105f6 0x227a057c0ad015e)) (q (w 0x944000415f931e 0x9860ff810284a3 0xa0632e847114c9 0x16338832b0009) (w 0x3c3c29f81ff0399 0xd543b680031126 0x2254240888708e2 0x2c8c734838f0d5e))) (q (q (w 0x121441a847d1116 0x3b047068a3c839b 0x224c0e6889f1356 0x16220e6c88d0006) (w 0x7fe446889f1356 0xedc0a8823d1b01 0x1cc444c805b031e 0xc8c42a808312c6)) (q (w 0x1f40d283a4831f 0x8940f780a10152 0x1d3c17182e7058e 0x16c61e8baf0f22) (w 0xc4498855110e 0x1abc78741a58122 0x224c19181a50ffe 0x4e456b41a58006)))) (q (q (q (w 0x2bc446889d1036 0x4e40a881a48273 0x2c8c734818f09da 0x418f876d03fe) (w 0x224c44a8887039a 0x2bc44680d50006 0x121441a848108e2 0x63e44e847d1116)) (q (w 0x7ec7648b650271 0x40ff831f13f2 0xa5415182a70536 0x215444a8887031e) (w 0x11b405680af111a 0x121441a848108e2 0x25ac39d40ad913a 0x1e9c08089cb15de))) (q (q (w 0x10c12f8de70f66 0x6bc09cc9e702b6 0x222c1248f2b097e 0x296c44f81d91646) (w 0xc4498895110e 0x63e734888d08ae 0x225444381d90271 0x2e2c4d581af19ea)) (q (w 0x22341f3838f0492 0x35405780ad031e 0x279c0d74139913a 0x34c06384f71942) (w 0x27bc0ec8ed3059a 0x224c44a8887048a 0xa8c4c7889f0006 0x227405680af111a))))))) (q (q (q (q (q (q (w 0x1cec29b8884834b 0x7433d842d017a 0x25ac07e815b0202 0x1e9c5778ac912ee) (w 0x76402187b30f52 0x13ac44a888713ce 0x179408a80031126 0x3540c781a5071e)) (q (w 0x223409c889d015a 0x26ac0024043815e 0x69402188990d5e 0x22340018893110e) (w 0x16056889d015e 0x10e17181c10e89 0x226444686af02bd 0x1ecc5eb8682817b))) (q (q (w 0x3f43788ac912ee 0x179c79c40d5955a 0xb9c34185930bd6 0x1ea43d3874f12ee) (w 0x3340628aa10f66 0x280c05e8cf501aa 0x22340568005106a 0x224c44e8895015e)) (q (w 0x359473440058006 0x3752056c4d71502 0x5240a68d650116 0x184c5d340bd9d7a) (w 0x4e631f846681ab 0x56e3c2880915a9 0x122c0ad86ff0235 0x57e15c80008237)))) (q (q (q (w 0x20c3c1870001 0x95c077418f84e2 0x3ce12b80f281df 0x2073c0e70001) (w 0x9b400040e581ca 0x3b60768000834b 0x20d7c6370001 0x190400041cd8c86)) (q (w 0x6060c0800083df 0x20ffc2670001 0xacc0004249849e 0x60e0c18000849f) (w 0x20c4c1890001 0xaec000425f857a 0x9b64d0800084cf 0x2138cb070001))) (q (q (w 0x2e74000428994c6 0x3060608000851f 0x2159cbd30001 0x2fb400042b58aa2) (w 0xaee42b80008573 0x211ec23d0001 0x95c73c42bd98d6 0xbd612b8ace85db)) (q (w 0x2185cec90001 0x95c34b432b9b1e 0xcd672f8000865b 0x3c321a1cf690001) (w 0x95c145436d84ae 0xdbe12b8cc08517 0x21b8ca450001 0x7d40004377892e))))) (q (q (q (q (w 0xe0666b800083eb 0x2f521c3c2570801 0x1fd4000438984ae 0xade15b80008723) (w 0x212bc2571619 0x38400043a58ac6 0xe9e291800081c3 0x23a2000cb990001)) (q (w 0x26a21d6c8f10006 0x1a644aa83b1873a 0x12bc0d143b38cb6 0x2ce441d43b5893e) (w 0x6641148b3287d3 0xfee35b890287f3 0x100670f890511ee 0x34c032830107d1))) (q (q (w 0x23544a08ca313f2 0x9142af896f132e 0xf2464c84bd0986 0x382c43243018b76) (w 0x1f7c1718aa10bde 0x130c18087450f4e 0xfe47768c99045a 0xf2416785bb0abe)) (q (w 0x1dfc3534301848a 0x36c47d43e98c96 0x924317440f875a 0x2bcc18544198cde) (w 0x93c0c7442384e2 0x18fc0d3424f8492 0x30c2215c44907e2 0x350c7b644318c9a)))) (q (q (q (w 0xfc42348d2b0162 0x11244d784d50c9a 0x10e614d8b3e8163 0x10265fe8a250811) (w 0x29ba21dc6051b09 0x21f2220ca0512ee 0xa14262869517f2 0x11860ef8f3a88bb)) (q (w 0x2f4219ec0db0679 0x270452344638642 0x18941594467940a 0x97c13e84b116ce) (w 0x35a4142873e88d7 0xb3c3a78aef05c6 0x34e43038dca850b 0x313c6944491859e))) (q (q (w 0x260461088a2892f 0x8b41dd83c3132e 0x1e644af87b70452 0x157428483031e9e) (w 0x1f2471c449f8b76 0x4142dd87370eba 0x16343dd44a1859e 0x1246e244b38abe)) (q (w 0x13de1678b0e89b3 0x12ca27fc22f1dd9 0x1ef473f44b388fa 0xab42428aaa8a03) (w 0x169c0c485288a17 0x145e30e8c2c8a2b 0x3472291c0051135 0x63a29bc81b076e)))))) (q (q (q (q (q (w 0x63a0c3c15f030e 0x12bc63f41898312 0x14ee7168420895f 0x3dc07a8b910319) (w 0xfc4678844309ca 0x2ec44d86490896 0x32620c6c6751136 0x2bc022453f8792)) (q (w 0x22722a3c89b031a 0x280c23685470d92 0x223c42a8bff094e 0x135c0c6889b015e) (w 0x226c0c680af111e 0x16ec32d8dca831b 0x151e44d80031126 0x22642a4c6bb1135))) (q (q (w 0x3b042fe45478a8e 0x15241f282871e1e 0x280c15184a70002 0x224c31a86910a8e) (w 0x113c0c6888d0006 0x13ac02286751136 0x1adc3d842879136 0xa1e44d82870a8f)) (q (w 0x223c2a4c6a90009 0x224a2a5c89b050e 0x226c446800314b6 0x223c0c6854b113e) (w 0x3e2c037418d850e 0x2b42828e6901ee 0x55c72e84d71aca 0x226c40d844d0c92)))) (q (q (q (w 0x3c3c1d08d6b111a 0x1f942dd85e50a62 0x20d423e888f1026 0x203c4bb8a910916) (w 0x2b60c6888b186a 0x1b340ba8c3d004d 0x66410b87110e06 0x3b0446a8af10336)) (q (w 0x221c44a813300e6 0x2bbc4cb86910a22 0x203c4bb8ac1102e 0x280c151829b0cb6) (w 0x30d433a80ad052a 0x712013c18d1116 0x39741f78e69016e 0x35ac446881b0c92))) (q (q (w 0x179401383810742 0xa8c40987e50b76 0x1444780ad1406 0x9e61a889b0cea) (w 0x9a039c44d0169 0x280c0a980731e1e 0x226c00280ad111e 0x9e33a85e50a62)) (q (w 0x1a442dd8ec10d39 0x17c40f282e080e7 0x16ec29f40ad845a 0x9c7a2889c816b) (w 0x9c05a888e804f 0x223a013c6911d82 0x253a057c6bb015e 0x1ad4057888d07ce))))) (q (q (q (q (w 0x634445878b1136 0x255205ac0271132 0x222c446833d1d82 0x226a05bc691031a) (w 0x2d440880b7015e 0x22644b680271132 0x152444d4027804e 0x2de01380b5913e)) (q (w 0x9c44f86b11135 0x183a013c0b7111e 0xfdc26840b781ae 0x39c09941758cda) (w 0x9c0b241c580ee 0xfdc0888a14804f 0xfde1dd85ee850f 0x149c17d816d1659))) (q (q (w 0x13da268c0d70a4a 0x221c44a839f0aaa 0x373227bc18d1116 0x13dc11681e51d16) (w 0xb920f2c5bb0abe 0x181455f89f9045a 0x1d3c4e089971c92 0x17bc3f587e10fbe)) (q (w 0x221c44a8ec103ca 0x157c348818d1116 0x7961e488930b76 0xce227bc4bd0986) (w 0x1924226806f07de 0x1a447608b7c80df 0x206c0aa8f8287df 0x39a41f787df1ad6)))) (q (q (q (w 0x12e41c7839700de 0x113444985bb0abe 0x141472e8f5287df 0x12e4264815508ae) (w 0x1b7c3ce888f084a 0x17d42f7881b03be 0x223c22688951ad6 0x37c435b889c88af)) (q (w 0x1a4476087df132e 0x35ac29b84568a93 0x226c22683ef0a92 0x9c25c84f7111e) (w 0x95444985bb0abe 0x1adc50182e287df 0x39a222bc50502ae 0x115c1ed83d500de))) (q (q (w 0x226c2268d6b1036 0x205c409874f0fca 0x224c2dd855f1842 0x388c44042cb8596) (w 0x204c40a87e5139a 0x226c00286751282 0x223c1e484bd0986 0x63444588870596)) (q (w 0x224c2dd855f0972 0xb441148eec8597 0x38e2168c5bb0abe 0xb4444944579ac6) (w 0x35ac29b85f489ef 0x226c22685490452 0x224c2dd855f0972 0xb2c1f784f7111e)))))))) (q (q (q (q (q (w 0x95601382550a22 0x2ba165c2290be9 0xe744a040af8d6a 0x226a1f7cc25126a) (w 0x2be12a8899015e 0x9561c98c951271 0x2ee32480bb0879 0x2d221ec6a91135)) (q (w 0x2bc5d040b5815e 0x2be44d80b5111e 0x3d4444d80051545 0x1fea05ac18d015e) (w 0x1d143fe8ae7102a 0x7042dd87891506 0xf9c1918427198a 0xcf432d87f1059e))) (q (q (w 0x224c0c6888b110e 0x227c44d85110006 0x9c057888d016a 0x2be4628d6a804f) (w 0x1be001836100dd 0x2bfc3fe87c31c29 0x2274501865b172a 0x1ac444f85bb0d6e)) (q (w 0x224c41a844d0c92 0x3c3c44c818d1116 0x26ec0ad40b58006 0x3d4419e8a0302b7) (w 0x63444580b5111a 0x63444589e90d76 0x223205ac02708da 0x135c00188930172)))) (q (q (q (w 0xa8401640b98d76 0x226c05c80b486c3 0x2f445fa8216816b 0x27044bb8c430173) (w 0x205c407819b0e9e 0x196c2dd8df10eba 0x221c44a889f1d82 0x224c358818d1116)) (q (w 0x1aec78788990006 0x2274236889b0006 0x126c734838f0956 0x2d601380b50952) (w 0x2d444786750a45 0x126c21e889c8937 0x250416881e4887b 0x224c03985bb097a))) (q (q (w 0x1e9c4cb889b0006 0x265c261807283cb 0x2a84039c7a703ca 0x227c013846d1132) (w 0x226c0018893087a 0x226c35a80b5111e 0x94a013c49b113a 0x63a05ac3930546)) (q (w 0xb2c4fc41e595da 0x4aa129c4c309da 0x2ea095c899004e 0x12e434786250cae) (w 0x1cc55084f308da 0x227c2dd895f0b16 0x14259825f0d52 0x14242b0899d0792))))) (w 0xc0d788911126 0x634445889b004e 0xe7 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,73752592536779443454320692),(1,2040039),(2,138555176583265),(4,38388006967746293205286972),(6,119860593524869),(7,500914421643819640010615308132436888911916),(9,119860593524871),(11,119860593524883),(12,1108007568621101203),(14,2293765),(15,1148554810284179552),(17,12101532525199028715525),(19,1876136),(20,563012082607071261),(22,69823015329812),(24,6235476935654773530676),(27,73753035317191154599231637),(28,4169459613248996679725),(31,38387453524891685272068134),(32,2535563671855448907461400188731396),(33,47833453936700),(34,136900472979552),(36,213862125658156),(39,69827377856572),(40,38387564173825980926386238),(44,7305658333200229924999),(46,53174799183416265153256422488200593412),(54,1387155418031472676),(55,136904298946775),(56,1071984270166769830),(57,7932856642751752314932),(58,563003285104361501),(61,508960090381336593),(65,508963389252026455),(66,169333179719700),(67,136355616112736),(68,70126146921143557438939268),(75,50583239688212),(78,154489773064237),(79,4686022487209388245054),(83,7674638256168252833927),(86,111232981829720296198225965),(87,1265573625080905745),(88,9408979012007084335266),(90,940931148534572090232270241845),(91,153937332576273),(92,4237604392511168497802850775393502305053892614),(94,4868335444997432160694707304972433),(95,130568674500338612504674366),(96,118208037281844),(106,1130533264211607716),(109,16979255381),(112,631416521395998294261552521268),(114,117107988783156),(115,86321663090740),(117,9408947489558740271319),(118,117107988668468),(119,702643465285042229),(120,8523849781),(121,954845044417790005),(130,170432825565222),(134,391859901523525685),(135,9371945885879246176398),(137,139649050722388),(141,4612068857383009550348),(142,8191210138977971642510),(143,1966243),(145,8560320698775009263749),(146,122416283436329226899832838),(147,96724396254816647764099101),(148,563005485268770893),(149,16107503721),(156,72846304058987637320040653),(157,1873559574507012125),(159,68007870329103000978653317),(161,572025879736524820),(173,563000536660934676),(174,1139534415213011092),(175,103915459944500),(176,138554573168781),(177,1121517267924459668),(178,1376358),(180,117108928127037),(181,175929444237329),(184,257522057164249040121491521541),(185,1315079681447600132),(186,1148541614736203933),(187,1315106069726666756),(188,1315106070263537668),(189,4612235510913610252317),(192,92919806599220),(193,125905424130100),(195,73751042816591677388529716),(196,73752924452052736723288116),(197,1720550988039798831),(198,1745064),(199,9002857882567748780084),(200,563012082942615637),(201,8449613208337075839173),(206,508963937195270152),(209,131956026753228),(210,12684795956),(211,604183958291987807583545737422),(212,126455515504774),(213,7896161295394677637173),(214,8265145765950108827744),(216,1148554809210437728),(217,16711491636),(221,14906410433264648798261),(223,6653432572926306143540192748372038),(224,227054990180414),(226,66497856775238581174181940),(227,238048428597286),(228,4686036006804967432262),(230,16443416628),(231,537330359618613449152261136518),(233,73752776990707731460759700),(234,102266259734690),(236,1024059),(240,4685981961960507113520),(242,6896623436806820511134950149881908),(244,126034501461787381667758092),(245,136904298168416),(247,16443547700),(248,1121514519011033236),(249,981900731069595794),(250,70126147164345635039248436),(251,130302598029444),(255,12013838388),(257,170431215026223),(258,128462463042712374295805999),(260,169330495365156),(261,995412629462950021),(262,1148538315999994006),(263,15348200035464847679556),(264,33551454927356013437829124),(265,68009752131199995640807559),(267,262474421304599456974683562005),(268,4026925064),(269,911231467481445198121057140781),(270,7047444454062500708488),(277,175930249420817),(283,8892267488468502978696),(286,77077913128302342915104820),(288,53332421566493),(292,12550823988),(294,84628718488138369597014082),(295,9002853371271070253108),(296,12013690932),(297,275381894428727563850984698548120964938781406572003372),(298,111225344864159682423021613),(299,623989789994527079329942306869),(300,74357239914028594649202823),(301,126035018141776923609833493),(303,139100905775156),(304,20771337624602265345176693796805705736),(305,8523409190731657134287),(307,139100905906228),(308,1013428127953821748),(309,226505636954141),(310,16442687540),(311,563012082606972957),(312,851275997957562420),(313,170436315299878),(317,463918595072999471),(318,117108525670452),(319,46691668915620048241965111133765804052),(320,563003286044237884),(321,14610298719827592052753),(322,130870906004782961385635868),(323,76472749435906351315771549),(324,1139514621251829812),(325,623988277066311086771828523061),(326,1842008532686258180),(327,9335025395928627650612),(328,563012082607071317),(329,508963937195294737),(343,14020088508101261893661),(345,564567156693471044645457993780),(346,1026939476591665204),(347,9002970478055991173172),(348,1139542110049198132),(349,8117540287063797047348),(350,7859209280796557885492),(352,1148553160883421371),(353,32988906012692),(354,138551150108828),(361,572017632392921147),(362,1139542661952872654),(363,140200551743650),(365,594278926303732231058777817224),(367,38388006967723750465118228),(372,80273342496835),(374,1008859098793811989),(376,1121518367436087446),(377,887298196832829572),(378,85767611654165),(379,950348591616016516),(380,124804368744580),(384,38387564214363326515789877),(387,6490685544094578573011241157541941),(389,9408623198495906701364),(390,812186592599971418775486529540),(393,563003285842878534),(395,116561924366468),(396,125358017388676),(397,125358554259588),(399,6510272591),(405,9335097462319832473652),(406,139103723774005),(409,84628718488134521172017170),(410,77078356079871730688172084),(411,8080633274370245238932),(412,126457663250566),(414,8322211925),(417,4645216558143371612435585889779764),(424,1477237857751433221),(425,12839492374438441811996),(426,15053020595190753755202),(428,923326993851793540),(430,4026966045),(431,932334193106534532),(432,69822545371156),(433,8389042196),(434,986377388634980484),(435,1139542661952815261),(437,1376309),(438,702644564997996597),(439,1711436586065682485),(440,59243416400315122732539956),(441,8523259933),(442,13429734148748914237484),(443,4868352778273971378809521342300212),(444,9335151509363719110844),(445,55528894382085),(447,119990573529169360849379332),(448,1080950232232017972),(451,85771907293237),(452,623994324093756107127457480757),(453,138554371768461),(456,9335020892328060756020),(460,1148550411634647238),(461,1860056472676393039),(463,1842030525603495980),(464,572019281996005463),(466,1085494519158644788),(467,604186376475645909420677234740),(468,762601290481541885112554242054),(469,1121517267924459716),(470,14227914836),(471,15436669071),(472,274854728797776962301364633666),(473,63473212974266446591045718230008610878),(474,1080985420899664029),(487,1148555360443424943),(489,15532635927911988576300),(494,72845344589573134576918664),(497,279255616047169556),(500,631424382291869186307911303358),(503,4259615214973147842881896816383645245340237868),(507,13577312605488510992463),(508,572019281995644975),(509,139103322161238),(510,108313439338637),(512,64682217331340772257742901),(516,20771378191899166632398626289141383188),(518,8523317298),(519,1139537163924963430),(524,77078097897519442973646900),(525,990910679573102740),(529,5172559195142712144406017662394420),(531,4685968447862754500695),(532,846828064969070597628530188358),(533,69219305198682468769243342),(536,9408839394920943370390),(537,77078245444445487419154622),(539,126035128867289459990233148),(540,1842040974185308206),(541,563003286044172317),(543,999917878962077846),(544,15385147566804842225684),(546,3121521),(555,7464813136390581461053062255345711),(557,311998672964313385240023810056),(558,266419144450050046375197840424200480025032976761331758),(559,3837386691425694507076),(560,13134550210374361554989),(561,841831267048722031688428978182),(562,1085494519158989007),(563,15384998935372755279892),(564,1139534415213011077),(565,76473413554718499652476980),(583,2150173130585465956269840052797468),(584,8523726908),(585,508960090515554321),(587,551315923019910383822771350907974771392556),(591,2576145826757548943048334918565950),(592,4685981958661636268070),(599,64382863906313925882445969),(602,224873012699202),(603,1135030266232430748),(614,12913288357382778961998),(616,6896781910058950643047596661841973),(620,3911160138226731360260),(624,140204377366732),(631,1585336894333091919),(637,1144032512986611838),(639,4169459613798484131857),(640,15680200893645992788004),(645,15385147560757058314260),(647,15436906723),(650,8892375604548789968948),(651,1148548762098712766),(652,9408879927867479441540),(654,436899747497435206),(657,16912810081),(660,1062977070777794724),(663,14611532850166615474222),(669,6653234531235698502246146660622415),(670,13208377720715449483311),(671,4685981961959768834110),(672,13208337187766832341039),(673,8449613206687674122437),(674,131407277514886),(675,16711950460),(682,123314344747336099095494722),(700,188024743452742),(703,574474001959604417141375287428),(705,279807395833728110513388732462),(706,10367565622565296332870),(708,69827377741911),(711,9002997515050206601364),(718,4612194980717128024093),(719,13429788193594314162220),(720,13429788191944442880044),(728,76473782561661419192287405),(729,57179973910536),(730,1135039063399170220),(735,309519165997544756919495245870),(741,13503521126143398363182),(751,1080995317645164718),(753,1144045712428351662),(756,38387564236878025916399665),(765,4612194980716792684626),(766,4058752127208035860542),(773,75263823593770421912248452),(775,18790645777),(776,1112516666678870180),(778,1139535514053419196),(779,21103786620225480697436294949458362421),(780,9335178530961013309619),(781,1130525566757953671),(797,9335083949870810767524),(798,4685896367176086364180),(809,9335178527112722612397),(818,119688268305299409180672066),(838,47834259308564),(845,1445725307562344510),(868,69827377725500),(869,1769950940997263366),(870,1787965337157812228),(871,68725651447861),(872,128450877253388956818538501),(873,1823994134176776196),(874,126035128889807458127224852),(875,126034501659974905484714052),(876,1751958533056086060),(877,434205),(878,227057674731558),(880,4169401060405453291540),(883,999887088206897294),(884,59157542524971855709911636795445379092),(885,609131789255712101702833127477),(889,3449113),(891,3514649),(893,1585335794821365789),(902,14352044320389790793794),(903,14499618272979467206722),(904,1783483730447679532),(905,14794766178158820032578),(906,1819512527466643500),(908,14942340130748496445506),(913,11252991316006586122306),(915,2531348),(919,3547445),(920,436900846740570182),(926,3252549),(927,307041168527758110209454997532),(929,80273342496875),(935,3547457),(937,3318085),(938,3318109),(940,3318111),(942,38387896273771601955635238),(944,3023177),(945,3481929),(946,1616849446199934984),(948,1026900988382969956),(949,954843394345042004),(950,14610298737421724516418),(951,1134987379439861884),(952,1143994578694602878),(953,131951194325124),(954,963850593599782998),(955,1035908187637710950),(958,53332488126481),(961,1099005867796832419),(967,136355616923774),(969,1008886589873487968),(970,2031669),(971,462804624196584106184806590227570263031828),(975,1580821747216007212),(976,657604719426961424),(977,7583809553),(978,1580810202880581638),(983,71334445664062866655125668),(986,136354073264332),(988,3121495),(990,3481957),(993,3383655),(995,3449191),(996,3481959),(1002,59485508672314747789346716269643661378),(1003,15385052987366524493860),(1004,139104865755262),(1006,33854018585804027250196524),(1010,3481969),(1014,13577312604388730732561),(1015,1657393389933207569),(1017,188025011920983),(1019,193520556818511),(1020,1144039658134085701),(1023,57179973926920),(1024,178677753569324),(1030,4612194980717128286244),(1036,32039670540121858879045636),(1038,7708187255893969360900892949757981),(1039,1531279404817883165),(1060,1819630178902294588),(1070,8080633258976881049740),(1071,3837359667078345818120),(1074,15053034108739421585474),(1076,13208440776058035019846),(1078,14021056788619625930829),(1079,1711436585126076507),(1081,1720444883154198590),(1082,1823994134915096582),(1083,15638257893),(1084,1878069770868924493),(1099,572010484828979260),(1104,557135586046667262227242877063),(1105,2576170584952838601561957374214188),(1106,18112881625602677411431079099358388268),(1108,508960090381336636),(1109,63473212944555885574409613688323981356),(1110,1148554259388358860),(1111,138552828133500),(1112,1531279404348096532),(1113,12544348973407935283220),(1114,1080981019094589574),(1116,21103766337811040899765554716277588012),(1118,8276134276314787336632057165553712),(1120,139102919516317),(1122,3023129),(1123,67),(1124,114861087508177387602190381),(1126,4686035998008270356542),(1127,421967749342159459622588177011004198264836),(1128,572010485097603134),(1130,20804255763),(1132,136349240836228),(1134,1531277205727518788),(1135,69827377405981),(1136,1585336894333083677),(1151,881501563393400308432514744324),(1166,1531292598890307652),(1172,1531292599561445461),(1178,277331515939669825596911108140),(1182,277318517883936931955645480969),(1184,210015244632123),(1193,2892057),(1196,114860497212369227316109380),(1197,1052357243690982083009507115055),(1198,3416421),(1200,51682885550100),(1201,51682885550088),(1202,169330495414325),(1203,169330495422517),(1204,9408812373322977894598),(1205,3383639),(1206,16980517032),(1207,3383607),(1208,2547993),(1209,4161183764),(1210,5704761397),(1211,3416445),(1212,3121505),(1213,1589839396126687324),(1214,980554901272097694701622673437),(1216,14093884496544566927422),(1217,1585336894333083733),(1218,18790645767),(1219,1139547609150505044),(1221,27717001310),(1222,188574767759422),(1224,8449599695888791928980),(1226,9408839395470833500310),(1227,3383679),(1230,116559507660869),(1231,188022797295635),(1234,1044962114592628775),(1235,1035944469373296661),(1236,262472306053458114634320543810),(1239,1148541614467752086),(1240,463918596079779860),(1246,468430991934406694),(1247,2515281262251981731508037960089628),(1248,3416405),(1249,13171538280711226884156),(1251,9408839372927153684625),(1252,3579082728199984545812),(1253,1824004582758588422),(1254,3514721),(1256,623994625845600194305648066696),(1259,3992279858616762383393142519677769382013452292),(1261,508960090515480605),(1262,1720444885033402430),(1263,436899746759032880),(1265,210015244730462),(1266,210015244755038),(1267,68727060791341),(1268,92369446412309),(1269,69825498636336),(1272,3137905),(1273,3023207),(1274,8191250689517230866567),(1276,262470492037476332793191841836),(1277,572019281996030039),(1278,13134550210371207331845),(1279,14093884491596093440062),(1280,9335025395928627650708),(1281,138549740666941),(1282,3416373),(1283,391859901523542054),(1284,9187514498681872752846),(1286,311992929939422362203222278210),(1287,572017632124321840),(1288,3514709),(1289,38386973864503724162400276),(1290,9335052421375286984858),(1291,1481734860644581396),(1293,15237506058024617959494),(1294,14094852773211955454014),(1298,3121509),(1299,1391681012522254396),(1300,14020097521897922011165),(1301,1445688469291941908),(1302,53198639728292136364343429),(1303,3407892),(1304,3121463),(1307,4161142822),(1308,436899746758688776),(1309,170432825540646),(1316,2271904730338006202848682145497134),(1317,29140413874196),(1318,9371959420870940672028),(1319,13134644792563942072388),(1320,14020088513050138288205),(1321,3449161),(1322,2892105),(1323,3837359667078345834504),(1325,69825901371479),(1326,9298239993615932465205),(1327,8449622214436684669076),(1331,4612235510914415722556),(1332,1080995317242536077),(1333,169328817643556),(1336,1603343596529541197),(1337,21475876912),(1338,9335097462319832735908),(1340,9335097462319832473764),(1341,8191340761509778399374),(1343,1139514621251829917),(1344,1108005919353659542),(1346,2810167),(1347,8523522101),(1348,8117526762517664342163),(1351,3579091739247999860806),(1352,1711437685778513980),(1354,4612172460519632535612),(1355,23689936956),(1357,563017030140674077),(1358,279256165802983444),(1360,193521630584924),(1362,12101573076292473503812),(1364,14906410433264178659372),(1365,15385147558008749203476),(1366,4026925076),(1367,9002984003701568995476),(1368,1148555905367113890),(1369,563017030878871612),(1370,175930249445405),(1371,12101573076290661130248),(1372,423386199231971366),(1373,7674638264415596716168),(1374,76472675441733133644497041),(1375,1531277205324841037),(1376,1711436586065731629),(1377,3514697),(1378,114852565098909483380736049),(1379,77078171576397250046582941),(1380,3547417),(1381,1531279404817883156),(1382,1531279404817883218),(1385,4685941425714898853967),(1389,9187541525778134745284),(1390,9408839379524223475862),(1392,74357940935341591244529842),(1396,3375124),(1399,3547447),(1402,138555176222816),(1403,9408915964910768808070),(1404,1711498158918287452),(1406,77076990962235442539315332),(1408,68725986992181),(1409,563012082606972981),(1412,563012082606972945),(1413,1711436584052219964),(1416,34156139369260889183748144),(1420,58488567395543243858346433611403673604),(1422,136897654390896),(1425,140202431127709),(1426,226506979418206),(1429,57179973926929),(1432,53332488618004),(1434,5172633493308612027649046307143830),(1437,14943123743886230568966),(1438,391858252256002086),(1440,9335174015816043831444),(1441,227054990278726),(1443,50583239802900),(1444,631425591586668718407550746814),(1448,2629652),(1449,4161142804),(1450,18790916101),(1454,106398017173118718021640212),(1456,9002984002601855197205),(1457,423386197755600916),(1460,2941257),(1461,9003042556540749717573),(1462,93694850352376715713495044),(1463,792366254119457978483499835398),(1464,314470321470415540720478142508),(1465,124833692506833550320599127),(1467,68725315903541),(1468,279807698323500495343442067494),(1470,124826276857169123924820030),(1471,9076838533990616522902),(1472,14020088513050473963580),(1474,626464157218722869561577939092),(1475,8855473099851636269140),(1476,1080981565830127687),(1477,436900847076171858),(1478,1477242807164370961),(1483,38387896273771601955954735),(1485,72846082459336082153635976),(1489,9408852906269715611783),(1495,188023401275411),(1497,126035128889807458127020068),(1498,1720545490481061935),(1500,8449599695888791535749),(1502,8254898236),(1503,8523395679932774629508),(1505,3137817),(1506,194072325898302),(1508,572013783833526319),(1509,1585335794821406800),(1512,102762605791365006471888902),(1516,1711436584052031547),(1517,9408965508355497582782),(1518,136353871487108),(1519,1720444884831576111),(1520,18790916125),(1521,1720444882952527919),(1522,4949452701895914736453497207259144),(1523,307042983687519092713074475052),(1524,13429788193594314162225),(1525,484580867950477526198262923972349360717860),(1527,20804149295),(1529,14020088501504192159789),(1531,13208337187768711766095),(1534,13134568226422474448964),(1535,9187478468785342161058),(1537,1139529467276009619),(1538,881516070503235683983752314957),(1540,2891796),(1542,175930384293947),(1544,108312969494662),(1545,68726725001276),(1548,3514388),(1550,14093884496543492988990),(1551,1603340298196131925),(1553,5111771402567281864138860839272596),(1554,2271899778577775274351287710793772),(1557,1711471770773463132),(1559,136349911851069),(1561,8523317268),(1563,626471413061253001856599474333),(1565,468427692124020744),(1566,218257487446025),(1567,73752887684684622807072900),(1568,4612194980717128286268),(1569,1441220607819104301),(1570,2924897),(1572,604183655986736918782690312340),(1573,1657456611449176161),(1574,197366498344998),(1575,122408425186410819356295234),(1577,119688342092277903713206338),(1578,4685909895568832315421),(1580,1612349146651205719),(1582,1080987069898653895),(1584,1585335794821480477),(1585,436900846270316552),(1586,9076811516241478590662),(1590,73752777022235678772707524),(1593,2535563671855448907461402672087084),(1597,1144052860663341242),(1600,20937876497285489741964483696322510914),(1601,7674638264415596716172),(1602,6493974569610130817159),(1603,29058834485),(1605,12987985065750416711748),(1609,13134644787616005505101),(1611,130307430326404),(1612,4685968444013859700798),(1613,108211847831768195333365839),(1614,311992929976338370547801489474),(1615,170431214927919),(1617,51509735027119074660946957828498800644),(1618,108210962388052657274740804),(1619,9076798001593970188423),(1621,13577312605488242360365),(1622,69827377766487),(1624,1711436586065690677),(1626,1585329197751713884),(1627,193520556818449),(1628,140204713115744),(1629,9187451443338951557268),(1633,309519165813126866775161995317),(1634,188023401275474),(1635,1002765588071216758497387053122),(1636,609136020532996765652402487430),(1638,1612350795918622799),(1639,15385147558008749203492),(1640,4612122919274464075836),(1641,62870636653085369849487496),(1644,6912622599),(1645,9003096605238333579428),(1647,9076770979996407218326),(1650,13577600837514064396392),(1653,279808000370424893023302664236),(1654,14130714927699797540944),(1655,13245334264205454065726),(1658,68725987041367),(1659,563012082338471996),(1660,1711543788650594349),(1661,56494339993990114379708428226505752596),(1662,75566940564456010818404530),(1664,169328817643540),(1665,9003002018649834406021),(1666,9187469459386929922181),(1667,175930249560117),(1669,53332018757661),(1670,572025877857533981),(1674,1148555359436914863),(1679,9408911461862038323398),(1683,9335178530960543547549),(1685,9335065929974743187604),(1687,9076770979996205965462),(1688,76473782561670216627486877),(1689,9002984002601856114836),(1690,71939646596776409890603142),(1692,4161241138),(1693,9408852905719624155286),(1694,14130701413602044952646),(1695,175929444253713),(1697,9076798002144061571207),(1698,1080994217999245484),(1699,999917878962151559),(1700,1121518367436087431),(1703,9076838537839242788999),(1704,9335137996365948010660),(1705,9076770979996205637767),(1708,2293777),(1709,963856087936049173),(1711,175930249560093),(1712,9003002018649833971859),(1714,8302034751047588880529),(1715,20804788274),(1716,20804788277),(1718,1135039063399170237),(1719,2695489),(1720,15680241429891399680048),(1721,1139534415213011140),(1725,15385147560759206117436),(1726,227055460081726),(1727,9335133486711153532949),(1729,131957436235919),(1731,4169432588352093732872),(1733,13134550210374361849892),(1740,555404300916011507175164883964768922746946),(1744,193520556802065),(1748,131957302001805),(1750,999917878961823879),(1751,999917878961578119),(1754,2576128491667288936085707345477676),(1756,1022438075987951764),(1757,193520556818509),(1760,2515281262251981731506388558430236),(1763,382840057213919282),(1764,628946386297930151885222052014),(1765,69827176546364),(1766,13577312605488242499632),(1768,479138510115790575446826639807628505088066),(1770,8855365009064546492550),(1771,116558701961237),(1772,1711436584253612092),(1777,119687567288493311217205314),(1779,222108462866476),(1780,2535563670948496279326199803977774),(1781,1148550411634647206),(1782,9076870068535266394247),(1783,1878056576125411410),(1784,14093884498193834369086),(1785,9371959419221404950654),(1788,12101573075742046683204),(1789,116561924366485),(1792,193522435891277),(1793,15237582624166085582910),(1795,1315079681447600149),(1797,1842030525804879918),(1800,999917878962077875),(1803,126457663250599),(1805,69826371133527),(1807,572025879736934453),(1809,193520556744781),(1810,311994441502547770308997775426),(1813,1477237858758156356),(1815,1819524075560099884),(1817,15385147574503235821645),(1818,139654621692029),(1819,479138676634410564464328488649847200038956),(1820,13208422760010325221414),(1822,111225344837124888237309997),(1823,837764099563708551),(1824,1531279404482338836),(1825,1711436586065633325),(1826,7637744768020833730696),(1828,210015244730478),(1830,136355549839465),(1837,628947897750361596845895303334),(1841,1035947774888738918),(1842,463926293131092053),(1845,71335183677961896652873934),(1846,1711436585126035509),(1848,139104865665236),(1849,7674566190327542120583),(1850,1819512527668027438),(1853,37783101264017565485015076),(1855,13134550211474074664996),(1857,6494042131851214160008),(1859,1139543212379906212),(1863,9371648620262064889941),(1865,21542658055),(1866,14906410425567597281333),(1869,1842018981268070406),(1870,6896289168210393001981406527668228),(1871,1477237858623922246),(1875,139104865886334),(1876,175926021578769),(1877,136349911523349),(1878,56825896815999337094086789),(1879,16644177929),(1880,1842034377115516977),(1881,74357830281905344559308966),(1882,1117016417277452433),(1885,136355616923772),(1887,1139547059999383758),(1888,17047027775),(1889,170979897286676),(1890,218271849136146),(1891,1139547609150259284),(1893,139103657795686),(1894,1819512527667970077),(1895,14020966716627682312237),(1897,4026966036),(1898,125358352932996),(1899,1117016417478811854),(1901,21475328059),(1902,56830987958485775434923799479128014877),(1905,15238055566999756218455),(1906,172884213794315999365151217887529065201710),(1907,8191210155471317213326),(1909,27717001269),(1910,4169459613798484131888),(1911,8523259924),(1913,1139547609955811424),(1914,139104932053099),(1915,1441321209106374676),(1916,572019278640160788),(1919,1031444175731146949),(1921,6308945927),(1922,69825498636341),(1924,224868919058498),(1928,8781695141198728511496),(1929,1585329197751574557),(1930,193520556679197),(1931,20605184100368234123130393486849908742),(1932,14647012048045118373892),(1933,108203030288100962368938063),(1934,1010265461698437987236542169117),(1935,123314344747334449559617602),(1936,1819630178902294557),(1937,792315781208162599688567537693),(1938,626472622282310627746025013436),(1939,812186592599971418776158175302),(1942,1842008535035191302),(1944,107598382910851810972704773),(1946,32038969464750270773895174),(1947,1540287703718486023),(1951,1059710829693804739066778370077),(1953,33853833920188962826453008),(1955,175930384195601),(1956,1126035163149123747),(1959,13134568226422474448981),(1963,8389042205),(1964,9408884439714182652111),(1965,57181517570055),(1966,2576175536713622981926657091674158),(1967,1842148723640483846),(1970,1148550411634647175),(1973,1010196854899879905402200621122),(1977,37783470270965980770877486),(1978,500914421643819640010504582637496452988972),(1979,56630687735837),(1980,127243353521454460862578732),(1984,2211045119104011747347490360803356),(1986,12101532543344930578500),(1987,1612349146718330887),(1988,1531274456545263635),(1989,126457864577158),(1997,8389115957)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2715732 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2274760858d093d 0x223c35b86b1008a 0x222c443889500e6 0xc4498891031a) (w 0x1161b5889b004e 0x11444c896d0a45 0x22442ae816480e7 0x1aec44c40bb804e)) (q (w 0x226c039888f008a 0x32461e8664808b 0x3904201834d194a 0x1e344e087630f92) (w 0x14241f3833d0f12 0x2ec191842d0646 0xf9c4438895133a 0x222c44d80031126))) (q (q (w 0x2244022888d031a 0x3445a34045804e 0x1ce19e848b07ce 0x1140c689e91115) (w 0x59623f86e08193 0x280c245858d0811 0x59444786b7113a 0x2264095899d0192)) (q (w 0x63444580271122 0xc4498045106a 0x227a0d7c6bb0257 0x78c5f388e10d56) (w 0x1ef43d48f4f1b16 0x27243c089c10782 0x19d422f80c91596 0x6bc447800508fe)))) (q (q (q (w 0x222c443899d0176 0x14240228835031a 0x9c44880031126 0x1ba2002c12b0bca) (w 0x1444d402781a2 0x1ed40018e62800b 0x2ee60f891a808b 0x29cc5ef80611e69)) (q (w 0x205c07e810105c6 0x25bc57786f70e8a 0x32616788c70e72 0x49a095c6b71ce1) (w 0x322093c8c71592 0x160c6cc845d0d26 0x1e4450e84c7098a 0x1f8c408895d024e))) (q (q (w 0x8a41e9839f0276 0xb8c53982a50532 0x842064c2cf118e 0x9e446a8d99003a) (w 0xe6c70186f30fca 0x3a4c7af896f132e 0x231c3a287490e96 0x11ac42680c9059e)) (q (w 0xb3c3d1882b02aa 0x24844a589431c9a 0x1ab40958903126e 0x275a064c6b90d6e) (w 0x207c45880650912 0x1f0c5618a110206 0x1f043db87bf1592 0x34418185090aba))))) (q (q (q (q (w 0x35a457780be824f 0x250c3ec82cf0257 0x24b42ae83230d72 0xfec35b8921065a) (w 0x109c1d040c98192 0x14043c0418d8b76 0x6be56583030aba 0x349c0848da9025d)) (q (w 0x2362108c66b0962 0xb2e002806b00d2 0x12050c2250142 0xac557417f82fe) (w 0xb462b880048057 0x3d3a196cb610cfd 0x124380436b8aba 0x23d406d89068093))) (q (q (w 0x153c57b85528727 0x27044bb89588737 0xfee3068b4687a7 0x1a62204c1b30009) (w 0x23f4180442799da 0x240400188fb117e 0x102435489070d6a 0x117606b82c2887b)) (q (w 0x1aa4483843d0801 0xc47d86b51202 0xf343f644018812 0x11ae2008902887b) (w 0x1224dc56b0009 0x15cc00241818302 0x6860d080048953 0x27220c1c1830009)))) (q (q (q (w 0x12259c3030796 0x11ec712419f833e 0x13fc03d849308de 0x8f4669830a80f7) (w 0xcb46804237846e 0x1ea211eca0512ee 0x39c0c7432d8a16 0x6b627281ac8927)) (q (w 0xeca27bc55f1259 0x138c0d144ff932e 0x35434744dd89ba 0x236435d877281ab) (w 0x14060dc800489c7 0xb2285cdd90501 0x31ec151841d0186 0x1dcc35781b30ee2))) (q (q (w 0x18d47a4844b03a2 0x19d4179864907e2 0x1dd443d831b000a 0x15d400241b385e6) (w 0x6cc35a887e83a3 0x6ce179887b0ee6 0x6e411f80670f41 0x15d40b38c1100b6)) (q (w 0xbcc43d80050ee6 0x6e6357888282cf 0xc6e179887b0ee6 0x1d8c3d087ad196d) (w 0xc8c6e4834d047e 0x15d40e582fb0632 0xc3bb80050ee6 0x1a440b382f310f6)))))) (q (q (q (q (q (w 0x6cc27187930982 0x15743bb41678636 0x23640b387690006 0x162c02781b882cf) (w 0xbcc0b486330a4e 0x59c2b78d510ede 0xc5c3b982f91822 0x1dcc2b786330f06)) (q (w 0x13e46c816705e6 0x21ea0b3ce9d06d5 0x5a63b787730d6a 0xd7c1b286b50f69) (w 0x1dbc3b9816906b2 0x6ce00b81f282d3 0x351a0dcc1cd056d 0x135c0d641cb89ca))) (q (q (w 0x7ce0018a08835b 0xdba15bc55b1e35 0xd5c09c42f38b02 0x60e680008273) (w 0xcf2075c64d01d5 0x7341d342f99c66 0xd662bd89348637 0x2e5a1b2c0031691)) (q (w 0x47c1bb436f8b8e 0xdde2be8a48823f 0x225a1d3c57b1849 0x24c4504523859e) (w 0x38600a80e08127 0xfa206ec0dd02e1 0xa8c22041718006 0xe6e325839a87d3)))) (q (q (q (w 0x10a216fc2a305bd 0x54421144298c3e 0x11060ef88a48847 0x96a177c2ef1155) (w 0x1424732836b0cee 0x144405d80050062 0x1e244ae8e7f1362 0xcf42ae83e7198a)) (q (w 0x8e400240318606 0x8e611d80048177 0x120bec17d0009 0x8d4002423b847e) (w 0x8ce1198004846b 0x120dac1b50009 0x1a4002406b80d6 0x6de0db800480d3))) (q (q (w 0x3f2002c1850009 0xa8c13f418581a2 0x96e2738430847f 0x9fe0f781830a55) (w 0x9fa29bc1a90a01 0x2c040b4454985a2 0x152c35d87928a97 0x1b222a5c8d90ee6)) (q (w 0x1abc3b885518546 0x13c1d5846d02d2 0x13e3b9854b0ed6 0x8ac554454b91b2) (w 0x158e31f852c8aaf 0xf04240859b1529 0x1b4c1aa8de70acb 0x31c66c831f051a))))) (q (q (q (q (w 0x34e47698cf501a6 0xa8c3a182e9048a 0x1ddc0b484e30f26 0x23642a587750006) (w 0x3d0a0b4c8d90812 0xfd40e942e997be 0x55c5cd41d3839a 0x152e03b84e38476)) (q (w 0x2aa0b3c32102cd 0x159e03c80bb00d6 0x21322b4c1cd031d 0x56a1aec2a306ba) (w 0x39c0c3415b8552 0x5c20c3c6270c26 0x3ab20b8c2d90bb2 0x4f416b814102be))) (q (q (w 0x3e2436940e781ce 0x8d40ea413d9396 0x28ac42441418472 0x16941878528846b) (w 0x15b61f88c6c8ad7 0x3fc65883410af1 0x25ac37b88090186 0x1c94396872f04ae)) (q (w 0x25241518a6b06ba 0x5842d7816d0306 0x1494295858b0b56 0x15641ad81390a1a) (w 0xc3c31f856d1206 0x53a1a0c44f0946 0x2cc27c8221043e 0x3bc1b686010bc6)))) (q (q (q (w 0x20ac03f823b0d66 0x99439686f70c1e 0x30c1ec83570546 0x36e4059c6b91292) (w 0x5b400281831cd6 0xf642b585a5071a 0x15641a084f71286 0x128c187835b06ae)) (q (w 0x3abc55b40ef889e 0x2cc0c1414f9056 0x14a46dc816d000a 0x1694168838d1cd6) (w 0xc3c1ad835707b2 0x992059c44f0946 0x35bc0b5421f8e4e 0x1fc110c82b029e))) (q (q (w 0xa8c10f80cf109a 0x87e191816d0306 0x25ac50d85791589 0x3f437886ef12ee) (w 0x30c1918b5105ce 0x20ac03f884d0552 0x14b46dc80c30526 0x24b419180ef043e)) (q (w 0x15b405989431206 0x2524251830f0c7e 0x3abc3ff421f889e 0x252a132c3b71d6a) (w 0xe3410f86ad031a 0xc8c059894304ca 0x18fc2b68903125a 0x113c07784a3061e))))))) (q (q (q (q (q (q (w 0x30346da421f86b6 0x8b41148b730742 0x200c3a78a53156a 0x235c49b88090ffa) (w 0x3c9a149c949109a 0xeec3a985ef0ec2 0xb244fc871519d6 0x2ad4171822d0452)) (q (w 0xaa446b89370a22 0xfda1a0c949109a 0x334186438d8b7a 0x1db439e8c3d0206) (w 0x1bcc3f28baf071a 0x1d243a5896b14a6 0x24dc28883410e8a 0x11e4426832311ae))) (q (q (w 0x213415482930d06 0x29475742939292 0xbdc22c809512c6 0x6d414a83710d06) (w 0x9fc3168569036e 0x36e421081d303aa 0x32c40c1827d049e 0x18fc2b6890310f6)) (q (w 0x1ff204ac65d089e 0xc8c1f680951686 0x113c31f856d1206 0x40c011830c812b) (w 0xe343b6873d187a 0x25ac52987e5175e 0x1ff440188051592 0x3c9a011c3231012)))) (q (q (q (w 0xa343b687570776 0x6d60328061187a 0x39b414a827d0265 0xeec24781b78d06) (w 0x53c0ab81b5069e 0x235c49b83ff09d6 0x55c0db41b5822a 0x10f41c6882b091e)) (q (w 0x235c49b83ff09d6 0x2ebc0da41b7822a 0x1f7c3f1896b14a6 0xa4c04a8023036e) (w 0x24dc28883ff09d6 0x15b4481832311ae 0x8e22789490c7e 0x8a04ac2331905))) (q (q (w 0x162c2d581610b5e 0xd6c1b48265043e 0x240c496832301de 0x15b422780b31286) (w 0x8e251830f0c7e 0x3b4c1ae80c304ad 0x5842d789490546 0x21dc735827f0b56)) (q (w 0x4e4251850d06ae 0xc3c227802306b6 0x143443b85268047 0x12640d140b38c7e) (w 0x29d40bf8c3681df 0xbc209cc6390b56 0x3a430541b589ce 0x142466181b0836f))))) (q (q (q (q (w 0x2bf418a89090aba 0x6dc55782fb01ea 0x139c6a18bff08da 0xc485864510d6) (w 0x10240da83f10c6a 0x18a429341b19226 0x14020dac41d0712 0x270c52741b7844a)) (q (w 0x87e6648cde83a7 0x21dc28680050245 0x95e18a8aae8247 0x21a2132c2a91a19) (w 0xbc418e84b919de 0x5a2149c64919be 0xbde5a08c0301d2 0x1baa10fc3f1043d))) (q (q (w 0x12c66f405580aa 0xae017802a861b 0x5a2186c0470619 0x53408381091c7e) (w 0x1ad448a41498292 0x1a46424341810a 0xd7605d807d06af 0x10fa1b8cbaf1879)) (q (w 0xe2619c843108aa 0x3aca1d0c04b0a01 0x5a21ecc49b033e 0x360068013002e) (w 0x14a2009c19b17a1 0x3ba00bc2d10306 0x3be15e841d1a66 0x5fc03e80bb03f1)))) (q (q (q (w 0x16b40bf8526857b 0x1b4c74a43f78c72 0x10f675883548863 0x38f222cce0b06a9) (w 0x8426c448f83b6 0x231c46a84308947 0x90c0c0818e8863 0x3dc13a838102d2)) (q (w 0x17e45ed43818182 0x5c28a862305ae 0x13e616884e704fe 0x2a403f808d0345) (w 0xf540d1408d814e 0x34ea28ac08d07b6 0x2cd40a68625075e 0x16fa292c64d09aa))) (q (q (w 0x244006452d999a 0x15c60ba81a28adf 0x3a15ec5ad0579 0x792007c4750cf2) (w 0x14a429382fb0c56 0x2c2c45941e583de 0x15ce23e89c112ee 0x39140fc837d07c1)) (q (w 0x37b21bec07d0156 0x2ec05545758bb2 0xf4a2bcc15100fa 0x149c13f858b05f6) (w 0x188c68a43d383de 0x7522c3c64b07b2 0x8cc111459186fa 0x17640cf82d9011e)))))) (q (q (q (q (q (w 0x16661c18d6c85b3 0x350a2cdc41903a9 0x6222d7c77308aa 0x2b820afc1ef02be) (w 0xdd434141898492 0xdd623e89771af6 0x3f22dbc29d17b1 0x24f22dfc8c71396)) (q (w 0x1ac3b945cd80ce 0x127400645d780d2 0xc5618a84f8893b 0x13e670b8053088d) (w 0x17660c182d10a01 0xcc42238053008e 0x2c0088168808f 0x27d419c400b802a))) (q (q (w 0x4dc0524011875e 0x98c07740158ace 0x19342248ba318ca 0x14e00581cd07e2) (w 0xd9428b83d91561 0x166a077c00b0b9e 0x37ac28683a5033e 0x18fc12b41378016)) (q (w 0x2c600580b084af 0x23d2198ceff1321 0x15bc05443399d1e 0x3228bc15107ba) (w 0x8ec1ee851707ae 0x16042be8e4887af 0x15be1bc8d508a2f 0x14fa123c24707c5)))) (q (q (q (w 0x1421f1c4c30b82 0xcfc2a040518986 0x27e456487c70206 0x1a741dc88171022) (w 0xa7c5b88c99141e 0x10f219fc2470c7a 0x185c64c8a0f077a 0x379a29fc2470c7a)) (q (w 0x2b2439785bf1dee 0x318c3d980610e9e 0x3b4a2a0c0d709e6 0x2b242df459b81ae) (w 0xb7473a8dcd0fd6 0xe744988cd90b36 0x10942a08a0d0d52 0xb3400182450792))) (q (q (w 0x166e77a80d712e6 0x1d3c56485bf1d29 0x13cc63187b300c2 0x16422e0c0d70792) (w 0x175c0508035011e 0xd5c083810902d2 0x1fc1128133025e 0xe3c1ce87b51dda)) (q (w 0x23040a885c1141a 0x2a7414a807b1056 0x35c12284eb084a 0x11ec463859b126e) (w 0x1ee005846d08de 0x164612282dd0585 0xb9c4c285bf1ce9 0x37343f5874f1592))))) (q (q (q (q (w 0x1504506839d0b22 0x166c49b807b059a 0x11ec237842501ae 0x52203dc3c9118e) (w 0x2c03b807d05ae 0x27e42e18eec8293 0x27c428b4541887a 0x3be42a045179896)) (q (w 0xb3c46383e3048e 0x11bc03d851701ae 0x25c464f407b88f6 0x155473a83e39e12) (w 0xcfc01684c3189e 0x91423d846f01ae 0x24ac3548947059e 0x1ec49989430006))) (q (q (w 0x10f45a9407b918e 0x35c123847b08de 0x17d464387ea8a2f 0xb76122845d05ba) (w 0x11bc28b84c30a7d 0x117616780d708f6 0x2f2450783bf1e85 0xefe16784c31932)) (q (w 0x16c1ebc15107ad 0x205c0fe81c68a2f 0x130c2e4869d141e 0x2a1c75341c7859e) (w 0x1ee03d86b50a7f 0x130c1dc85c51931 0x164631386188a83 0x1ed22cdc0d70059)))) (q (q (q (w 0x139c4608d150272 0x2c2868f590cce 0x39342ac846d1296 0x14fc4a1807b09ee) (w 0x1554705859a8b7f 0xf2446b893700a2 0x14fc2df82cf1286 0x3d6414381a280a3)) (q (w 0x4e40ea86c3115a 0x4e6005850d07ee 0x13dc09c81fb00a1 0x1564275846d1c9a) (w 0x14629f894300f6 0x24c209cc6a9128d 0x4e435481a38abe 0xf8c4fc41398006))) (q (q (w 0x2dc41df81fb8aaa 0x11ec23789331256 0x249c22e42878006 0xa5c14380030abe) (w 0x91409c859b053e 0x1ec02886b5118e 0x13cc7058a9680a3 0x130c1dc81c70f36)) (q (w 0x1ee1678dc1092a 0x32dc14f82971e85 0x1d3c4e682e305ca 0x12f44398817102a) (w 0x3abc1e58be48273 0x8043ee41c79056 0x1e9c29a86dc850f 0xefe1678dbb1932)))))))) (q (q (q (q (q (q (q (w 0xc021f1c6b50f29 0x23bc1d688bb11d6 0x1443ca83e3130e 0x12f633a8b1c892b) (w 0x4e443985c71a79 0x142418e82cf067e 0xc3c07b891f0886 0x192422584b906d2)) (q (w 0x24ac49988d307e2 0x23040c9433f8006 0x341425e833f0632 0xeac5ff844b07e2) (w 0x64e00581630186 0x1eac18e8a531549 0xf2407b84f30886 0xeac17d84b90c92))) (q (q (w 0x2c22583f117fe 0x125422582f70326 0x64e236879507c6 0xcfe1d6855f11dd) (w 0x4e44df83bf00f5 0x9145e482cf0a82 0x19d4499892b097a 0x2ffc25c8003022a)) (q (w 0x1ee00588c708da 0xb3c3a78aef0861 0x318c49387b300ca 0x12e41e4855f09e6) (w 0x30c01e807b0346 0x112c0b186a905ee 0xf8c0c9833f17fe 0x11b402887950006)))) (q (q (q (w 0x1b6c426403d8016 0x11744254051807a 0xce423f8839108e 0x94a03dc6b50d52) (w 0x265c3f289411956 0x276c18387450e96 0x157c23984830792 0xeb447588bb11de)) (q (w 0xce403d8b87107a 0xc01e86b50d52 0xe1c10f407b80a2 0x112c0b18d0506da) (w 0x192403d819387e2 0x11b401e80510006 0x13ac27386c0807b 0x146236800b17fe))) (q (q (w 0xb241168021119d 0xb9c64f8a6b010a 0x1d3c577872f1a0e 0x2b6a010c2450546) (w 0xbec2c588e70952 0x322c1c685070a12 0x1fac2798a0d17ee 0x23ac3b387b30f9a)) (q (w 0x842af83c91176 0xeb42388481084a 0x11f447788bb11d6 0x387c01e879500a2) (w 0x14423e88ef075a 0x25d203dc03d0f2a 0x68e14b8ceb05ba 0x371c11a8cc705b9))))) (q (q (q (q (w 0x35c122855f0792 0x87c14f81a2843f 0x157c1e4893b11b6 0x11bc4a28003125e) (w 0x14403d88f308f6 0xb9a028c03d0f2a 0x1d1c1868d53036e 0x2140718a05009e)) (q (w 0x1abc06188510226 0xfc422581631a0a 0x1ee15181d10c92 0x121403d86af11e9) (w 0x1e54028847d08da 0x278c11e880e80f7 0x1ee078807a81c7 0x169c0bf87af0a51))) (q (q (w 0x179458e417f8472 0x137c1b4800c8347 0x150409c8dc109ca 0x9141b082cf1792) (w 0x2ffc0b184b90186 0x24ec46d846d07fe 0x4e60058003125e 0x1504123829f03f5)) (q (w 0x35c12282cf0b36 0x4e4479846f08f6 0x24bc49d88db0bca 0x14403d81a30006) (w 0x150a01ec03d0f2a 0x139c0b8405189ca 0x1924001819280f7 0x64e765890a8273)))) (q (q (q (w 0xa4a0d1c6b71211 0x16ec01c8e2f00aa 0x68c48b890d1222 0x22d435480510d6e) (w 0x2ffc1d5844b02c6 0xc0c9864907e2 0x1d5435a8ec70016 0xf4236867506a6)) (q (w 0x1444844039822a 0x245c32d80e280ab 0x18d435784b90d76 0xa8c1f88bff0896) (w 0x1aec47240e38016 0x2402a40e381c6 0x242c48881b1122e 0x112c57a82a30006))) (q (q (w 0x2ffc1d584d70972 0x1ac447a40098016 0x23bc4728e1f00ab 0x2bd40718009075a) (w 0x2601e846d0072 0xde201cc0af016d 0x27044b384d1052a 0x16ac40b880f0e5e)) (q (w 0x2be25c81ad13fe 0x1f3c28085a119c9 0x259410486d902da 0x175c77587250fbe) (w 0x128441281950332 0x16ec486855f0072 0x3be405780191222 0x18c433a8649059e)))))) (q (q (q (q (q (w 0x11b435a891105da 0x242425480030326 0x38e15f82bc816f 0x41c0a282c7015d) (w 0x8cc04782db0bae 0x6b427285ab186e 0x2094071843502a2 0x24442af85bb0072)) (q (w 0x16402740af8016 0xb6c05480770746 0x53408385d7043a 0x23c1198151028e) (w 0x160028500809f 0x3d407b85d702d2 0x1662548233009e 0x24403b86e701e5))) (q (q (w 0x16ac084800d025e 0x29fc5c28c3703aa 0x654460815100b2 0x209407180af0942) (w 0x12a405b855f0072 0x16ec31883ff1212 0x64c23686b51222 0x21a202cc00b0006)) (q (w 0x27044ae87c702ce 0x27fc0cd880f1022 0x91416784a101ba 0x1424176890d0972) (w 0x244400181930ab6 0xd41be40a98d6a 0xd5c08385d702d2 0x70c0a88abd025e)))) (q (q (q (w 0x2c03e80bb057e 0x175c5168168806b 0x23c02780f501ee 0x6542c58c370466) (w 0xd416784a1093e 0xe441280a902a2 0x18c42dd80590ab6 0x230c48680030326)) (q (w 0x2c23686b51222 0x1adc01e80091de6 0x13e27f87248073 0x75416b808f0239) (w 0x2c0a88add0516 0x2bd4176836280b3 0x23e01e80090072 0x32054c69b05c5))) (q (q (w 0x259a057c3d507b6 0xa8c49982cf009e 0x1aec2128e1f118e 0x24ac06b8142809f) (w 0x13e35d8003009e 0x5ac417806f1be5 0x14144b38a050e8e 0x1ac426b8153128e)) (q (w 0x13c35d844d0546 0x2bd423a8487011e 0xf423680090072 0x20f46eb83608013) (w 0x2bd4354813911ea 0x1ac446f88f48073 0x4e401c88e5107a 0x1aa401689168073))))) (q (q (q (q (w 0x210424582a115ea 0x13e0f5802d85ea 0x214435d8e1f1095 0x1ac4027848b108a) (w 0xf42368039005a 0x2602004c0090006 0x1dc0b4402d8c0a 0x175c0ab8e450a2a)) (q (w 0x2ac03f800c8073 0x175c0ab8eb50072 0xf603481688073 0x28a004c0090f29) (w 0x3a0a027c3af1f16 0x16ec213406f8466 0x23e3278d4e80ff 0x28e26784d30855))) (q (q (w 0x1322055c30506a1 0x302455040b78642 0x27e2071c00901bb 0x1f946668ceb08ae) (w 0x197432f85950f86 0x2a543d387ad0c06 0xf245508cf714ce 0x2cc2079c8d7126e)) (q (w 0x3dd207ac3c901ae 0x289c680410790de 0x4761e08c528213 0x13d43d98ac91ab1) (w 0x33c598412f8796 0x7f41e084588273 0xb8c53984f509de 0x1d343d9810510e6)))) (q (q (q (w 0x1bdc564896f132e 0x13d20a1c2cf0dde 0x1d343d984f1016a 0x1bc437b8ac912ee) (w 0xc1450b80aa816b 0x53600581d4828b 0x9c20b3c00b14fd 0x2c0e7416b8016)) (q (w 0x64e005828882db 0xc2a0d6c00b06bd 0x2c5c241b78016 0x7460058abc839f) (w 0x2efa0eac00b0685 0x2c16b41eb8016 0x7f60058bfe83f7 0x108a104c00b0a31))) (q (q (w 0x2c11b421d8016 0x5060058140843f 0xc52073c00b01cd 0xb4202400b8016) (w 0x1bc437789c1132e 0x2a0416a81a6805b 0x2ff20d3c3f11a5e 0x1ef43d483c11c6e)) (q (w 0x1e044e089c908be 0x2b2c181855d02de 0xee47c2416f835e 0x150406b8012835f) (w 0x23ba009c2cf020a 0x23a445d88eb0602 0x4163ca844b0006 0x1ea457789c10025))))))) (q (q (q (q (q (q (w 0xd52009c4f50f66 0xb3c0a18f0911a2 0x4c1e083b9046b 0x24ac4698933046f) (w 0xc004810501ea 0x259465141058f2a 0x914577872f11aa 0x1e1423180be8473)) (q (w 0x3be40cd81990472 0x243446182cf0942 0x157c22588e501ae 0x2fe22680031216) (w 0x91477c82051145 0x1cbc4cb89651c92 0x1e143bd878115de 0x51420583c30776))) (q (q (w 0x243446180bf060a 0x242c2dd855f01ae 0x113422588e50006 0x113400481051222) (w 0x3d447a40bf8f2a 0x2405f8917128e 0x2fe3ca844d0896 0x23ba082c2ad02f5)) (q (w 0x5dc036414581ba 0x4f4247860d0e0a 0x270423387e5080a 0x1eb403083450e5e) (w 0xc0c18287b30f52 0x27245508a3905d6 0x1e52036c1450792 0x51605f813d8d52)))) (q (q (q (w 0x243ca844b00d9 0x1e54225814514ba 0x203412e8c40828b 0x333422082e682ef) (w 0x33dc533850b0c06 0x16dc0bb82a31cda 0x1e9c3a789770f86 0x23a455087b30f52)) (q (w 0x35c47588bb0006 0x5ee47981778792 0x51406b88ef0d52 0x2fc3ca844b0012) (w 0x1aa43678914828b 0x112c004814511ca 0x2fe05f8795089a 0xfc450080c301b9))) (q (q (w 0x24ac1e48139108a 0x3d447486c10006 0x4e627580031256 0x516463830110a1) (w 0x5145a0830111e9 0xb3c03f4145918e 0x8162bd8581127e 0x38c06180cf0289)) (q (w 0x4e41e4855f040a 0x3d40048795017e 0x35fc0b140e38012 0x5163ca8eef0186) (w 0x24cc0a2823711dd 0x4e4071894711a6 0x1b040048795017e 0x4e609e80e389d6))))) (q (q (q (q (w 0x34c45484d91cf5 0x24bc06e82a313ce 0xc744b44145924e 0xbec77f8205954a) (w 0x294c06e80c31976 0x157c1f88aa10f56 0x5160018511028a 0x3d4479817701b9)) (q (w 0x38c0758009028a 0x4e43ca8003017e 0x1f94649810681eb 0xa74155895d12ee) (w 0x2a8462087a90f5a 0x41e2c685090792 0x5162af85611231 0x32ec62482fb0409))) (q (q (w 0x1eac52980dd0186 0x3ac1f886351542 0x5ea0a2c003028a 0x3d40a2806d01ae) (w 0x38c05f87950012 0x3a412b406d8272 0x35240f98773096e 0x2974273801903fa)) (q (w 0x13a074c4eb0c92 0x25a46ac882902a2 0x31240178033000e 0x30c65d8c3f1846) (w 0xfc431a80b501fa 0x234c4a280e914ba 0x13ac004813900da 0xc05f80e301d6)))) (q (q (q (w 0x128c171404f8f2a 0x1ea43a78aab199e 0xa8c4f384f50f66 0x640e581ac80db) (w 0xc74095401980a2 0xb3c2af85bb0dd6 0xc35b890b122e 0x1adc48883f10c92)) (q (w 0xfac1d440e38d52 0x1c943bd840b080a 0xbb40168eeb130a 0x245c4728245059e) (w 0xc28886b71216 0x23941768aca805b 0x3bac3bd81a30d6e 0x3a435b891681d3))) (q (q (w 0x13c00480e3005a 0x2442016c795017e 0x1aa401640e38d6e 0xb6027879501c6) (w 0x327c6668f731cd9 0x180c39987c51012 0x2140848aab0e5e 0x58a042c2a3048a)) (q (w 0x21406180cf149a 0x231c00185511262 0x251a071caf50d82 0x38e57a80e30aa2) (w 0x6c442080cf0109 0x1e5400180091216 0x2bd43ca86b1118e 0x2fc027802d01c6)))))) (q (q (q (q (q (w 0x38c00f87950012 0xb402787950012 0x2fe36788e8803f 0x2fc70f86cf11e9) (w 0xb40048af50006 0x2fe00f8795009e 0x2405f86cf11dd 0x1e54027802d15ea)) (q (w 0x1b3c47240bf803e 0x2bd400f80bf0d62 0x13c3ca8009005a 0x24c4078892e803f) (w 0x253458088f4805b 0x387c4d382de809f 0x14417840bf859e 0x24c42a8892e81c7))) (q (q (w 0x3d6777894c81d3 0x3d607a80b501f9 0x213c2c780191dfd 0x13ec071401984ae) (w 0x95c0f880190aa2 0x192407a80c3019e 0x66463844b0c66 0x38e48b855115e9)) (q (w 0x6635d86b50032 0x24c42a886b5125d 0x103447a41098006 0x1ea45088b5c8257) (w 0x259c233872d0de2 0x4aa09cc2450256 0x4ae122813901ae 0x23cc4a6893b046d)))) (q (q (q (w 0x1ad41518139918e 0x42600c81090256 0x2f4430285c51c91 0x1bdc5088985080a) (w 0xd04392872d132e 0xc35d890b121a 0x42448b88e505da 0xfa00cc6bb0032)) (q (w 0x1b4c73a85c70332 0xdec063840d007f 0x15741228cd901ea 0x3a446389231276) (w 0x20ba074c5510006 0xac10589d11ab2 0x58c61f88510066 0x3d406180cf03e2))) (q (q (w 0x231c074894d016a 0xfc422586350d6a 0x474509402b89d6 0xdec06b89c906fe) (w 0x91448c88e90606 0x145c41040b5859e 0xfa067c77d0206 0xdec46080cf018e)) (q (w 0x50c473883d0aba 0xfe150824519b2 0xfc00983c10469 0xb3c05a812b0a82) (w 0x246c06b816e8027 0xc009892711d6 0xac46386750bca 0x1fe404b40138032))))) (q (q (q (q (w 0xac00988f501ae 0x4e401640138032 0x4c02780030aa2 0x38a009c0190056) (w 0x2400986b50d76 0x24ba004c01f0f2a 0x22009c8e91602 0x263ca801f0d5e)) (q (w 0x1ff200cc4f70319 0xc943ff401f9436 0xd540638f2d187a 0xf2418f8de31da6) (w 0x8e0118a5e8057 0x12ec2408de90055 0x1214079402b897e 0x3cb45b1402d8abe))) (q (q (w 0xfe781831f06aa 0x184796823f01f9 0xc4c18f87ff06aa 0x3cb4130404f8646) (w 0x12fc6f18355187a 0x212205ac3230626 0x1b4c3c880cf8e9e 0x37643dc8cc481af)) (q (w 0x1d7c74f40e387da 0x164c365808507d2 0x38c2658c9d0f3a 0x2161918f5b0546) (w 0x89411780391055 0x254c65b40399286 0xf5c75740e39ab2 0xb2c1eb40e980b6)))) (q (q (q (w 0x2a447c0867c81e7 0x25e465a40f58cb6 0xf82084c4851452 0x5f4722803b0622) (w 0xee05d856700f2 0x2a3a002c2d10009 0x253203cc4850876 0x24144a2892f13f6)) (q (w 0x27ec42840bb8006 0x209208ec84b108a 0x20a4413882f13f6 0x42441f412b9046) (w 0x24c2084c901120e 0x4e608e83731eee 0x242c0a1c55f0319 0x100409c8911122e))) (q (q (w 0x4e63ca80030012 0x240441f83c90209 0x241408484c10cb6 0x16145f04105920e) (w 0x426191855f0b76 0x41408e8f570175 0x1e5400180090272 0xc084890a8177)) (q (w 0x244448b88f71082 0x4f43ca80090176 0xc7bb890a8177 0xcb437d41059082) (w 0x24046ad89050792 0x3d5c49741098012 0x4243ca80031eee 0x41c03641098176))))))))) (q (q (q (q (q (q (q (q (w 0x211c41c80830056 0xc8c4de81990792 0x20fc00188450abe 0x213c42587950012) (w 0xf24620806c8057 0x2ec084802a80db 0x2408288f68057 0x241a015c02b0f2a)) (q (w 0x41670f80bb8d62 0x157c0c686a910a1 0x212c0018845107e 0x1e5400484eb15ea) (w 0x2142083c6db0056 0xc4228e1f0d62 0x212c01581070f2a 0x1004482402b8db6))) (q (q (w 0x267c5aa86d2820f 0x1d3c564896b0376 0x3c0c27987b30f4e 0x24c2084c3c90982) (w 0x249c46581090d52 0xc485892f0006 0x136208ec1430213 0x292c5568511053e)) (q (w 0x534061821112e6 0x89411981d102ce 0x4e60a882450962 0xd409c86550a01) (w 0x16c03280670256 0x1ffc0ca893f0226 0xcf400189bd0d52 0x157c191811d0962)))) (q (q (q (w 0xac00481070212 0x47477983c90f2a 0xd60048795020e 0x1bc0468a690445) (w 0x7ec773814d0466 0x5441ae808b02a2 0xcc01d8058823b 0x35840b480f90836)) (q (w 0x47432b88b502a2 0x16c0338b23105a 0x20c3ff81950972 0x157c1918635137a) (w 0x4244fd894d0792 0x2bd40158009020e 0x3912019c795006a 0xb1c112814b0242))) (q (q (w 0x22f4274809102a2 0x2a94369828d1d2a 0x294c3f2882d175e 0x194033874f12d6) (w 0x1eac3d6805b00c2 0x14741c787b30f4e 0x11b41da8aa11b0e 0x157c4fd894d0066)) (q (w 0x236c49d8af50646 0x41c0158109006a 0xe4a019c0090f2a 0xc20789fb0d52) (w 0x1e54083833d11e6 0xcf401988e50012 0xce0048795020e 0xc4958a5b1639))))) (q (q (q (q (w 0xcc00481071222 0x151c3ca40338f2a 0x23ec70f80338066 0xd600487950006) (w 0x9540df88011f35 0x283419085bd071a 0x1b43b387eb08e2 0x157c47e88bf0042)) (q (w 0xd41518cf70792 0xcc1ff800311f6 0x1eca01ac7950012 0xf2401a84f30042) (w 0xc45f88fd11f6 0xd600480330f2a 0x3b4c4248e931e59 0x33dc38c83550546))) (q (q (w 0x1e5400188cb124e 0x12fc25d80330546 0x1114625403b806a 0x231c027405985e6) (w 0x157c1e48cf700b2 0xd401d80330546 0x232c493803e8077 0x33dc01a87950006)) (q (w 0xcc151803b0502 0x31c79b8b18807f 0x3b4c3c887b301a6 0xfa010c2a30042) (w 0xd601a803b0106 0x286c36987451091 0x3d6c2de80d3018e 0xa8c70f80851da6)))) (q (q (q (w 0x157c191890d1186 0xe3201dc0031216 0xfe2af82b713e6 0x2447b803b0065) (w 0x35a01dc795006a 0x3b4c21780d3018e 0x3c0c48688c3009f 0x242c01d83230546)) (q (w 0x23dc01987950006 0x3c7a01ac0350012 0x336418f87311e5a 0x1c4201dc24512c2) (w 0x31c36680b50aca 0x336413d81d901a6 0x19615182451da6 0x24ac49980331712))) (q (q (w 0x2448087950006 0x2e24189803b11a6 0x24ac49988d30066 0x2448087950006) (w 0xd601a806d9222 0x24624083c114ad 0xc8c79380cf0ecd 0x378c39e87190546)) (q (w 0xa8c25f84bb19ee 0x41447d40b58792 0xd43ca80030012 0x28c407a40c78066) (w 0x162426284c71ad2 0xc49386b11262 0x231c15184eb022a 0xb0c06181b4819f)))))) (q (q (q (q (q (w 0x54c49281130952 0x91431a86750d62 0x129c15180cf1c3e 0xbca069c3ff089e) (w 0xfa00fc57d003e 0x13ac06980850b1a 0x157c00f8e1f118e 0x13c1ff80cf0646)) (q (w 0xc8c2af8f5b003e 0xffc15180cf118e 0x1e540158035018e 0x1ac44a3401f8066) (w 0x1e5401a801f01e2 0x6ac47b401f8066 0x4e009890a8057 0x16445d80b50105))) (q (q (w 0x239201ac55f1602 0xa8c1918035021a 0xd600186750026 0x22ec47280650041) (w 0xc8c01a8b0311d6 0x19d43ca80030026 0x24019801f0056 0x2fc05d401380da)) (q (w 0xcc00987950006 0x152010c009003e 0x7c3ca8003017e 0xcc5bb80330026) (w 0x2e2408640138042 0x23bc15180031256 0xcc0048901003e 0xf5a009c7950026)))) (q (q (q (w 0x7e035807710ba 0x1e5400480f1020d 0x8435789068043 0x263ca80090026) (w 0x5a2010c06b0079 0x33d401d401f803e 0x24fc48b832300ca 0x2bd2015c8c71262)) (q (w 0x4c35a80f11e0a 0x2c72019c7950012 0x179400180330056 0x4c3ca86bb0d5e) (w 0x198405b40098012 0x265c1678e4916fa 0xeec21e40138b76 0x1c62015c5ef0be2))) (q (q (w 0x3c544708c4f0fee 0xd6256849c8067 0x2ee40288ca702d1 0x2aea01dc3f11dfe) (w 0x12047b5403d8466 0x121c23a83b2809f 0x6ca02cc81700ab 0xe7467d4065865e)) (q (w 0xcdc257800c80db 0x2412f8d2680ef 0x2d60048188810b 0x152477f80b7829a) (w 0x14341d2846507b2 0x2ee00481ef0c9e 0x48c09b83f50afd 0xe6432581ef05a2))))) (q (q (q (q (w 0x15a205fc0091eca 0x1a2467e40c7882e 0x1a3a067c2510372 0x33a063c009018e) (w 0x18b42b440cf8012 0x2413e825f051e 0x15a4310803a81a7 0x2304258827d0722)) (q (w 0x56201dc0090372 0x1446a140a5814a 0x3b40b483f1082a 0x72a028c00901ca) (w 0x3b40b480350826 0x102201ac00901ca 0x3c64a480d78012 0x27344398f150665))) (q (q (w 0x1d3406289970de6 0xb8c61987450e92 0x214063884d052a 0x24b4311862b0a82) (w 0xb4405d80171aa2 0x24dc4a182cf0b46 0x24463818303de 0x35c4a186ab1296)) (q (w 0x4260768256820b 0x240f781a717ba 0x13ac34886c2821b 0x3c408285e50227) (w 0x60c01d411d81ae 0xe8412d403b8012 0x2f7446c84f9042a 0x2ee41e786a70a42)))) (q (q (q (w 0x1a2c0a681fb1322 0x35c0c183f10b5a 0x48600486670c9a 0x4842b184111e49) (w 0x92431d84dd021a 0x13ac0f785690c56 0x60c0dc864d0bca 0x48600480d7020a)) (q (w 0x442ef82150149 0x10cc1d7804b18ba 0x96c2d581f703f6 0x2f7465380d50ca6) (w 0x139c0868051006a 0xec09080ed11b2 0x60c1f881ef0372 0x199c32685e509d6))) (q (q (w 0x3c4082811d1296 0x292008c00901ae 0x96c59a83890096 0xd6c1fe8bdd07c2) (w 0x35c19889911772 0x19340fd86a71b06 0x3afc10a81a509ce 0x139c0fd83cf0d4e)) (q (w 0x4412f82670326 0x193408285e509d6 0x35c08e894b0cce 0x2362008c00901e2) (w 0x29e4067814d0aea 0x21dc05981230832 0x252c32680110a1a 0x3c41f881ef023a))))))) (q (q (q (q (q (q (w 0x4600480d70306 0x1484280822503c1 0xd600481830b16 0xd406382950921) (w 0x193c49684f70b76 0x252c12c861b0c42 0x36bc6d6830f1286 0x2c407288d90146)) (q (w 0x12942248d730d72 0x44489815d08d2 0xfc40f7818301ae 0x2dfa008c00901e2) (w 0x3b8c59240358c9e 0x24b474388771286 0x240c184c114b6 0x250c00c892c8077))) (q (q (w 0x175c04940198d72 0x2a240b68077039e 0x554252825f01a6 0x140c73940518012) (w 0xc6c2eb88d91a56 0x55435c81830372 0xd5c69a40778012 0x67c11980950b72)) (q (w 0x1dc14a81930922 0x2cc35c80510112 0xcac13f81230306 0x240aa850d10ee) (w 0x236404580a080a3 0x9f40728b530112 0x48c0c180510186 0x55428688770656)))) (q (q (q (w 0x250c16787a31056 0x244c00c80090d72 0x252400889030076 0x2a8452a8df88033) (w 0x107420f846d05f6 0xf3c0c9403b8792 0xfcc2b4863b0f6a 0xec30f862d0c52)) (q (w 0xee004866703de 0x2cc437b84831e7d 0xec061805181fa 0x24dc04184bf0976) (w 0x60c069884d11ae 0x2435589430792 0x53412485688077 0x138406181710326))) (q (q (w 0xcac18f824100a2 0x24b428688770c76 0x1aac4a183c90076 0x13ac22980d3109a) (w 0x4448188d7126e 0x644a581831292 0x644a58cb90012 0x14aa008c0d71292)) (q (w 0x7bc43b80b30b32 0x240c180110cea 0x8742eb803c8033 0x136c13e84a701c2) (w 0x2b0201dc00902aa 0xf63b687110cba 0xea03bc0090211 0x19d435f4089815e))))) (q (q (q (q (w 0x1ed2049c0110d22 0x2c59188d9008e 0x9f412781410182 0x19341f881ef109a) (w 0x60c168856b115a 0xb140dc40478012 0x111c02b88d90352 0xfc433a800b17ba)) (q (w 0x15ac456864d0176 0x4408a818305a2 0x8ec2ec400b8012 0x15e004805b1d5e) (w 0x250c023800b0202 0xb2416683588017 0x1ecc34182e31c02 0x2b2404e89770e9a))) (q (q (w 0xaa400586f10dee 0x442888047090a 0x244c049894b1286 0x4433a86c48017) (w 0x1b42005c00b0bca 0xbec06181e303ce 0x10741f7828d00ae 0x21940ca819b0ada)) (q (w 0x9e42368479091a 0x265c46a86c91826 0x171c3a2874b12de 0x372c17180a90b8a) (w 0x7bc288865b059e 0x11241f88937118e 0x9a442680110552 0x250c05d892d0016)))) (q (q (q (w 0x250c3c780091206 0x752023c9030016 0x98c6f6854d1dae 0x24b428688770c9e) (w 0x196c6e585b90b76 0x44154844907e2 0x24e0048269109a 0x24c4a58bdd135d)) (q (w 0x240c005844900ee 0x11b404e400b808e 0x38041f289f90002 0x7043d9842d059a) (w 0x4043778ac912d6 0x213413e858f01d2 0x10942298937118e 0x244c18f8cf503b2))) (q (q (w 0x2744fc40018012 0x66402b81010122 0x24dc46389bd032a 0xc8c18f8cf503b2) (w 0x1740ef8682808f 0x1ecc3d4874f12ee 0xd1c06286fb00ea 0x231c080801d01fa)) (q (w 0x176154848503b2 0x1ecc3418e01074d 0x1bc4564809d12ee 0x1214154804700ba) (w 0x2fc49683230002 0x231c0f785111286 0x32b44a58425126e 0x2c008831f19ea)))))) (q (q (q (q (q (w 0x1b12023c0091226 0x19d4023805d8bca 0xcdc07440478022 0x1bbc1718101052a) (w 0xb3c0e081530e8a 0x1de3c7800904fa 0x10a048c2cf0f1d 0xc8c03bc077185e)) (q (w 0x11c048800b0022 0x15a431085528127 0x213446c827d0342 0xc7414a82a90372) (w 0x162c00480771826 0x24b428680b30246 0x4416880910126 0x24023800b0306))) (q (q (w 0x2db4542837080ef 0x40400e80fd0e22 0x70402186ef054e 0x7619181d9118e) (w 0x20ac75783cd0b65 0x2b1c2b1821d05f6 0x4cc2b481610c56 0x9f44a180110cea)) (q (w 0x3ad401d40918012 0x54c04882950442 0x9f425380231646 0x252c0238183109a) (w 0x13dc0058323031a 0x2449680771286 0x1f0c296867c8047 0x1bbc302860907da)))) (q (q (q (w 0x76446380fd0d1a 0x7a201dc2a90646 0x8b41578595022e 0x21d4382871502f2) (w 0x4ec4bb803b019a 0x26f40cc80230552 0x13dc4968f5b0646 0x250c49b88c70a22)) (q (w 0x2c008807703b2 0x16e46b8400b8012 0x1c437a83cd045e 0x175c02581011056) (w 0x47c0d0850100b6 0xe0c2da81b903da 0x2cc00c827f0b16 0x19d4005850d10ee))) (q (q (w 0x1dc4a181830022 0x37ea005c0d70012 0x932008c18f0c2a 0x97c2b740199306) (w 0x11b423e89490b46 0x60c00588f103de 0x792011c00905a2 0x244e0897715f2)) (q (w 0xba41e388b8808f 0x29cc5e58e49176a 0x1d1c39987a9101e 0x233446884c3008e) (w 0xb3c14a829b054e 0x2432d81830d92 0xb4449b800b11e2 0x87a025c9430046))))) (q (q (q (q (w 0xb2a02dc00902a2 0x20ac02d815101c2 0x13c41db84b91b42 0x8c00588f11796) (w 0x24025894b1286 0x18442ea86a680b7 0xbec27081b703f6 0x196430285a50806)) (q (w 0xa54023817f03ca 0x33e478487d306ea 0x1d3c56489c112ee 0x144402d87b30f52) (w 0x250c01182d10306 0x12c4a5800b11e2 0x18ac00840238012 0x168c12f8d51002e))) (q (q (w 0x60c16880231292 0x244a1800b03de 0xfec6b34011918e 0x23c423f8c190e72) (w 0x1aac4a440178016 0xaa42b98a2e8047 0x23c400b894b0046 0x23c475589430016)) (q (w 0x46008884d0016 0x18ac31484930b5d 0x30400581ef0c3a 0x17745ed40178012) (w 0x23040fd81b7001a 0xfdc011c0090cce 0x97c273801714ea 0x23c419e89491206)))) (q (q (q (w 0x5e00481830016 0x8a025c00907a5 0x252c2d685ab09ce 0x7bc23681131e4a) (w 0x23c419e890309d6 0x244a4825f0016 0x15140738bda8047 0x265470885af1a86)) (q (w 0x18b436184e7002e 0x30c0c786210c4e 0x97c060802301ba 0x4422a85e503de) (w 0xcf4481894909d6 0x240c1800b11e2 0x3aac23f8b30802f 0x2c4788017109a))) (q (q (w 0x64200bc0110792 0x5c00588f1126e 0x9ca008c0d70022 0x7bc025818f0e66) (w 0x2c0f780370012 0x388c00c40178012 0x1d243a686f3139a 0x8e19e81068033)) (q (w 0x9f202dc009031d 0x2407240718012 0x24600480ec80ef 0xac2049c00901bd) (w 0x240b940958012 0x28600481cc813b 0x7fa051c00903dd 0x2412440a58012)))))))) (q (q (q (q (q (w 0x2ee004825e8167 0x5aa05fc00904d9 0x240c940c78012 0x30600480c0819b) (w 0xad2067c0090565 0x2439f40d38012 0x37600482b881ab 0x6da06fc0090575)) (q (w 0x2419a40e58012 0x3c6004826881db 0x7d2082c00911fd 0x241c841078012) (w 0x43600483a48213 0x712070c00901c1 0x2410e41138012 0x476004824e822f))) (q (q (w 0x60a08fc00904fd 0x240c041218012 0x9e00480268247 0x1522095c0090701) (w 0x2470341338012 0x4e60048568826f 0x61a073c00901cd 0x24029413d8012)) (q (w 0x26004815e80a7 0x440a1c0d71225 0x2c35c88f2828b 0x56635d8eba8297) (w 0x25dc767415f828a 0xb841d98231101e 0xd5438f84390aae 0x171c2e2870f0e32)))) (q (q (q (w 0x85a0b0c65b059e 0x15c13a80ff0496 0x23c449b82cf032a 0x25dc76782790016) (w 0x205c4078aef1592 0x121c23a816113ba 0x24dc32d8011118e 0x57c167800b11e2)) (q (w 0x3fe0a286bb084a 0x196c4bb8c2b008d 0x1de46ac83d0808f 0xd3c18282fd051a) (w 0x14d429c8057069a 0x4446381950336 0x171413c800b11e2 0x23543af86f113ba))) (q (q (w 0x2c47880470e66 0xb440af81450d76 0x11c40782cf0242 0xb440af88f101fe) (w 0x51435d800b0242 0x265c02a804680af 0x231c02b87450e8e 0x2c47882cf0022)) (q (w 0x484168815f126e 0x11e0a286bb084a 0x9d202ac2651099 0x11c3c740578496) (w 0x112023c1450d76 0x336c0a685a5016a 0x434232864f07b2 0x484051892d0a1a))))) (q (q (q (q (w 0x11e0a286bb008e 0x22bc23580db0295 0x15c6da40b58016 0x1ff457782f91d9e) (w 0x1e443c481990e8a 0xc8c6628a070382 0x16241f3865b059e 0xbc0cf800480af)) (q (w 0x47418b8141029a 0x336c09980370b4a 0x15c496850d021a 0x23c449b890300aa) (w 0x28c09082d101ae 0x11c05a88c70016 0x35c3c74005828a 0x1b2002c145000a))) (q (q (w 0x16c4f18e490186 0x16ac69885910cb2 0x4446380a306d2 0x250a023c0bb0956) (w 0x16002805581ae 0x1e9202bc06b0a95 0x2de426487970336 0x1ed401c858b071e)) (q (w 0x230402380c11a62 0x10942f2884d0176 0x27fc2dd89370242 0x198430286030cb2) (w 0x13dc4a482cf1302 0x1400588f1125a 0x35c05188c70022 0x1bbc5b74047828a)))) (q (q (q (w 0x26a41908b7d0e8a 0x10141fc8cd90912 0x24dc212804701a2 0x1984302860713fe) (w 0x24b427b82cf1302 0x1406b800b11e2 0x1e7a023c8c70022 0x4c3f2895b015a)) (q (w 0x1e043a78aef0f86 0x181c02387850ef6 0x444a0898113fe 0x24b42dd8937084a) (w 0x35c167800509ee 0x11e045810e8027 0x4ac2eb81690a2a 0x2ec46080c10226))) (q (q (w 0x1ae0aa84d70956 0x1ac4268b3b1e41 0x3d1c46a8f871056 0x1d3c5778ac90f8e) (w 0xb3c00988171022 0x179446380a31292 0x24b42dd89370d22 0x51406b800509ee)) (w 0x27 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5030641769290831263174944692420636),(1,2040039),(2,1876080),(4,1031422182813835412),(5,1876181),(6,14631420108),(7,4103507276490550193378779082299520044358828076),(8,1876065),(9,1035953822806040700),(10,515036255462052825211459403909),(11,38552257109167519868346317207683711014),(12,97020982974503606016393282),(14,2535563674877837270493668382572550),(15,596751480139113021607144202374),(16,9799082121),(17,136903559970901),(19,7221379702755353480213822851006493),(20,563012082607071261),(21,61146779990770796343424453748611104826),(22,74958013011088825471434781),(24,56631627538517),(25,122416726315824528765763613),(26,1040449725517127830),(27,73753035317191154599231637),(28,74962256266692162879635505),(29,940872212958180045336864858132),(30,65804493416521889230309797621563605038),(31,4169450606049742217295),(32,2535563671855448907461400188731396),(33,47833453936700),(34,119860593524838),(35,76774980697122784677077127),(36,161085567524908),(37,1032512118911171487201105772629),(39,123315045764145496264917058),(40,2292174757820739158443198788116500),(41,77077876478043214352933077),(42,1966192),(43,1085491215791693957),(44,71780887947922170796708023156246855742),(45,1098981675118133396),(46,138555109933169),(50,8523377664984241242311),(52,9731907719),(55,788217905451991176),(56,14295474325),(57,5839167517),(58,563003285104361501),(59,14295408787),(60,4612122919274128392221),(61,9408920468511067398319),(63,314473646385435442613838282814),(65,508963389252026455),(66,1139548160517644445),(67,136355616112736),(68,77077876451017767693557905),(70,4868318109604165922084120947654791),(71,1040453574143393927),(72,14295408773),(73,10182981046450943836164),(74,11658900734477227884572),(75,50583239688212),(78,160531650748420),(79,4686022487209388245054),(80,2007253),(81,2007269),(82,1466533),(83,7674638256168252833927),(84,572024229194088508),(85,1477237858087075845),(86,111232981829720296198225965),(87,123709689569425),(88,1148557008301646037),(89,1532083),(91,74357940935341591244423340),(92,4237604392511168497802850775393502305053892614),(93,16980091037),(94,4868335444997432160694707304972433),(95,2007164),(96,14429692051),(99,12685000861),(100,139103523578070),(102,16980091054),(103,68916889244808477129572509),(105,125358822826131),(106,37480611392548597035008028),(107,249),(109,16979255381),(110,139104261480615),(111,990910679573217413),(112,9408839364680615092369),(113,6510329873),(114,140199410892957),(115,1148522918877257861),(116,1117025213370048521),(117,1148544363515281623),(118,9408979013656217125021),(119,5172638445068806067162994609471660),(120,123709488275613),(121,9150670547927438606481),(122,517250301749823222766139517874676651491356),(130,107605171312670936087953412),(131,8560320698772660527252),(132,1139528917520515229),(137,8117414157133615865989),(139,9408830365177941754001),(141,4612068857383009550348),(143,127558718603460),(144,1876133),(145,1351813),(146,122416283436329226899832838),(147,107900540574275572928626717),(148,563005485268770893),(151,6510313489),(155,160531650748437),(156,959370086669648020),(157,1873559574507012125),(158,138000320405637),(159,68007870329103000978653317),(160,16174760113),(161,1835104),(164,77077212075463599038013581),(166,12483674284),(167,12102181084233475096646),(172,16175079548),(173,563000536660680724),(174,1139534415213011092),(178,4169401056556021424148),(180,9798992004),(186,1148541614736203933),(194,18791178269),(197,1720550988039798831),(206,508963937195270152),(207,15503581351),(215,12101532543346071429188),(224,227054990180414),(227,5030641762943638668815261254819934),(228,4686036006804967432262),(233,37783101291044113199169596),(236,1024059),(245,1040453574210543748),(257,170431215026223),(260,1148544913069760644),(262,1148538315999994006),(263,15348200035464847679556),(265,68009752131199995640807559),(267,262474421304599456974683562005),(268,4026925064),(269,911231467481445198121057140781),(277,175930249420817),(285,16174686353),(288,53332421566493),(294,84628718488138369597014082),(305,8523409190731657134287),(309,226505636954141),(311,563012082606972957),(321,14610298719827592052753),(322,130870906004782961385635868),(323,33854018585804027250221100),(328,563012082607071317),(352,1148553160883421371),(357,136349240926345),(361,572017632392921147),(364,140203236122769),(375,7748194939520982125782423545937964),(395,116561924366468),(396,125358017388676),(399,6510272591),(414,8322211925),(426,15053020595190753755202),(434,77078319285472674971369662),(435,1139542661952815261),(437,1603340847884836949),(439,4686022491058282995759),(443,277332120254960645426268094510),(453,138554371768461),(454,13577312604388730921039),(461,77077581330138584218648710),(463,1842030525603495980),(470,14227914836),(472,274854728797776962301364633666),(473,63473212974266446591045718230008610878),(491,1085487367500996744),(494,72845344589573134576918664),(507,1139538264443338925),(525,990910679573102740),(532,103372566488501108851007558),(539,126035128867289459990233148),(542,279806488733480985624857493553),(543,999917878962077846),(557,311998672964313385240023810056),(560,13134550210374361554989),(564,1139534415213011077),(587,551315923019910383822771350907974771392556),(589,16175145191),(591,2576145826757548943048334918565950),(601,3726679202636423659537),(602,224873012699202),(614,12913288357382778961998),(625,8892344039765556953224),(635,136354877808745),(640,1044931881714614408),(645,1711436584387829820),(647,15436906723),(650,4868335443787030466444542472159367),(657,69825498636348),(658,631421964071236519981839810710),(663,14611532850166615474222),(667,70126183832651601462493318),(669,6653234531235698502246146660622415),(670,13208377720715449483311),(672,572013784035090494),(682,123314344747336099095494722),(683,122113314269310600025178129),(696,77077876451016117956739229),(700,936843840786145416),(705,279807395833728110513388732462),(707,1148550411634589871),(708,69827377741911),(718,4612194980717128024093),(719,13429788193594314162220),(728,76473782561661419192287405),(729,57179973910536),(730,1135039063399170220),(741,13503521126143398363182),(742,33852358140129020014116873),(747,131951194415241),(756,38387564236878025916399665),(765,4612194980716792684626),(766,4058752127208035860542),(781,1130525566757953671),(868,69827377725500),(873,1823994134176776196),(874,126035128889807458127224852),(875,126034501659974905484714052),(876,1751958533056086060),(889,3449113),(891,3514649),(902,14352044320389790793794),(905,14794766178158820032578),(906,1819512527466643500),(908,14942340130748496445506),(913,11252991316006586122306),(935,3547457),(940,3318111),(942,38387896273771601955635238),(945,3481929),(946,1616849446199934984),(950,14610298737421724516418),(958,53332488126481),(967,136355616923774),(993,3383655),(995,3449191),(1002,59485508672314747789346716269643661378),(1003,15385052987366524493860),(1010,3481969),(1015,1657393389933207569),(1017,188025011920983),(1023,57179973926920),(1036,32039670540121858879045636),(1038,7708187255893969360900892949757981),(1039,1531279404817883165),(1071,3837359667078345818120),(1078,14021056788619625930829),(1081,1720444883154198590),(1082,1823994134915096582),(1083,15638257893),(1084,1878069770868924493),(1111,138552828133500),(1120,139102919516317),(1122,3023129),(1123,67),(1124,114861087508177387602190381),(1128,572010485097603134),(1130,20804255763),(1134,1531277205727518788),(1166,1531292598890307652),(1172,1531292599561445461),(1184,210015244632123),(1198,3416421),(1205,3383639),(1207,3383607),(1211,3416445),(1213,1589839396126687324),(1214,980554901272097694701622673437),(1216,14093884496544566927422),(1218,18790645767),(1221,27717001310),(1222,188574767759422),(1226,9408839395470833500310),(1227,3383679),(1234,1044962114592628775),(1236,262472306053458114634320543810),(1239,1148541614467752086),(1246,468430991934406694),(1248,3416405),(1251,9408839372927153684625),(1254,3514721),(1262,1720444885033402430),(1263,436899746759032880),(1266,210015244755038),(1267,68727060791341),(1269,69825498636336),(1276,262470492037476332793191841836),(1278,13134550210371207331845),(1283,391859901523542054),(1286,311992929939422362203222278210),(1290,9335052421375286984858),(1298,3121509),(1307,4161142822),(1309,170432825540646),(1319,13134644792563942072388),(1320,14020088513050138288205),(1321,3449161),(1336,1603343596529541197),(1337,21475876912),(1341,8191340761509778399374),(1348,8117526762517664342163),(1357,563017030140674077),(1360,193521630584924),(1366,4026925076),(1367,9002984003701568995476),(1369,563017030878871612),(1370,175930249445405),(1372,423386199231971366),(1375,1531277205324841037),(1376,1711436586065731629),(1380,3547417),(1382,1531279404817883218),(1385,4685941425714898853967),(1396,3375124),(1399,3547447),(1402,138555176222816),(1412,563012082606972945),(1416,34156139369260889183748144),(1425,140202431127709),(1429,57179973926929),(1432,53332488618004),(1438,391858252256002086),(1460,2941257),(1461,9003042556540749717573),(1463,792366254119457978483499835398),(1472,14020088513050473963580),(1477,436900847076171858),(1478,1477242807164370961),(1489,9408852906269715611783),(1497,126035128889807458127020068),(1498,1720545490481061935),(1502,8254898236),(1505,3137817),(1506,194072325898302),(1512,102762605791365006471888902),(1518,136353871487108),(1519,1720444884831576111),(1521,1720444882952527919),(1524,13429788193594314162225),(1525,484580867950477526198262923972349360717860),(1527,20804149295),(1529,14020088501504192159789),(1531,13208337187768711766095),(1538,881516070503235683983752314957),(1542,175930384293947),(1544,108312969494662),(1545,68726725001276),(1548,3514388),(1550,14093884496543492988990),(1561,8523317268),(1565,468427692124020744),(1566,218257487446025),(1568,4612194980717128286268),(1569,1441220607819104301),(1570,2924897),(1572,604183655986736918782690312340),(1574,197366498344998),(1575,122408425186410819356295234),(1577,119688342092277903713206338),(1578,4685909895568832315421),(1580,1612349146651205719),(1584,1585335794821480477),(1593,2535563671855448907461402672087084),(1600,20937876497285489741964483696322510914),(1609,13134644787616005505101),(1611,130307430326404),(1613,108211847831768195333365839),(1615,170431214927919),(1617,51509735027119074660946957828498800644),(1627,193520556818449),(1628,140204713115744),(1634,188023401275474),(1638,1612350795918622799),(1640,4612122919274464075836),(1644,6912622599),(1658,68725987041367),(1665,9003002018649834406021),(1669,53332018757661),(1679,9408911461862038323398),(1695,175929444253713),(1698,1080994217999245484),(1708,2293777),(1711,175930249560093),(1714,8302034751047588880529),(1715,20804788274),(1718,1135039063399170237),(1721,1139534415213011140),(1726,227055460081726),(1744,193520556802065),(1748,131957302001805),(1754,2576128491667288936085707345477676),(1757,193520556818509),(1765,69827176546364),(1768,479138510115790575446826639807628505088066),(1770,8855365009064546492550),(1779,222108462866476),(1783,1878056576125411410),(1784,14093884498193834369086),(1788,12101573075742046683204),(1792,193522435891277),(1805,69826371133527),(1809,193520556744781),(1813,1477237858758156356),(1818,139654621692029),(1820,13208422760010325221414),(1824,1531279404482338836),(1825,1711436586065633325),(1828,210015244730478),(1830,136355549839465),(1837,628947897750361596845895303334),(1848,139104865665236),(1865,21542658055),(1869,1842018981268070406),(1876,175926021578769),(1877,136349911523349),(1879,16644177929),(1889,170979897286676),(1890,218271849136146),(1894,1819512527667970077),(1898,125358352932996),(1901,21475328059),(1902,56830987958485775434923799479128014877),(1906,172884213794315999365151217887529065201710),(1924,224868919058498),(1928,8781695141198728511496),(1929,1585329197751574557),(1930,193520556679197),(1931,20605184100368234123130393486849908742),(1932,14647012048045118373892),(1934,1010265461698437987236542169117),(1936,1819630178902294557),(1937,792315781208162599688567537693),(1944,107598382910851810972704773),(1946,32038969464750270773895174),(1953,33853833920188962826453008),(1955,175930384195601),(1964,9408884439714182652111),(1965,57181517570055),(1966,2576175536713622981926657091674158),(1980,127243353521454460862578732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2715732 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1ae4fc824b1acd 0xe341a4850716d5 0x28c1dd8321199a 0x1f9440887c714a6) (w 0x85c5e8406d9026 0x1ac23a80b8816b 0x1f94056886d00da 0x1d3c57789c112ee)) (q (w 0x203c40981990336 0xb3c4c0875d102e 0x196c2dd8937118e 0x4c00588f1000a) (w 0x484002892d09ee 0x2cc02d401381ae 0x2dc022406d829a 0x15342a7832f033e))) (q (q (w 0x1b2022c64f0a62 0x1402036c0dd033e 0x1140368e5b042a 0x193c06b894907ee) (w 0xe0c18b802f006e 0x2c05181210a4e 0x47c00285e50d22 0x116009850d10ee)) (q (w 0x28ec00b8aef00b1 0x6544788937059e 0x70c0838e5b0486 0x11433a85b51ada) (w 0xdc293811f0706 0x4c286864f10ee 0x2c051812101ae 0x142f28011118e)))) (q (q (q (w 0x2522009c4250d22 0x313471c401795ea 0x39c2022c75d0c0e 0x1af2011c8af0046) (w 0x2c73886910bca 0x4e06b8013000a 0x85c369806301f5 0x23543038ac10e2a)) (q (w 0x25bc4bb86f304ea 0x1d1c3a481990336 0x8bc1728a370e8a 0x1bc072405983b2) (w 0x175c05781490af2 0x4fc4e3406382a6 0x18c2bc8bdd01ca 0x30426a85d7015e))) (q (q (w 0x20aa031c17502a6 0x24dc496806300b2 0x206409240598bca 0x27043f28de7001e) (w 0xa9c17e8321064e 0x1ffc00d86f10dea 0x2f7408082190b66 0x16416382c90a4a)) (q (w 0x18c757882b079a 0x3040a981750072 0x24dc2f284f7125a 0x3d641c18570801f) (w 0x143443b85270a56 0x179446380a3001e 0x240c4788121000a 0x252c35680170016))))) (q (q (q (q (w 0xe600880131226 0x1ab400b848b02b5 0x3aac426894b0022 0xe4005801311e2) (w 0x2d201cc0111226 0x9d42de824b18e6 0x3d6c19e85fd1886 0x1d3c19189bd0332)) (q (w 0x1e244e0879115de 0x39202cc3e7198a 0x145400685790426 0x3e40268a7b015e) (w 0x359402c82c7017a 0x1d8c0a780e10bae 0x33143c684db02a6 0x231c27b892d0646))) (q (q (w 0x24dc1f384250bca 0xc94020804a809b 0x2cf43998ec3072e 0x90c0ca82771572) (w 0x1c00d80090736 0x14ac1c183170b6a 0x143443b8527006e 0x28c039884d009a)) (q (w 0x48400285e5118e 0x244c06d833d07ce 0x1094228894b126e 0x2c008801311e2) (w 0x232002c0d70072 0x44c0b480f7008e 0x230405d84ab015e 0x55426b80c10bae)))) (q (q (q (w 0x51c08583d68013 0x54407b808b00d2 0x18ac608805a8017 0x12e42dc854d011e) (w 0xd2c65b8e49063a 0x2843b387b3102e 0x193c1e582fb07e2 0x4e60e82868023)) (q (w 0xf2c03382ff10bd 0x1c7404f8231189e 0xe7c36c8715009e 0xde32d854106de) (w 0x4e32d801313b9 0x2fbc70084970e29 0x205c40a8aef139a 0x76c01b80138026))) (q (q (w 0x24dc53982e3181a 0xde00282cf1242 0x28ec09b89fd0125 0x1c0461e82070206) (w 0x1c343b6806b0dda 0x30747218e010e26 0x273446a887313ba 0x265c4ae89770de6)) (q (w 0x1d1c3a4874d12de 0x2a6c49b80370e8a 0x1432d82cf1242 0x30340ed8012806f) (w 0xb3c49b8a7305c6 0x5a400d80928027 0x1bb461e808f0206 0x3804389876d0972)))))) (q (q (q (q (q (w 0x235443989e5183a 0x25bc4cb86f3139a 0x4c3a287490e9a 0x30401b855d125a) (w 0xfc432d8a9b109a 0x141678921126e 0x54461d882a8027 0x42406780e905f6)) (q (w 0x25241f884b11182 0x17340804037800a 0x2bbc56488d5176a 0xb3c1718a7303b6) (w 0x306409b851a8073 0x2f7c5da86030e72 0x1c143e88ecd0b3e 0x1ecc3e080331e2a))) (q (q (w 0xb8c53981db0072 0x2fbc7664041859e 0x2bbc023c9cd0066 0x21340208817102a) (w 0x250c4908937006e 0xb8c14a8a730026 0x4201bc005059e 0x89c06a8663050a)) (q (w 0x33c07481511056 0x30425888c10212 0x24dc1f8811500e2 0x156414a81db1292) (w 0x14490855d125a 0xe402388148023 0xb3c1718a7315de 0x30640628ec48073)))) (q (q (q (w 0x2f8c39c8c530dee 0xcc78a8ecd176a 0x213401c87b3102e 0x29cc17180370022) (w 0x4c1678943126e 0x3c54762897c8023 0x3a40804033939a 0x2354019884d1182)) (q (w 0x1d243a6896f0de6 0x4c4a480110e8a 0x231c49b8943059e 0x7a008c90311e2) (w 0x4e06080710016 0x5a2008c0111225 0x1b0a00fc0770122 0x4434880338bca))) (q (q (w 0x8601083d68023 0x270449488790765 0xe63828104806f 0x13c43d486051bdd) (w 0x144c01c4041813e 0x25743eb86d70da6 0x1ea406c80cb00be 0xf2c6d084b310be)) (q (w 0x40201cc30308fe 0x1bbc27982e50136 0xb3c4c58bc50e8a 0x12e079882a808f) (w 0x13606088c101c6 0x6f44a0836b0b95 0x1bbc04a895d132e 0x3c245f481db0de2))))) (q (q (q (q (w 0x1f443ed82e505c6 0x313c00c85550e82 0x11ec4a4804d0986 0xb3c490893708fa) (w 0x1360028943022a 0x27e47848bc317bd 0x196c0948c0d06aa 0x6417182e503b6)) (q (w 0xa143d94059859e 0x12c0ed8da1044e 0xb8c02c89491182 0x130c060801905ca) (w 0x231c4a1804d0082 0x45416788d1126e 0x1a4401980051242 0xc2468540199226))) (q (q (w 0xce152829913f2 0x1063a486f30309 0x1041728bb50065 0x2ba44b789971866) (w 0x21347558c550986 0x244c16788d10032 0x231c00889371242 0x29a008c903000a)) (q (w 0x1c18c8ed5070a 0x29c455f4019800a 0x324c6228e008067 0x165c4bd8e00809b) (w 0x4606b801080b3 0x36ec3f983950e45 0x2f144c684f30462 0x148c02381db0402)))) (q (q (q (w 0x24dc4f58e1b059e 0x35c00888c70982 0x27ac2f48e1a808f 0xb3c02380110982) (w 0x66479a80fc8023 0x26f40218f5b0dde 0x10e191855d0382 0x3b92008c0110285)) (q (w 0x35c4904047891a 0x2c0b4405b800a 0x1264624400b80ae 0x7ac131801f01be) (w 0xfc405084d7011e 0x4202bc0050892 0x35c481405f82b2 0x34088812c80d3))) (q (q (w 0x174c2e880c7029a 0xf741c5807d0c02 0x8ec1ef849b09c6 0x2a036c00502ae) (w 0xda005c0c109ae 0x13ac3998aef102e 0xa0a01bc8c70022 0x3034539822b1d8a)) (q (w 0x2942037c74f1592 0x24741d980778b2e 0x1bc3c28809102e 0x20ac167803711aa) (w 0x3c447883030016 0x17c32d801109d6 0x2e46b893700b6 0x2a424684790761))))))) (q (q (q (q (q (q (w 0xaa416786c91b96 0x24dc32d801109d6 0x17c005884d11ae 0x15403480110d76) (w 0xde00280c88017 0x1b2455980470151 0x2c42682a903b2 0x196c16788d7126e)) (q (w 0x324c7ae404780b6 0x7043fe87b701ea 0x16245698323098a 0x14241b78047022a) (w 0x235c49b801109d6 0x16c32d82cf0016 0xb2c036404787fe 0x356414a882b1512))) (q (q (w 0x13ac3fe86ef01ea 0xffc4a488d7126e 0x1c42538153022a 0x26944ee40558022) (w 0x25bc4cb81c104f2 0x1546af884c80bf 0x131c262805f0e8a 0x24b424d80558b12)) (q (w 0xdc4a482cf008e 0x11e008800b084a 0x70413c853913b9 0x8c2034c96f132e) (w 0x1c6417087210aae 0x1edc7218c051eba 0x1a43a287fd0ef6 0xb3c02d850906de)))) (q (q (q (w 0x131426383e70cb6 0xdda036c00b0b12 0x131426389dd0316 0x1ff403b87450b12) (w 0x1b4496849b00be 0x23c4167893711ae 0xdc4a4865b008e 0x16c008800b084a)) (q (w 0x65c74d8e4080df 0x205c577827900d6 0x390c03b835500de 0x126c02f87fd0ef6) (w 0x131c262806d125a 0x24dc02388f10b12 0x16c32d82cf11ae 0x2c21280371292))) (q (q (w 0x157402d40478022 0x1ac02a892c80d7 0x109401b8949059e 0x11c2ac80110016) (w 0x14d42998a0680ab 0x36d4577820280d7 0x1ac72482d3102e 0x1a43fe8e4300ee)) (q (w 0x16c32d82cf0a12 0x1a6005858907ce 0x1ff437780770499 0x1314034892d00be) (w 0x1544788589098e 0x252432d80470ab2 0x16c00882cf006e 0x235c49b800b084a))))) (q (q (q (q (w 0x2e06b894301ae 0x11e2018119080d 0x203c19d895d149d 0x1560e48df100fe) (w 0x186a02dc0570021 0x325c00c868f09fa 0x11a46b98449003e 0x66002815d094a)) (q (w 0x41437a87630155 0x127c0938b6f0bda 0x6438088f10606 0x29cc14a86d9044a) (w 0x213417182a50532 0x1a447a3882b0012 0x2fc49b88c70bca 0x142400884eb002e))) (q (q (w 0x1140cd81991242 0x1400582cf0b76 0x160c7988ca28033 0x181c330821b17d6) (w 0x235466689811282 0x1f0c4cb895d0fca 0x1d143a3874b12de 0x142402281990032)) (q (w 0x2484463800b0b76 0x6600282cf126e 0xbbc4d487631c55 0x11c24484770dea) (w 0x44275881f004e 0x11618182a50016 0x112023c98516dd 0x1bbc4e0895d132e)))) (q (q (q (w 0x29cc11480470de2 0x213447882e301a2 0x3d1c415800900ae 0x231c00585e50d22) (w 0x13ac00b89371242 0x6449682cf0022 0x244264045800a 0xc0c5c680271056)) (q (w 0x294c379805b11e2 0x1d1c3a489c112ba 0x1a4400c892d008a 0x2484463800b0bca) (w 0x1400884eb002e 0x14490800b0ac2 0x1a442f28e348013 0x2606b80090016))) (q (q (w 0x2400880371209 0x660048902802f 0xc47d855b00a9 0x5c32d858d0032) (w 0xb3c00488f90016 0x1c0404e4003800a 0x322004c0250db2 0x140088003084a)) (q (w 0x1a4406b86bc8007 0xe00580030bca 0x1082005c0051241 0x16e417d846d0852) (w 0x273462c8df909ea 0x1d344b587c314a6 0xc8c1e487450e92 0x14da00bc2e70023)))))) (q (q (q (q (q (w 0x1c01781c303da 0x2140528c971a8a 0x13ca00cc0050212 0x2b243d98aa1099a) (w 0xf2429e8ccd16de 0x9e0018f210eb2 0x2bbc5648c9f008d 0x3c8443a80270f9a)) (q (w 0x11cc506402799b2 0x333455084f31e26 0x1d143a687c3139a 0xf2400c884d004e) (w 0x15dc48982430ab6 0x1aac058862f1286 0x231c298850f07e2 0x2fc49b800b0a12))) (q (q (w 0x240c32689490cce 0x6600280031296 0xf245508e231ba1 0x23741aa40278006) (w 0x27044ae8f090066 0x9c3d987a91592 0x2da40d740278606 0x15742848027199a)) (q (w 0x1aac4a18cb90606 0x2c463801911e2 0xc4a4894b126e 0x21d41e280508033) (w 0x3b2019cf211e46 0x4201bc00502a2 0xcc02882c70186 0x20ac01b884d0086)))) (q (q (q (w 0x20c1e484bb1656 0x244c18f86ab1286 0x3242ae83231eb6 0x2fc00c84251ce2) (w 0x231c49b894b1292 0x4600180050016 0x368465b8c9b1901 0xa6c76d40198006)) (q (w 0xde1668ea88067 0x71c190876517ed 0x28449b846d009e 0x8ac01b839f025e) (w 0xcc49b80990796 0x20ac0a88012806f 0x139c07480370027 0x4428488c71646))) (q (q (w 0x2c2ae89031296 0x4a022c0031286 0x1f0c4e6801909ce 0x231c02287450e9a) (w 0x134481894b126e 0x44005855d0a12 0x12a009c0031286 0x304074885f0796)) (q (w 0x1154181847d01d6 0x14c44a1801311e2 0x2c2ae89031296 0x4e001801109d6) (w 0x4a00cc067006d 0x13ac008867500ba 0x11845128bf28027 0xcc00c82cd1e86))))) (q (q (q (q (w 0x142446382e3156a 0xb42ae8903126e 0x2134242800b0552 0x283200cc0110026) (w 0x27342858c611936 0x1d1c3a687c312ee 0xde00182a90e8a 0xe409384611e85)) (q (w 0xcc00c82cd11e2 0xb401b82e3156a 0x134009884d0552 0x24dc0088509118e) (w 0x250a009c00b0aba 0x11b417d86b303a6 0xaa400f8d03155e 0x26bc4268ba317ba))) (q (q (w 0x28407883f10892 0x4c48980110016 0x66001894b1206 0x4400786b31285) (w 0x6447885311206 0x4c489894b118e 0x122c04b400f8006 0xc0c007884d1d56)) (q (w 0x2c008801911e2 0x12fc1948078801f 0x25dc4e6881c8027 0x1f343e287cb0e9e) (w 0xa425d804d0faa 0x157428480790026 0x2a6a009c0030646 0x7200cc2a9177a)))) (q (q (q (w 0x6647ad80310086 0x762ae8323137a 0x1574033819d08b5 0x5a016c0030646) (w 0x27e44a182a7045a 0x33d4026831f0002 0x6644a5850909d6 0x2842ae8323137a)) (q (w 0x24dc00e82c703b2 0x1c408a88c70022 0x3c005803111e2 0x1acc04440178006) (w 0x252c59180171226 0xb4415803111e2 0x231c0058011001e 0xc3c740178006))) (q (q (w 0xec0128f18803b 0x2ecc21b8c93007a 0x4ec01f895d12ee 0x244c00e89430b1a) (w 0x5c42682a90026 0x3d6c49b850903b2 0x157419189bd0332 0x231c0058011001e)) (q (w 0x3e16c81168017 0x8a45d98009086d 0xcc2c682a91192 0x264bb895d156a) (w 0x32008c4a7001d 0x7e431585a91eb2 0x50409180810272 0xb040b480e5018e)))))))) (q (q (q (q (q (q (w 0x2c8c060808f0b0e 0x126c325807109ce 0x252c005892d0b9e 0x4e001890307e2) (w 0x2b244bb8ec50a5d 0x1ecc3d482270e9e 0x1df46d08075018a 0x3d0a00bc4850796)) (q (w 0xb8c01982e7059a 0xee4506401d8552 0x142c6308f1509ea 0x1d1c3a68977139a) (w 0x5340eb8017003a 0xaa427385870582 0x231c009884d090a 0x1aac4a485e5126e))) (q (q (w 0x1acc489864b0b9e 0x2c496894b1206 0x83403240138006 0x39c2d4843f132a) (w 0x4f4040836503f2 0x48c06380e50282 0x139c10485870582 0x1aac359801308aa)) (q (w 0x2c496864b0b9e 0x96001894b1206 0x46c17381dd0039 0x3aac1548041002e) (w 0x4c1d68025109a 0x1acc48986ab1292 0x2c49b88c70bca 0x3752009c0031296)))) (q (q (q (w 0x4c40038135006a 0x2ec6d48c970706 0x3b42588109010a 0xfc4005892d0cce) (w 0x4c4a5890300e2 0x3c43628003000a 0x16c2003c0131206 0xe3c072800d06ce)) (q (w 0x2ec013807b1182 0xa444a480bf0cce 0x248449b88c709d6 0x250c481892d1296) (w 0x2c00383ad0026 0x20aa00bc003000a 0x1ab44a48b0900c6 0x1c1d680171226))) (q (q (w 0x240c005894b1242 0xc00280131286 0x2740248d3e800f 0x285400a851f1056) (w 0xbc00683e112ba 0x83c0eb81ed0036 0x351464b8383071e 0x3c8c2c58da905f6)) (q (w 0x120c239868f0842 0x199c05f892108da 0x23c00f807b019a 0x2c448984e707e2) (w 0x1c42689491c9a 0x231c49b80131286 0x240c005892d1296 0x21d2006c003000a))))) (q (q (q (q (w 0x2b24598810100c2 0x3c840068aa10f66 0x1c4268937118e 0x252c05889130792) (w 0x4c4a189491206 0x14ec506400d8006 0x2a84279846d08e6 0x1d3452989cd1e2a)) (q (w 0x23c00f800d0e92 0x2c448983c909ce 0x24b449b88c707e2 0x1c42689430016) (w 0x25240098e4d017e 0x14001894b1206 0xc0c0b28cb8801b 0x252400683ad1d56))) (q (q (w 0x250c4a5800b1242 0xc003884d0026 0x1674490400d800a 0x56002884d0552) (w 0x1354029826f0759 0x213400680151226 0x240c0098943000e 0x2c496894b1242)) (q (w 0xd92003c0050006 0x188c16380e30972 0x8468f8f111056 0x4591831d01d2) (w 0x1aac4a480a1109a 0x2c496849b0b9e 0x109422980d31296 0xc00284eb000e)))) (q (q (q (w 0x75c02c89f88003 0x12e41b280ef0cb2 0x6466882c7059a 0xc7c00082a9090a) (w 0x1aac4a481d919ea 0x192c4908937118e 0x13ac4a5800b125a 0x60028003000e)) (q (w 0x3b72006cd7d04d5 0x1d3c5778ac912d6 0x3c5a009c7b30f4e 0xa9455680159d26) (w 0xef41cf843d1e46 0xb2400984f31e3a 0x120c120800d059a 0x3c8c00a8050801b))) (q (q (w 0x120c00684ed097e 0x8a4009400d8482 0x16ca00ac4f513be 0x106c00782fb1d5e) (w 0x5e00180711296 0x279c58882291ef1 0x1eac1e4858d1882 0x12c44a440199542)) (q (w 0x24dc00b846d0032 0x231c005892d1242 0x44a183c91c9a 0x13ac003842508a6) (w 0xb340094017800a 0xa40068aa1002a 0x250c1e48017109a 0x248449b88c70002)))))) (q (q (q (w 0xd52000c005000e 0x11f40948acd096a 0x33d423e8b8b097e 0xeb4212802307ce) (w 0x24dc49080070002 0x6002800b118e 0x3562006c003010e 0x42009c7ef118a)) (q (w 0x2c496894b00e2 0x3244a480131056 0x250c0008913084a 0x144908007001a) (w 0x16e401540118006 0x11e432c87e50d4e 0x1a0c5c0874b05fe 0x25dc004843709b6))) (q (q (w 0x304c16382cd0276 0x764008884d0552 0x24b43258937118e 0x1634726894b0016) (w 0x1c21280c91292 0x344a180011226 0x600180051242 0x2607e86d50de1)) (q (w 0x11b441580c3001d 0x39342fd8b090012 0x1094011892d1296 0xeb4039884d07ce) (w 0x1c490800b0002 0xc002800d1286 0x1ae 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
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
  intro h11 h12 h16 h20 h27 h28 h32 h36 h44 h58 h59 h64 h79 h92 h100 h128 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2715732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1133 21),Z2135,Z2908⟩,⟨⟨Z290,Z4015,Z290,Z290⟩,(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96),Z2343,(R Z3183 u58 58)⟩,⟨⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),Z4129,(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44)⟩,(R u36 Z1725 36),(R u128 Z2477 128),Z3488⟩,⟨Z923,(R u101 Z1936 101),(R u37 (R u21 Z2720 21) 37),Z3712⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3907,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1171 85),Z2168,(R u121 Z2938 121)⟩,⟨⟨Z400,Z4036,Z400,Z400⟩,(R u32 Z1512 32),Z2365,(R u128 Z3240 128)⟩,⟨⟨Z706,(R Z4145 u60 60),Z706,Z706⟩,(R u36 Z1771 36),Z2579,Z3550⟩,⟨Z972,Z1983,Z2778,Z3755⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3952,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1230 u96 96),Z2219,(R u121 Z2981 121)⟩,⟨⟨Z455,Z4084,Z455,Z455⟩,(R Z1548 u96 96),Z2388,(R u128 (R Z3314 u96 96) 128)⟩,⟨⟨(R u79 Z762 79),Z4161,(R u79 Z762 79),(R u79 Z762 79)⟩,(R u36 Z1828 36),(R Z2619 u59 59),Z3603⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u36 Z2022 36),Z2814,Z3783⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z3995,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2304 101),(R u57 Z3117 57)⟩,⟨⟨Z491,Z4102,Z491,Z491⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u79 Z2424 79),Z3335⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1895 101),(R u36 Z2659 36),Z3654⟩,⟨(R u21 Z1081 21),(R Z2058 u100 100),Z2856,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1143 21),(R Z2142 u58 58),(R u57 Z2926 57)⟩,⟨⟨(R Z298 u69 69),(R Z4021 u20 20),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1470,Z2347,Z3193⟩,⟨⟨(R u79 Z647 79),Z4133,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1729,(R u57 Z2490 57),Z3501⟩,⟨Z927,(R u101 Z1940 101),(R u101 (R u85 Z2746 85) 101),Z3718⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3914,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 Z1191 32),(R (R Z2191 u44 44) u59 59),(R u121 Z2942 121)⟩,⟨⟨Z404,Z4041,Z404,Z404⟩,(R u32 Z1516 32),Z2370,(R u128 Z3291 128)⟩,⟨⟨Z718,Z4149,Z718,Z718⟩,Z1782,Z2590,Z3566⟩,⟨(R Z988 u91 91),(R u101 Z1988 101),Z2795,Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3956,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1245 57),Z2250,(R u121 Z3028 121)⟩,⟨⟨(R u12 Z463 12),Z4088,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u32 (R u27 Z1554 27) 32),(R Z2404 u15 15),Z3318⟩,⟨⟨(R u79 Z773 79),(R Z4165 u60 60),(R u79 Z773 79),(R u79 Z773 79)⟩,(R (R u36 Z1839 36) u44 44),Z2636,Z3616⟩,⟨(R u85 Z1064 85),(R u36 Z2028 36),Z2826,Z3789⟩⟩,⟨⟨⟨Z173,Z3999,Z173,Z173⟩,(R u92 Z1317 92),(R u101 Z2320 101),(R u121 Z3137 121)⟩,⟨⟨Z503,Z4117,Z503,Z503⟩,Z1659,(R u79 Z2428 79),Z3378⟩,⟨(R u85 (R u65 Z873 65) 85),Z1905,Z2678,Z3661⟩,⟨Z1102,(R u57 Z2070 57),Z2869,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1157 85),Z2154,(R u121 Z2930 121)⟩,⟨⟨(R u79 Z335 79),(R Z4026 u20 20),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1493 85),Z2352,Z3211⟩,⟨⟨Z654,Z4137,Z654,Z654⟩,Z1756,Z2541,Z3521⟩,⟨Z932,(R u37 Z1959 37),Z2766,Z3724⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3941,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1205 u20 20),(R (R Z2196 u11 11) u59 59),(R u121 Z2973 121)⟩,⟨⟨(R u65 Z434 65),Z4045,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1525,Z2374,(R u128 Z3296 128)⟩,⟨⟨Z722,Z4153,Z722,Z722⟩,Z1809,Z2594,Z3572⟩,⟨(R u92 Z1026 92),(R u101 Z1998 101),Z2799,Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3960,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1271 121),(R (R Z2273 u76 76) u100 100),(R u128 (R u92 Z3085 92) 128)⟩,⟨⟨(R u12 Z472 12),Z4093,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u32 Z1562 32),(R u79 Z2412 79),Z3323⟩,⟨(R u79 Z805 79),(R (R u36 Z1844 36) u44 44),Z2643,Z3620⟩,⟨(R u85 Z1069 85),Z2035,Z2838,Z3816⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4007,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,Z1339,Z2332,(R u121 Z3150 121)⟩,⟨⟨(R Z508 u76 76),(R Z4121 u60 60),(R Z508 u76 76),(R Z508 u76 76)⟩,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3433⟩,⟨Z903,(R u37 Z1909 37),Z2686,Z3668⟩,⟨(R u85 Z1108 85),(R u121 Z2093 121),(R Z2881 u64 64),Z3841⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3899,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1167 85),Z2164,(R u121 Z2934 121)⟩,⟨⟨Z353,(R Z4030 u20 20),Z353,Z353⟩,(R u32 Z1503 32),Z2356,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z690,Z4141,Z690,Z690⟩,(R Z1761 u100 100),(R Z2562 u58 58),Z3528⟩,⟨(R u27 Z954 27),(R u37 Z1970 37),Z2771,Z3747⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3947,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1220,Z2211,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z443 65),Z4049,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1543,Z2382,(R u128 Z3304 128)⟩,⟨⟨(R u79 Z753 79),(R Z4157 u60 60),(R u79 Z753 79),(R u79 Z753 79)⟩,(R Z1814 u100 100),Z2613,Z3578⟩,⟨Z1038,(R u36 Z2016 36),Z2806,Z3776⟩⟩,⟨⟨⟨Z139,Z3984,Z139,Z139⟩,Z1293,(R u37 Z2278 37),Z3105⟩,⟨⟨Z477,(R Z4098 u60 60),Z477,Z477⟩,(R u79 Z1599 79),(R u79 Z2417 79),Z3329⟩,⟨(R (R Z829 u76 76) u96 96),(R u101 Z1890 101),Z2647,Z3645⟩,⟨(R u21 Z1077 21),Z2051,Z2850,Z3823⟩⟩,⟨⟨⟨Z285,(R Z4011 u60 60),Z285,Z285⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2339,Z3178⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4125,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,(R u101 (R u65 Z1704 65) 101),(R u128 Z2467 128),Z3439⟩,⟨(R Z907 u20 20),Z1931,Z2700,Z3696⟩,⟨Z1128,(R u121 Z2106 121),(R u128 Z2887 128),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3876,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1140 21),(R (R Z2138 u44 44) u58 58),(R u57 Z2923 57)⟩,⟨⟨Z292,Z4016,Z292,Z292⟩,Z1447,Z2344,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z4130 u60 60),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,(R u36 Z1726 36),(R u128 Z2478 128),Z3491⟩,⟨Z924,(R u101 Z1937 101),(R u101 (R u85 Z2736 85) 101),Z3713⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3908,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1180,Z2169,(R u121 Z2939 121)⟩,⟨⟨Z401,Z4037,Z401,Z401⟩,(R u32 Z1513 32),Z2366,(R u128 Z3242 128)⟩,⟨⟨Z707,Z4146,Z707,Z707⟩,(R u36 Z1773 36),Z2586,Z3551⟩,⟨Z981,(R u101 Z1985 101),Z2790,Z3756⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3953,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1235,Z2220,(R u121 Z2982 121)⟩,⟨⟨Z459,Z4085,Z459,Z459⟩,(R Z1549 u96 96),Z2390,(R u128 (R Z3315 u96 96) 128)⟩,⟨⟨(R u79 Z770 79),(R Z4162 u60 60),(R u79 Z770 79),(R u79 Z770 79)⟩,(R u36 Z1831 36),(R Z2620 u59 59),Z3613⟩,⟨(R u85 Z1060 85),(R u36 Z2023 36),Z2815,Z3784⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3996,(R u12 Z152 12),(R u12 Z152 12)⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2307 101),(R u57 Z3118 57)⟩,⟨⟨Z492,Z4114,Z492,Z492⟩,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2425,Z3337⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1896 101),Z2674,Z3656⟩,⟨(R u21 Z1083 21),(R Z2060 u100 100),Z2858,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1144 21),(R (R Z2143 u44 44) u58 58),(R u57 Z2927 57)⟩,⟨⟨(R u79 Z331 79),(R Z4023 u20 20),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1481 85),Z2348,(R u128 Z3198 128)⟩,⟨⟨(R u79 Z648 79),Z4134,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1732,Z2511,Z3505⟩,⟨Z929,(R u101 Z1941 101),Z2753,Z3719⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3915 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u32 Z1196 32),(R (R (R Z2193 u11 11) u44 44) u59 59),(R u121 Z2943 121)⟩,⟨⟨Z405,Z4042,Z405,Z405⟩,Z1518,Z2371,(R u128 Z3292 128)⟩,⟨⟨Z719,Z4150,Z719,Z719⟩,Z1785,Z2591,Z3568⟩,⟨(R u92 Z1017 92),(R u101 Z1995 101),Z2796,Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3957,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 (R u27 Z1248 27) 57),Z2252,(R u121 Z3036 121)⟩,⟨⟨Z466,Z4089,Z466,Z466⟩,(R u32 Z1557 32),(R Z2406 u15 15),Z3319⟩,⟨⟨(R u79 Z774 79),(R Z4166 u60 60),(R u79 Z774 79),(R u79 Z774 79)⟩,(R (R u36 Z1840 36) u44 44),Z2639,Z3617⟩,⟨(R u85 Z1065 85),(R u36 Z2029 36),Z2829,Z3791⟩⟩,⟨⟨⟨Z179,Z4000,Z179,Z179⟩,(R u92 Z1325 92),Z2325,(R u121 Z3138 121)⟩,⟨⟨Z504,Z4118,Z504,Z504⟩,(R u37 (R u1 Z1666 1) 37),Z2435,Z3395⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1906 37),Z2680,Z3663⟩,⟨(R u85 Z1103 85),(R u57 Z2074 57),Z2872,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3884,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1158 85),Z2156,(R u121 Z2931 121)⟩,⟨⟨Z336,(R Z4027 u20 20),Z336,Z336⟩,Z1496,Z2353,Z3225⟩,⟨⟨(R u79 Z657 79),(R Z4138 u60 60),(R u79 Z657 79),(R u79 Z657 79)⟩,Z1757,Z2548,Z3522⟩,⟨Z934,(R u37 Z1960 37),Z2767,Z3735⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3942,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1214,Z2201,(R u121 Z2974 121)⟩,⟨⟨(R u65 Z437 65),Z4046,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1532,Z2375,(R u128 Z3298 128)⟩,⟨⟨Z723,Z4154,Z723,Z723⟩,Z1810,Z2600,Z3574⟩,⟨(R u92 Z1029 92),(R u101 Z2000 101),Z2802,Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3981 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1280 121),(R (R Z2274 u76 76) u100 100),(R u128 (R u92 Z3091 92) 128)⟩,⟨⟨(R u12 Z473 12),Z4095,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u27 Z1566 27),Z2413,Z3325⟩,⟨(R u79 Z807 79),(R u37 Z1875 37),Z2644,Z3635⟩,⟨(R u85 Z1073 85),Z2045,Z2839,Z3817⟩⟩,⟨⟨⟨Z247,Z4008,Z247,Z247⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2333,Z3155⟩,⟨⟨(R Z509 u76 76),Z4122,(R Z509 u76 76),(R Z509 u76 76)⟩,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3434⟩,⟨(R Z904 u20 20),(R u37 Z1910 37),Z2688,Z3670⟩,⟨(R u85 Z1109 85),(R u121 Z2096 121),(R Z2883 u64 64),Z3854⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3900 u20 20),Z35,Z35⟩,(R u85 Z1168 85),Z2165,(R u121 Z2935 121)⟩,⟨⟨Z372,(R (R Z4031 u20 20) u60 60),Z372,Z372⟩,(R u32 Z1504 32),Z2359,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z697 u16 16),Z4142,(R Z697 u16 16),(R Z697 u16 16)⟩,(R Z1762 u100 100),(R Z2563 u58 58),Z3540⟩,⟨(R u27 Z956 27),(R u37 Z1971 37),Z2773,Z3749⟩⟩,⟨⟨⟨Z87,Z3948,Z87,Z87⟩,Z1221,Z2214,(R u121 Z2978 121)⟩,⟨⟨(R u65 Z446 65),Z4081,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1544,Z2383,(R u128 Z3307 128)⟩,⟨⟨(R u79 Z755 79),Z4158,(R u79 Z755 79),(R u79 Z755 79)⟩,(R u36 Z1819 36),(R Z2615 u59 59),Z3579⟩,⟨(R u21 Z1044 21),(R u36 Z2017 36),Z2811,Z3778⟩⟩,⟨⟨⟨Z141,Z3990,Z141,Z141⟩,Z1296,(R u37 Z2287 37),(R u57 Z3106 57)⟩,⟨⟨Z478,Z4099,Z478,Z478⟩,(R (R Z1601 u91 91) u96 96),(R u79 Z2418 79),Z3331⟩,⟨Z830,(R u101 Z1891 101),Z2648,Z3651⟩,⟨(R u21 Z1078 21),Z2052,Z2851,Z3824⟩⟩,⟨⟨⟨Z286,(R Z4012 u60 60),Z286,Z286⟩,(R (R u27 (R Z1367 u11 11) 27) u59 59),Z2340,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),Z4126,(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28)⟩,Z1712,(R u128 Z2469 128),Z3447⟩,⟨Z920,(R u101 Z1932 101),(R u37 (R u21 Z2710 21) 37),Z3707⟩,⟨Z1129,(R u121 Z2109 121),(R u128 Z2893 128),Z3871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3877,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1141 21),(R (R Z2140 u44 44) u58 58),(R u57 Z2924 57)⟩,⟨⟨Z293,(R Z4017 u20 20),Z293,Z293⟩,(R u21 Z1449 21),Z2345,(R u128 Z3186 128)⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4131,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,(R u36 Z1727 36),Z2483,Z3495⟩,⟨Z925,(R u101 Z1938 101),(R u101 (R u85 Z2742 85) 101),Z3715⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3909,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1182,Z2170,(R u121 Z2940 121)⟩,⟨⟨Z402,Z4039,Z402,Z402⟩,(R u32 Z1514 32),Z2367,(R u128 Z3245 128)⟩,⟨⟨Z713,Z4147,Z713,Z713⟩,(R u36 Z1774 36),Z2588,Z3563⟩,⟨(R Z983 u91 91),(R u101 Z1986 101),Z2791,Z3757⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3954,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 (R u27 Z1239 27) 57),Z2221,(R u121 Z3026 121)⟩,⟨⟨(R u12 Z460 12),Z4086,(R u12 Z460 12),(R u12 Z460 12)⟩,(R Z1550 u96 96),Z2394,(R u128 (R Z3316 u96 96) 128)⟩,⟨⟨(R u79 Z771 79),Z4163,(R u79 Z771 79),(R u79 Z771 79)⟩,(R u36 Z1834 36),Z2626,Z3614⟩,⟨(R u85 Z1061 85),Z2025,Z2823,Z3786⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z3997,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2310 101),Z3129⟩,⟨⟨Z495,Z4115,Z495,Z495⟩,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u79 Z2426 79),Z3339⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1898 101),Z2675,Z3658⟩,⟨(R u21 Z1085 21),Z2064,Z2859,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1154,Z2148,(R u57 Z2928 57)⟩,⟨⟨Z333,(R Z4024 u20 20),Z333,Z333⟩,(R u85 Z1487 85),Z2349,(R u128 Z3199 128)⟩,⟨⟨Z650,Z4135,Z650,Z650⟩,Z1737,(R u121 Z2516 121),Z3517⟩,⟨Z930,Z1957,Z2764,Z3721⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3916,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1197 32),(R (R (R Z2194 u11 11) u44 44) u59 59),(R u121 Z2944 121)⟩,⟨⟨Z406,Z4043,Z406,Z406⟩,Z1519,Z2372,(R u128 Z3293 128)⟩,⟨⟨Z720,(R Z4151 u60 60),Z720,Z720⟩,Z1791,Z2592,Z3569⟩,⟨(R u92 Z1020 92),(R u101 Z1996 101),Z2797,Z3761⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3958 u60 60),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2255,(R u121 Z3037 121)⟩,⟨⟨(R u12 Z470 12),Z4090,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u32 (R u27 Z1558 27) 32),(R Z2408 u15 15),Z3321⟩,⟨⟨(R u79 Z775 79),Z4167,(R u79 Z775 79),(R u79 Z775 79)⟩,(R (R u36 Z1842 36) u44 44),Z2641,Z3618⟩,⟨(R u85 Z1066 85),(R u36 Z2030 36),Z2830,Z3792⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4002,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u92 Z1326 92),Z2329,(R u121 Z3143 121)⟩,⟨⟨Z505,Z4119,Z505,Z505⟩,(R u37 (R u1 Z1672 1) 37),Z2437,Z3417⟩,⟨Z883,(R u37 Z1907 37),Z2682,Z3665⟩,⟨(R u85 Z1106 85),(R u57 Z2076 57),Z2875,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1159 85),Z2158,(R u121 Z2932 121)⟩,⟨⟨(R u79 Z343 79),(R Z4028 u20 20),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1500,Z2354,Z3231⟩,⟨⟨Z671,Z4139,Z671,Z671⟩,Z1758,Z2554,Z3524⟩,⟨Z936,(R u37 Z1961 37),Z2768,Z3742⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3943 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1215,Z2203,(R u121 Z2975 121)⟩,⟨⟨(R u65 Z440 65),(R Z4047 u60 60),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1533,Z2376,(R u128 Z3301 128)⟩,⟨⟨(R u79 Z751 79),Z4155,(R u79 Z751 79),(R u79 Z751 79)⟩,Z1811,Z2601,Z3575⟩,⟨(R u92 Z1033 92),Z2009,Z2803,Z3773⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3982 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1282 u91 91),(R (R Z2275 u76 76) u100 100),(R u128 (R u92 Z3096 92) 128)⟩,⟨⟨(R u12 Z474 12),Z4096,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u27 Z1571 27),Z2414,Z3327⟩,⟨(R u79 Z812 79),(R u37 (R Z1888 u5 5) 37),Z2645,Z3639⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2046,Z2841,Z3820⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4009,(R Z268 u5 5),(R Z268 u5 5)⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2335,Z3158⟩,⟨⟨(R u79 Z551 79),Z4123,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3436⟩,⟨(R Z905 u20 20),(R u37 Z1911 37),Z2691,Z3675⟩,⟨(R u85 Z1111 85),(R u121 Z2100 121),(R Z2884 u64 64),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3901,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1169 85),Z2166,(R u121 Z2936 121)⟩,⟨⟨(R Z378 u16 16),(R Z4032 u20 20),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1507,Z2361,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z698,Z4143,Z698,Z698⟩,Z1765,(R Z2565 u58 58),Z3545⟩,⟨(R Z959 u20 20),(R u37 Z1972 37),Z2776,Z3752⟩⟩,⟨⟨⟨Z88,Z3950,Z88,Z88⟩,Z1224,Z2217,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z449 65),Z4082,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1545,Z2385,(R u128 (R Z3312 u96 96) 128)⟩,⟨⟨(R u79 Z756 79),Z4159,(R u79 Z756 79),(R u79 Z756 79)⟩,(R u36 Z1822 36),(R Z2616 u59 59),Z3589⟩,⟨(R u21 Z1050 21),Z2019,Z2812,Z3780⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3991,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1305,(R u37 Z2291 37),(R u57 Z3111 57)⟩,⟨⟨Z479,Z4100,Z479,Z479⟩,(R u32 Z1608 32),Z2420,Z3333⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1892 101),(R u36 Z2650 36),Z3652⟩,⟨(R u21 Z1079 21),Z2053,Z2852,Z3825⟩⟩,⟨⟨⟨Z287,Z4013,Z287,Z287⟩,(R u92 Z1435 92),Z2341,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),Z4127,(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44)⟩,(R u36 Z1723 36),(R u128 Z2471 128),Z3452⟩,⟨Z921,(R u101 Z1934 101),(R u37 (R u21 Z2716 21) 37),Z3708⟩,⟨(R u21 Z1130 21),Z2112,(R u128 Z2899 128),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1142 21),(R (R Z2141 u44 44) u58 58),(R u57 Z2925 57)⟩,⟨⟨(R Z296 u69 69),(R Z4020 u20 20),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1452 21),Z2346,(R u128 Z3187 128)⟩,⟨⟨(R u79 Z645 79),Z4132,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u36 Z1728 36),Z2488,Z3500⟩,⟨Z926,(R u101 Z1939 101),(R u101 (R u85 Z2745 85) 101),Z3716⟩⟩,⟨⟨⟨Z61,Z3911,Z61,Z61⟩,(R u32 Z1190 32),Z2181,(R u121 Z2941 121)⟩,⟨⟨Z403,Z4040,Z403,Z403⟩,(R u32 Z1515 32),Z2368,Z3263⟩,⟨⟨Z717,Z4148,Z717,Z717⟩,(R u36 Z1775 36),Z2589,Z3564⟩,⟨(R Z986 u91 91),(R u101 Z1987 101),Z2792,Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3955,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1242 57),Z2222,(R u121 Z3027 121)⟩,⟨⟨(R u12 Z462 12),Z4087,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1553,Z2399,Z3317⟩,⟨⟨(R u79 Z772 79),Z4164,(R u79 Z772 79),(R u79 Z772 79)⟩,(R u36 Z1837 36),Z2630,Z3615⟩,⟨(R u85 Z1062 85),Z2026,Z2824,Z3787⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z3998,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u92 Z1316 92),(R u101 Z2316 101),(R u121 Z3132 121)⟩,⟨⟨Z502,Z4116,Z502,Z502⟩,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u79 Z2427 79),Z3341⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R Z1904 u69 69) 101),Z2677,Z3660⟩,⟨(R u21 Z1086 21),(R u57 Z2067 57),Z2863,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1156 85),Z2152,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z334 79),(R Z4025 u20 20),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1490 85),Z2351,Z3209⟩,⟨⟨Z651,Z4136,Z651,Z651⟩,Z1755,Z2537,Z3519⟩,⟨Z931,Z1958,Z2765,Z3722⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3917,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1202 32),(R (R (R Z2195 u11 11) u44 44) u59 59),(R u121 Z2945 121)⟩,⟨⟨(R u1 Z411 1),Z4044,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1520,Z2373,(R u128 Z3295 128)⟩,⟨⟨Z721,Z4152,Z721,Z721⟩,Z1808,Z2593,Z3570⟩,⟨(R u92 Z1023 92),(R u101 Z1997 101),Z2798,Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3959,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1268 121),Z2261,(R u121 Z3039 121)⟩,⟨⟨(R u12 Z471 12),Z4092,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u32 (R u27 Z1560 27) 32),Z2409,Z3322⟩,⟨(R u79 Z776 79),(R (R u36 Z1843 36) u44 44),Z2642,Z3619⟩,⟨(R u85 Z1068 85),Z2031,Z2837,Z3810⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4004,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R u92 Z1328 92),Z2330,(R u121 Z3144 121)⟩,⟨⟨(R Z506 u76 76),Z4120,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2456 u44 44) u64 64),Z3432⟩,⟨Z901,(R u37 Z1908 37),Z2684,Z3666⟩,⟨(R u85 Z1107 85),(R u57 Z2080 57),(R Z2880 u64 64),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1166 85),Z2161,(R u121 Z2933 121)⟩,⟨⟨(R Z349 u69 69),(R Z4029 u20 20),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u32 Z1501 32),Z2355,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z689,Z4140,Z689,Z689⟩,(R Z1760 u100 100),Z2560,Z3525⟩,⟨(R u27 Z953 27),(R u37 Z1969 37),Z2770,Z3746⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3944,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1218,Z2204,(R u121 Z2976 121)⟩,⟨⟨(R u65 Z441 65),Z4048,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1536,Z2379,(R u128 Z3302 128)⟩,⟨⟨(R u79 Z752 79),(R Z4156 u60 60),(R u79 Z752 79),(R u79 Z752 79)⟩,(R Z1813 u100 100),Z2604,Z3577⟩,⟨(R u92 Z1035 92),Z2011,Z2804,Z3775⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3983,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1288,Z2276,(R u128 (R u92 Z3097 92) 128)⟩,⟨⟨(R u12 Z475 12),(R Z4097 u60 60),(R u12 Z475 12),(R u12 Z475 12)⟩,(R u79 Z1595 79),(R u79 Z2415 79),Z3328⟩,⟨Z818,(R u101 Z1889 101),Z2646,Z3641⟩,⟨Z1076,Z2047,Z2849,Z3821⟩⟩,⟨⟨⟨Z284,Z4010,Z284,Z284⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2336,Z3166⟩,⟨⟨(R u79 Z556 79),Z4124,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u101 (R u65 Z1703 65) 101),(R u128 Z2464 128),Z3437⟩,⟨(R Z906 u20 20),(R u37 Z1913 37),(R Z2694 u100 100),Z3680⟩,⟨(R u85 Z1112 85),(R u121 Z2102 121),(R Z2885 u64 64),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3905,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1170 85),Z2167,(R u121 Z2937 121)⟩,⟨⟨Z389,(R Z4033 u20 20),Z389,Z389⟩,(R u32 Z1511 32),Z2362,(R u128 Z3239 128)⟩,⟨⟨Z702,Z4144,Z702,Z702⟩,(R u36 Z1770 36),(R Z2567 u58 58),Z3546⟩,⟨Z969,(R u37 Z1974 37),Z2777,Z3754⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3951,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1227,Z2218,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z450 65),Z4083,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1546,Z2387,(R u128 (R Z3313 u96 96) 128)⟩,⟨⟨(R u79 Z761 79),Z4160,(R u79 Z761 79),(R u79 Z761 79)⟩,(R u36 Z1825 36),(R Z2618 u59 59),Z3602⟩,⟨(R u21 Z1052 21),Z2020,Z2813,Z3782⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3992,(R u36 Z148 36),(R u36 Z148 36)⟩,(R (R Z1310 u28 28) u58 58),Z2299,(R u57 Z3112 57)⟩,⟨⟨Z484,Z4101,Z484,Z484⟩,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u79 Z2421 79),Z3334⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1894 101),(R u36 Z2653 36),Z3653⟩,⟨(R u21 Z1080 21),Z2057,Z2855,Z3826⟩⟩,⟨⟨⟨Z288,Z4014,Z288,Z288⟩,(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96),Z2342,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),Z4128,(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44)⟩,(R u36 Z1724 36),(R u128 Z2475 128),Z3458⟩,⟨Z922,(R u101 Z1935 101),(R u37 (R u21 Z2719 21) 37),Z3710⟩,⟨(R u21 Z1131 21),Z2117,(R u128 Z2905 128),Z3874⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
