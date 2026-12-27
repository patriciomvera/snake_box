import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2613628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100067638165556) (lf 57349) (lf 57349)) (lf 1433763) (lf 8560262142083443769480) (lf 16712016073)) (node (node (lf 13490004101) (lf 126458065109076) (lf 13490004101) (lf 13490004101)) (lf 1466419) (lf 14027448465) (lf 16712122584)) (node (lf 14496727176) (lf 11658630518499585720364) (lf 136904298930389) (lf 3195173)) (node (lf 12148121765) (lf 1613893) (lf 17114587343) (lf 3219847))) (node (node (node (lf 1335443) (lf 109963377180726) (lf 1335443) (lf 1335443)) (lf 11879686285) (lf 1925327) (lf 13503516619794991923246)) (node (node (lf 927837190414786694) (lf 15435915366) (lf 927837190414786694) (lf 927837190414786694)) (lf 270245118056103956) (lf 14698586323) (lf 2048188)) (node (lf 414364153214615572) (lf 69823216672815) (lf 14967087323) (lf 3178801)) (node (lf 96218610196615) (lf 1630279) (lf 1013431976714764448) (lf 126453501706256))) (node (node (node (lf 11074117765) (lf 12885778496) (lf 11074117765) (lf 11074117765)) (lf 11745419407) (lf 990906280989720716) (lf 15570960560)) (node (lf 3422740499) (lf 34088551858198) (lf 121510330671253) (lf 1148555359906676926)) (node (lf 53330676293649) (lf 12819292335) (lf 123709890978005) (lf 3227975)) (node (lf 57727112241189) (lf 118210990497927) (lf 61029808365607) (lf 13422362659))) (node (node (node (lf 13356032135) (lf 1597547) (lf 13356032135) (lf 13356032135)) (lf 106114751783081) (lf 16040845519) (lf 1859763)) (node (lf 12147925139) (lf 12819341499) (lf 999917878962176198) (lf 3326217)) (node (lf 1351843) (lf 106115691323553) (lf 12913288357932669026382) (lf 3318163)) (node (lf 1044931881915957412) (lf 360328107062231048) (lf 1908841) (lf 17046683683)))) (node (node (node (node (lf 155655) (lf 109963242962996) (lf 155655) (lf 155655)) (lf 1925307) (lf 745549) (lf 16712016041)) (node (node (lf 7379454313395251101828) (lf 139652204838996) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3959873587) (lf 123709085556881) (lf 8523833435)) (node (lf 1270064576834265106) (lf 106115557138605) (lf 15101272265) (lf 3162407)) (node (lf 1368103) (lf 11953832472922519257092) (lf 53332690051105) (lf 9663963152))) (node (node (node (lf 872488965) (lf 126456051843126) (lf 872488965) (lf 872488965)) (lf 846773498580074636) (lf 1679437) (lf 16040911023)) (node (node (lf 2951623176328392572936) (lf 16643981419) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 103915996881045) (lf 14698569875) (lf 2089087)) (node (lf 14966595739) (lf 106115691405495) (lf 14967070875) (lf 3309875)) (node (lf 127004935774343) (lf 56630687899719) (lf 1859683) (lf 11274616867))) (node (node (node (lf 13221798021) (lf 13422362691) (lf 13221798021) (lf 13221798021)) (lf 16040452239) (lf 7449747535) (lf 811091)) (node (lf 14161191059) (lf 1107989974220161190) (lf 990909030104334484) (lf 3187075)) (node (lf 1843361) (lf 9371810785588751548590) (lf 15101305045) (lf 3162443)) (node (lf 216195324652584968) (lf 127008023044231) (lf 495453140528414758) (lf 14362001443))) (node (node (node (lf 40134925950983) (lf 17046683715) (lf 40134925950983) (lf 40134925950983)) (lf 12953460911) (lf 44535523123217) (lf 16712130791)) (node (lf 14295408773) (lf 16845889723) (lf 1108007568553951430) (lf 3178773)) (node (lf 1351717) (lf 869299194305052832) (lf 123710025162959) (lf 3309923)) (node (lf 1044931881915941000) (lf 114912455614661) (lf 66527500509225) (lf 105564391079976)))) (node (node (node (node (lf 9518817198302440767492) (lf 126455917625396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094042157) (lf 745539) (lf 876643)) (node (node (lf 112161729912964) (lf 15772336214) (lf 112161729912964) (lf 112161729912964)) (lf 12550840499) (lf 8265082710607389065360) (lf 2089211)) (node (lf 2214813717) (lf 864795044787683500) (lf 1794139) (lf 3309863)) (node (lf 56628540153895) (lf 112713432342661) (lf 53332622934048) (lf 100065222246416))) (node (node (node (lf 4630618117) (lf 139650191573046) (lf 4630618117) (lf 4630618117)) (lf 7449485359) (lf 7315497029) (lf 140203773452495)) (node (node (lf 6493974569610265067656) (lf 139654620758136) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 846776247694688404) (lf 50583239802948) (lf 69826438225983)) (node (lf 122058542678170) (lf 12953575607) (lf 1810525) (lf 3326271)) (node (lf 6715398561535624495238) (lf 56630687883271) (lf 15571108036) (lf 12214255651))) (node (node (node (lf 4764803079) (lf 14362001475) (lf 4764803079) (lf 4764803079)) (lf 26941189333009) (lf 7449862223) (lf 2056439)) (node (lf 3556941843) (lf 1107989974220161190) (lf 51682885648454) (lf 3252619)) (node (lf 12953329809) (lf 35738221944865) (lf 1826911) (lf 3293515)) (node (lf 468400752277356552) (lf 8486466157489704943750) (lf 128108608413863) (lf 15435874339))) (node (node (node (lf 9740205138888510980100) (lf 123158724870216) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 106114751766673) (lf 53331750395921) (lf 17114783959)) (node (lf 47832446984199) (lf 1548349) (lf 14564384981) (lf 3277079)) (node (lf 10773096719422698307588) (lf 565315) (lf 15101321423) (lf 3260783)) (node (lf 385059) (lf 119310502125705) (lf 15638257833) (lf 116559507521576)))) (node (node (node (node (lf 1597573) (lf 139650057355316) (lf 1597573) (lf 1597573)) (lf 4094009357) (lf 1679555) (lf 2056427)) (node (node (lf 13892722831) (lf 15033262176) (lf 13892722831) (lf 13892722831)) (lf 1482805) (lf 5704933395) (lf 17114816699)) (node (lf 6241296397) (lf 35738356211759) (lf 6376087635) (lf 3244331)) (node (lf 88858040197222780681601030) (lf 14295867589) (lf 123710025212113) (lf 109960827043856))) (node (node (node (lf 10000343173) (lf 116561118134336) (lf 10000343173) (lf 10000343173)) (lf 11879702695) (lf 14027432077) (lf 15973810352)) (node (lf 7674638256168252833928) (lf 34638307680279) (lf 50583239688212) (lf 69826371108926)) (node (lf 1318945) (lf 17114341567) (lf 53332555767885) (lf 3293509)) (node (lf 8486322024707295297670) (lf 118211393167559) (lf 15570862244) (lf 548899))) (node (node (node (lf 11208302727) (lf 15435874371) (lf 11208302727) (lf 11208302727)) (lf 35737416605713) (lf 14027448463) (lf 2056419)) (node (lf 5704425477) (lf 4228341811) (lf 122610110881991) (lf 3326211)) (node (lf 303139) (lf 35738289045536) (lf 69825498701911) (lf 3293521)) (node (lf 128104984289447) (lf 57729796874311) (lf 8781695141208057757862) (lf 1335403))) (node (node (node (lf 11342520455) (lf 136352864600136) (lf 11342520455) (lf 11342520455)) (lf 12953460905) (lf 123709085573321) (lf 16577650871)) (node (lf 14563844233) (lf 35738221977645) (lf 136903762043081) (lf 3277083)) (node (lf 11611218085) (lf 1614019) (lf 17114587355) (lf 3252619)) (node (lf 10994736881380318609442) (lf 119310502109321) (lf 128108608430249) (lf 11275165736))))) (node (node (node (node (node (lf 155653) (lf 105565196386356) (lf 155653) (lf 155653)) (lf 1532079) (lf 8560262142083443753096) (lf 16712016041)) (node (node (lf 11342585993) (lf 14227955796) (lf 11342585993) (lf 11342585993)) (lf 3691421747) (lf 123709085556937) (lf 136905708339416)) (node (lf 14496825480) (lf 106115557187765) (lf 15101272277) (lf 3227941)) (node (lf 11611185285) (lf 46734412161093) (lf 9371954918371161194702) (lf 3277179))) (node (node (node (lf 1597587) (lf 116560447045686) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 1794243) (lf 13503584176538449985582)) (node (node (lf 1187857) (lf 15772467302) (lf 1187857) (lf 1187857)) (lf 32988905898004) (lf 14295916691) (lf 16779018428)) (node (lf 414364153214615564) (lf 11732417495893935570990) (lf 16846135515) (lf 3211569)) (node (lf 127005338443943) (lf 47834058006599) (lf 1013431976714698912) (lf 15771762704))) (node (node (node (lf 13221601413) (lf 15772155968) (lf 13221601413) (lf 13221601413)) (lf 16040452263) (lf 1695823) (lf 1007715)) (node (lf 5570224147) (lf 30239925518358) (lf 990910679573217476) (lf 1148553160883421374)) (node (lf 1297089473536073744) (lf 140200551833775) (lf 15101305051) (lf 3260743)) (node (lf 26940786663433) (lf 127007083520135) (lf 56631493189671) (lf 13423108168))) (node (node (node (lf 891803995215036551) (lf 1925315) (lf 891803995215036551) (lf 891803995215036551)) (lf 97318524493969) (lf 16040714383) (lf 1728691)) (node (lf 14295408787) (lf 12685107355) (lf 1108007568621101266) (lf 3293453)) (node (lf 1368227) (lf 869299194305052832) (lf 12913288357382577635406) (lf 3162467)) (node (lf 8560081976655523119240) (lf 468414498119122952) (lf 66527500755017) (lf 17046986878)))) (node (node (node (node (lf 286727) (lf 116560312827956) (lf 286727) (lf 286727)) (lf 1053944579064430754) (lf 876621) (lf 15638012073)) (node (node (lf 1155085) (lf 123159664394326) (lf 1155085) (lf 1155085)) (lf 3691405331) (lf 15101206729) (lf 8523833403)) (node (lf 12550627475) (lf 12953559221) (lf 16711950553) (lf 3211559)) (node (lf 30239724216359) (lf 11953868503918561476612) (lf 53332689952801) (lf 10939924496))) (node (node (node (lf 1409359877) (lf 12214689846) (lf 1409359877) (lf 1409359877)) (lf 1433647) (lf 5436448837) (lf 17114718415)) (node (node (lf 2951695233922430500872) (lf 16644923512) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 103366241173668) (lf 8043744303020015894674) (lf 69827243663455)) (node (lf 14966841505) (lf 12953575611) (lf 14698569883) (lf 3277117)) (node (lf 100617059360903) (lf 47833655336967) (lf 13060772241828601151522) (lf 11275624488))) (node (node (node (lf 1105927) (lf 13423370312) (lf 1105927) (lf 1105927)) (lf 8781505959783715618958) (lf 6375989319) (lf 811059)) (node (lf 14161240211) (lf 135252682399922) (lf 990910679573102740) (lf 3195139)) (node (lf 12953329809) (lf 1581121) (lf 15101305037) (lf 3195211)) (node (lf 468400752277372964) (lf 8486466157489772093634) (lf 468430992672604198) (lf 14362632278))) (node (node (node (lf 40134925950981) (lf 17047249022) (lf 40134925950981) (lf 40134925950981)) (lf 11879702673) (lf 53331750412305) (lf 16712130775)) (node (lf 14295670933) (lf 12550824091) (lf 123709622509781) (lf 3277077)) (node (lf 29140078370853) (lf 106115624206496) (lf 140202833862871) (lf 3342691)) (node (lf 385069) (lf 119310502125765) (lf 1908967) (lf 11274838056)))) (node (node (node (node (lf 1106053) (lf 12080472116) (lf 1106053) (lf 1106053)) (lf 3288702989) (lf 876635) (lf 1007723)) (node (node (lf 1216014783430647814) (lf 136353804124246) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12148170899) (lf 1728595) (lf 2056411)) (node (lf 4093911061) (lf 1564735) (lf 6376104027) (lf 3326247)) (node (lf 56627600613383) (lf 14295834821) (lf 53332622835744) (lf 105562780467216))) (node (node (node (lf 2483200005) (lf 12885450816) (lf 2483200005) (lf 2483200005)) (lf 4228243495) (lf 5167947789) (lf 140203773452463)) (node (lf 7674566190327676371080) (lf 103366241058964) (lf 50583239802900) (lf 69827176546398)) (node (lf 999903581619568782) (lf 140200686117047) (lf 53332555817045) (lf 3350935)) (node (lf 8486322024707362447522) (lf 98530627489893313900199942) (lf 15571108004) (lf 12215148598))) (node (node (node (lf 2617434119) (lf 14362894422) (lf 2617434119) (lf 2617434119)) (lf 35737416622097) (lf 14027448519) (lf 2023651)) (node (lf 5704425491) (lf 4228358203) (lf 51682885648406) (lf 3260675)) (node (lf 15100813457) (lf 292768064666468384) (lf 53332690034775) (lf 3342667)) (node (lf 97318121824421) (lf 1646665) (lf 131407143297191) (lf 15436374118))) (node (node (node (lf 9731907719) (lf 126457259802696) (lf 9731907719) (lf 9731907719)) (lf 12953460909) (lf 53331750363153) (lf 17114783927)) (node (lf 1252030384766599174) (lf 35738222026805) (lf 123709622509769) (lf 3293463)) (node (lf 10773132750418740527108) (lf 581699) (lf 17114603743) (lf 3285391)) (node (lf 483375) (lf 128106595147913) (lf 15638257865) (lf 117659019165736)))) (node (node (node (node (lf 1204359) (lf 105565330604086) (lf 1204359) (lf 1204359)) (lf 3984766962290204639244) (lf 1925325) (lf 1957999)) (node (node (lf 11745222791) (lf 15772418144) (lf 11745222791) (lf 11745222791)) (lf 32988906012708) (lf 6107619411) (lf 16846119099)) (node (lf 6241624085) (lf 69823350956087) (lf 8255168603) (lf 3260715)) (node (lf 88859811084653856798556166) (lf 13758931077) (lf 123710025179345) (lf 116557896908816))) (node (node (node (lf 11074084997) (lf 117660629778496) (lf 11074084997) (lf 11074084997)) (lf 12819243183) (lf 14832738501) (lf 130857454665904)) (node (lf 1204243) (lf 30239992635415) (lf 121510599237829) (lf 1148555360443678942)) (node (lf 4362346513) (lf 12819325111) (lf 6510321749) (lf 3342661)) (node (lf 1384489) (lf 127007486189767) (lf 1892455) (lf 1597475))) (node (node (node (lf 13355786375) (lf 15436636262) (lf 13355786375) (lf 13355786375)) (lf 35737416572945) (lf 14966972615) (lf 2056403)) (node (lf 5704687637) (lf 4228341787) (lf 122609976631495) (lf 3350935)) (node (lf 319523) (lf 35738154827808) (lf 69825498701903) (lf 3211615)) (node (lf 128104984289445) (lf 44535120453641) (lf 9076843046387410583718) (lf 1925283))) (node (node (node (lf 13490004103) (lf 139651399532616) (lf 13490004103) (lf 13490004103)) (lf 11879653521) (lf 14027448521) (lf 2039929)) (node (lf 10738630792) (lf 4362575925) (lf 14564384969) (lf 3211553)) (node (lf 12148088997) (lf 1630403) (lf 140202699579599) (lf 3162491)) (node (lf 1433773) (lf 8560262142083443769540) (lf 2040041) (lf 15771959336))))) (node (node (node (node (node (lf 286725) (lf 12080144436) (lf 286725) (lf 286725)) (lf 1925295) (lf 647245) (lf 15638012073)) (node (node (lf 13490069641) (lf 15772319828) (lf 13490069641) (lf 13490069641)) (lf 3959857203) (lf 14027432137) (lf 16712007896)) (node (lf 118757994430600) (lf 12953559227) (lf 14564368585) (lf 3309861)) (node (lf 12148056197) (lf 42336097181701) (lf 1843297) (lf 3309947))) (node (node (node (lf 873787397950718084) (lf 117659958689846) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185293) (lf 1925339) (lf 17114718439)) (node (node (lf 26940249612297) (lf 136354877866086) (lf 26940249612297) (lf 26940249612297)) (lf 103915996995749) (lf 14698602707) (lf 16779018428)) (node (lf 414364153214566412) (lf 11732696719620923932718) (lf 14832853147) (lf 3309873)) (node (lf 100616656707719) (lf 56630151028807) (lf 1013431976446263456) (lf 136349106503696))) (node (node (node (lf 11074183301) (lf 136352327729216) (lf 11074183301) (lf 11074183301)) (lf 12819226767) (lf 5436465223) (lf 1007699)) (node (lf 10403094675) (lf 34088551759894) (lf 990910679573217428) (lf 9408965512754617893054)) (node (lf 1319057) (lf 17114325175) (lf 14832853205) (lf 3293511)) (node (lf 26940786647049) (lf 127008023109831) (lf 61029808136231) (lf 14227767331))) (node (node (node (lf 1122313) (lf 16643981379) (lf 1122313) (lf 1122313)) (lf 11879702697) (lf 1712209) (lf 1126035161941164210)) (node (lf 117110136283283) (lf 16845873339) (lf 1108004270019068102) (lf 3211535)) (node (lf 1466531) (lf 106115624304816) (lf 123710025195735) (lf 3195235)) (node (lf 1044928033423917192) (lf 468418346611163144) (lf 66527500754985) (lf 98967321215016)))) (node (node (node (node (lf 548871) (lf 117659824472116) (lf 548871) (lf 548871)) (lf 1417261) (lf 647235) (lf 1925227)) (node (node (lf 3020038157) (lf 126458199326806) (lf 3020038157) (lf 3020038157)) (lf 92484965266054652776169490) (lf 14027399313) (lf 8255135803)) (node (lf 14698111123) (lf 12953559213) (lf 16711885001) (lf 3227943)) (node (lf 56628003282983) (lf 117111747322053) (lf 53332622934096) (lf 92368640737296))) (node (node (node (lf 2483101701) (lf 15772074038) (lf 2483101701) (lf 2483101701)) (lf 3288719399) (lf 6241787981) (lf 17114718383)) (node (node (lf 2951695242168969052172) (lf 17046683755) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 103366241173652) (lf 1744981) (lf 69827243663423)) (node (lf 104464343318670) (lf 140200686117051) (lf 16846119067) (lf 3162431)) (node (lf 127005875364007) (lf 56629748359175) (lf 1892579) (lf 12080021539))) (node (node (node (lf 1543577607) (lf 14227767363) (lf 1543577607) (lf 1543577607)) (lf 1450033) (lf 7449731143) (lf 679987)) (node (lf 945853788618653843) (lf 135252212596902) (lf 1761367) (lf 3219847)) (node (lf 15100813457) (lf 35738356260897) (lf 14832804045) (lf 3244363)) (node (lf 468396903785332744) (lf 7896134315035445444742) (lf 495453140528185382) (lf 15033172003))) (node (node (node (lf 40134926016521) (lf 116561655005256) (lf 40134926016521) (lf 40134926016521)) (lf 106114751766697) (lf 53331750395977) (lf 16712130743)) (node (lf 954862087049461892) (lf 16845856923) (lf 119311441764553) (lf 3211543)) (node (lf 29139809902597) (lf 106115489988768) (lf 15101321431) (lf 3211631)) (node (lf 483373) (lf 128106595147973) (lf 16712016103) (lf 13087604776)))) (node (node (node (node (lf 1204357) (lf 15772057652) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 12175328519692063703106) (lf 1958123)) (node (node (lf 9731956871) (lf 139652339056726) (lf 9731956871) (lf 9731956871)) (lf 12550856883) (lf 5839167571) (lf 2056379)) (node (lf 6241394709) (lf 35738356244535) (lf 6241869907) (lf 3162411)) (node (lf 56628540203047) (lf 117111478853765) (lf 53332488618016) (lf 9664225296))) (node (node (node (lf 4630683653) (lf 13087801408) (lf 4630683653) (lf 4630683653)) (lf 7449468967) (lf 14027432133) (lf 9372022478413690945710)) (node (lf 7674638256168252850316) (lf 1499191) (lf 46734747664404) (lf 69827176546366)) (node (lf 122058542678158) (lf 12953575599) (lf 6510321755) (lf 3178821)) (node (lf 8486285992611741450374) (lf 98531217785703672605851654) (lf 127558517031076) (lf 12885426211))) (node (node (node (lf 4764917767) (lf 15033172035) (lf 4764917767) (lf 4764917767)) (lf 35737416605737) (lf 14966989007) (lf 2023635)) (node (lf 46732801122323) (lf 4094124083) (lf 47834259308566) (lf 3293443)) (node (lf 15101075617) (lf 35738289143856) (lf 69825498701915) (lf 3178833)) (node (lf 128104447402149) (lf 44535120453701) (lf 9076870068535266394310) (lf 876579))) (node (node (node (lf 92918464454791) (lf 13422649416) (lf 92918464454791) (lf 92918464454791)) (lf 11879686289) (lf 12396576851988690042896) (lf 16577781975)) (node (lf 1252047976952643590) (lf 4362575931) (lf 136904298930391) (lf 3326231)) (node (lf 99517413531813) (lf 680003) (lf 140202699612375) (lf 3309935)) (node (lf 876591) (lf 119311039013061) (lf 15638257833) (lf 123156577386536)))) (node (node (node (node (lf 1335431) (lf 12214362166) (lf 1335431) (lf 1335431)) (lf 11879686309) (lf 1695939) (lf 69826438291535)) (node (node (lf 13892706439) (lf 136354475212896) (lf 13892706439) (lf 13892706439)) (lf 32988906012692) (lf 5839151123) (lf 16846135485)) (node (lf 270233571573268492) (lf 69823350956079) (lf 8255135771) (lf 3309867)) (node (lf 88859811120685952352403462) (lf 14295801989) (lf 1013431976714764496) (lf 117657408552976))) (node (node (node (lf 13221568645) (lf 123158187999296) (lf 13221568645) (lf 13221568645)) (lf 16040468655) (lf 13758931085) (lf 15973613744)) (node (lf 1543675923) (lf 34638307581975) (lf 121510599237781) (lf 1148555360443678910)) (node (lf 6509830161) (lf 140200551866551) (lf 6510321741) (lf 3162439)) (node (lf 26940786663461) (lf 113812943986823) (lf 61029942616135) (lf 1335363))) (node (node (node (lf 11208351879) (lf 876611) (lf 11208351879) (lf 11208351879)) (lf 11215841098488869093392) (lf 16040714439) (lf 2056371)) (node (lf 46732801122309) (lf 8254906427) (lf 135804653068487) (lf 3178761)) (node (lf 417827) (lf 106115691421873) (lf 69825364451415) (lf 3277151)) (node (lf 128104984289417) (lf 44535120437257) (lf 9076870068535266164902) (lf 16643981347))) (node (node (node (lf 9731907717) (lf 117661971955796) (lf 9731907717) (lf 9731907717)) (lf 12953460881) (lf 15101206735) (lf 136905708339416)) (node (lf 118757994430600) (lf 4362575917) (lf 16711885015) (lf 3244321)) (node (lf 11342749829) (lf 1728707) (lf 14967038159) (lf 3187075)) (node (lf 1532077) (lf 7969930299079227113608) (lf 1908937) (lf 136350717116456))))) (node (node (node (node (node (lf 548869) (lf 13087703092) (lf 548869) (lf 548869)) (lf 1532067) (lf 630851) (lf 16712016073)) (node (node (lf 13490266249) (lf 136353669906516) (lf 13490266249) (lf 13490266249)) (lf 3557187603) (lf 15101206733) (lf 2056315)) (node (lf 1269787) (lf 12685107381) (lf 16711885013) (lf 3326245)) (node (lf 6641602578041397330052) (lf 46734143692805) (lf 53332690051153) (lf 3342715))) (node (node (node (lf 1089541) (lf 123157516910646) (lf 1089541) (lf 1089541)) (lf 12684992653) (lf 1053962173398220994) (lf 16040911055)) (node (node (lf 44533509398537) (lf 139653412798566) (lf 44533509398537) (lf 44533509398537)) (lf 99517816152213) (lf 14430134419) (lf 1802428)) (node (lf 12819112091) (lf 11732696719070832541742) (lf 16846151899) (lf 3227955)) (node (lf 127005875314855) (lf 43435608825863) (lf 1013430876934635680) (lf 139647641436176))) (node (node (node (lf 13221666949) (lf 139650862661696) (lf 13221666949) (lf 13221666949)) (lf 16040583343) (lf 6376005711) (lf 1007667)) (node (lf 12013707411) (lf 104465887019174) (lf 972894631594852500) (lf 3162371)) (node (lf 1581217) (lf 17114325167) (lf 123709890928845) (lf 3342663)) (node (lf 57727649128485) (lf 118211393151111) (lf 495453140528414790) (lf 14228414548))) (node (node (node (lf 40133315338247) (lf 16644595832) (lf 40133315338247) (lf 40133315338247)) (lf 106114751783057) (lf 53331750412361) (lf 17114800375)) (node (lf 12147925125) (lf 12819325083) (lf 1108007568621101254) (lf 3244303)) (node (lf 1859747) (lf 106115624304800) (lf 15101321435) (lf 3228003)) (node (lf 1044931881915957384) (lf 468418346611146760) (lf 57731273269289) (lf 100066832859176)))) (node (node (node (node (lf 548883) (lf 123157382692916) (lf 548883) (lf 548883)) (lf 3288703013) (lf 745551) (lf 909419)) (node (node (lf 9887797121270329483268) (lf 14362173526) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12282405043) (lf 15101206673) (lf 13946306040904549089338)) (node (lf 119859250946194) (lf 12685058221) (lf 9150593986187843240136) (lf 3260711)) (node (lf 30239321546759) (lf 13758963909) (lf 436900847076114464) (lf 98965710602256))) (node (node (node (lf 4630585349) (lf 136351656640566) (lf 4630585349) (lf 4630585349)) (lf 4228259887) (lf 6241755205) (lf 16040714415)) (node (node (lf 114910844559497) (lf 17047576702) (lf 114910844559497) (lf 114910844559497)) (lf 99517749035156) (lf 51132995510293) (lf 69827243532351)) (node (lf 122056529363086) (lf 106115691372719) (lf 9224371956933029675162) (lf 3211583)) (node (lf 127005875298439) (lf 56630687948871) (lf 15637979301) (lf 12080930868))) (node (node (node (lf 2617319431) (lf 14228676692) (lf 2617319431) (lf 2617319431)) (lf 35737416622121) (lf 5302181903) (lf 67076786634802)) (node (lf 1220629) (lf 135252682399910) (lf 52232641372183) (lf 3227907)) (node (lf 15101075617) (lf 35738356162593) (lf 1008927827197329612) (lf 3260747)) (node (lf 468400752277372936) (lf 8486430125394151096454) (lf 495452590436827174) (lf 15033720928))) (node (node (node (lf 9740061023700435124228) (lf 117661166649416) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879686313) (lf 44535388905489) (lf 17114783975)) (node (lf 47832446984211) (lf 9224227824150620029082) (lf 136903762043093) (lf 3227927)) (node (lf 29140078338053) (lf 1597507) (lf 140202833862863) (lf 3244399)) (node (lf 876589) (lf 110514274869385) (lf 15638257865) (lf 109962437656616)))) (node (node (node (node (lf 1335429) (lf 136351522422836) (lf 1335429) (lf 1335429)) (lf 3020201997) (lf 1695949) (lf 1925347)) (node (node (lf 11745239183) (lf 126458870415456) (lf 11745239183) (lf 11745239183)) (lf 12282388627) (lf 6107603027) (lf 17114816731)) (node (lf 6241624097) (lf 69823350956091) (lf 8255152219) (lf 3195179)) (node (lf 56628540137479) (lf 13490495621) (lf 123710025212121) (lf 13087408144))) (node (node (node (lf 4630814725) (lf 109964048269376) (lf 4630814725) (lf 4630814725)) (lf 7449600047) (lf 14832771277) (lf 15973810384)) (node (lf 7674638256168252850312) (lf 34638307680295) (lf 414377900465750036) (lf 69827176415294)) (node (lf 122058542629006) (lf 140200686117039) (lf 6241869909) (lf 3227973)) (node (lf 8486322021408760414342) (lf 98531217821735768159698950) (lf 15168209060) (lf 12886237248))) (node (node (node (lf 4765048839) (lf 15033983072) (lf 4765048839) (lf 4765048839)) (lf 26941055115281) (lf 16040730831) (lf 2023603)) (node (lf 3556941829) (lf 8254890043) (lf 51682885550102) (lf 3318163)) (node (lf 1335331) (lf 35738289143840) (lf 53332690001999) (lf 3211601)) (node (lf 97318121824393) (lf 40136939708425) (lf 9076870068535266394278) (lf 1925155))) (node (node (node (lf 110510650499207) (lf 15772221512) (lf 110510650499207) (lf 110510650499207)) (lf 106114751733905) (lf 12396644407632502292496) (lf 16577781943)) (node (lf 14563942549) (lf 4094124085) (lf 15101272279) (lf 3244315)) (node (lf 95119098552453) (lf 811075) (lf 14967070935) (lf 3342703)) (node (lf 876603) (lf 114912455598217) (lf 136904835915945) (lf 126455112319016)))) (node (node (node (node (lf 1597575) (lf 13087719478) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 1794255) (lf 69826438291503)) (node (node (lf 13892968591) (lf 139653010145376) (lf 13892968591) (lf 13892968591)) (lf 29140413874196) (lf 14430150867) (lf 2048220)) (node (lf 414348759649124364) (lf 69823216705591) (lf 4501428942933745877018) (lf 3326251)) (node (lf 100617059377319) (lf 7822338331541218279556) (lf 8302034753247350751392) (lf 123154966773776))) (node (node (node (lf 10000375941) (lf 126456722931776) (lf 10000375941) (lf 10000375941)) (lf 12819226791) (lf 14832738445) (lf 130857454665904)) (node (lf 3422724115) (lf 34088551858214) (lf 119311307415701) (lf 1148555360443547838)) (node (lf 6510092321) (lf 17114325179) (lf 6241820749) (lf 3211591)) (node (lf 22542605918217) (lf 127008023060679) (lf 61029808365639) (lf 1597603))) (node (node (node (lf 13355835527) (lf 1925187) (lf 13355835527) (lf 13355835527)) (lf 11215908654132681342992) (lf 13893165199) (lf 1859795)) (node (lf 10182981059645083369476) (lf 8254873627) (lf 9076798002144061571270) (lf 3293449)) (node (lf 811043) (lf 106115691421857) (lf 69825364418639) (lf 3293535)) (node (lf 792726454291169416) (lf 468418346611163204) (lf 9076870067985174806694) (lf 16644333688))) (node (node (node (lf 11342520453) (lf 123159530176596) (lf 11342520453) (lf 11342520453)) (lf 7084346957107568115856) (lf 123709085573265) (lf 16712122600)) (node (lf 14496825492) (lf 4094074925) (lf 123709622493385) (lf 3178789)) (node (lf 99517413499013) (lf 1859779) (lf 17114587351) (lf 3195259)) (node (lf 1925293) (lf 8560262138234951729288) (lf 1908905) (lf 139649252048936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1342347c6130d1d 0x195c16748b38752 0xa3c16542c7858e 0x22d624a84d2859f) (w 0xcb619683370415 0x137a45bc6450d6d 0xb0a45cc6710af6 0x135a45dc5cb0c96)) (q (w 0x62c15f48bd8752 0x1c640b881f90642 0x1b3c36486d10dfe 0x175a45fc0110d8e) (w 0x1aea460c6570cc2 0x1a7a461c6550cb6 0x191c16048c58d26 0x232632684d2918f))) (q (q (w 0x1a7a465c2830581 0x125425948cd8d22 0x234633884e2919f 0x1386270865509cd) (w 0x234e2b484e78772 0x235614b8295021d 0x1a7a387c7730e1d 0x52408148d78ca2)) (q (w 0xcac19a820a91b3 0x236e0a381028657 0x21b246ec17b03c9 0x221a46fc5070a1a) (w 0x238646f88790a0a 0x238e286850b10e1 0x238c44e850910f1 0x239e34886a291cb)))) (q (q (q (w 0x1342474c0eb0989 0x233442348eb892a 0x23be46687fe91db 0x1b94478c7810e95) (w 0x1c0008093082a 0x23d618588e691e7 0x21fa47bc3470415 0x21b247cc8710a0a)) (q (w 0x23e647c85090a06 0x23ee43884fb1115 0x23ec27b850910dd 0x23f646d883c91f7) (w 0xb2a47fc1030292 0x20da480c673068a 0x20e2481c7e90c0a 0x176a482c8370a0a))) (q (q (w 0x241e1df8675034e 0xb7e28e82df0211 0x139228ec6790595 0x15b42714909877e) (w 0xe361c684c29217 0x243641b85091079 0x243e43d8509113d 0x1382488c6910d41)) (q (w 0x141441149138782 0xc6c35b49159042 0x246637680f2922f 0xab248dc6070d09) (w 0x1bb407a491d8cae 0x2486136820a923f 0x248e404850d102d 0xa7a492c48b0b4d))))) (q (q (q (q (w 0x3ac40449278506 0x15fc270492990da 0x24b633686829257 0x24be40b80eb110d) (w 0x1a8236bc6d70de5 0x3ac44446f38cba 0x1d843a849319032 0x24ce0fc84150e3a)) (q (w 0x185449ac62d0415 0xab249bc305061a 0x39607289398526 0x18e249dc3c10049) (w 0xc4c165493d8c5a 0x250618586a2927f 0xdaa4a1c53b023d 0x1c7a4a2c1470672))) (q (q (w 0x131238fc1f90db6 0x19cc1654947893e 0x252e45b84d09293 0xcc44a6c1a5058d) (w 0x5d41968364929f 0xa5c16549518616 0x25560d2806292a7 0x1bba4abc57f11a1)) (q (w 0xa3c15646ef8ef2 0xffc21a840092b3 0x1bd636d86f492b7 0x874105495d81e6) (w 0x1f7c433802492bf 0x13ec286889290cf 0x21e427e886e92c3 0xa5c012496192c2)))) (q (q (q (w 0x25960cf82c692c7 0x19fa19ec33d0415 0x55440149678cce 0xdec49d4969901e) (w 0x21fc0aa88389277 0x5ec13c81e892d7 0x5840b181e492db 0x25c624a84b492df)) (q (w 0x13824b9c5730269 0x1a2435b49758ada 0x195433182cc92ef 0x25ee2a5859c92f3) (w 0x12d24bec6730599 0x1c740fc497f8c9a 0x260633386808e3b 0x260e0a485730b49))) (q (q (w 0xb324c2c45d0c69 0x69c33b83c312c6 0x148421d842692c7 0x261e2d285a708b6) (w 0x19024c4c27906d5 0x22dc269498b84de 0x263e33c82cc931b 0x26460b181650f66)) (q (w 0x264e305827903cd 0x19924cac31b0589 0xe4c26345238a46 0x266604280fc932f) (w 0x16c24cdc13906b5 0xc6c1ac499d886a 0x26861cc84c2933f 0x4024d1c31b057d)))))) (q (q (q (q (q (w 0xa0c14d49a5819e 0x26a62948582934f 0x16d24d5c14106b5 0x1a6c33249ad8726) (w 0x26be326829c8d37 0x26824d8c55909a1 0x23c43b649a18a9a 0x26d631089b3882a)) (q (w 0x16ca4dbc1690395 0x26ee0e589b982d2 0x268c4dec647122d 0xd6a4e0c559137f) (w 0xa0c15f49c385f6 0x271e34886ba938b 0x1c644e4c7790d9d 0xe042d849cb8022))) (q (q (w 0xc1c187820a939b 0x27461d083de939f 0x105400889c90e99 0x274e01b81cc9393) (w 0x4436586cd1231 0x275618982be8d9b 0xf824ebc10f026d 0xa3c15749d980ca)) (q (w 0x277624a89b093b7 0x16ca4efc3810961 0x4fc2ca49e182f6 0x4bc173834893c7) (w 0x1b6c36c49e5826a 0x1b6e14980cc8db3 0x82a4f3c0cf0971 0xab419d89e98446)))) (q (q (q (w 0x27ae14782cf055e 0xb2a4f6c2950cc9 0x273425849ef8662 0x1b2439a8388939b) (w 0x27ce20a874913e3 0x27d618986870d6d 0x27124fbc2950415 0x154426849f98636)) (q (w 0x27f6349866493f7 0x14ec4ffc0db0965 0x280e1d089b09403 0xa7a502c647057d) (w 0x11cc2ca4a0782d2 0x282e126835a9413 0x82a506c57f0d75 0xa0c1614a0f8d32))) (q (q (w 0x284e23285949423 0x1b3e36886cf0021 0x16e2368c64d0965 0x124431b4a1582d2) (w 0x1b46368829e942f 0x1dda34dc4a50d35 0x8c41ac4a198e3e 0x27dc1654a1b8d6a)) (q (w 0xaaa50ec163035a 0xa3c40a4a1f851e 0x288e0d1820a9443 0x7e2512c3130d69) (w 0xa0c14e49cb9396 0x1c6638c81f8944f 0x1052514c64b057d 0xc0c105474d8e9a))))) (q (q (q (q (w 0x28b629d84b89457 0xab2517c53b0b29 0x191c35b4a318446 0x1b2436380109467) (w 0x28d629d84b28d93 0x1b1e00889f10d8d 0x283a4f8c53b0b21 0x15e43624a0f8c32)) (q (w 0x1cbc1914a378d2e 0x1cbe34886bc8647 0x8dc31083171431 0x16d250cc6b30d6e) (w 0xd143624a39873a 0x16ca51ec5511477 0xa041654a3f83a6 0x290e1ce84ca9483))) (q (q (w 0x29163f985590ffd 0x291e25182970cc9 0x1a0a524c33f0d89 0x4fc1ac4a4b8a0e) (w 0x293e0a280b6949b 0x1744528c6690cfd 0x295629d88ce94a7 0x13f43414a5781b6)) (q (w 0x296e03e80b294b3 0x24252ec083016d 0x297e05b80b500fa 0x40a530c45b0269) (w 0x29960428a63828a 0x12ca533c0db0539 0x127c2714a69819e 0x29b612d835a94d7)))) (q (q (q (w 0x1d6a537c06501f5 0x158e2b1841511e2 0x28234cc6991491 0x21c08248f18482) (w 0x28ae1848a2a9493 0x2972538c185055d 0x5a41514a5d84f6 0x167a53ac5b514e7)) (q (w 0x127c2634a778ada 0x135432485c694f3 0x29f618586a094f7 0x8741554a7f8d22) (w 0x2da540c6a10cba 0x14043404a83812e 0x2a1e2b484de950b 0x19e4544c4a709c9))) (q (q (w 0xdb410e82b29517 0x2a3e06782ac951b 0x1afa548c5ed0cfd 0x19a45484a938ae6) (w 0x2a5603082cc9523 0x175a54bc6490b95 0x8fc0da4a998b5a 0x198c4bc82cb1537)) (q (w 0x2a7e0c885cc953b 0x2a6a550c525021d 0x139416682cb152a 0x2a8e134836a9537) (w 0x2a962a584830b4d 0xd9c1b682730655 0x2aa623e85a4954f 0x2a6a555c56d0b49))))))) (q (q (q (q (q (q (w 0x15a42d24a9b9322 0x16bc2634aad88fa 0x13942e882cc955f 0x40c01c80fe9563) (w 0x2ad607484c49567 0x1a0a55bc5310995 0xdaa55cc6690bda 0x25c1254abb8472)) (q (w 0x1a8c32e82ac957b 0x12c425a8531019e 0x2b060d682c8957f 0xb22561ca9709a9) (w 0x21ca562c6730666 0x222563c5e90bca 0x18e2564c091016a 0x8ec4af4acb8bd6))) (q (q (w 0x2b3602d85da92bf 0xaaa567c0eb098d 0xe041f34ad18cc2 0x2b5633082ae95a7) (w 0x4256bc49f159d 0x19bc2eb46d98db2 0x2b6e2b284e095b3 0x9a41b582470c79)) (q (w 0x17ac33a85da95bb 0x1b41f34adf8b5a 0x2b8e0d782cc95c3 0x1a12572c3a909a9) (w 0xea42e64ae78bf6 0x2bae04a80b695d3 0xcf2576c5fd0c81 0x90c164433d8686)))) (q (q (q (w 0xb3c11f82cc8687 0x1a541058aef851e 0x19dc1674af18ca2 0x2bd61e1840095e7) (w 0xb1a518ca31055d 0x39c5384af78626 0x2be61d4883e94e3 0xd0416382410269)) (q (w 0x2bf611c82c695f7 0x1a9257fc33d059d 0x2bbc4f54b018d0e 0x2bfe3398afe93d7) (w 0x1002581ca0f0d79 0x2c2582c48b0be6 0xdaa583c05900ba 0x19fa584c14f0656))) (q (q (w 0xad44c84b0b8bf6 0x2c3e2a484c4961b 0x82a588c5091011 0x1cba589c30d060a) (w 0x175258acb13047a 0x2bf41b54b178b5a 0xf42634afd865e 0x2c6e19882c69633)) (q (w 0x283a582c3c31609 0x2c7636186bf0c5a 0x2c7258fc28f1201 0x19bc312869911ee) (w 0xc24139836c8d33 0x2c8e32c85b69643 0xcfc35f4b258d3e 0xab2507ca0f0416))))) (q (q (q (q (w 0x1b0a593c30b0de6 0x23c2360c6c10ca2 0x58c0db46c380ba 0x6ce0b181b2836f) (w 0xf4231ac6150c69 0xdec1e543d186f6 0xf3e1bd83ce8797 0x12aa1e6c37b0799)) (q (w 0xde41cf44ab86fa 0x234e27988d2873f 0x6e20d8c1630361 0x58c0da41b982c6) (w 0x61e0b08186836b 0xb3a478c6151309 0x13c456b49858cda 0x257e0b0895e95af))) (q (q (w 0x6720ccc15b0331 0x56c0cd419d82b6 0xa360ae828c8337 0xe221c5c3710715) (w 0xdcc1d9438986e2 0xede1b983b68767 0x188a1dac3730769 0x183c31046238c1e)) (q (w 0x16ae30885aa8c43 0x5ca0b8c15902e1 0xc3c540417382b2 0x261e1bc89869503) (w 0x2a7250ec6771439 0xdec4b14a9d8caa 0x25460b0895092c7 0x22fa54dc2b51535)))) (q (q (q (w 0x1b5400848bf82b2 0x1b2e36580108dab 0x7e2008c6d30021 0x1c5c0fc46d38e2a) (w 0x7e638d81f88e2b 0xa3238bc7270519 0x1d2420a428d8e52 0x1c9e3a584148e37)) (q (w 0x1052394c74f0829 0x1d4c20a47498ea2 0x1d2e3b385aa882b 0x16aa3a7c76b0b55) (w 0x1da42d547518eca 0x16ae3b185aa8ea7 0x1a3a3b1c7830d1d 0x1dfc34747658f0e))) (q (q (w 0x1da63c2868e8ecf 0x1cb2347c77b0d1d 0x1df4384472d8efa 0x1cf63be873c8e13) (w 0x1c6a369c77d0da5 0x1df42d5471b8efa 0x1a3e3be868e8b57 0x1b2a380c7810e01)) (q (w 0x1e0438a46cb8f02 0x1c9e3c087268e2b 0x1d9a3a8c7810ea1 0x1de438147678f02) (w 0x1c363bc870c8e07 0x1d0239bc7790e6d 0x1de438b47418ef2 0x1d2e3bc874a8e2f)))))) (q (q (q (q (q (w 0x1d0a3b5c7730ee1 0x1dcc00847438ee6 0x7e63b981f88023 0x1b7a394c7730e51) (w 0x1d8437146df8ec2 0x1ce63b087388dc7 0x1d623a2c7610e89 0x1d843af47598ec2)) (q (w 0x1b563b086d48ebf 0x1cc23a4c7610e91 0x1ccc38347318e66 0x1c4e39987128e0f) (w 0x92370c7330dc1 0x1074012473390c6 0xdf61be8024883b 0x921bcc3790049))) (q (q (w 0x218401247618f76 0xdbe1b780248ee3 0x921bdc37b0049 0x1064012437f86fe) (w 0x108e21180248833 0x923b9c7ed0049 0x213c01247799096 0x1df641a80248ef7)) (q (w 0x923bfc86b0049 0x207c012478190a6 0x1e1642d80248f07 0x923c3c8570049) (w 0x1e5c01247bb900e 0x8e0118426804b 0x109a3cbc7bf084d 0x7c21340198032)))) (q (q (q (w 0x109e3ed8796803f 0x1d82399c7db0e65 0x1f643b8476182ae 0xdbe3de836e8ee3) (w 0x1d3a1bfc16706fd 0x57c3a9474f82be 0x16ae0af85aa8ea7 0x1d2a3a8c15f0ea1)) (q (w 0x1eac3b9474b82be 0x1de63e187788ee7 0x1df23bdc7c70ef5 0x1f8c3bf477d8f6e) (w 0x1e063e587808eff 0x1e123c1c7b30f05 0x1f3c3c347858fa6 0x1e5e3d787ba8f0f))) (q (q (w 0xb1a012c78b0049 0xd7458a478b943a 0x1efe33c8a9a8f77 0x272a3f6c07b1609) (w 0x5b4403c287050a 0x219a40fc2a3053a 0x22ac00c801f0046 0x122c1cb8402906b)) (q (w 0x19dc2ed484b8bfa 0x9bc188484f834e 0x1a9c34f86410d2a 0x121c31b48538bfe) (w 0x5ec14982ae90af 0x218619e894890b7 0x1dca431c0db0969 0x1002435c0e301d2))))) (q (q (q (q (w 0x204250ec48b0c16 0x18e254dc8090752 0x2c562fa8b058c4a 0x135c24e83ab0d9d) (w 0x11f42ce4b2989a6 0xde2596c56f1657 0x2cbe26588e90946 0xdaa598c1a70bad)) (q (w 0xcde58987bb066e 0xd9a3ddc32f06d5 0x2c1c1664337866e 0xbc41ad4b078cf2) (w 0x2cd602282aa9667 0x272624c84971391 0x272a59bc97f0539 0x1afa59cc18d0326))) (q (q (w 0x99c1054b3b8d22 0x15544bb426784e2 0x2cf632d84e484e3 0x2cfe0ad81590395) (w 0xb025a0c3bf0bbd 0xa3c4f74b438516 0x12d25a2c67913df 0x14cc2584b47819e)) (q (w 0x2d2e2aa85909693 0x6740e54b4d8a66 0x19c42bf8b3a969f 0x2d4e3388b3a96a3) (w 0x2d5619883391061 0x2d4a5abc6950d45 0x2d2a5acc57f0672 0x10f40484b4b8a6a)))) (q (q (q (w 0x2d760c885ca96b7 0x20d25afc54d0719 0x1df25b0c57d0aee 0x2d8e00c801f0046) (w 0x1dfa5b2c18f0585 0x2d9e4578019003e 0x12ca03bc07715d5 0xce41b44aeb8a62)) (q (w 0x2dae06784c496d3 0x193a5b6c4ed0989 0x15f42704b6f8512 0x8bc11886b496e3) (w 0xdd41b884b096e7 0x8bc11886b896eb 0x184c30786b496ef 0x8b45028b7296f3))) (q (q (w 0x1b4c3904a05845e 0x1c6c3aa472184be 0xafa5bdc4750eab 0xefc26f4b7d863e) (w 0xa245be4b7f8cea 0x2af61a08abc96fb 0x2cea5c0c625138d 0x11cc41b4b83868a)) (q (w 0x185412189ce970b 0x188435a4b8782c6 0x2e2e32585ca9713 0x2e36117822d0589) (w 0x7325c7c22f057d 0x2da25c8c15b02b2 0x1542e54b698296 0x2e5618582b09727)))))))) (q (q (q (q (q (q (q (w 0x2e4a5cbc30b12b1 0x15fc35f4b9380a6 0x1a441a286711733 0xc9616e83249737) (w 0x1d325cec6250c7d 0x127c5b64b9f88ce 0x184c30786b296db 0x2e8e34586b69743)) (q (w 0x23d44564ba5862e 0x123431d4ba79082 0x2eae1df85d49753 0x156c2c984490d65) (w 0x2ebe0248378975b 0x7325d8c47307cd 0x10ac2584bb38066 0x2ede31286c4976b))) (q (q (w 0x1ada5dcc679059d 0x5845d74bbb8626 0x2d8e4218b62975f 0x1e9a5dec2750c79) (w 0xd644194bbf84fa 0x2f0e34586b49783 0x271a5e2c1090245 0xc3c4884bc78c56)) (q (w 0x2ef630d8bbc9793 0xb425e5c61b1449 0x8c1bd4bcd8312 0x2f463bb8620979f) (w 0x2f4e12782550e39 0x175a5eac31d06b1 0x1e025ebc629035a 0x22440118019003e)))) (q (q (q (w 0x2f6e33c84e297b3 0x2f7633c83c109c9 0x1a445e4833d0d7d 0x2f865d2893297bf) (w 0x82a5f1c4970961 0x2d842704be58676 0x26f64de82c097cf 0x2c0a5f4c32d1639)) (q (w 0x2c0e1398269065a 0xda25f5c6931069 0x2c125f6c27d0296 0x18945818bef8be6) (w 0x13b424f8b7e97e3 0x2fce1d084e096ff 0x2fd62f983bf0801 0x2fde23d84851069))) (q (q (w 0x283a5fcc6950d41 0x2f245a989c7048e 0x2ff64e786a097f7 0x2eba5ffc38107c5) (w 0x7c3c14c01803e 0x30161a38b1c9807 0x301e2ad85550e91 0x30262ad85550e99)) (q (w 0x2d9a5a4c4971691 0x16425b3c8af0046 0x15fc4444c0b8a62 0x127c27784c4981b) (w 0x304630d86b8981f 0x2d8a609c57f10d1 0x82a60ac5770afa 0xaaa60bc27304d2))))) (q (q (q (q (w 0x13a260cc16502c2 0x197c2ed4c1b8742 0xf045e74c1d89d2 0xe442014bcf8772) (w 0x307e1df84e08723 0x6c24dec31b1379 0x30862ed85d50486 0x308e200803d07f5)) (q (w 0x264615a89911539 0x72a54ecb350559 0x129c1be4b358322 0x309e2a688cc984b) (w 0x30a613580970169 0x30ae31683470d79 0x2c2560c3411581 0x13041584c2d812a))) (q (q (w 0xf7c2258592985f 0x2dd44264c3188ce 0x30d62bf86c49867 0xafa61bc0570765) (w 0xb0a61cc319032a 0x11142e34c3b832e 0xf7c4244c3d8892 0x137a61fc37306e2)) (q (w 0x186c2e44c418aea 0x311622e83ce9887 0x311e33584fd0d01 0x164a624c30b0559) (w 0x4fc4f84c4b88e6 0x313e04880b8989b 0x15c4628c4790b49 0x4bc12280a098a7)))) (q (q (q (w 0x10fc0484c558262 0x2cc05b8221007e 0x38403d877298af 0x41262cc0ff0206) (w 0x2a3262dc08101ce 0x1cba184c32d0612 0x19b43404a8d8ce6 0x15242654c5d8a16)) (q (w 0x2bf4589836698bf 0x19cc19b4c618662 0x19dc57143378666 0x19bc3128b0295c7) (w 0x318e171810e9607 0x15a4632c05b079d 0x242a633c4e309ca 0x164566490b89ee))) (q (q (w 0x31a62858980959b 0x31ae16680590201 0x18b4636cb131221 0x174c0da4c6f8e5e) (w 0x412638c0610486 0x17ec3414c7380fa 0x31de4bc84e498eb 0xdf263cc5510b19)) (q (w 0x116c1e74c7b80f6 0x129c2728c7d89c6 0x32060398a6298ff 0xd9a641c5511225) (w 0x1fda642cb21065a 0x16d2643c7ef0bc6 0x19dc0da4c8995aa 0x11341da4c8b8482)))))) (q (q (q (q (q (w 0x323e0508134991b 0x62454bca971165 0xaca648c313058e 0x6042d94c938302) (w 0x325e32e86a4992b 0x294e2ea8a530bad 0x277264cc5ad0b65 0x16b42d84c9b8752)) (q (w 0xd0a64fc5ed193b 0x127c2724343848e 0x328e0c482c69943 0x1d32652c8d71615) (w 0x127c2614ca78e06 0x32ae3338b3a9953 0x52e0a5826706c5 0x1902133c5490d4d))) (q (q (w 0x17409a4cad8916 0x122c2d24caf858e 0x12ca659c4f31963 0xafa28cc5130a32) (w 0x257a65ac15b02ba 0x32de1b6836705ce 0x12d265cc5ad0cc9 0xb0a65dc37106ea)) (q (w 0xa4c5d74cbd8322 0xdba65fc2b3055a 0x11941f04cc1873a 0x331625a884c9987) (w 0x1a7a663c0c506dd 0x331a664c5250a5a 0x193a665c4c5156a 0x33361bb83750506)))) (q (q (q (w 0x1642667c9b110d1 0x15646264cd1827e 0x335631686c099a7 0x335e36082490269) (w 0x2142663c0e9198d 0x13142788cd99362 0x336e1ba8373198e 0x1faa66ec0db12e1)) (q (w 0x17842f4806512da 0xdc41b983df07c2 0x122c279859c92db 0x338629d8c3299bf) (w 0xe4c4244ce3909a 0x83c0fc876299cb 0xd6c18c831b062a 0xbec09f83570536))) (q (q (w 0xa0c208885d0f72 0x33a624785a299cf 0x21645dbc66f176d 0x10341b986230b9e) (w 0x472675c86906ee 0x7e406f808d05fa 0x339c34787630dd2 0xdcc26a82b90c9e)) (q (w 0x1c42e87b906ea 0x2362088377001e 0xc5418d8319020e 0xc6c18c808c8dd3) (w 0xeec2ea408d862a 0x8c2a6869e99db 0x15343514cef90be 0x43c00c82e319e3))))) (q (q (q (q (w 0x4d404c8cef06de 0x217c3748795028a 0xc6c43486910626 0xdcc4fd813f109a) (w 0x1dac67546e986ea 0xae415e864f0ec6 0x1a4447584d50aa2 0xc6c18a88690dd2)) (q (w 0xdd41b983130632 0x4d2374c41106ee 0xa4c0874763813e 0xbec40282ad0522) (w 0x27ee663835705e2 0x1aea675c17b0565 0x26c2677c66f0c4a 0x338a679c37506e6))) (q (q (w 0x20cc09f86e913f6 0x239a374c81d1992 0xbc44fd8c330a62 0x1bbc38c49fb86ae) (w 0x1ee446582f301ea 0x33d6007800d10ba 0x14ec426849f19b5 0x331c1564cdb8a62)) (q (w 0xb041408cdb1866 0x1ee40fc86f101ea 0x2144007800d10ba 0x281467a880505e2) (w 0x336e1ab83590422 0xdd45b7c2d716dd 0xd5c66d8cf586ee 0x127c278895699b7)))) (q (q (q (w 0x336c4fd886899ef 0x336e29d8b7493f7 0xc6c4348c1316a5 0x215409f89fb0626) (w 0x215437488511066 0x332a374ccc9103a 0x330a4fdc4f7093e 0x15b407e859f00ca)) (q (w 0x13dc1b883730292 0xdc41ba8b471092 0x624fdc9fb109a 0x15b4469859f0906) (w 0x11e42cf4c1389ee 0x304c1b744798ad2 0x19d45d54c1390be 0x8c2418a769987))) (q (q (w 0x13dc42f84791826 0x135223cc14913f6 0x21324fdc37506e6 0x3f406780e912e2) (w 0x304e1b885090102 0x25c406789d901f9 0x3f24ecc37106e6 0x213466384cb007a)) (q (w 0x21242cf846513b2 0x17a43f549d99826 0x1fc67cc3e31997 0x3ec1b8837300ca) (w 0x25c40678c131092 0x15444ec8503109a 0xdc41ba837309a2 0x1ba423c88510292))))))) (q (q (q (q (q (q (w 0x1d7c3b449d99992 0xc5415c85610c9e 0x46c08a83570636 0xdd420689711866) (w 0x2134208837706e2 0xdcc3afc4d10823 0x1312609c58506ea 0x3140658c130a06)) (q (w 0x21444fd89d906de 0x332441986e908f2 0x641b74479903a 0x304e23e89d98046) (w 0x1ba6374854908f1 0x36c67dc2fb0539 0x2dd267fc28319fb 0x1ba4680c84d0a62))) (q (q (w 0xec082447988f2 0x340e03283e28dd3 0x34162d284590269 0x3ec032808319f1) (w 0x25b4239879502a2 0x1e524b6c37106e6 0x17a423987eb0106 0x215442483e307c2)) (q (w 0x3fc03285030a0a 0xdc41b9814701f6 0x33e623c8d01198e 0xdc41b985e907c5) (w 0x342633a84e49a0f 0x1894685c5c710b1 0x21a419c86c10c36 0x17a426889b10aa2)))) (q (q (q (w 0x141442a88511092 0xdd41b9850309e2 0x33c07d4d0d86ee 0xdc442684b51a1f) (w 0x14ec42a4d1186ea 0x344268ac4f71a27 0x194036879502a2 0xdc41b985e907c6)) (q (w 0x14246894d119a1a 0x30cc68888491a2f 0x168a686cd0d109a 0x1941f08d1188ca) (w 0x13440aa855101f6 0xdd41b988510a1e 0x3454424867b06e2 0x30cc25a80cf1a2e))) (q (q (w 0x34561b88375109a 0x21a468bc2791289 0x13c442a88511362 0x34343f58d150a06) (w 0x3fa686c37506e6 0x331e6638d15828e 0x331a68cc0870201 0x338442a4cc79a1a)) (q (w 0x218a670c84d02aa 0x242268dc37106ea 0xdcc5ae49098cea 0x343407f4d1d86ee) (w 0x11e467c8cc719c2 0xdd4663884d168e 0x11e667c847906e2 0xaca609c4871825))))) (q (q (q (q (w 0x15c43b14cb7996e 0x331e2b986c08ec7 0x33e631585810d81 0x1a4468fc30d0d41) (w 0xdd4343864e9a43 0x1c0c0b84d2386ee 0x43c17189109a4b 0x196c63186a29a4f)) (q (w 0xdbc2808549156a 0x131c24f8cd89a53 0x141c69388691982 0xdcc694885501d2) (w 0x12da660c36f06ea 0x12de1b8837501b6 0x12de25b8a9d1009 0x12da66cc6911855))) (q (q (w 0x43c17686a30a62 0x3324660884d18c6 0xbb61b7847910ca 0x332417682eb021d) (w 0xbb60a3836685d7 0x12de271845b09c9 0x138a631c15501fd 0x5144cc4cc189de)) (q (w 0x349e04180fa9993 0x180c3f54d29828a 0x141c67188549a57 0x33cc4344d2d8a16) (w 0x49c42a8cab1a5f 0x34b407f81490252 0x19a433e4cab818a 0x31409480fe9a5b)))) (q (q (q (w 0x32c33584fd09c6 0xd5a094ccab10a2 0x4a41754cab8636 0x131a094c47910ca) (w 0x972175c4c50876 0x179c68e425d8e46 0x34c612d835888f3 0x1a12609c85f1825)) (q (w 0x34743f54d338a16 0x34de2b688509a6b 0x34d269cc5ed10b1 0x216440e85e10c06) (w 0x347469c4d358bda 0x34e61e384e09a3b 0x330269dc54b003e 0x2962660c66b093e))) (q (q (w 0x19f252ccd350cd6 0x215227ac66b09ea 0xdcc2684d3d8a16 0x5ec1574d3f86ea) (w 0x1154243801e9a83 0x350e2d085a70a52 0x27417381490269 0x151c00f810f0ae2)) (q (w 0x14c42928b75109a 0x2dd642a801b10be 0x2dd442f81491a85 0x2dd60948d3d10aa) (w 0x270269ec3930b61 0x199c6974d458322 0x143448d4d478cfa 0x9ec04a8a4e9237)))))) (q (q (q (q (q (w 0x1e423284730f2a 0xf7c2f0867e949f 0x26c44348667149e 0x1fac1b8837506e6) (w 0x4a448d884908f2 0x216440e8a5910a2 0x23da527cb751522 0x4d405b822105ce)) (q (w 0x1e540a280950166 0xf8c232847300ca 0x217c3de8373187e 0x2a6247bc84906e2) (w 0x216433786250352 0x17842f485e30fd6 0xdcc268855111ee 0x79a52cc84906ea))) (q (q (w 0x29646674b7580f2 0xd6252cc37506e6 0xa0c67d408d811a 0x14c464185909a93) (w 0x320e276849f098a 0x352e24f84ed16bd 0x14b634a852d021d 0x165408f8473011d)) (q (w 0x23a464185311092 0xbec40280df01d6 0x7e438e86eb0dc6 0xd5c5028cf50422) (w 0x1c42e87b906b2 0xc6c0838407001e 0x336c42684f1093e 0x3f2047c13f10a2)))) (q (q (q (w 0x37e1b88375168e 0x7e627880eb1a29 0x256a203c32b06c5 0xb8c55046e38782) (w 0x333434386a10d3e 0x338c00d81f9100a 0x23e266808e83f3 0x20cc0478cf710d1)) (q (w 0x20740948ce303f2 0x212466588f6811f 0x7a0fcc07b00f2 0x4d4292854d013a) (w 0xbec41983390d46 0x333414e868705e2 0x33c07588050506 0x2012351c85f01fa))) (q (q (w 0x78c1ab817b05f6 0x173c2f08189057a 0x1fac31288590b8e 0x186c046824d04b6) (w 0x51441986c10f2a 0x1a8c09c8147024e 0x27ec426810706ee 0x15444d8886903f2)) (q (w 0x2361ba837309a2 0x2134046850514b1 0x4a4047885119b6 0x23640e8a4f10ca) (w 0x6c2a4852d0d3d 0x23e04688550252 0x36c402830b196d 0x217c0aa8cbb019e))))) (q (q (q (q (w 0xdcc3af89fa824f 0x2134093883306ea 0x23440e808f10aa 0x194432d84e2811f) (w 0x52469d8d42824f 0x16820fcc4f710be 0x235c271452d82aa 0x15b40fc852b0a4a)) (q (w 0x4a4047885109ee 0x244a046c08d10aa 0x3432047c5090ada 0x1902094c5031a02) (w 0x10444fd41f984f2 0x21442c2837311d6 0x20cc281884d09ee 0x25c2094c81d0252))) (q (q (w 0x8f431b4411819e 0x11f400f8c128b9f 0x1a7c2d38693090e 0x4a6094814910be) (w 0x1faa351c1490b4d 0x17fc42c884908f2 0x332375c5eb0bfa 0x1d7e0708293094e)) (q (w 0x30ca474c01f13b1 0x4a609485310a92 0x18f2474c85f11d1 0x20442548f78476) (w 0x276606780fc9097 0x16d2527c4a3132d 0xdcc1f14a598b5a 0x3ac6624aa186e2)))) (q (q (q (w 0x15a44744c13819e 0xc6c1aa4c338aca 0x15442688d369907 0xfea65bc37506e6) (w 0x196c34f4cbb8726 0x2072662c4350986 0x178409488651a3a 0x332e09488651a56)) (q (w 0xa0c67ac31b0581 0x219466586849a03 0x12942714ccb8252 0x3476071836e9a1b) (w 0x4a4432850b1995 0x332e18981308253 0x2422695c5310b29 0x3a468e4d37894e))) (q (q (w 0x350e335867c9a77 0x215227cc4f90c0e 0x214430381291a8e 0x1a1227cc50d09f2) (w 0x2a4442c46079a6a 0x207427c884908f2 0x1fac304867e88f3 0x199c667447988f2)) (q (w 0x181c27e885108f2 0x4a442a837506e6 0x13e617886a088f3 0x289a303c47b0c7d) (w 0x17f465d4ccf819e 0x285265dc3b908f6 0x201406789270dd6 0x13c440e8ad7098e))))))))) (q (q (q (q (q (q (q (q (w 0x18bc31c4a15893e 0x1a8458982691a6b 0x33346918ce71066 0x215442f87bd0506) (w 0x20ca6a3c81d0252 0x13844b6855119a2 0x4a442a8d47100a 0x20724b6c47910ca)) (q (w 0x4fc4e146eb8dd6 0x117422986369a9b 0x285426086eb12da 0x13c42988cbb1092) (w 0x13062a6854511d2 0x21a4232862b0c6d 0xdd41b989b107be 0x25b6094885506e2))) (q (q (w 0x16cc0bd8d471009 0x178c3f588590b5a 0x11e4432896d0bd2 0x34744cb44798dd6) (w 0x100c32f83bd0076 0xe4c2d885b907f6 0x11e4424847b0a0a 0x4fc1ab43bd8dd6)) (q (w 0x13041de885088f3 0xef62a6854511d2 0x130603c807f06dd 0x14c41de84b11099) (w 0x175a1dec37106ea 0x51c09846eb8362 0x154467388330672 0x33344d884d110d2)))) (q (q (q (w 0x2074046837506e6 0x239a4b6c12910aa 0x1ef43608249139e 0x23409b83bd10be) (w 0x4de4e786a4811b 0x13442a8808d068e 0xdd442f87bd06e6 0x1a444b68805077a)) (q (w 0x23609488551a5e 0x4a60948cdb10a9 0x92607584f1128d 0xef412481291099) (w 0x1a7a046c08d10a2 0x23440282831a46 0x32a2046c3bd103a 0x15dc27141298726))) (q (q (w 0x4ac08143bd894a 0x23433c84e30596 0x25b618982d0903b 0xdbc14b84a71039) (w 0x207604683ff0782 0xa5c25389090f7d 0x2074043807b06de 0x30cc68647bf811a)) (q (w 0x23433c848311d2 0x3a4516884c8907 0x120c42a8101019e 0x20420183ff08a6) (w 0x2012241c3710f7e 0x21341b7818510c6 0x127c25383c70b6a 0xdd427184e10cbe))))) (q (q (q (q (w 0x1efe046867906e2 0x139440ec65f0b61 0x23433c87bf08b6 0x285609c89f08f7f) (w 0xb34163829512bd 0x1fac0d381e503ce 0x217c2f185e910b2 0x285406f4ca9811a)) (q (w 0x37c261884c81bf 0x1544619852110aa 0x1efc47484a509c6 0x130a06fc08d0cf2) (w 0x12d23dfc49f0a9a 0x21341b88375134a 0xdba06fc0df0f7e 0xa5c02c85b50076))) (q (q (w 0x23416582c70cc2 0x30ce070885a8f7f 0x1304666c2970599 0x17a442c87eb034e) (w 0x2a8466dc08d0bc6 0x120c42480df00ca 0x23433c868310ca 0x120e245840281bf)) (q (w 0x15240de8d4d10a9 0x16b442c85e50b96 0xdcc15181690b6a 0x281a341c2fb06ee) (w 0x198408085b5019e 0xd1448087bf0502 0xdcc4d888690ce6 0x37c428808d06ea)))) (q (q (q (w 0x156458f88688f7f 0x1efc40284d1011a 0x37c428837506e6 0x341c42440df90aa) (w 0x13041b787eb00f6 0x281e46c80de8f7f 0x1fac40e86830985 0x12d442680e30982)) (q (w 0xdc40a480ff019e 0x1a0e503837501be 0x304e1b883751825 0xd6c3f5825b0f29) (w 0xbc40bd813902a6 0x304c15682af01fe 0x2343418805051e 0x38c3df468381be))) (q (q (w 0x2acc06784b5109a 0x1a0c419815501fe 0x19406f837106ea 0x19dc42c40df940e) (w 0x1efe0d381e48d07 0x40a503c0e3149d 0x24b44324a4f80f6 0x17f406fc08d01be)) (q (w 0x40c0a287949827 0x1fac550806500da 0x212406f85e10bfe 0xcf43c540df9826) (w 0x304e046885f0f7a 0x32a264ec5eb1939 0x54c6874ca999b6 0x336e0368795096a)))))) (q (q (q (q (q (w 0x4e467083131781 0x12b404680fb058e 0x339e33c82d09783 0x66403786df0e21) (w 0x3400381c3014e 0x8d45e0808d056a 0x171c61f80cf0312 0x2a8403284b50b96)) (q (w 0xddc1b8837506e6 0x188a003c5e307a6 0x1dac2e585c7046a 0xdcc26a80f30de2) (w 0x3c0068375081a 0x178c04682b506ee 0x13c442a88511362 0xdcc003884d0a06))) (q (q (w 0x19cc51d400786ea 0x154430d8691001b 0x26c426885c710d2 0x2341bb837506e6) (w 0x240433085b0801f 0xdd41b989b110d2 0x3c2f0806f811a 0x142427d885510a2)) (q (w 0x216406f80071092 0x17ec037400f993a 0x142c27e885510a2 0x3e06f800f10ca) (w 0xb1a037c5070d01 0x21c20140a78666 0x10362a484c281bf 0xaba36fc1a70599)))) (q (q (q (w 0x52407f476b81d6 0x2ebc1f78a8a9783 0x31ae33c8c6b0202 0x341e01e80470201) (w 0x19e402c805b18ed 0x34763368a4a98ef 0x222535c67914d5 0x3fc63b83ef02a2)) (q (w 0x30fa683cd070202 0x54442a879508e6 0x178c3418ca89a47 0x2e0a341c08d0bc2) (w 0x15444348b838ce6 0xdd41b984d11362 0x13c442a8851011a 0xe4c61f4ca98a06))) (q (q (w 0x3c0a4859f08ca 0x32de65b85491952 0x1b1430d86311a15 0x16441ab85510626) (w 0x1514474813f05f6 0x1a4446685310a9a 0x2341bb83730ce6 0x23a2685ccb710aa)) (q (w 0x138c2bb857d0732 0x26c44288679093e 0xdd41b98d0b10d2 0x32dc42a800f011a) (w 0x19e44284ca99952 0x2bfc43489eb1362 0x201414780eb1462 0xdcc65b88551952))))) (q (q (q (q (w 0x2341ba885f0f7a 0x32de0758b969953 0xbac22d854511d1 0x127c27184e5098a) (w 0x342e046867909e2 0x2154697c15518c1 0x217c3de83731362 0x21226a3c08d06ea)) (q (w 0xf0408188d91a46 0x13946858d3b18ee 0x214433c84f1093e 0x23465488331a8e) (w 0xb1c1218c6c9a17 0x31b633983330e5e 0x32a44198d0b10d2 0x32a6046885f0f7a))) (q (q (w 0x3392685c66d00dd 0x292c672c8650d06 0x292e65485e1001e 0x234525866d19c9) (w 0x2c2a525cca9001e 0x33960468ca98cda 0xb1c14a82470415 0x1ef40d38179059a)) (q (w 0x3ea691c08d10be 0x30fc0678587142a 0x2a8403284b50962 0x292c426837106ea) (w 0x339443288490d06 0x12c429886a4987f 0x88c47486971a77 0xdc41ba8c130c62)))) (q (q (q (w 0x30fc1c78a4b109a 0x198c63548e9801e 0x33c42884fb1212 0xdd41b984b51362) (w 0x2134007808d06e2 0x30fc47488691496 0xefc4ee885091d3 0x292c4268373187e)) (q (w 0x2144208810098d7 0xdc41f583bf07de 0xfae525884d001e 0xfac1cf84350c75) (w 0x31ac4348c13043a 0x19dc52588e90baa 0x1046007808d0b5a 0x1a0c550806519b5))) (q (q (w 0x3394432837106ea 0x20ca341ca4b109a 0x5540e4879504b6 0x40407f8065010a) (w 0x2a2c4288971019e 0x176c0c481af06de 0x1a0c42483eb0a12 0x19dc525884d06e2)) (q (w 0x5a42088855011a 0x7920e4cc990b5a 0xb3469182970982 0x7243f581a70bae) (w 0x7262d6808d0cee 0x1fac1cb86831091 0x72401e80490f7e 0x21521b7c08d001e))))))) (q (q (q (q (q (q (w 0x7241cb836f187e 0xfe442441c9801e 0x3c07f80fb000e 0xd4a003cce510ca) (w 0x54c3ca811b04b6 0xc4c4198d130272 0x62400382c719c2 0x12d425885cb019e)) (q (w 0xdc41ba83730bca 0x292c426808d06ee 0x338a007cce510ca 0x21c081436f9496) (w 0x2d1a1fcc50907d7 0x292c426837106ea 0x10440a480068823 0xdbc42a81c910b2))) (q (q (w 0x21620e4c5ff000f 0x7243f5800f0bd6 0x15ac35d4007800e 0x7262b78bc6801f) (w 0x276a1b7c225030d 0x17ac2ea441182f6 0x64011877a8983 0x1dea341c885003e)) (q (w 0x30923cac0e101ce 0x19d427084e30792 0xc5405e89ca8f7f 0x20ce15f8c390586) (w 0x21260bd82910555 0x248242cc3af13b9 0x19dc16448e984c2 0x272e33785d49243)))) (q (q (q (w 0x175c2ec86750799 0x27b633b89ec9497 0x2a86312866f0bb9 0x2d1e18f83211265) (w 0x88c5e3c049030d 0x30e62d98c138b62 0x30fe353869f0cb2 0x792635c0cf1a81)) (q (w 0x273c15481e90472 0x213e2d6884e99b7 0x338606a80dd0db1 0x43a09bc341026d) (w 0xcf45464ce385ce 0x11401c81de951b 0x201e403829c99cb 0x310633884a51881))) (q (q (w 0x143a689cce3025d 0x348e07d80ff010a 0xa0c14380370d99 0x1b36257829d0546) (w 0x213a6a0c4f709c1 0x151c1c64d478be2 0x3c45b28170871b 0x1c7438c86d50e06)) (q (w 0xb0c02b84d49a9b 0x11141da4d4f81e2 0xc6c2ac898c9aa3 0x354e1d485ca931b) (w 0x56c2f085ed0fa2 0x27043f045ed82be 0x3ea6aac15b0cce 0x17b433f4d57828a))))) (q (q (q (q (w 0x13f43e687c91aaa 0x1c9c48c45ed8a16 0x179420887a89aab 0xaac0c08be49ab3) (w 0x1f5c0ab8341139e 0x1f024c2c985051e 0xe042dc4be58c02 0x57c0ad8d529ab7)) (q (w 0x2b3e2838ace9aa7 0x233a6aecc9b0f81 0x33c5164d5f819e 0xf5c3e4867913d6) (w 0x1f043e885cb1aa6 0x1f5c0ab85fd0bd6 0x5640ad81cd02be 0x28b62ff87a90bc2))) (q (q (w 0x14c4264865513d5 0x2b5c3e485590b22 0x1dac3da813f0b5e 0x28b43e28cb701d6) (w 0x28b614787d702ae 0x55c155818115fd 0x2bfa65bc28f0fae 0x28b43f08cb7061e)) (q (w 0x34ba516c7d702ae 0x28b43e687d702ae 0x1f44621863c996f 0x96c3c4848f0bd6) (w 0x57c0ad8b3f049a 0x1ed451687cd0bc2 0x17fc3d44a2d996e 0x1e446e4a2d945a)))) (q (q (q (w 0x3840738761034a 0x1d8246ec411145a 0x1e22621c0e101ce 0x93412d861b157a) (w 0x2e5c3da8b3f0b92 0x23743d4815f02b6 0x1f7433b87d11ab2 0x2ea43c44abd930a)) (q (w 0x354c12d87c11753 0x8e45cb87b5167e 0x23743d48a2d0486 0x1f446ac86790f92) (w 0x2af44c287dd0cee 0x6b454c4abd95de 0xa3c1a1c6770686 0xe840314a99945a))) (q (q (w 0x9140e685cb00ca 0x3840738761058e 0x2af40af815902b6 0x1f7454c87d10bca) (w 0x2a6646e87a9130a 0x2af454c81ab1885 0x2af61df8ade9533 0x1dba65bc5e90f82)) (q (w 0x27f40114d2f8e82 0x16c45d7838f094e 0x6bc2ea86270b66 0x19dc3eb8cb7077e) (w 0x1f042f287d10b5a 0x125469d49fd8bd2 0xe4c10587c50d2a 0x16cc2d881810702)))))) (q (q (q (q (q (w 0x55c4fe87c9139e 0x28b454c828f0fae 0x1f042f287d10b5a 0x1f7446e87a90bd2) (w 0x54c05b4985930a 0x10ac5bd49fd891e 0x12e42ca849707ae 0x1f3429d813f0966)) (q (w 0x1ed412d878913fa 0x172c2e4844d0662 0x6bc02e87c50fa2 0x57c0678c4301d6) (w 0x2cfc12687d50f72 0x5640ad81cd00ca 0xb3446e87a9130a 0xab23dcc2cf051e))) (q (q (w 0x5443da835705e2 0xcc43da47d58272 0x3ec3ea878904b6 0xa3c16783130f72) (w 0x56c0e68065167e 0x23743d4898502b2 0x28ac19883648f73 0x93454c87d702ae)) (q (w 0x261446e87a9167e 0x1ed412d8ba88fab 0x17243e0861b0faa 0x19dc3e487d11aa6) (w 0x28b40af87b90cf2 0x26140ad8b3f049a 0x1a823dcc8dd0f52 0x2a0411d820b05d2)))) (q (q (q (w 0x5543eac36d06ce 0x23763eb81570616 0x26160ae815b1345 0x2fea516c7b90f62) (w 0x28b43f086710ad6 0x23743da87d702ae 0x28b62a4824891bb 0x1f4454cc17b1931)) (q (w 0x2f925d4c5e10bc6 0x19a43e885e11aa6 0x23743e486810d0a 0x2f9633182ae91bb) (w 0x236465bc0651721 0x17842ff8d598f52 0x52462180fe9ac3 0x35646b1c8d900f2))) (q (q (w 0xdb442488e89ab3 0x35963da830b02aa 0x2b54568808719b5 0x55c5d485b30f82) (w 0x32fa66dc17b0fae 0x310c2d88629139e 0x122c2d687ed0c6e 0x17a42f287c10fa2)) (q (w 0x35846ac8d630f52 0x23743ee87d702ae 0x23763378a928fdb 0x354c18987e10fa2) (w 0x193c65a89a30d0e 0x310c04a89fc997f 0x1b412680fb0f12 0x5245c88b3f00ca))))) (q (q (q (q (w 0x56c65f4c438bd2 0x359424a815f02ba 0x55c62187a91752 0x1f743dc87b10fae) (w 0x1f1428487c10a16 0x1fb427b87c90a06 0x1f446ae87c48fdb 0x19a4283850d0fc2)) (q (w 0x180c33f86850cce 0x1fb43e68c470f92 0x310e2f38d529753 0x1f44621850d0f81) (w 0x19fc33586690f92 0x2ea65d487a90d0a 0x1f02621c14706d9 0x199c34086010bda))) (q (q (w 0x5740ad89a30fc2 0x180618582ec8bdb 0x32d418985ed0f6a 0x17b63dc87b11752) (w 0x1f5c0ab81470fa9 0x13b44cb47d58616 0x19bc3974ba9893e 0x1c26acc625197f)) (q (w 0x188c12d87770dc2 0x172c1d781cd167e 0x56c2f28d530b92 0x57c0ac800b000a) (w 0x5043c4400583e2 0x18dc232848d0b26 0x186c26787c10c16 0x56c2e485cb1aa6)))) (q (q (q (w 0x178466d400b82be 0x1f2400287a90016 0x1f843f687cd16a2 0x17b43ee82c30626) (w 0x5740ad87b90f62 0x1f843488a7d0f6a 0x163dc87b1196a 0x1f446ac83131969)) (q (w 0x1ee43d887e1000a 0x1f544c287b4800b 0x163dc87b1000a 0x2eaa005c2f10d49) (w 0x154436041f18b5a 0x13a23bbc61b0bdb 0x1f5636287b98cb6 0x17223f6c0650399))) (q (q (w 0x2acc3df49858bca 0x118400f4a7d8292 0x101e0a38406967f 0x1632181c3031091) (w 0xcb4551484987aa 0x28ae6428b211456 0x188a5d5c4970c9d 0x14144cb46239366)) (q (w 0x175c22e83cc990b 0x354e03c80fa99b7 0x7a2303c62b0c0d 0x1d84105807f02ee) (w 0xa540d2819f11d2 0x55c4a482c7052e 0xa7a0bbc3330fae 0x25260ac815d01b6)))))))) (q (q (q (q (q (q (q (w 0x277a6aec0050f5a 0x142449249df8a62 0x358617d829a924b 0x1eb46b1c53113fd) (w 0x14245244d65800a 0x1a1c6b2869e9493 0x12540af815d0c9e 0x3ec043850e9acb)) (q (w 0x57414f4d6781fe 0x35a600287ad02b2 0x1a126b5c66d0cfd 0xbec3da4d6d8a0e) (w 0x56414d82f105da 0x32d418980050f5a 0xbec3d64cb582ba 0x15cc2d04d6f800a))) (q (q (w 0x5646b04d718292 0x35ce0ae80050f5a 0x3326bac62d1625 0x35e62518d778216) (w 0x1f82131c2631505 0x44c2c8855918da 0x55c6b787b50236 0x57414d829f0fae)) (q (w 0x1ec400287ad02b2 0x11542d347e1996a 0xa6c178826698db 0x5640ae87e10f9a) (w 0x143d68d650f8a 0x111432289b08fc3 0x11942c94cb5975a 0x1fc66687609acb)))) (q (q (q (w 0x19dc0d381e716ea 0x1f225bac2790bea 0x13926b7c7e1188e 0x35743e24d079a0e) (w 0x41603f81049abb 0xffa483c5ad120d 0x2cfa6bdc3970102 0x2424270895b094a)) (q (w 0x35ec69b8761159a 0x19d42d683bf0baa 0x2cfe3f087c90fae 0x18e432084570c69) (w 0x2c4a6bec32f1af7 0x35f41b282c7033e 0x1f5c0ab827902ee 0xa7c03289a482ef))) (q (q (w 0x5dc3d485e51722 0x1eb40ac815d0fa2 0x5de6b787dd000a 0x1f1424f8d07098d) (w 0x143d680cf01b6 0x26963f087c90cf2 0x1f742f48b3f0f81 0x269414f4b3f9ade)) (q (w 0x5640ae817716ea 0x3f20bbc0050f5a 0xa7a4d2c147196e 0x57459f89a5019e) (w 0x2cfe00287ad02b2 0x1efc272845b0045 0x131417585450ec2 0x1f1403c807f093e))))) (q (q (q (q (w 0x249c06780db0202 0x55c33a8b3f0f52 0x143d681590fae 0x5dc3d887e10f92) (w 0xe042f18bb082af 0x131c3e087890f9a 0x21c0418155093e 0x40407f87c500ca)) (q (w 0x143d680cf01b6 0x35bc3ee87e10f92 0x56449381570fa2 0x5dc3d880050f5a) (w 0x1f742f289a482ef 0x1ea46b480cf1ade 0x55e0ab87d102ee 0x55e0ab8d730f69))) (q (q (w 0xe7a0bbc21f04fd 0x25243e247618092 0x1f843e4815709e2 0x19020abc0050f5a) (w 0x13ec4844789890e 0x1ec62a586a68f53 0x138c178865b0d41 0x1f240ac815d0536)) (q (w 0x1ed600287ad0fc2 0x19d43e88bf30b95 0x1f240af815b0f6a 0x55e0ab85e10fc2) (w 0x1f240ab84f11ab9 0x123c2d241578fc2 0x44c2c8415b82a6 0xa7c0ab85510236)))) (q (q (q (w 0x143d681590536 0x15b43e6400582ba 0x1f843e48157000a 0x55e1bb8752800b) (w 0x1d3a0acc3770e95 0xddc2d5415d86ee 0xdde1bb875082bf 0x4a22d5c0eb0f29)) (q (w 0x1414503412989da 0x1d3e27d8d368e97 0x294a3a8c27d16d1 0x19dc56046698cd2) (w 0x1e5621b8cc48ea7 0x212a3d6c6791941 0x13b465d47b58a12 0x1f162f889068f83))) (q (q (w 0x2cba3e4c5451189 0x19cc5ef47cd81d6 0x1f5e3378bf08fa3 0x13a23eec6771561) (w 0x194c2ee47e18cf2 0x199c58545d98bb2 0x1f5e20d87d68bbb 0x2fea425c5fb187d)) (q (w 0x14e420a49078ce2 0x8c60049498a66 0x281e5638c86934b 0x1b1a529c15d0c9d) (w 0x9d432046c7800a 0x2b0666c8a0e9563 0x16cc597c43b0ec1 0x2da665285b1167f)))))) (q (q (q (q (q (w 0x1a1432985070a1a 0x7825bac5fb0cfe 0xb5415f4b918c06 0x28a42e44bdf85a6) (w 0x2fc6118822f1453 0x2eda5fdc3a90b8d 0x19cc3324bb78d22 0xc3c3534c018d22)) (q (w 0x321e32484b2987f 0x32de00d801301d9 0x32ee393875b0ac1 0x13a2662c869115a) (w 0xb0a683c671094a 0xf9269bc0ef0516 0x35761d188eb088e 0x5ca6b4c20f02e5))) (q (q (w 0x39c6394d6f8dfe 0x35ce07080fe98e7 0x33aa6bec6330d89 0x36060758d7f8616) (w 0x926c1c17b03bd 0x1e8c00f80190046 0x31b663685a09b0b 0x2a4a6c3c4eb0819)) (q (w 0x14c07a4a938672 0x13826c4c2c1057e 0x16c2704d8b80c2 0x1a242ae86b29b1b) (w 0x231e46386b49b1f 0x167a6c8c7470769 0x11fc00c4d9395d6 0x10b42c84d958912)))) (q (q (q (w 0x1450c4d978b26 0x207e002881e9433 0x1b2259cc0051671 0x1400846c9800a) (w 0x1b2e00286ca8023 0x1b624e4c0051391 0x1436746d9800a 0x1b5600286d48d9f)) (q (w 0x1c7a38ec0050e39 0x1438c471f800a 0x1b4e00286d28e33 0x2ca238ac0050e29) (w 0x145f04b29800a 0x24ce002893297c3 0x1c825e9c00517a5 0x144194721800a))) (q (q (w 0x2d1e0028b469067 0x201a366c0050d99 0x146704807800a 0x160028d4c99c3) (w 0x353628384f11125 0x366603c81a503cd 0x7c26cdc7370711 0x1b5438e41f18bde)) (q (w 0x367e1d685ca9b3b 0xeac31086cf0edd 0x1dbe45989b1089a 0x2dec6d0c2591265) (w 0x36962c98d971b47 0x175a6d3c8c10599 0x16b40d38da98be2 0x36b604181de9b57))))) (q (q (q (q (w 0x82a6d7c6350c75 0x197434a82cd033e 0x87431d4db18ca2 0x36d636486dc9b67) (w 0x36de0b886d50e09 0x36e638c870d0331 0x1ae26ddc667138d 0x156435c4dbd8abe)) (q (w 0x6400f87869b7f 0x18da6e0c89b0046 0x1b6420a4dc3890a 0xd6c18a8bd29b8b) (w 0x192c2e44dc786ae 0x372e0c88dc98586 0x1a9a6e6c4a717b5 0x1a4c2a74dcf8876))) (q (q (w 0x1cba6e8c6a10d4e 0xec0f04d759aea 0x197434f4dd383ce 0x55427b85a69bab) (w 0x288e0b18a229baf 0x3766065852b021d 0xb2a6edcd8d01f9 0x13826eec6630caa)) (q (w 0x36da6efc7bf079e 0x36de14d829d0066 0x37862af83a309a1 0xc4248cc6cb1231) (w 0x176a6f1c1fb0406 0x379633a81a90792 0x1d324ccc4fb1331 0x18826f3c5570aa6)))) (q (q (q (w 0x67c4fb4de98462 0x3712430c2c710c2 0x19dc36f49f78706 0x37ae0d385de8dbf) (w 0x1fea6f6c1b10bbd 0x122c31b4def84f2 0x18643504df18c2a 0x16c43b085b29be7)) (q (w 0x37ca6fac6170836 0xccc457435d86ba 0x20b433b8daa9bef 0x185c2f78d3c9b57) (w 0x37ee02d83cc9bf3 0x249a598c6771661 0x27140df80fb019e 0x17ac2eb4dfd80ca))) (q (q (w 0x175c03085d49bff 0x380e30b86151c03 0x1d063a687410769 0x7420acc1590e99) (w 0x64415f4e0580da 0x38260c881ce9c0f 0x285a703c2831c0d 0x108420d861504fa)) (q (w 0x37be2f28dee942f 0x34f2705c5fb1155 0x14046fa4d3d8c2e 0x18dc34283f5142e) (w 0x185c30a85fb0b62 0x93470288768a03 0x1094210827d1b0a 0x185c2d981690836))))))) (q (q (q (q (q (q (w 0x370409e8a2e942f 0x2214212841b0842 0x119450b8df11a7a 0x36143fd86150c6e) (w 0x106c212842104fa 0x37c609e8594942f 0x644702c2c71059 0x21dc03681cf0312)) (q (w 0xd741268a170bfa 0x108413e8d850ff6 0x22ac6f7841b084a 0xb24416435d8a02) (w 0x28460c88a108a03 0x1cca50bc49513fd 0x9e41ae4def81c6 0x38361858df286bb))) (q (q (w 0xb2a707c6051a79 0xea41ef48d591aa 0x127c33c86649c23 0xa8a709c6170c32) (w 0x221270ac9f3006e 0x19bc35e4e179bf2 0x134424a8e169c33 0x386e0b48d5a9c2f)) (q (w 0x228a6c8c6d91b21 0xe7a1aec35d0bd6 0x106c15985b7008e 0x186434f4e1d8c2e) (w 0x16cc5e385b09c3f 0x388e30b81ff1c43 0x26ea712c2790532 0x3544424e278312)))) (q (q (q (w 0x38ae357864e9c53 0x1cca1aec35d1c49 0x3bc269495392a6 0x38407387329c4b) (w 0x6c02f89d69c5b 0x6c02e89d69c5f 0x38c6070810e93af 0x2052719c54f0d49)) (q (w 0x4021aec35d1c1a 0x123c31b4e3581c6 0x19a271cc89b1c6f 0x38da334c6170c2a) (w 0xd7413f8e378c2a 0x205271dc20503fe 0x12d406a80cf13b6 0x119c20a89c90db2))) (q (q (w 0x356c1ef846d1692 0x1ac0b484f1110a 0x17a40e781cb00d2 0x217c30683bf10ee) (w 0x14144424d5b8742 0x108444883cd13ba 0x22bc6ad8e3d8742 0x38ec44d87fb049a)) (q (w 0x6c40c486691156 0x185c2eb82051c06 0x136451d4d5b8c2a 0x108430a8619079a) (w 0x185430c8a3c9477 0x330c70b8890947b 0x28ec51e86150c2e 0x175c70181b11ab6))))) (q (q (q (q (w 0xe8410286170c2a 0x160c7178e3c9477 0x19dc33a88af0692 0x10841048a3b0cde) (w 0x226c1ae8205084a 0x160c4eb4a3b9c76 0x19dc33a83490362 0x18542ea85d91396)) (q (w 0x185c21284210412 0x330e1ae82051c76 0x8241a484251c5d 0x3141bd4d5b840a) (w 0x4c46648e17808e 0x12340a280850806 0x160c0c48d5b1496 0x1f6c30a84cd1382))) (q (q (w 0x226c30b84250842 0x210c0ff827f1c76 0x20b44578cc31476 0xd7410282090692) (w 0x19d41e486ea8fb7 0x81430a87db1122 0x298a375ccc30c2e 0x21dc2f481cf00ca)) (q (w 0x22ac3fd824d077e 0x8140ff827f0cd2 0x6246618a3b06ba 0x185c37586770bae) (w 0x299413f46698c2a 0xf34102835d03fe 0x1bac33b8e030cd2 0x19a66618a3b0842)))) (q (q (q (w 0x4fc1ac83131ab1 0x93471d889b0cd2 0x19a62f5835d1086 0x185c4f046eb8be2) (w 0x185c30a8b308fb7 0x278651982be9383 0xd5251dc7db0cd1 0x210c1268a4b85f6)) (q (w 0x19bc3624a6386ba 0x1864189831b115e 0x298c40a4b318c2a 0xd744218b311476) (w 0x205251dc6690be2 0x127c6c34a6385f6 0x25e64bc84e29663 0x19a430a8a3b1b55))) (q (q (w 0x22bc18d894a9477 0x175c4168cc38cde 0xf2444886eb1382 0x210c30b861500c2) (w 0x28ec2a8866906ba 0x15fc51d4d5b8742 0x26fe4df88ae9b0f 0x15441ae88431b0e)) (q (w 0x185c2eb81891476 0x361e37586750c2a 0xa3c1898a4b1029 0x69c4e087dd058e) (w 0x136426d8d87105a 0x9342108d5b079a 0x28ec334835d1086 0x185433b8dea89b3)))))) (q (q (q (q (q (w 0x1bac2ec44db8c2e 0x272c4df46eb8c2a 0x20b4375818903b2 0x210c30b861509b6) (w 0x28ec2a8866906ba 0x1f760748dee8dd7 0x23ac44285050202 0x75c44883a10aa2)) (q (w 0x136451d83bf0786 0x175a4dfc6690dd6 0x224441689bf1986 0x13642f983bf1382) (w 0x28ec2a886eb0742 0x210c30b86150cd2 0x142446c44d986ba 0x4ec3d14669810e))) (q (q (w 0x93418d835904f6 0x1e8a375c35d1086 0x4ec1ac49bf84f6 0x26fc1ae8843049a) (w 0x2706375882d15ee 0x16cc51dc1691ac1 0x20b43ed88150506 0x185c4e088af0ce6)) (q (w 0x14024e0c35d1086 0x5a414d82810506 0xbec1aa83130b66 0x210c4e0824d0c2e) (w 0x30d4457450186ba 0x292e26782c49383 0x1864189831b1381 0x1f6c40a49c18c2a)))) (q (q (q (w 0x19c445745018a02 0x3a4e0c9c10636 0x3e30a86190ce2 0x326e4488c9b10ed) (w 0x1002661c8b71165 0x326c4424d5b810a 0x228c28384fd0a1a 0x185471c868509b2)) (q (w 0xd740ff850104fe 0xc4c7024c9b840a 0x6445c589a29b0f 0x127c33c890a9b57) (w 0x37be36c87469bd7 0x7fc13f86151c71 0x380e1ae8501040a 0x380c69e8cd31109))) (q (q (w 0x34f6448835d1086 0xc4c4e18a2119cd 0x210c126813f06b2 0xa3c7114a2186ba) (w 0x36ac510882c9c73 0x136445187fb0bca 0x380c4218c9b1156 0x288669e835d0a02)) (q (w 0x28841d084fb1ab5 0x7fc13f848d1a7a 0x28861ae8501040a 0x140433c8e390599) (w 0x356e365891e9a7b 0x268c034806b0516 0x64418d8e09058a 0x217c2668d3d105a))))) (q (q (q (q (w 0x1fec2f28a2110ee 0x22ac28084d91146 0x9341ae88431936 0x36ac6c388b69a7b) (w 0x22442ac83a91166 0x380c51088771a7a 0x210c64d88ab0bca 0x1fec26c88a306ba)) (q (w 0x38e41684a218a02 0x22bc3398501068a 0x185c2d94c9b9442 0x1b2c1d4891e9a7b) (w 0xafc325828b0b96 0x228c42f8313058a 0x2a5a48fc82d09b2 0x5a469e4a978752))) (q (q (w 0x326c41681910396 0x228c3fd85e5049a 0x1c264dc50109b2 0x3c45614d3d9b6a) (w 0x14c470f4ac38762 0x199c63c86ba9b0f 0x11946c386150c32 0x326c45586150c6e)) (q (w 0x28844578e371136 0x8140ff850104fe 0x1ac48f450186ba 0x20b40c88e0900d2) (w 0x1364451824d068a 0x247e0c88a968ccf 0x19cc2a88891105a 0x186435e86c10ce2)))) (q (q (q (w 0x136445186670c2a 0x21da333c5010bc2 0x199e28086670bfa 0x140433386050ff5) (w 0xbec3b588149443 0x23ac15e888506aa 0x20b41d48a9709ae 0x19c433985511122)) (q (w 0x186435e86c10cae 0x1364451824d0c2a 0x26fa63cc35d1086 0x31e418983590282) (w 0x210c1268a2110ee 0x1fec0ed85e106ba 0xd620edc5010cce 0x17fc2804667849a))) (q (q (w 0x28861788df2937f 0x31e630a8313198d 0x2e2e0c88b8b057d 0x31e426c88a3105a) (w 0x40c039873298f3 0x22142818a471566 0x185c30c84d1092a 0x19cc35d855102a6)) (q (w 0xea430a861918f2 0x1364451800f1122 0x1fec13f85fd10ee 0xd7410281ff137e) (w 0x76c44d85010bc2 0x12544ec84b283b7 0x291e57b88b693b3 0x31e6189831b1c09)))))))))) (q (q (q (q (w 0x1bae0ed86eb115d 0x20540b482810555 0x268c70381cb05e2 0x14042f0824d1906) (w 0x210c0ed88af0636 0x1bac3fd819106ba 0x2782375c4d91146 0x17fc3fd4c9b8aa2)) (q (w 0x139463280fc9b0f 0x210c1478a6298cb 0x31e41aa82cd06ba 0x22bc1ae8843049a) (w 0x1bac416867903b6 0x298e06a89188dd7 0x9345108af706a9 0x278257bc35d1086))) (q (q (w 0x64418d8dab1496 0x20b44df87fb1497 0x228c28085e115ee 0x22bc1ae884309b2) (w 0x76e375889103b6 0x75e02c81d70369 0x6d40d980610f59 0x1bae03084e48a03)) (q (w 0x6e41e7857f0fc1 0x76c21082050dd6 0x13c424f867109b2 0x1b144ea882c8dd7) (w 0x62430a8619147a 0x28fa4dfc55103b6 0x19cc0d98a3d83b2 0x2a5c2e5864b137e)))) (q (q (q (w 0x76c0c48617040a 0x136445183a90bc6 0x76c30b8a3c937f 0x1bac4df8890947b) (w 0x287c40a46eb90ee 0x72c17882fb02d2 0x1ac43fd81b306aa 0x173432484d1147a)) (q (w 0x93410283a90b96 0x1bac45781db0312 0x21dc2f1835d1086 0x1402375c4d91146) (w 0x1bac4488a3d09e2 0x14060ed84d9040a 0x75c375c39307f9 0x1840ff827f091a))) (q (q (w 0x76c1028501036a 0x140428284d906ba 0x1841e741d7947a 0x179451e87fa86bb) (w 0x5a41cf85b68a03 0x1fec0da81cb0026 0x185c20d820503b2 0x178c0ed8189049a)) (w 0x75c26c88a310ee 0xebc1d71bea 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,144294180267714720978730915843553859092484),(3,67),(5,16779018301),(6,1148555359906676919),(7,140203504967895),(8,1805979735667294212),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,657604719426961424),(55,16712122581),(59,7674750854956036792455),(70,1491011),(71,123709488177287),(83,140200686051494),(111,8560262142083443753129),(114,117110606307475),(130,972870438983204997),(147,138003609223383),(148,120960709206217),(155,75566497793037753153659042),(165,70729281746455554384216209),(171,27112816739),(172,32040297801484556246286402),(173,123709958062225),(174,27381252195),(175,26106183779),(184,1315075283132653572),(185,1315079681447600132),(187,7084401001952498221200),(195,810742502202318980),(204,10846928735012546469894),(205,10847144907794660253702),(206,10847144912193109417990),(216,819750800968704134),(217,1035927981531660455),(218,1035923583082487942),(219,1035927981128999046),(220,1035927981531652230),(228,140204243165391),(235,129206039486585),(237,15772033190),(248,1108016365720756425),(252,127557309046953),(292,120960709206197),(302,14462468055461750177808),(305,7674633757517434462344),(307,15101239484),(312,69825498669118),(326,14905230450026009223186),(355,12752183462),(359,135252682399925),(367,155039394127890),(373,972894631594926228),(374,12953567420),(385,106115422920873),(388,631420149317294895502663614612),(401,14462535618802949210158),(402,11732696752056584101934),(405,1053948428495978658),(406,9408893426020367302818),(411,9408893426019830349984),(414,9408893424920318804130),(417,1044962119425343663),(430,1035941177416278183),(439,810740302977540228),(443,26374619235),(444,887298196832829572),(445,896305396087570564),(446,950348591616016516),(447,124804368744580),(452,1459208065542299652),(453,1459212463857246212),(454,8302007727800893153481),(456,70125667467949770584162437),(463,954875284611965060),(473,12027664488512367419398),(474,12027736546106405347334),(475,12027736550504854511622),(478,135254628827351),(485,1035945575865450695),(486,963883583378350214),(487,1035941177416278150),(488,1035945575865442438),(501,118760746066080),(508,123708548391072),(515,8633945524590058242210),(518,1013428677710069956),(520,100617462030484),(522,15053020595190753755202),(524,923326993851793540),(526,932334193106534532),(529,986377388634980484),(531,119860593524899),(572,53330676531260),(577,8560302678878136598664),(597,981902380739747986),(603,1108004270019068111),(608,1108016365720846534),(620,15772475569),(621,1058472919314129065),(624,122060287959238),(627,999917878962151625),(634,136904768757975),(636,2048061),(640,1058443227332157543),(652,52232909922324),(654,118210252169394),(657,9076816019291618558130),(662,1013431976714764481),(689,311992929939422362203222278210),(725,99515802632276),(743,127557308915887),(748,1071984270166769830),(750,2089209),(758,140203706007647),(768,12953567413),(771,1148545462221480112),(784,1648378493358686254),(785,311994441502525245713119985710),(794,1144045712428351662),(819,97311141642272),(820,15101141161),(833,981901280825409620),(839,1751969532534800442),(844,9408893446913168605346),(845,9076816018191838306482),(849,123709823844560),(864,140203706269886),(865,113260906021007),(867,22972247214609227875139588),(868,1751936540138848260),(869,1769950938648330244),(870,230282539526695494737429979142),(871,1787965337157812228),(872,414377898519330836),(873,1751958533056086060),(874,1823994134176776196),(875,3318039),(876,1842008532686258180),(877,945855437886095507),(879,127005875388585),(880,3350793),(881,70125667499474967975755911),(884,972868239959949445),(885,7969952820925856006280),(887,3252503),(889,1540275),(890,3350807),(896,3219749),(897,3252517),(899,3350821),(900,3186983),(902,3252519),(903,3285287),(905,3350823),(906,1769972931565568044),(907,14646976032994075500562),(908,1783483730447679532),(909,14352044320389790793794),(910,1819512527466643500),(911,1842030525603495980),(912,32038895664264827462058000),(915,14499618272979467206722),(916,14794766178158820032578),(918,3187007),(919,140204243271870),(920,3350847),(921,129202415255684),(923,3252549),(924,3318085),(926,3187015),(928,2150187984958800258232302042628102),(929,3285319),(930,3318087),(932,14942340130748496445506),(933,14295834771),(934,14610298737421724516418),(935,127008023060627),(936,140200686092433),(937,127005875388591),(938,12433582936723997425730),(940,3318097),(943,118209647952019),(944,954875284611965093),(945,1013423728363954336),(946,1837537925454839866),(947,1769983931044282426),(948,1819523526945357882),(949,117110136520868),(951,172881887401904745725890694958196736540676),(952,80273342496875),(953,756685010740740136),(955,140200484135007),(956,900800198816596040),(957,954843394345042004),(958,864771401797632064),(959,1143994578694602878),(960,963850593599782998),(961,819735405523927094),(962,1035908187637710950),(963,1008886589873487968),(964,127558449995952),(965,1053969319149887660),(970,118761551700173),(971,810728206269186100),(980,127008023134409),(982,972895731307823287),(984,15101173948),(986,15101141125),(988,1130538761300140230),(989,869295345209041056),(991,8523395679932774629508),(992,118211795869897),(994,1040449724912951465),(996,1794261),(998,66498890031610684440100996),(1000,9408893441962749108386),(1002,77078097870495646521802942),(1003,9408879921819226218658),(1005,129208187003049),(1006,129206911672454),(1008,999917328870719671),(1014,617050326306177060),(1027,2150098844208105591415719610859524),(1038,15570985156),(1039,2150098844208105591415721020260358),(1049,144296838723723621971026709771024144056324),(1050,1117012568181407864),(1060,3579091739247060246597),(1061,136903963082920),(1063,1044962120432017577),(1065,990906280117174441),(1067,130857454805197),(1068,4685936918815998386255),(1069,99517144924307),(1072,77077654932443652016119970),(1073,46734747664437),(1075,1116972980930379896),(1077,959359089606967336),(1113,463922444504809545),(1114,51682885672982),(1115,69825297276990),(1116,9408812373322977894598),(1117,3837386676579804168214),(1118,463922444504735766),(1119,172881056005563541084852520398541734068228),(1120,1071984270166614182),(1121,140203706269907),(1122,1802459),(1123,572017629976780822),(1124,51682885394454),(1125,34088551882774),(1126,2089180),(1127,50583374045204),(1128,1148539965267435730),(1129,123709488226505),(1130,1108005367852753051),(1131,2023644),(1132,15101264008),(1133,14497095816),(1134,1148555359436939454),(1135,136903760969800),(1136,119305065365576),(1137,136903761068104),(1138,119305065463880),(1139,17114562748),(1140,8633945523490613698722),(1141,51682885673030),(1142,120959164989504),(1143,120957554376744),(1144,1144045712428294318),(1145,32039854985043496312889349),(1146,140202498072757),(1147,130855843913903),(1148,119303454752840),(1149,119303454769224),(1150,1008925072914382912),(1151,118756383391808),(1152,17114259634),(1153,1049444271125954600),(1154,977386677893398592),(1155,9408893441964896592034),(1156,1040450275608510665),(1157,135255031472338),(1158,977386678698704960),(1159,1144033610820223048),(1160,2089148),(1161,999917878962102407),(1162,977381180335259702),(1163,572024229194113079),(1164,2435213424755130548228),(1165,2040009),(1166,135802303979668),(1167,31435871762645741338026025),(1168,1040435979809603750),(1169,977380083239551028),(1170,123709823721632),(1171,30240126828564),(1172,900801844728102964),(1173,140202229817542),(1174,136904768684215),(1175,1116974629257904180),(1176,1143996227424780340),(1177,262470492037476332793191841836),(1178,9408915966558156980386),(1179,1148549309572554914),(1180,103366240927891),(1181,7933005284632488460420),(1182,140203303239855),(1183,135252212596799),(1184,137453719003317),(1185,3579051173861910544396),(1186,17114341552),(1187,990910679707459732),(1188,123314344747336099095494722),(1189,572008835561603134),(1190,104465886945415),(1191,106115154387079),(1192,77077654945953351655039141),(1193,9076856534643418120324),(1194,7305734904839054360711),(1195,140202229817554),(1196,103366375415956),(1197,8560262140434176327816),(1198,1842001935952134150),(1199,1053947328648847525),(1200,119305065381960),(1201,69822882570179408582426756),(1202,104465886994601),(1203,17114800360),(1204,810736450055700532),(1205,954851638131720256),(1206,1107986125593821247),(1207,127554691555464),(1208,47834460618772),(1209,1148541612789596302),(1210,123709555400902),(1211,69825297342526),(1212,9076798002144061350054),(1213,1013431976446263501),(1214,140200014921894),(1215,46733808001044),(1216,17114800344),(1217,140202833805520),(1218,4464607518428148080678),(1219,70730462455180858096132256),(1220,106115624149152),(1221,127557308883113),(1222,4685909891719199383574),(1223,118209782366374),(1224,8486470663837037428870),(1225,905329639316308104),(1226,571992890495254550),(1227,972894631594893460),(1228,968384431541878929),(1229,88515048603696),(1230,127558517137613),(1231,571992890495336480),(1232,118761551708365),(1233,571992890495352870),(1234,8634058124478226407589),(1235,32989040255012),(1236,9371954918370892693659),(1237,436884902009765905),(1238,1044959372659728548),(1239,45633759518740),(1240,572010484829143110),(1241,13540387581146570522690),(1242,274854729019115366590001463342),(1243,743151116342337574),(1244,15571107877),(1245,8560307120894843887654),(1246,572008834085085206),(1248,1058464114294644791),(1249,35737685065760),(1250,34088551882790),(1251,140204243271902),(1252,262468981064678267941168398340),(1253,9408911461862038323398),(1254,1044959364538605650),(1255,1053946228801650850),(1256,896273505820680260),(1257,3837233538248413872133),(1258,105007051849766),(1259,8191336257911895941255),(1260,7969714090555870994517),(1261,100617461989524),(1262,572010484829167686),(1263,121509256011858),(1264,572008833883758630),(1265,53332488618049),(1266,76774980764688875326275726),(1267,81919790981188),(1268,8633927509091902857378),(1269,9076852027195366064276),(1270,9224412492627606724791),(1271,135252883726517),(1272,53332622876704),(1273,262470492037476336092465086468),(1274,138001528119390),(1275,17614096571487847391846150224063021060),(1276,571992890495377446),(1277,5839020054),(1278,1013406682913554568),(1279,50583239802933),(1280,53332018872373),(1281,896286151345365074),(1282,69822679752751),(1283,1035937876733272169),(1284,436899746289025041),(1285,97311141625888),(1286,1148555360443678935),(1287,77078097852481245260644514),(1288,463901001746030614),(1289,114905475416096),(1290,88517196365909),(1291,50583374045237),(1292,314473646127153998484904353836),(1293,4686022469615054348320),(1294,8302007721203017785480),(1295,103366375415972),(1296,1925181),(1297,8634116660276118233255),(1298,105011884277870),(1299,32989040254996),(1300,4058752127206357917734),(1301,9408893426019696132256),(1302,123709488275637),(1303,53332018855968),(1304,99517749108884),(1305,69825297104947),(1306,53332018872340),(1307,1148553160883396798),(1308,1044959372659425413),(1309,90714071801906),(1310,15772033193),(1312,135252682399795),(1313,990910679572709509),(1314,9371909852130196578344),(1315,824249999797502035),(1316,1013420428419661972),(1317,38387232159450402621153321),(1318,53330676531248),(1319,118760745992327),(1320,16712007911),(1321,1837535725022232626),(1322,53332153114644),(1323,53332153114677),(1324,127558852575396),(1325,7674566190327676371077),(1326,936841641964216462),(1327,62871669684270893737582734),(1328,932354537024651406),(1329,210469755947025351500909035524),(1330,14497161361),(1331,46733271146546),(1332,81919790981202),(1333,999917878962200759),(1334,292766963879641105),(1335,10738630665),(1336,12148162693),(1337,90713736257556),(1338,8560307171473184170004),(1339,8302025743849005645984),(1340,972895731307806868),(1341,4058752127208035762198),(1342,8523409194030259167394),(1343,17114341557),(1344,12148154541),(1345,7674638264415596716168),(1346,136905708282069),(1347,74357239914028594649227462),(1348,1108004270018969747),(1349,972895730301067411),(1350,9408911462958328283298),(1351,103366241173525),(1352,2040039),(1353,1148555360443572417),(1354,1107994922022486151),(1355,3837386689776091471910),(1356,127558852452521),(1357,8486403092793753395252),(1358,103366241173637),(1359,4058752127206894788649),(1360,1148545463832068262),(1361,106115624198304),(1362,1013428677173125280),(1363,1053948428294570144),(1364,1013431976446255264),(1365,1013428677844271264),(1366,1013428677844263072),(1367,8597155632980245651604),(1368,127557308883089),(1369,14496825477),(1370,990910679573217413),(1371,972894630654935133),(1372,16711999704),(1373,869299193432563872),(1374,127008023060646),(1375,846776241452892228),(1376,9408947491757964492962),(1377,3837386685925653004295),(1378,1148524020133937318),(1379,1035937873579024425),(1380,283148828649031044570458329201318871220356),(1381,15973802160),(1382,9076843046387410083975),(1383,1121513419298078901),(1384,124807187701924),(1385,887266306565939208),(1386,124806717800596),(1387,118211795779765),(1388,9408911461862038323366),(1389,1013430327178879174),(1390,114362162733216),(1391,127008023036070),(1392,3837283095438514528273),(1393,127005875388551),(1394,463918595878494230),(1395,2040024),(1396,4058752127208035786790),(1397,121501739794452),(1398,13960290480),(1399,135252212621487),(1400,9261319467932461662370),(1401,127006345191605),(1402,70126220906302428157116551),(1404,8486367012868504215616),(1405,122058073039008),(1406,106115154436256),(1407,9408893420522138075298),(1408,14765490299),(1409,9408893446911222489250),(1410,140203303690416),(1411,532369531816794499237045960839),(1412,8634089642526913167522),(1413,2040054),(1414,14429905059),(1415,1013428677710069908),(1416,1013429225250160692),(1417,1053948428361777314),(1418,140203236130985),(1419,1108016365787996358),(1420,7969952822021810364549),(1421,12953510054),(1422,9408947485158747242658),(1423,17114259637),(1424,106115020202144),(1425,16845930660),(1426,14765555876),(1427,12953493652),(1428,119989355976491107170304004),(1429,1013431976714764495),(1430,1148541614803321039),(1431,995412079304810661),(1432,123709488275652),(1433,103908211294240),(1434,3837386668332997222436),(1435,382843355748802580),(1436,2150190453584585897409895756611588),(1437,140204243140798),(1438,1130538760897487046),(1439,8560307185227281268933),(1440,74357719596934553157574822),(1441,34088551628819),(1442,118210453495989),(1443,2576128490155799620174094440783916),(1444,53332421550148),(1445,69825498669088),(1446,572010485097603104),(1447,5963285945831363328468749115490310),(1448,17114521790),(1449,140202632470718),(1450,106115690905654),(1451,14765490363),(1452,17114521793),(1453,108313439215748),(1454,3837386691973973729321),(1455,972894631594926281),(1456,1117015317564457080),(1457,981897982156210240),(1458,247725470047715335),(1459,1144034165945630846),(1460,1121523865732415688),(1461,990910679573217301),(1462,990910129817329812),(1463,441397847553171511),(1464,118761685901510),(1465,69827176046639),(1466,249),(1467,69825296998447),(1468,8523702334),(1469,262470492148165809933201719312),(1470,69822948237350),(1471,1040453574143418569),(1472,140204243214558),(1473,17114579127),(1474,7379562373944026071057),(1475,131404324577447),(1476,110621398517228526578941998),(1477,3837386676580274069545),(1478,30239858483222),(1479,247725470584791078),(1480,1121493075581255844),(1481,468430992672219143),(1482,869294245831540884),(1483,106115154485396),(1484,1148555360443490494),(1485,17114521783),(1486,1148545463832150192),(1487,980480551227314684194674253890),(1488,8523702366),(1489,69825297104955),(1490,69825297129531),(1491,990891432280416320),(1492,118211795820692),(1493,549493036716564530),(1494,572024229395554336),(1495,108312969494662),(1496,3837359656632179630088),(1497,3837107435808439205893),(1498,414377900465856589),(1499,140203236507838),(1500,118210252169397),(1501,105011884277854),(1502,114360820310127),(1503,1144020420103487504),(1504,15101264020),(1505,69826370846779),(1506,698225990771489792647470661644),(1507,887308094182588581),(1508,17114243245),(1509,131404458352762),(1510,1107989974220161063),(1511,579421832775745762476176982148),(1512,1837529677708247086),(1513,14905446628855839596585),(1514,571992890025566240),(1515,9076843046387410460847),(1516,981902380337037398),(1517,999917878962176183),(1518,7969961829224622252167),(1519,33539064520742),(1520,21103644601263457654040081686669410348),(1521,50583642480708),(1522,116010624778388),(1523,9150557956290641444984),(1524,77078097852481246535712930),(1525,1130539859737935992),(1526,106115624304785),(1527,140203236335792),(1528,3837386668333064380454),(1529,122060287959111),(1530,8523368657784785150088),(1531,1117012568382709880),(1532,1540283),(1533,4058752127208774099017),(1534,1126028561851203746),(1535,887266306096152584),(1536,1148542163887775922),(1537,579421832443704358700487573558),(1538,9408947485157740609698),(1539,122408425186410819356295234),(1540,119688342092277903713206338),(1541,121502545199136),(1542,1004420928631717972),(1543,1121517267924459668),(1544,131400163115070),(1545,8560307167632947478693),(1546,1004420928095387712),(1547,1053948428160475298),(1548,12617949347),(1549,1108007568553951303),(1550,74357498236003469619675302),(1551,1040453574210543817),(1552,609136625549358428175966994566),(1553,8560262142083443769477),(1554,968389929234120836),(1555,17114505421),(1556,936844940499099788),(1557,140204511772847),(1558,6493974569610130817159),(1559,66801010733996155004666020),(1560,3837359659931050475552),(1561,12148088979),(1562,9408965512754617835710),(1563,12027664488512367419431),(1564,1044959371048943784),(1565,463901001544548359),(1566,468430992672694351),(1567,14765433005),(1568,1148538315999994054),(1569,12953551024),(1570,1076486768202145926),(1571,2040023),(1572,106115020243092),(1573,436900845800652817),(1574,53332622876737),(1575,515044718053547161498277707908),(1576,8302034751047723458720),(1577,1013428677307343008),(1578,8191282198221545406598),(1579,66800826099900788803485832),(1580,65289410665551508943175720),(1581,972888032578633861),(1582,16711950519),(1583,1013428677709955220),(1584,1053948427959025824),(1585,123709555220628),(1586,4990042280206309504228332823380116),(1587,609136020865042665328319463561),(1588,17114800353),(1589,99517749075989),(1590,1013430876934627488),(1591,9408947491756018483362),(1592,131404995559591),(1593,972877036052947077),(1594,16712122584),(1595,972895729294057607),(1597,7785431311700773118084),(1598,609136020532996765652469997702),(1599,74357424381469331073163398),(1600,14496702599),(1601,571992890830938160),(1602,117112082866324),(1603,54432000286740),(1604,1044942877837525140),(1605,9113515823514512384134),(1606,12027777091697191215110),(1607,67102983902949884982067334),(1608,453117490250211826354417614911),(1609,103366241132692),(1610,127558516908205),(1611,14765490355),(1612,15571148964),(1613,1004372540053184550),(1614,1892548),(1615,16711999684),(1616,1108004270019092678),(1617,12752183335),(1618,2040028),(1619,10810269458237556883522),(1620,2039991),(1621,571992890830938144),(1622,127558449963184),(1623,999903583163121799),(1624,1013431976446206112),(1625,1013431976379097248),(1626,4685909891720273322016),(1627,116560313360519),(1628,1126035162276708530),(1629,311992929976338370547801489474),(1630,463901001544704022),(1631,140203706343614),(1632,136904097587413),(1633,4685936917166730846270),(1634,76771438557433324471173196),(1635,140203706294462),(1636,118760745894033),(1637,122056529363007),(1638,135252212498579),(1639,81917643251765),(1640,53332622934081),(1641,572010484829167681),(1642,140202632265903),(1643,1148539963522277536),(1644,17114775727),(1645,4990047236500344315685013342699654),(1646,47834460618805),(1647,1013431976714756297),(1648,15089819494550180372486),(1649,119859586490514),(1650,792726454291046533),(1651,968378385771675814),(1652,1013431976714305681),(1653,103366241099924),(1654,74357719601440902302261449),(1655,140204511650014),(1656,137453249339580),(1657,69825498636355),(1658,571992890495352854),(1659,17114521813),(1660,17114456254),(1661,35737685082132),(1662,46733606690866),(1663,46733606707253),(1664,571992890495377430),(1665,617050328453922884),(1666,8302034751047723368608),(1667,1148539965468762310),(1668,1040450275608510662),(1669,16711852215),(1670,1108007568822436055),(1671,10738532373),(1672,1013431976714305617),(1673,8191336258459906752654),(1674,14497095828),(1675,17114341545),(1676,118760746066068),(1677,5704802357),(1678,136904768659639),(1679,16778797229),(1680,17114341549),(1681,74961665921338909939368081),(1682,1787953244006555652),(1683,92919471177873),(1684,11342610577),(1685,121502545084448),(1686,136904768807128),(1687,3006791),(1688,292768063391268881),(1689,16712007905),(1690,127557241798831),(1691,47832447107091),(1692,999917878962151559),(1693,1126003266640560196),(1694,21763099804354644795244548),(1695,6308945987),(1696,123709958054086),(1697,136904768684247),(1698,38387195238940657437827113),(1699,127006882062505),(1700,35737819324436),(1701,118211795853513),(1702,119311306784854),(1703,391858251249369095),(1704,12027736547755672788998),(1705,92919471177863),(1706,2150158270771006118239627001348102),(1707,9933299848),(1708,17114652862),(1709,3173137230899041058820),(1710,3837314627233714348040),(1711,81919790997589),(1712,35737685082148),(1713,121501739794485),(1714,114905475432480),(1715,74961665921338910543446164),(1716,1315079681783144452),(1717,16712007863),(1718,16712007893),(1719,1747425245675167748),(1720,140202833838296),(1721,118759403815059),(1722,77078097852465303415922850),(1723,945858738031591571),(1724,959369536913703059),(1725,1144041864137408686),(1726,77078245480481981489201327),(1727,106115020169364),(1728,117110941851817),(1729,815248300920062088),(1730,981897982155816976),(1731,15772491816),(1732,10256777048639016419346),(1733,999917878961823879),(1734,999917878961578119),(1735,69826371084375),(1736,252563344724350999821138575364),(1737,557140121031340012155456602132),(1738,8634089656273022886021),(1739,53332622811168),(1740,1044935730676441223),(1741,1787970838340345860),(1742,262463237744553761983627837444),(1743,3837386691974174916615),(1744,17614096554156082120668583234478915601),(1745,144294679032498808326202026140991415001134),(1746,1182071540700742911102716243291304700766699552),(1747,9076870068535266042022),(1748,9076870067985174569126),(1749,38387232159441056772317225),(1750,792726454291169425),(1751,76775349870721431156162734),(1752,9261319467931857658018),(1753,1071984268623061157),(1755,163426221028544491710826299398),(1756,262460819745340580137078677510),(1757,140204444598494),(1758,572017631654699070),(1759,572017632325853246),(1760,1008926177124515936),(1761,130857454641353),(1762,262470492037476332790507159556),(1763,122105418783588137889505312),(1764,4058752127205888016406),(1765,4058752127205888040982),(1766,999917878961954963),(1767,13758931132),(1768,123159531061436),(1769,1044931881915957381),(1770,1802419),(1771,1013430876867526849),(1772,14161494171),(1773,8191327264454791561351),(1774,14161526967),(1775,549710667369995835211026317444),(1776,572004986935435337),(1777,105565801316527),(1778,8560329705974398263431),(1779,119687567288493311217205314),(1780,1648378493358686257),(1781,123709488275639),(1782,4990062091780815668180820811907206),(1783,1472713363241877508),(1784,53332488618001),(1785,1925308),(1787,1058452028123439230),(1788,129208120156361),(1789,963883583378350217),(1790,5903237357004080357385),(1791,1108016365720846502),(1792,9076870068535266394247),(1795,463904850171043881),(1796,3837386668332997222408),(1797,15772491896),(1798,15772164277),(1799,129206912098473),(1800,3837386685927331012676),(1801,1058464124227739826),(1802,17614096554156082342047530916287782932),(1803,7342691439533838475398),(1804,1148555359906750654),(1805,15569821733),(1806,8670924587728272531620),(1807,1925340),(1808,1044959370444898472),(1809,129208186994856),(1810,423386199232012307),(1811,8560307155533218316329),(1812,1058462464221552659),(1813,4685914399718014181426),(1814,129204764188806),(1815,8191336262859966857351),(1816,981886985496125589),(1817,9224380963032302977212),(1818,118761551192200)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613628,get4 s2613628 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613628 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185c3ed89bb0ff5 0x7660ed8189049a 0x17f40ec8a3d1c45 0x1364451850103ae) (w 0x19b433f8e0b03af 0x76c1028a3d0366 0x75e0eb88ab09b2 0x2ba20ecc6150c72)) (q (w 0xbc41aa41db8322 0x14061c08ab689b3 0x224233fc05f079d 0x1140c347db968a) (w 0x26ee14482be9157 0x26fe2ad861d0d65 0x28f62b684eb0b3d 0x11da51fcb390b95))) (q (q (w 0x111c35947558eaa 0x17f431d4ab78892 0xa04709889095d3 0x193c44288b3105a) (w 0x145c5a68515122e 0xc5c5e14af78b22 0x29de2798a7698f3 0x36d638c818f0d9d)) (q (w 0x136a0f8c67503e1 0x387a26dc8a30742 0x69c1634df58a92 0x381621589329c07) (w 0x1652705c33106d5 0x18647194e138a72 0x387e2c284250836 0x1c2a719c6170b6d)))) (q (q (q (w 0xc4c1ab4e378e2a 0x111c22583de9c73 0x38de71b819a9c77 0x38f618e83170e39) (w 0x166471fc6c30269 0xb1c34f863d091e 0x185430c83130292 0xd5a720c1d70842)) (q (w 0xbc43d18e438276 0x185431e8df3091e 0x210c7208e4583ae 0x20b418d8e449c83) (w 0x390670688431c82 0x1b0c7168d290369 0xb1c09a867713ae 0x10841048205059e))) (q (q (w 0x26cc6f449d7884a 0x3916087812e9367 0x73c078802d0d9d 0x8d41628d370396) (w 0x1c9c3b686211bd2 0x391e42f860d0e9a 0x34a407d80790141 0x4c47188421040a)) (q (w 0x8241a4842513ca 0xea44514e31840a 0x1e8c03685eb07ca 0x1194245848f10ee) (w 0x75c30a86390c7a 0x39246c386389c93 0x361e44d81d70c2a 0x31dc39980c91215))))) (q (q (q (q (w 0x5240818ab301fe 0x2212724c67909ee 0x20b41418df519fa 0x210c6c388911c92) (w 0x392644d8e41102a 0x382a265c03d0995 0x392e0aa8e0b83ae 0x13e47208a271029)) (q (w 0x2214725882d01b6 0x390440a86191bea 0x6626fac89b1c92 0x1e471641998e26) (w 0x1732720c0ff0206 0x30cc3994e498312 0x2242725c07900fe 0x37d44578d87001e))) (q (q (w 0x83c14d400f9136 0x7662f081d89137 0x5043d1400f801e 0x3c232848d0b26) (w 0x1854574cae91b0f 0x37d6007855903ae 0xe8445186770981 0x130645b89b11166)) (q (w 0x185c30a89d70626 0x109421085850b06 0x3c4578559099a 0x393e23987a29c9b) (w 0x4e40a28e518b26 0x15646fa88771c9a 0x365a726c00f115e 0x26c42268e47027e)))) (q (q (q (w 0xc6c45b86b904e2 0x1564726882d1496 0x39363fd800f115e 0x3934729ce0d1085) (w 0x361e6c3863a9c9b 0x22dc4598ae910ed 0x75c30a89d70626 0x393414786df1146)) (q (w 0x10842c285830ab2 0x3c45784cd084a 0x18ec305887693af 0x164c3d1846508e6) (w 0x18544eb8139028a 0x3c457855903ae 0x36843d149d79c9a 0x5142268d9706b2))) (q (q (w 0x38c411a89b10272 0x278445b86b904e2 0x2e944eb882d0636 0x160c42f860d0696) (w 0x133421284210b0a 0x393400788af0ab2 0x4fc00749d79ca6 0x126c4598a1895d3)) (q (w 0xd6c12a89330d12 0x164c6cb846705f6 0x217c306831d15d2 0x21dc0078559174a) (w 0x275c40a87fb1bea 0x18542604da1915e 0x368400785590c2e 0x13064578df510ee)))))) (q (q (q (q (q (w 0x1e8c6d0c25b1385 0xf9a718c139028a 0x391c3b7846d070a 0x26c46fa844d10ee) (w 0x22dc35c82711bfa 0x27e418d80ef0316 0x13044168a4b137a 0x156442f87fb1c62)) (q (w 0x275c40a800f115e 0x130632185c8870b 0x75c30a860b1b0d 0x62454b88a28edf) (w 0x136a6c3c2c71c06 0xc4c45b89b11166 0x15643b788771b0e 0x5bc14d44db801e))) (q (q (w 0x1c2c38a86cb05f2 0x26c411a85c50336 0x3bc07888b70d72 0xa0c4de89f90636) (w 0x15645d2885f0c1a 0x136c416476f801e 0x22bc1c281bb0ede 0x23521c2c9d7102a)) (q (w 0xb1c02e81b50cee 0x81419881350262 0x38a226dc147084a 0xcc0b580051bf2) (w 0x217c3068a270536 0x64469b476f8506 0xcc0b588a3000a 0x1834513829b0ede)))) (q (q (q (w 0x2ca23b7c28310be 0x21dc002871901de 0xa6c3b7803302d6 0x156442f860d144e) (w 0xc8418f8283001e 0x235603683e48edf 0xc4c3b782f106d1 0x275c40a88af03ae)) (q (w 0x1dbe1c28843028e 0xe844dec5eb0bb1 0x381c0c489b11146 0x20b43b789c5116e) (w 0x16142c1861509b6 0x156426684250842 0x275c40a800f115e 0x1dbe3fd83851086))) (q (q (w 0x38fa594c1471c15 0x18ec4e2848d0626 0x21c4c9860b0312 0x51c0eb84210c2a) (w 0x75c189836a9b0f 0x37e62fa86389beb 0x37d445b88b31146 0x2ca44168d8710ee)) (q (w 0x160c0eb8615028e 0x133421284210b0a 0x205400788af0ab2 0xe14421876f13ae) (w 0x119429889e2870b 0x185430c863d0d3e 0x1dbe421800f03ae 0xe143b781d71289))))) (q (q (q (q (w 0x17b618985ec870b 0x1dbe1aa81bd1389 0x2b0a4ebcd250e31 0x8dc2e44b29832e) (w 0x2ba41ab4d258466 0x19e416783131b0f 0x2f326fac3851122 0x37f614d81cb0502)) (q (w 0x3192705c0e90201 0x354331888509e2 0x10840c48b3919ce 0x228c33c885f0c1a) (w 0x13c47144e3f819e 0x19403480fd0d9e 0x1052714c0cf10be 0x164c6cb84670a6a))) (q (q (w 0x38a40e7834f0b22 0xe14448885f1c7e 0x1c6438f8e310626 0x37d440a800f174a) (w 0x38c643b860d063a 0x207c32581931b3d 0x228c43b8e31053a 0x5ac71185eb0bfa)) (q (w 0x205442f860d02da 0x22bc18e87fb1bea 0x2bdc23a4d9f9086 0x1c7c3ac8a19082a) (w 0x2f4c5d685931b2e 0x192c1a7825b04aa 0x367c14d8dfd0c8e 0x18344578ba5063a)))) (q (q (q (w 0xe14448867910be 0x37d440a800f0626 0x186461a87fb1086 0xe1444886790c2a) (w 0x17fc0f444758626 0x1ccc0b4807f0c33 0xa0414b81a50536 0x75c23a82cb058e)) (q (w 0x20541c288910cf2 0x361c42183131bea 0x27046c344759086 0x11d441683851122) (w 0x6f414d44759086 0x2bde1aa89c50eb3 0x30d66c480110de1 0xa6c02980bd0066))) (q (q (w 0xa0c51388cb138a 0x13ec1f684e49b0f 0x13c401e839e87db 0xf620d80ff01f6) (w 0xf409c81511ca1 0x16dc2d983ed10ee 0xa7414d80cf02d2 0xe14448800f0c2e)) (q (w 0xb2c40a828108ea 0x224433c8ddd1772 0x4f400743ed870a 0x164c232863c9773) (w 0x3c0eb86151772 0x54418583629773 0x2ee60eb8bb90f46 0x3c4cc813d0f45))))))) (q (q (q (q (q (q (w 0x1945ff4d9f8272 0x139407e85b70742 0x36c442849f09e2 0x367c43b81390c2e) (w 0x37d61c28891019e 0x1c643908e291c11 0x22bc451831f0642 0x18346fa86710cea)) (q (w 0x21dc09c88150ff6 0xe1444880cf1b3e 0xf9c1c085b68c1b 0x21dc306847300da) (w 0x224400786171b3e 0x183606787fb070a 0x11940eb86150c79 0xd2c007860d0b26))) (q (q (w 0x5b40b583131772 0xa0c513829b02d2 0xfb44168bb9102a 0x18363fd84750626) (w 0x2ee623a83131771 0x13c42c8853b1109 0x33c07d81010272 0xa044a9807f053a)) (q (w 0x19e416382cb034a 0xe144488313001e 0x367e5dc88150c1a 0x3fc27880db1109) (w 0x34626fac0cf0272 0x5446934dfd89f6 0x37f443b84730f46 0x33c0078df50b26)))) (q (q (q (w 0x367c4168a271a4f 0x11d430683851122 0x11d2306cbb9102a 0x13ec68a4bb99c1a) (w 0x228c33a8dfe9b3f 0x18540c481911beb 0x38361c288910c2e 0x360e0eb80f91b05)) (q (w 0x37d250aca15001d 0x18544e28e070312 0x37d61c288910c2e 0xf607f84fb0079) (w 0x38cc01e835f1be5 0xa7414d80cf02d2 0xfb419988af1466 0xe144488df5105a))) (q (q (w 0x20543fd860d08ea 0x37dc165403d9772 0x16da1f6c2811466 0xb1c0d28953008e) (w 0x2212457c6790c2e 0xcc44574a15942a 0x3ec2788a14915f 0x254c1ae807f09ca)) (q (w 0xb1c6ee81a5034e 0xcc46fe86790842 0x349c1508169115e 0x20b2150c67907da) (w 0x224442f82a11b0e 0x2ee440a860d070a 0x2d0201ec475007a 0x6240c888a30cea))))) (q (q (q (q (w 0x3342150c6170c2a 0x387c00743ed8a62 0x17f44d6447585e2 0xf6510803c8c1b) (w 0x2c1a30bc4fb07d5 0x38b40488d8b01ee 0x75c20d81ff01ce 0xf42a883851122)) (q (w 0x96c3d182ad051e 0x2ba41ab835905e2 0xa3c16782cd0626 0x1fec1c288910cf2) (w 0x192c2e588a281ef 0x138415f83a1077e 0xe1444884fb0542 0x387a0ffc03d0aa2))) (q (q (w 0x732150c00f095a 0xbc423c441b9c1a 0x22444e0800f0f47 0x3dc41682a1070a) (w 0x34c207bc843102a 0x193450042a18282 0x210c07b88a399fa 0xe143ed40f7801e)) (q (w 0x54472785948fb7 0xd92457c00f0272 0x1cca4a9c1d70616 0x30d2399ce2d1272) (w 0x12e43268499070e 0x14ec1c2885f0966 0x19420d485f801e 0x12c42f80cf01f6)))) (q (q (q (w 0x38740b481850e66 0x7fc43b88af095a 0x1f6c41689530626 0x1fec185800f0a76) (w 0x154426d41ff81ee 0x11d623a829c8837 0x106c416828301b6 0x12b407b81ff102a)) (q (w 0x265c1e740f7807a 0x8141a48e2f0fba 0x127c21284210412 0x2244278855114d6) (w 0xf3a0ffc03d070a 0x376c26380fd07de 0x19d40ff81470842 0x13c446884e109c6))) (q (q (w 0x154407b8885093e 0xfbe01e83851122 0x1f74087805f025d 0x7fc0a383ef01c6) (w 0x138427188d10cea 0x3dc442849f09e2 0xe1444884250412 0x18ea07bc03d0aa2)) (q (w 0x18542ca84650bfe 0x210c09f80f703ae 0x3ea0ebc00f0a76 0x17409741ff9c96) (w 0xf42a88e411b06 0x3840878e2d01ee 0x75c0a384250412 0x21dc45781fe87df)))))) (q (q (q (q (q (w 0xe1444883ef1b3e 0x3c29d80f703ae 0x69c30b83ce83ff 0xcc4163814709d2) (w 0x108433c8a010926 0xf42a883851122 0x205407b81d7001e 0xa0c23a400f83fe)) (q (w 0x7fc40a80db095a 0x20b44a7800e83ff 0x3e07b81d703fe 0x75e2108e0f079d) (w 0x1e471788db0691 0x138c468867503ae 0x127c2788a6b09c2 0x81407b800f110a))) (q (q (w 0xe1444884250412 0x1b3a007c03d0aa2 0x764007403d81ba 0x14402b81ce801f) (w 0xbf471e40f7876a 0x15cc5c141d786b6 0xd64089835483b3 0x8166f78d5083ff)) (q (w 0x3bc104c0f10db1 0xe161d884d48693 0x10541c4851317c5 0xb541aa43ef8e76) (w 0x193a20dc28d05b2 0x354426844218a2e 0x11d61a28d58884b 0x38f42af8de91785)))) (q (q (q (w 0x158230ac71909b7 0x14cc3a647338eba 0x13446cb8591088a 0x20c23edc4950b26) (w 0x2d5447388a715e6 0x206c0ec88468fbb 0xc2c3ee47fb907a 0xb6414647dd8ff6)) (q (w 0x205633b89ee8ff7 0x7340e8822d0339 0x210e02b81cc905b 0xa3242fc339176d) (w 0x1aca43bc17303da 0x672442c6a50d0e 0x35a40b981cf03d6 0xc9c1a94891905a))) (q (q (w 0x5cc0f681eb042a 0x170432743279ad2 0x22be21585948b83 0x234634585c50d69) (w 0x35a45e9834f039a 0x1abc1aa49398e0a 0x170c0b9864f042a 0x24e40e781d10836)) (q (w 0x112c36a8d910e0a 0x16fc16a864e8837 0x38f43458bc306ae 0x1ad249cc25517a6) (w 0x1da432749538636 0x1c2c38288909383 0x36424f7c6cb0daa 0x63c20a8a158706))))) (q (q (q (q (w 0x292c46382c50c1e 0x112c4fd855d0636 0x7324fdc49509aa 0x1c140c88e091ad2) (w 0x20c2510c6d51b22 0x35a40e74ae991ea 0xf5c3634b41839a 0x19cc4534bb7805e)) (q (w 0xd625dcc2cd0cee 0x2e945e981d783ae 0x203c0ec881897c7 0xbec1514d279002) (w 0x360e2e286b89a63 0x24ca6c3c0230f2d 0x1b541464d8b875e 0x6400f8d869b3f))) (q (q (w 0x37be21586c69b0f 0x52462d8a4f0ef9 0x5244924df38176 0x18cc1a3872e9beb) (w 0x76443d4df78cde 0x2c7c44f4dfd9042 0x122c1fd4e0d904e 0x35c44234e0f8be6)) (q (w 0x16fc3274d71921a 0x103c28b8d8f076a 0x224409d80709c3b 0x38744f983af17c6) (w 0x1c2439e87070dc2 0x30439a873b0e72 0x10bc00386c70712 0x22425f1c4d100aa)))) (q (q (q (w 0x1c6c3a686ff0e1a 0x1b6407788909c3f 0x388e20a87070e26 0x38a61d183d70752) (w 0x1b1c41b890d1be5 0x193c15d8b409be7 0xea429b8e229c5b 0x200c6f983a307ae)) (q (w 0x22426f9c055085e 0x57c0ae86ff0e26 0xf5c1d4864f1c47 0x245c48c8be30182) (w 0x38be2688055000e 0x1c36380ef17c5 0x38a42688055085e 0x10bc0038e2f0a2e))) (q (q (w 0x20f25f1c4d100aa 0x1c5f18df39be6 0x2f8e24a84d1116a 0xc4c33b8d83107d) (w 0x62414782c7059a 0x304660885d89b07 0xaf40c8883f0bde 0x200c41b8d831036)) (q (w 0x62424a84d10742 0x67470e8d8a9b07 0x1c5438587190e2e 0x292c64686b8833b) (w 0x2f4c3a2819d0636 0x8b46c18ba504aa 0xbc01b81d1039a 0x1c5f18003070e)))))))) (q (q (q (q (q (q (q (w 0x12542688055085e 0x19446c419d916a 0x145c32785c31682 0x1c1c24a83af13e6) (w 0x142421783890e76 0x7cc5a747179bfa 0x96c09d868f064e 0x55c20780710c9e)) (q (w 0x125438b83b51122 0x1b1c07787390182 0x1c24396800700aa 0x1b8438387350e7a) (w 0x383421783890e76 0x1c36380ef1a4e 0x387a193c055085e 0x304711864f0a2e))) (q (q (w 0x145c71646e193de 0x1054384c15d0e0a 0x1b8407786d90daa 0xc9c1d183d70752) (w 0x10bc00384951be6 0x233440c432780aa 0x2d3e37780f28e5b 0x3ca5f1c0071aa9)) (q (w 0x20b438886d78dae 0x15429b8be3075e 0x193c3a2815697c7 0x103e2078517076a) (w 0x229c43d890f1c1d 0x17bc5504517919a 0x145c438889f112e 0x7340c48be30322)))) (q (q (q (w 0xc1c3802f006e 0xe0429888b5064e 0x125426883a1085e 0x5cc0e5419d833a) (w 0x6444e986c6864f 0x371228bcbb70752 0x33224e9c3870746 0x67425a4aa18a12)) (q (w 0xdb20cec4950966 0x32360aa8be38616 0x24926aac30b0d4d 0x3554407880912d2) (w 0xea41a585311b17 0x362a6f9c49509a2 0xe8c3704d8b8696 0x14c424a8d8b070e))) (q (q (w 0x236a370c055085e 0x250440788090a12 0x1cd40af864f0d0e 0xf5c5db83890182) (w 0x37cc3708065005e 0x134402a842f0a62 0x36f20afc8b5092a 0xaec2078741089a)) (q (w 0x1b1c01b81cd057a 0x1540778517176e 0x1b54384440f885e 0x12541c389d30db2) (w 0x1540778517176e 0x57c20786e1885e 0x57e45a849509a2 0xa3c16686511281))))) (q (q (q (q (w 0x29c400440f95d2 0x1f72053c40f1032 0x1ce41c48d270752 0x73401b8d690e0a) (w 0x1c5c44f440f839e 0x30469388f50fba 0x103c01783d7176e 0x14c400380a70312)) (q (w 0x29e1a58055085e 0x103e64688f5113d 0x206428485730a59 0x934207880f1012) (w 0x2edc363803703a2 0x57c05380ef0dc2 0x1542178531000e 0x67445a849509a2))) (q (q (w 0x29e24a84b3096a 0x2e840afc8cd1159 0x67624a84b30a62 0xaac1b3869512bd) (w 0x103e185894117c6 0x24ca053c19d014d 0x3ca0cec3af031a 0x25244f986f50006)) (q (w 0x1b86299842f000e 0x16b4384c5ef0b61 0x12cc29d80a68e2f 0x3c57840a7892a) (w 0x2ba60d785da8fbb 0x19443438bbb0595 0xcbc0b1820a95e3 0x3c16582cd0652)))) (q (q (q (w 0x14dc29f8dc4976f 0x362e1d18be381b2 0x14c40038925106e 0x134402a80a7017a) (w 0x5245d088b5092a 0xac5d94dbd907a 0x37ce06c89189767 0x37f6015803303a1)) (q (w 0xc6c35c844d17c5 0x134402a80bd000e 0x383e5d088b5092a 0x2f46fe86d717a5) (w 0x383c36bc91900aa 0x1c6de8ba1174a 0x134402a80a7017a 0x35c26dec8b5092a))) (q (q (w 0x20f442085311b16 0x134402a80bd000e 0x37ca6b8c8b5092a 0x134402a80bd000e) (w 0x193a6c5c8b5092a 0x371a6f9c6130c22 0x1b5408d8115115a 0x14c44664e1d81b2)) (q (w 0x2f8c1d7815c9c3f 0xae43b48df30c9e 0x45424a8353062a 0x1b5436c85370236) (w 0xd4e02a80bd01b2 0x15405e8e1f1c39 0x1c45a849509a2 0x29c6de8d711b16)))))) (q (q (q (q (q (w 0x12bc1858abe9b7b 0xa640538dbd092a 0x134402a8918957f 0x2762711c0071c3b) (w 0x12c403283d7121a 0x274a714c49509a2 0x5741c1864f0d12 0x7340c88d830576)) (q (w 0x1c1436c84b11ad2 0x125426880550daa 0x5247148841116a 0x274c1c44d83907a) (w 0xd405e86d90e76 0x1540038abf0962 0x29c45a849509a2 0x2852716c8410532))) (q (q (w 0xaf44bb8e2d080a 0x38a46c181cf1c12 0x154711883d0292 0x12c401a800709a2) (w 0x29c45a80bd157e 0x7fa50ac4950532 0x2e845d2831b17a6 0x38a61c184149b07)) (q (w 0x1b547118d831429 0x2afc2588035017a 0x12542688055000e 0x285614c80a7116a) (w 0x1c45a84951c39 0x9461288718957f 0xa4c15f810f1995 0x5a415882810522)))) (q (q (q (w 0x1ec3c34d838396 0x3fc07d817f0a1e 0x30646468147080e 0xc2c15682930566) (w 0xa4460b817f801e 0x19ec1858c19055a 0x29c06784cd095a 0x28560078a150532)) (q (w 0x2d044e982bd12ed 0x15436a87050706 0x387645a849509a2 0x388e0b582f90545) (w 0x298e00380dd14c5 0x2f402a80070dad 0x19470e46d7974a 0x113401a80fb1b22))) (q (q (w 0x383c35c84b10292 0x2f436b831b1496 0x204c4078803019e 0x15450a8007014e) (w 0x1b5e45a849509a2 0x383e0b582110545 0x1adc22686890829 0x1c48c4e2d8d72)) (q (w 0x38c617886a69c5f 0x14c455f8287053a 0x25da55fc4950966 0x1b1c45f89d3063e) (w 0xa0c077892702d6 0x10bc45a84d100aa 0x2afc24a84b3096a 0xa8a4bbcba1000e))))) (q (q (q (q (w 0x14c44bb816d1c62 0x1b5a4bbc4950966 0x1b5e36b897701b6 0x12c24f7c03513dd) (w 0xe8c1d489ef17c6 0x3ec28480651012 0x134402a800701fe 0x2f40678813092a)) (q (w 0x17f454d4abf916a 0x38c62db85b90b5a 0x142424585fd07f5 0x13441eb8e1c9c67) (w 0x1945104e1d892a 0xe24284840513b2 0x1b6439d8e1d1012 0x15400384af006a))) (q (q (w 0x2f4409849509a2 0xd2c4b48abf116a 0x285436b80a7101e 0xe8c49288088e77) (w 0x134402a800717c6 0x22d405e8813092a 0x25a439d84b10a62 0x285424a80a7101e)) (q (w 0x20b236bc6d70696 0x246239dc3d70752 0x34f24ecc05501ba 0x28560e880ad815a) (w 0x22fa55fc31f1745 0x25da71fc28302d6 0x67236bc6d701b6 0x1c64386882d0a6e)))) (q (q (q (w 0x18a0cec22d1c1e 0x38746f7470d812a 0x1c29d84b10b1a 0x125426880551742) (w 0x25de6c588b5017a 0x14e435c844d1365 0x12c45a482bd0322 0xd40198dfd039a)) (q (w 0x29c6c589770056 0x125426888b5000e 0x1ada4bbc6d71742 0x25da4d9c68b05a6) (w 0x1b5e36b84951402 0x272a4bbc3811649 0x272e2f586250b5a 0x246239dc73b0d8d))) (q (q (w 0x25da6f7c00702da 0x1cea4bbc53102d2 0x12d421786cb0e16 0x125426880550966) (w 0x6740e8473b916a 0xa1439d802f039a 0x10bc0038977053e 0x134402a84b3096a)) (q (w 0x5620cec8b5092a 0x27020acc3a30752 0x1cee1d181590e92 0x1a3c4bbc1570c9d) (w 0x27cc39a8739075e 0x14dc17b873b0712 0x6740018287053a 0x12cc25a842f000e))))))) (q (q (q (q (q (q (w 0x14c40af849509a2 0x1b5c24a80a70966 0x67612b825082bf 0x732128c5fd0b71) (w 0x1c640ce822d1a7a 0x27ba12bc0070d9e 0x2762347c3a907ae 0x276600389c1817a)) (q (w 0x73a054c0a904bd 0x276426840ad815a 0x27be4098be293b3 0x38ba707c2f506ad) (w 0x362c0af4e1d817a 0x2b600380ac82bf 0x10bc4e981570841 0xa0c6f984b3096a))) (q (q (w 0x1b1a210c3a9092a 0x390625984b5085e 0x249a723c1911065 0x3902725c0dd02da) (w 0x392c36a84950842 0x38a671484b08843 0x2852210c0db0841 0x1c2104a15800e)) (q (w 0x273a210c0f101de 0x16dc329816719b2 0x336600786a11c62 0xaec2588df317c5) (w 0x38c60e881cb07ae 0x22644098c8d1081 0x34f409d81229c83 0x10142048a210212)))) (q (q (q (w 0x12541a984b10d8e 0x3c407786cf0dee 0x4e407d4e4d800e 0x12c4363842b015a) (w 0x24c5f1819100ca 0x12542688d911442 0x3bc36786e7019e 0x393e00388b501e2)) (q (w 0x193a728c66f1525 0x394e15f82dd85ba 0x5fe41e817f101d 0x193c0a182df0245) (w 0x2ac15e82bb06aa 0x12c41eb83d51682 0x7ac0f7809317c6 0x38c40b98215042e))) (q (q (w 0x1b3c37e86f70dce 0x7be00386d50e0a 0x193c5e9868d13a5 0xe0c5a082bb1be6) (w 0xd2c6de84b107ae 0xea40ab81ef0e0a 0x29c1d180070daa 0x3bc07884d10842)) (q (w 0x1b9e24a815f116a 0x84c718c1430245 0x1a3438c819d0422 0x62c15d864f05be) (w 0xf5c1c189d31682 0x1b9c7208be30962 0xea40ab81ef049a 0x134421080a70746))))) (q (q (q (q (w 0x1b3c37e86f7092a 0x1c07786d50e0a 0x7be0af88b501e2 0x1c6421982151c99) (w 0xc5436381cb1be6 0x12c415e82b90632 0x1b3c24a835303fe 0xae600380f101de)) (q (w 0x393c0c881eb064d 0x101420584331b22 0x1c1424a84d10d8e 0x3c400380ef0daa) (w 0x2e9c40941eb916a 0x193c0f6876486a7 0x28540ab82bb02e6 0x111422783af015a))) (q (q (w 0x14dc08a835317c6 0x7ac25885310232 0x1b6424a84d10572 0x1c07786d50e0a) (w 0x1b1a056c8b501e2 0x36f451084b1080a 0x1c1a5825b1a7a 0x7bc05680f101de)) (q (w 0x12542688421014e 0x46636b815f116a 0x2f7c15f82db0245 0x34f4052819d0512) (w 0x10cc6c88a210322 0x1b3c25786c7080a 0x1a4472840a5800e 0x32341d788191022)))) (q (q (q (w 0x2942588d7117c6 0x93408c8e4102fe 0x12b433d81ef015a 0x3c40778007099a) (w 0x134421080a7019e 0x57c36b88b5092a 0x134421080a701b2 0x29624a815f116a)) (q (w 0x292056c251106d 0x14ec052411994ae 0x15401a8e1c82bf 0x1cb44a088ec82ff) (w 0x163c09e8d3c83d7 0x1b1c202842b1442 0x1540bf8849000e 0x2f425884d1006a))) (q (q (w 0x29c0528495116a 0x3562052c15f0232 0x46640880a78672 0x57e24a8e1f0965) (w 0x1a9c1788a731649 0x12d4298838102ff 0xae624a81ef8966 0x10861c183ab13a5)) (q (w 0x2c744e382e11269 0x16c40b082230ca6 0x1a4435085fd04a2 0x1424658444f801e) (w 0xae606d82b88b1f 0x732346c0511085 0x1a3426a8053009a 0x1a7c3498d848d1b)))))) (q (q (q (q (q (w 0x52467485a308fa 0x16dc020836e8daf 0x5940b182c88083 0x1b9e5c1881a86df) (w 0xf9237bc065039d 0x2c14e46fd80d2 0x5ac17f82a28017 0xb0c0c88d909087)) (q (w 0x24d63578a529093 0x250616182c10322 0x37fa424c4cf1091 0x274e33785ad0c4a) (w 0x28861d5806907c5 0x135457283d71121 0xe2436c80c11123 0x158446884d494a7))) (q (q (w 0x1c9c3ad86ed01e6 0x1c3a48711105a 0xd5c05448d1839a 0x23442c3858911e6) (w 0x7440f681f305aa 0xbc018828d0ff6 0x1cd45298003006e 0x105438287110e4a)) (q (w 0x146400387490e36 0x125425984b5085e 0xbc387882c8063 0x3cc48c86f1006e) (w 0x114426a85c70182 0x192c00380310896 0x21da018c495096a 0x111c37e40a98e0a)))) (q (q (q (w 0x1ce43a483890896 0x24000868d0152 0x12d428c842f0062 0x29400384950966) (w 0x1f7434f40318572 0x2a63ec86a7061e 0x20ac24a84b30a62 0xc601882b91026)) (q (w 0x1a7c3f187dd1061 0x14c469388cd187e 0x1a540b089e8851b 0x1a9c34f8b251bc6) (w 0x5843ee42d5801e 0xe0461f869f164a 0x300a37ec5310de3 0x168c0c2848708fa))) (q (q (w 0x1a7c0a48b250d26 0x3c1c085310dfa 0x1bf437888268dfb 0xd2c1c0853105aa) (w 0x96c09d81d685ab 0x1b6405d82d483af 0xb56003842f082a 0x2f4c2e28e3d1785)) (q (w 0x7440e684d504aa 0xdc01780f3105a 0xb52079c7110006 0x1c9c37680f30aa2) (w 0x2942af84950e92 0xae4146842f000e 0x29428c80311be6 0x3ce24a84b3096a))))) (q (q (q (q (w 0x2d041c487390e09 0x1354026805307ca 0xb56000844b088e 0x1a45a0805309a9) (w 0x1d244f987050756 0xb2a37ec00105aa 0x1a7c1988dd50ca2 0x206a387c8011006)) (q (w 0x14c438786f11aaa 0x1bc624a84b50966 0x1bc2387c05d1915 0x12cc21786fd01e6) (w 0xc46f984b50a32 0x125400380a50572 0x7246c3403194aa 0x206439685430a96))) (q (q (w 0x2242079c00f101e 0x1bc605e87050e22 0x3c3e8844f0f85 0x1c9422788208e4b) (w 0x246434784d48e4b 0x1a3e01a8007092a 0x16dc32981671581 0x2f24347868d02d2)) (q (w 0x34c1c084950e4a 0x1a3a392c00f1a4e 0x163c0b4887b0d1a 0x20c444f814913b6) (w 0x34c39280cf092a 0x125414684b11a4e 0x1bc4347428d8aa2 0xd41c186fd0e92)))) (q (q (q (w 0x1e3a347c007092a 0x168c674846515c2 0x202434784b10a62 0x204c2a884950b1e) (w 0x157c2ae880f0292 0x1a3c4f946f1851a 0x1a32392c035000e 0x2fc6cf89db02d2)) (q (w 0x33c00381f71be6 0x1fee32c85b083ef 0xed420d893903a1 0x1cfc0eb84d500e2) (w 0x1b2c36a89190dba 0x34c0b4868d0d92 0x157c0678007055e 0x1a3c24a81f7051e))) (q (q (w 0x157c24a803503ee 0x163c41040718aba 0x20ac413868f0292 0x157c2ae855100e2) (w 0x106e0698be280e3 0x1b7615781690d1a 0x1c14780cf092a 0x14c405484950962)) (q (w 0x2082054c4950962 0x5242c7841b1442 0x1c054882b104e 0x2a624a84b10aa2) (w 0x2a236ec28f0db9 0x1bc4146855f00e2 0x1a3c58880fe80e3 0x33c407881312d2))))))))) (q (q (q (q (q (q (q (q (w 0x52448680fe8153 0x2c9c420883d0d1e 0x1b0a054c0cf0152 0x4d41b580af08b2) (w 0xcc407d85a3058e 0x203c400880312d2 0x206c42086dc815f 0x12c429880af164e)) (q (w 0x1c24a80710152 0x157c2ae80cf0aa2 0xc415c80a5051a 0x20645c1880080e3) (w 0x278a054c5590aa2 0x7dc057c7250856 0x12bc2a98557092a 0x20ac05741f7806a))) (q (q (w 0x154c2ab84af03ee 0x7de29d84b0815f 0x2be0548495015e 0xa365cb8b1f108d) (w 0xa3440d8b550c01 0x156406780a9015e 0xae4052803100e2 0x75c674878e8063)) (q (w 0x524396855f0e92 0x204c40785310aa2 0x12cc25a842f0a32 0x186c54f4071892a) (w 0x1b044088a9b0153 0x1a4454983390cde 0xb040ac8e2a815f 0x1b64077828b09aa)))) (q (q (q (w 0x2bc40c855f082a 0x14b42848809070e 0x204c37e80711006 0x14642a88007101e) (w 0x12cc25a842f0a62 0x18cc4e34071892a 0x229a0ebc9cf0cde 0x2a7c466828d993a)) (q (w 0x3312300c44b08a2 0x168a347c601119a 0x1b5e0a486d7090e 0x2f4a36ec0ef1685) (w 0xbc0e8825509b6 0x10543ba86d9006e 0x136e2af86fd0e92 0xc6c52586dd16f2))) (q (q (w 0x20fa347c3810d1e 0x23d447387b703ae 0x180465d41d7801e 0x1b721a9c00706a6) (w 0x1352378c28b1c56 0xbc0e683b50576 0x193c36c8037070e 0x157c24a81570de2)) (q (w 0xdc01781cc8e4b 0x1a7a416cd370db2 0x20b40c887250d0e 0x1d2439384150e7e) (w 0x157c00384950dfa 0xa040a4840e8e4b 0x1c946f988991082 0x1464038868f06a6))))) (q (q (q (q (w 0x12d421783810a62 0x3c00384950966 0x20644e9881080e3 0xd42108d9086a7) (w 0x1a3e5938846881f 0x3c0aa830906cd 0xab432b8b3a8613 0x20f4690830b065a)) (q (w 0xc22392c00f0f9e 0x19bc07943098616 0x21de40c83d31536 0x63c448c0511681) (w 0xfbc363870711a3 0xd4409800710ee 0x25da43bc07101a6 0x1bfc5a081910576))) (q (q (w 0x3ec36486d500ca 0x146c43b84d501e2 0x33c00384950812 0x203c0a480d3006a) (w 0x224426a487780e2 0x1c0436580f1031e 0x1d6c43b85608e03 0x1c401a80d30e02)) (q (w 0x361a43bc495000e 0x152c2a188770886 0x21de007880f0e5a 0x16b41c187091011) (w 0x1b74525881109b6 0xe0443b855d0636 0xc44098007092a 0x26f226dc2b9014a)))) (q (q (q (w 0xb1446381890c36 0x1c2618d83a1099e 0x142403283e31011 0x204438480ff01f6) (w 0x12c4298872d1496 0x1254407814909b6 0xae40188071019e 0x6441da44db814a)) (q (w 0x1cd4468882d0e7a 0x104c1f783890e0e 0x5a466c43ef8812 0x193c1448bd303a2) (w 0x1c36c86d502ba 0x34c34880350702 0xf5c24a8ae50756 0x1a665e486988e13))) (q (q (w 0xfbc57287090519 0xe040038495099e 0xa3628d8413006a 0x186c32589d50d81) (w 0x1c260c88a9f0b96 0x194c0b38c2b141d 0x5a40b9820d0b6e 0xa2415d8bd30396)) (q (w 0xe04384815d0c9e 0x1b2437f86d50db2 0x1a4401a8007017a 0x26dc2db473d801e) (w 0x16b414482bb17a6 0x154439e48778c9e 0x135407882b9014a 0x25c4e7473d892a)))))) (q (q (q (q (q (w 0xc4c12a81351b06 0x1b415f8e470f4e 0x6442e58b410c96 0x224600787e3019e) (w 0x2244453815d10ed 0x1bfc39e889f0292 0x1b6436486d50d8e 0xa3426a80bd01e2)) (q (w 0x104c20485110a36 0x2942a88007092a 0xa3601a83810572 0x32ec209c3830769) (w 0x34dc26a8df30322 0x1d0c00480ef017e 0x15843ad875d0e02 0x2940038495051a))) (q (q (w 0x1e12146c0350572 0x6401184270d32 0x3c2a58543003e 0x1e7c0a280fc8d33) (w 0x1a645b3473d8a1e 0x1b439e854b0a86 0x1b1c1e98d5d00ca 0x180426a8a9f017a)) (q (w 0x1014225845105aa 0xe0401a828d0886 0x125426684ad0cf6 0x1c40678551000e) (w 0x136c05282b90062 0x233429f8cc4851b 0x136e28985310896 0x15843ad80d90e01)))) (q (q (q (w 0x136c26a80bd0a26 0x1c424a80070962 0x227c6fa887a8c03 0x180422383df119a) (w 0xa34258853109b6 0x29415c8031092a 0xb140c786d8851b 0x136e18d86dd13f6)) (q (w 0x37a430a86130d69 0x1b540ff824f04aa 0x1db426d80f10d9e 0x1c24a80350e02) (w 0x292c18d86dd0abe 0x46c08a835689b7 0xc6c26d84b10237 0xc41468071092a))) (q (q (w 0x20fa146c0a50572 0x274c26dc7d30612 0x6241a9868f0e4a 0xf5c36486ff1682) (w 0x1d6c2b083ef0756 0x154400384950e02 0x1806347881886a7 0x33c01a80d306a5)) (q (w 0x441f7873286a7 0x6441d88ae51a6e 0x1c24a84cf06a6 0x4644014353806a) (w 0xfbe3378b808233 0x1b439e811909b6 0xf4c15d8b4100ca 0x102428d86c70c9e))))) (q (q (q (q (w 0x1d6c0ae86ff0ac2 0x3c438086d90d92 0xd4c26a8709017a 0x1c24a84cd095a) (w 0x33c30080350aa2 0x2be05788028233 0x152c213830916c5 0x1cf405781d70a86)) (q (w 0xf4c6ae806500da 0x135438480bd0d8e 0x110c202844b05aa 0x133425686010232) (w 0x33c2a88007092a 0x327440840af806a 0x75e007832c8233 0x261a105c00f0415))) (q (q (w 0x3c19542d5801e 0xcae00789508613 0x27aa196c00f0f15 0x3c5534353801e) (w 0x136e007895e8813 0x2c2219ec00f0679 0x3c589451b801e 0x185600789ce8ac3)) (q (w 0x2bfa347c00f141d 0x3c00c4699801e 0x7e007801e8033 0x1f42011c00f0045) (w 0x3c4834725801e 0x1cf60078bfc8e67 0x31ba3a1c00f17d1 0x3c60b475b801e)))) (q (q (q (w 0x1e2e0078a2a8ebb 0x31823e8c00f1605 0x3c19b4877801e 0x22460078bce866f) (w 0x4da0a5c00f0295 0x3c5464137801e 0x23a600788e891e7 0x101a47ac00f1b29)) (q (w 0x3c4d24407801e 0x24e60078a22920f 0x21824a8c00f1ae9 0x3c6d84861801e) (w 0x257e5938840801f 0x2e340ce820f0e41 0x234407b82890e06 0x103c2108d4f0d1a))) (q (q (w 0xd424a87010e7e 0x1d14209874892ef 0x25dc00486f102ae 0x1c24a811912be) (w 0x157c2ae8381019e 0x19ec03880af099e 0x12c429881ea8827 0x125430080af0d22)) (q (w 0x1c4067828d0cf6 0x2be05282b90062 0x3c405e800713dd 0x7ac4af8be283d7) (w 0x1c26a80bd01e2 0xae403880cf051a 0x12c405280af0abe 0x106a0f5c4950062))))))) (q (q (q (q (q (q (w 0x231a378c0071442 0x1a1c310864f056e 0x1d1434f83770eea 0xed40e68b8d0e7e) (w 0x401580331bfa 0x2e341078718930f 0x234407b82890e06 0x364439f8d4f0d1a)) (q (w 0x1c37889870e02 0x12c429880af0abe 0x257c0f584cf092a 0xc403880cf051a) (w 0x1c406980a50572 0x7ae05280310572 0x11944048ae10dad 0x25a429685a30a12))) (q (q (w 0x14c40f5880f1006 0xae42a884950962 0x6720f5c0a5051a 0x1b3c69e81c316fa) (w 0x84471841c3800e 0x1a2c16f8257033a 0x70c5a082bb0c9e 0x4437c86cf1ad2)) (q (w 0x95e00386c90dfe 0x1c7450a81130435 0xafc0c581bf0126 0x1b54327868b0d5e) (w 0x2e54056421b800e 0xa0415d81cb02d2 0x48c05581428a5b 0x22fc0c582150126)))) (q (q (q (w 0x1a2c16f81d1039e 0x95c296864f0436 0x10ac1c184310866 0xe04067895f082a) (w 0x4437c86d9095e 0x4640038035017a 0x1b6437286fb02ba 0x135405e80f10e02)) (q (w 0x7ac1c080350826 0xc40388007092a 0x157c2ae828d0572 0x2a7a049c0a5015e) (w 0xa0442482bf0d62 0x5a4056830b0562 0x10541c181c30396 0x1574067828d12be))) (q (q (w 0x20b41c080af0abe 0x2b0c36486ff1682 0x24c0c88d37000e 0x29415c8071006a) (w 0x163c40440ab8062 0x204c4b484150706 0x1c41680ab101e 0x157414682b90aa2)) (q (w 0x2b0c05280af0abe 0x2ae01880930322 0x12c420d895f1025 0x24c0c88ac30156) (w 0xa3406780af0abe 0xae4052849500e2 0x394a038c031000e 0x14b432740938512))))) (q (q (q (q (w 0x34f40498765033a 0x1bfc36786d91682 0x742049c0070d92 0x48c09e8d3d04be) (w 0xb7c0f682d702e6 0x62c15d864f0eca 0x4437c86d90126 0x10cc00386c90dfe)) (q (w 0x57420a84d50706 0x15642ab86d9081e 0x33c05280710aa6 0x1c0439184af0702) (w 0x1c15c8031006a 0x25dc26a4011892a 0xae424a801101e2 0x154c2ab8031000e))) (q (q (w 0x2102008c0a500e2 0x156400888ad14fe 0x2042008c0a500e2 0x24e401881910be) (w 0xddc39883250c9d 0x1cea055c73f0e8e 0xed41c1815905ba 0x13546f9818b0156)) (q (w 0x3bc05f8d370dba 0x125404980110012 0xc42a880070572 0x1c42a985590aae) (w 0x37c469e4011814a 0x155c20a842b0706 0x12bc05280710aa6 0x1b2437f8b41105a)))) (q (q (q (w 0xae40038d371586 0x24e01880350322 0x2ae3078517153d 0x34dc56180930816) (w 0xc400380110322 0x28d4038849503ee 0x1052008c071092a 0x1c36c813f115e)) (q (w 0xd3c07b4093806a 0xb1421583830b2a 0x3c40c786fd09aa 0x1254380873f0126) (w 0x155c01880070572 0x1c400880a50aa6 0x193a056c035095e 0x1cea057c3770ece))) (q (q (w 0x2bc39f83b50706 0x2fc36e84d5062a 0x1254056800901de 0x15642ab8031000e) (w 0x4405280710aa6 0x22b41f788a08013 0xd6415b864e815b 0x2be5b78bd30ed2)) (q (w 0x2b424a800903ed 0x2942a880710ab2 0x371c057882c8013 0x25243a486fd02ae) (w 0x12cc25a85890a72 0xae424a80ad0012 0x155c0188551000e 0x4405285530ab2)))))) (q (q (q (q (q (w 0xf74363400980e2 0x12c42ca8b410856 0x1b2429d813f0dfe 0x1052056c0071766) (w 0x12d429c882d0156 0x34dc56180ad0966 0x154c00880090322 0x125401880710aae)) (q (w 0x2600382b9014a 0x203a008cca30399 0x643cb40319c1a 0xb2c387813480e3) (w 0x2961478331058e 0x1e0a055c3190e39 0x106c25a40ad958a 0x640118782815f))) (q (q (w 0x8c00f8784817f 0xa0c6a740f78032 0x9e4590851a8287 0x21c305848282af) (w 0x5ec2ff8c8882b3 0x5ce208883082bb 0x1c6011801f00e1 0xd9c1b6826d03ad)) (q (w 0x6760bc85b2831f 0x36c3f241c38bfe 0x17fc0bc85b883d7 0x95e06d88188437) (w 0x5c00e81630159 0x2182056c02102ca 0x36c401425f868a 0xe7c03f81e8851b)))) (q (q (q (w 0xcac14888e8856f 0xc2c60c82b3055a 0x63c18288e885af 0x1ebc0c7c147128a) (w 0x64011877285bb 0xc96474836a85bf 0x12cc0678b2703d5 0xb5a0f5c009092a)) (q (w 0x285c16e42d79abe 0x18020f5c1eb05ae 0x23a216bc0cf01b6 0xcae1b683670652) (w 0xc142b088e90f75 0xb5c259432b8656 0xffa0f5c49503d6 0x30ac34742d79206))) (q (q (w 0x103e1a38cd487df 0x195c15684138c2a 0x10c63488bc907de 0x33c14688470f6e) (w 0x7ae0f58551119e 0x27604e8d130269 0x2962146cae513e5 0x83c1aa44338be2)) (q (w 0x66a28bc29b1b6e 0xbe438e452d8b86 0x21c50e458f85e6 0x17fc2dc46018a12) (w 0x1a361d584d48d17 0x236236bc1491491 0x58415746e5810e 0x1bee21886f182ca))))) (q (q (q (q (w 0x2cea0acc50902b1 0xabc30a8657068e 0x1c061a38cd68dfb 0x1a44381c4130d41) (w 0x154400487ab0ffe 0x12c41c080cf02ba 0xb1a387c4950966 0x35f2391c19f0682)) (q (w 0x2002398c66f068e 0x3c4146473b9146 0x1654049842b0232 0xe0424a813f01a6) (w 0x154c39d88a3006a 0x12cc258808d0aae 0x24e24a81eb0e1e 0x194c0f5c5ff0b61))) (q (q (w 0x3c434640f381e6 0x2407987e4851b 0x125438784b10702 0x125425980db0126) (w 0x24c2a88b828127 0x24c4ff88188127 0x239a049c4950e1e 0x14ec04940f38826)) (q (w 0x1a360bd8a1e8827 0x1c3e1c0817b0d15 0x24a39dc0cf12e2 0x5ec21947659c3e) (w 0x32ea3b3c3810867 0x351c54d45138a26 0x9bc10547698742 0x182c0f187bb84ca)))) (q (q (q (w 0xcde0568336905b 0x20fa424c6ff02e1 0xfac41b485f9a8e 0x14b43274861921a) (w 0xd0419d820a8a5b 0x22fe6a388a6915f 0x227c195c1550655 0x20c43f188470a76)) (q (w 0x104c434851291a3 0x144e3b280930a7e 0xb1c481c3410c29 0x1f8c2e681890d1a) (w 0x1b7c453844b08a2 0x20c400487ff051e 0x229a4afc7650a26 0xa043258b930dbe))) (q (q (w 0xbec4318cfd0d9a 0x2064289844b09aa 0x125441888d112be 0x21a400487ff0126) (w 0x52444f40938eca 0x21ea468c7650826 0x243e44f890f0dca 0x144c487870f1c75)) (q (w 0x104c3b280090ffe 0x211c17884088827 0xa0c06d8cfd053a 0x24c46884131032) (w 0x359a049c7650fc6 0x33c2c884138272 0x19ec26684ad119e 0x8f430a45138b0a)))))))) (q (q (q (q (q (q (w 0x12146e186a10c82 0x15e42c08b628ecb 0x1eec316863c91a3 0x1a8421b83070c2a) (w 0x1b1a4afc6910d3e 0x2f401a842b07aa 0x1c467858d0962 0x22d424a84d100aa)) (q (w 0x68404d806292ef 0x25de29d8976930f 0x104440749a58126 0x13443b38af8936f) (w 0x273e2b98430937b 0x257c2bc85811b81 0x12cc06787cf0df6 0x1bee00484950fea))) (q (q (w 0x33c4afc6f1139d 0x269424a86fb0966 0x16b454d84d08df7 0x12c41c081790b6e) (w 0x1a3c00487e5092a 0x1c045248a9b0cde 0x13442b98149019e 0x1f943d7880f0966)) (q (w 0x269400484950df6 0x2ba37dce1f0126 0x14dc24a83a30842 0x269617888e6815f) (w 0xb7a4e7c0db0df5 0x7c05f42df803e 0x1c4d286cc817f 0x12d425980550a62)))) (q (q (q (w 0x24c45a84d1092a 0x1bee37d8495139e 0x22fa194c3290415 0x243a45fc3a10752) (w 0x24c00487ff12ee 0x1d9c258490f8df6 0x1ffc48783a9114e 0x24c24a84d10012)) (q (w 0x243c1d1841b0df6 0x125445a80f109a2 0x5cc37d88690126 0x2437d87ff019e) (w 0xea421988a682e7 0x12d42688381121e 0x1bec3ff8093092a 0x95c0b9c1730012))) (q (q (w 0x17e442743a38df6 0x249c0b485b4909f 0x229c41885f10b5a 0xe0448783a9117e) (w 0x206426883a3096a 0x24c37d87ff02e6 0x3122049c009092a 0x20403d87730526)) (q (w 0x243f2814701f6 0x142407f4173819e 0x1bee62d8c588747 0x29543fa81550a12) (w 0x5ce00487e502e6 0x34dc36e82330335 0x243e0678b26917f 0x1b640778ae5117d))))) (q (q (q (q (w 0x29438887e7051a 0x15740a38749082a 0x1fda052c7eb0aa2 0x2ba146c3a9102a) (w 0x15414687e701de 0xe1c05288b509a2 0x243c25a84b3085e 0x1f940b987ef1bc2)) (q (w 0x2424a87eb0fd2 0x69c49040a58126 0x5ce0a78826815f 0x4c2146c19f0415) (w 0x25343be8815818a 0x287c54e8175115e 0x14b245fc28f0f6e 0xb0416186af0642))) (q (q (w 0x243e3dd81e68a5b 0x106e20d86d91c51 0xc0c30288e903d1 0x23fc181c50f02f6) (w 0x1334256878700f2 0x38404985590cf6 0x55a4bbcd7f01ce 0x25de4bb89a5828e)) (q (w 0x2944bb830b1831 0x364069841a92ef 0x273e03f80fa8837 0x27566a98c330efa) (w 0x24c2ac883d0292 0x22fc481894c93c7 0x384073877d0f6e 0x20fc0778ae4917f)))) (q (q (q (w 0x12d41c387670db2 0x1254467853f082a 0x206c049855f0aba 0x1df40258861117e) (w 0x278c06780e101ce 0x2944bb883d0292 0x24c2ac8551000e 0xdb413683088ecf)) (q (w 0x23a428d48bf85da 0x146e45f830d060a 0x1ebc40789691006 0x29404985590ece) (w 0xca619783288ecf 0x144a181c3030205 0x35fc05249038a76 0x1334256830292ef))) (q (q (w 0x1f3c3c380790cf6 0x30640ab43039206 0x77a181c30302af 0xc0a4f1c1a100f2) (w 0x25dc07080e70616 0xc0e3b380a5028e 0x5244bbc9031079 0x27a61818767014a)) (q (w 0x2756052830313aa 0x125443089bd0969 0x25dc2c289d5019e 0x1d9c052830313d2) (w 0x25de48189688607 0x1d9c0528903101d 0x200c4bb851b0606 0x2943b383030f5e)))))) (q (q (q (w 0xc0e0a483a2814b 0x1b3a1d1c2350335 0xa043f38d4f01de 0x2bba3b3c2ad06a6) (w 0x26543f349038cee 0xeac3fb819b1206 0x8ac38984d515ca 0xa3c67a87e692ef)) (q (w 0x14fc46749958502 0x18544bb84150836 0x13541d58995055a 0x15743d587eb092a) (w 0x1fd418187ef0abe 0x25de00480930ab2 0x1eac3f5891d0ecd 0x2bec1a487e68ecf))) (q (w 0x10543a687670c2a 0x1941f18383070e 0x1fbc4bb84cf01f6 0x1eac3f584950606) (w 0x5242af855d0aa2 0x2404985590fea 0x693 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,144294180267714720978730915843553859092484),(3,67),(4,544992735355641897),(5,1126020856678858772),(6,1148555359906676919),(7,1130504123328045218),(8,7010586963918794817544),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,657604719426961424),(24,1008875592206434356),(30,119989023840511190087385094),(32,1017921280006226061),(55,16712122581),(56,981897982156111924),(59,7674750854956036792455),(70,1491011),(71,123709488177287),(73,4649124500410815144021),(78,8191336267255999774855),(82,36573917221508354666922036),(83,17114652865),(84,8818012098223959105577),(85,122105418783589787358388268),(86,140200685887542),(87,1040435979809603753),(95,981897982156128310),(111,8560262142083443753129),(114,117110606307475),(121,1148539965535592610),(123,1035947774888738918),(130,972870438983204997),(140,107764219953204),(141,51131653275669),(147,138003609223383),(148,120960709206217),(155,9224362933788440174754),(161,391858251249393671),(165,7121298999747663904913),(171,8301904131263621832864),(172,123708548612265),(173,123709958062225),(174,107764287611028),(175,140193571708948),(184,1315075283132653572),(185,869294794445946934),(187,7084401001952498221200),(191,120959432826900),(195,810742502202318980),(199,140200685936802),(204,15089679871965743341574),(205,10847144907794660253702),(206,127558516842665),(216,819750800968704134),(217,1035927981531660455),(218,1035923583082487942),(219,1035927981128999046),(220,1035927981531652230),(225,15168020649),(228,140204243165391),(235,1148524020670759074),(236,17114603703),(237,33249297426088229165522985),(245,15168209065),(247,46734747541524),(248,130857387614409),(251,53332018872388),(252,127557309046953),(255,35738289045525),(258,252564251418715710793019604996),(260,123615875086332472095555588),(261,102266259734690),(269,13154754729),(292,120960709206197),(296,13490487460),(299,1144013269855019029),(302,14462468055461750177808),(303,1148518521837527202),(305,7674633757517434462344),(307,15101239484),(312,69825498669118),(326,6863013048721104756898),(336,436884902143926289),(347,574468258824028433212132106404),(348,5839167541),(355,12752183462),(359,135252682399925),(362,8302007725051375820960),(363,4381498186133613593810054096093224),(366,1148524019932536884),(367,981897982156013608),(373,972894631594926228),(374,12953567420),(385,15101141140),(388,106115691282594),(401,14462535618802949210158),(402,7121298998647011426464),(403,722988416932649641539545645060),(404,869299743725289634),(405,1013416031312748706),(406,127006345191596),(411,1148524020133789750),(414,1148522920622260386),(417,1044962119425343663),(420,30077191215913960650773932000047439937),(425,1107986125795115156),(430,1035941177416278183),(439,135252682399907),(443,26374619235),(444,887298196832829572),(445,896305396087570564),(446,950348591616016516),(447,124804368744580),(450,463918595878076423),(452,1459208065542299652),(453,1459212463857246212),(454,8302007727800893153481),(456,70125667467949770584162437),(463,954875284611965060),(465,10847185470977632165894),(473,12027664488512367419398),(474,12027736546106405347334),(475,12027736550504854511622),(478,135254628827351),(485,1035945575865450695),(486,963883583378350214),(487,1035941177416278150),(488,1035945575865442438),(501,118760746066080),(502,121502545199169),(503,9408965512753543741602),(508,123708548391072),(515,869298093988085922),(516,106115489874080),(518,1013428677710069956),(519,17114579119),(520,100617462030484),(521,74961665921338910543347745),(522,15053020595190753755202),(524,923326993851793540),(525,2150158272886847717547756346318854),(526,932334193106534532),(528,2150158273491421285300415744196626),(529,986377388634980484),(530,807167736690847856388574085126),(531,119860593524899),(536,1148539962918191252),(537,127006747828393),(551,140202632356036),(570,17114652855),(572,53330676531260),(577,8560302678878136598664),(597,981902380739747986),(603,1108004270019068111),(608,554003234286264358),(613,8117540287059636330629),(620,103908211408944),(621,105015844151461),(624,122060287959238),(627,999917878962151625),(634,136904768757975),(636,2048061),(640,972894627433259077),(649,51081580427684767418998869),(651,1338799984786681399450123550998534),(652,52232909922324),(653,1013416030373167264),(654,118210252169394),(657,9076816019291618558130),(662,48851704946348715154568486831868002310),(688,106115557081250),(689,311992929939422362203222278210),(711,14905446628856040955950),(725,99515802632276),(736,4501505510174120886311),(743,127557308915887),(748,1071984270166769830),(750,2089209),(758,140203705229375),(768,123708548628649),(771,1148545462221480112),(774,124259109773476),(778,103915996954786),(779,118210990252192),(780,96768365985928),(784,1648378493358686254),(785,311994441502525245713119985710),(794,1144045712428351662),(819,97311141642272),(820,15101141161),(831,1035941177416278159),(833,981901280825409620),(837,13154721956),(838,103366375415977),(839,9408947485157673500834),(844,1148518522441531554),(845,9076816018191838306482),(849,123709823844560),(864,140203706269886),(865,113260906021007),(867,22972247214609227875139588),(868,1751936540138848260),(869,1769950938648330244),(870,230282539526695494737429979142),(871,1787965337157812228),(872,414377898519330836),(873,1751958533056086060),(874,1823994134176776196),(875,123708548391060),(876,1842008532686258180),(877,945855437886095507),(878,47832917008403),(879,127005875388585),(880,17614238568164229386770481041924874246),(881,70125667499474967975755911),(882,123709555286185),(883,1148539963655585846),(884,972868239959949445),(885,7969952820925856006280),(887,3252503),(888,12148039828),(889,1540275),(890,3350807),(891,617050326775963686),(893,7969898762884705681448),(894,77077212206081183310954644),(896,140202632143008),(897,1148555358832599202),(899,3350821),(900,77077211823232327721869353),(902,891803995416363143),(903,12148088901),(905,3350823),(906,1769972931565568044),(907,15503794372),(908,1783483730447679532),(909,14352044320389790793794),(910,1819512527466643500),(911,1842030525603495980),(912,32038895664264827462058000),(913,12282355881),(914,1148539963052564642),(915,14499618272979467206722),(916,14794766178158820032578),(918,120958359683124),(919,140204243271870),(920,1148555359436914863),(921,1148539965200048290),(923,3252549),(924,3318085),(925,815244451286540373),(926,137451101601954),(928,2150187984958800258232302042628102),(929,9408947485158948569250),(930,3318087),(932,14942340130748496445506),(933,14295834771),(934,14610298737421724516418),(935,127008023060627),(936,140200686092433),(937,127005875388591),(938,262472305868950137102397882384),(940,2213848007116476194855),(941,1148553157863260322),(942,106115355779234),(943,118209647952019),(944,954875284611965093),(945,1013423728363954336),(946,9224416984681757974690),(948,60453043299803283929489460),(949,117110136520868),(951,19647332235249081842475045),(952,80273342496875),(953,756685010740740136),(955,140200484135007),(956,900800198816596040),(957,954843394345042004),(958,864771401797632064),(959,1143994578694602878),(960,963850593599782998),(961,819735405523927094),(962,1035908187637710950),(963,1008886589873487968),(964,127558449995952),(965,1148524019999588512),(970,118761551700173),(971,810728206269186100),(977,103910358917182),(980,127008023134409),(982,972895731307823287),(984,15101173948),(986,15101141125),(988,1130538761300140230),(989,102266461036706),(991,8523395679932774629508),(992,118211795869897),(994,1040449724912951465),(996,1794261),(998,66498890031610684440100996),(1000,1148544911525945506),(1002,77078097870495646521802942),(1003,9408879921819226218658),(1005,980480551227332701892322541600),(1006,1130504123932049570),(1008,999917328870719671),(1014,617050326306177060),(1021,16846225604),(1027,2150098844208105591415719610859524),(1034,999903581619527827),(1038,15570985156),(1039,2150098844208105591415721020260358),(1046,60755385385630143480086664),(1049,144296838723723621971026709771024144056324),(1050,1117012568181407864),(1057,29140078370836),(1060,1747420847360221188),(1061,136903963082920),(1063,1040442028130230441),(1065,990906280117174441),(1067,130857454805197),(1068,4685936918815998386255),(1069,99517144924307),(1071,7305775444934093750336),(1072,7084310920608866697280),(1073,46734747664437),(1075,1116972980930379896),(1077,959359089606967336),(1083,106115154329760),(1090,990895280638247006),(1096,65894390187793823386845316),(1101,270245118056210477),(1105,53332018733109),(1109,810742502202318997),(1111,105015642783906),(1113,463922444504809545),(1114,51682885672982),(1115,69825297276990),(1116,9408812373322977894598),(1117,3837386676579804168214),(1118,463922444504735766),(1119,869298093518241952),(1120,1071984270166614182),(1121,140203706269907),(1122,1802459),(1123,572017629976780822),(1124,51682885394454),(1125,34088551882774),(1126,2089180),(1127,50583374045204),(1128,1148540514217754688),(1129,123709488226505),(1130,3837283095438648746001),(1131,2023644),(1132,15101264008),(1133,14497095816),(1134,1148555359436939454),(1135,136903760969800),(1136,119305065365576),(1137,136903761068104),(1138,119305065463880),(1139,17114562748),(1140,869296994543542434),(1141,51682885673030),(1142,120959164989504),(1143,120957554376744),(1144,1144045712428294318),(1145,1148548759145513122),(1146,1013429776952729733),(1147,130855843913903),(1148,119303454752840),(1149,119303454769224),(1150,1008925072914382912),(1151,118756383391808),(1152,17114259634),(1153,127005875413167),(1154,977386677893398592),(1155,981897982156251301),(1156,1040450275608510665),(1157,135255031472338),(1158,977386678698704960),(1159,8560127012651796807816),(1160,2089148),(1161,999917878962102407),(1162,977381180335259702),(1163,572024229194113079),(1164,2435213424755130548228),(1165,2040009),(1167,31435871762645741338026025),(1168,1040435979809603750),(1169,977380083239551028),(1170,123709823721632),(1171,30240126828564),(1172,900801844728102964),(1173,140202229817542),(1174,136904768684215),(1175,1116974629257904180),(1176,1143996227424780340),(1177,262470492037476332793191841836),(1178,123315119533106292343693362),(1179,1148549309572554914),(1180,1040433780048076967),(1181,7933005284632488460420),(1182,140203303239855),(1183,135252212596799),(1184,1010197458956893768208167018518),(1185,3579051173861910544396),(1186,17114341552),(1187,990910679707459732),(1188,123314344747336099095494722),(1189,572008835561603134),(1190,104465886945415),(1191,106115154387079),(1192,9408947469215828779170),(1193,572024230267854903),(1194,7305734904839054360711),(1195,140202229817554),(1196,103366375415956),(1197,8560262140434176327816),(1198,1842001935952134150),(1199,140202833518740),(1200,119305065381960),(1201,69822882570179408582426756),(1202,104465886994601),(1203,17114800360),(1204,810736450055700532),(1205,954851638131720256),(1206,1107986125593821247),(1207,127554691555464),(1208,47834460618772),(1209,1148541612789596302),(1210,123709555400902),(1212,9076798002144061350054),(1213,1013431976446263501),(1214,140200014921894),(1215,46733808001044),(1216,17114800344),(1217,140202833805520),(1218,4464607518428148080678),(1219,891808944829300871),(1220,106115624149152),(1221,127557308883113),(1222,4685909891719199383574),(1223,118209782366374),(1224,8486470663837037428870),(1225,905329639316308104),(1227,972894631594893460),(1228,968384431541878929),(1229,88515048603696),(1230,127558517137613),(1231,571992890495336480),(1232,118761551708365),(1233,571992890495352870),(1234,1013416031178530978),(1235,32989040255012),(1236,9371954918370892693659),(1237,436884902009765905),(1238,1044959372659728548),(1239,45633759518740),(1240,572010484829143110),(1241,69825297096763),(1242,274854729019115366590001463342),(1243,8264965596672353370164),(1244,15571107877),(1245,34088820334630),(1247,572024229798355023),(1248,25692293401736602496196629),(1249,35737685065760),(1250,34088551882790),(1251,140204243271902),(1252,262468981064678267941168398340),(1253,17114652870),(1254,1044959364538605650),(1255,92919471177861),(1256,896273505820680260),(1257,17114652838),(1259,32038674249289998237212676),(1260,232759024658543927256024277013),(1261,100617461989524),(1262,572010484829167686),(1263,121509256011858),(1264,572008833883758630),(1265,792729753027379335),(1266,76774980764688875326275726),(1267,81919790981188),(1270,9224412492627606724791),(1272,53332622876704),(1273,262470492037476336092465086468),(1274,138001528119390),(1275,17614096571487847391846150224063021060),(1276,571992890495377446),(1278,1013406682913554568),(1279,50583239802933),(1280,53332018872373),(1281,896286151345365074),(1282,69822679752751),(1283,1035937876733272169),(1284,436899746289025041),(1285,97311141625888),(1286,1148555360443678935),(1288,463901001746030614),(1289,114905475416096),(1291,50583374045237),(1292,314473646127153998484904353836),(1293,4686022469615054348320),(1295,103366375415972),(1296,3837314620635906121735),(1298,105011884277870),(1299,32989040254996),(1300,4058752127206357917734),(1302,123709488275637),(1303,53332018855968),(1304,99517749108884),(1305,69825297104947),(1306,53332018872340),(1307,1148553160883396798),(1308,1044959372659425413),(1309,90714071801906),(1310,8302025743299115614368),(1311,144297005627753958997277645950011090026500),(1312,135252682399795),(1313,990910679572709509),(1314,9371909852130196578344),(1315,824249999797502035),(1316,1013420428419661972),(1317,38387232159450402621153321),(1318,53330676531248),(1319,118760745992327),(1320,16712007911),(1323,53332153114677),(1324,127558852575396),(1325,7674566190327676371077),(1326,936841641964216462),(1327,62871669684270893737582734),(1328,932354537024651406),(1329,3136189716049103593478),(1330,14497161361),(1331,46733271146546),(1332,81919790981202),(1333,999917878962200759),(1334,292766963879641105),(1335,10738630665),(1336,12148162693),(1337,90713736257556),(1338,8560307171473184170004),(1339,8302025743298780012704),(1340,972895731307806868),(1341,4058752127208035762198),(1342,8523409194030259167394),(1344,12148154541),(1345,7674638264415596716168),(1346,136905708282069),(1347,74357239914028594649227462),(1348,1108004270018969747),(1349,972895730301067411),(1351,103366241173525),(1352,2040039),(1354,1107994922022486151),(1355,3837386689776091471910),(1356,127558852452521),(1357,8486403092793753395252),(1358,103366241173637),(1359,4058752127206894788649),(1360,123708548219025),(1361,106115624198304),(1362,1013428677173125280),(1364,1013431976446255264),(1365,1013428677844271264),(1366,1013428677844263072),(1367,8597155632980245651604),(1368,127557308883089),(1369,14496825477),(1370,990910679573217413),(1371,69827176308815),(1372,16711999704),(1373,869299193432563872),(1374,127008023060646),(1375,69825297080375),(1379,1035937873579024425),(1380,283148828649031044570458329201318871220356),(1381,15973802160),(1382,9076843046387410083975),(1383,1121513419298078901),(1384,124807187701924),(1385,887266306565939208),(1386,124806717800596),(1387,118211795779765),(1388,9408911461862038323366),(1389,1013430327178879174),(1390,114362162733216),(1391,127008023036070),(1392,3837283095438514528273),(1393,127005875388551),(1394,463918595878494230),(1395,2040024),(1396,74357498236005667501957255),(1397,121501739794452),(1398,13960290480),(1399,135252212621487),(1400,1130504123730354270),(1401,127006345191605),(1402,70126220906302428157116551),(1403,19647332235249081842548777),(1405,122058073039008),(1406,106115154436256),(1408,14765490299),(1410,140203303690416),(1411,532369531816794499237045960839),(1413,2040054),(1414,14429905059),(1415,1013428677710069908),(1418,140203236130985),(1419,1108016365787996358),(1420,7969952822021810364549),(1421,12953510054),(1425,16845930660),(1426,14765555876),(1427,12953493652),(1428,468430991934283783),(1429,1013431976714764495),(1430,1148541614803321039),(1431,995412079304810661),(1432,123709488275652),(1433,103908211294240),(1434,3837386668332997222436),(1435,382843355748802580),(1436,2150190453584585897409895756611588),(1437,140204243140798),(1438,1130538760897487046),(1439,8560307185227281268933),(1440,88255421988844984502124548),(1442,118210453495989),(1443,2576128490155799620174094440783916),(1444,53332421550148),(1445,69825498669088),(1446,572010485097603104),(1447,1787958740423688198),(1448,17114521790),(1449,140202632470718),(1450,106115690905654),(1451,14765490363),(1452,17114521793),(1453,108313439215748),(1454,3837386691973973729321),(1455,972894631594926281),(1456,1117015317564457080),(1457,981897982156210240),(1458,247725470047715335),(1459,1144034165945630846),(1460,1121523865732415688),(1461,990910679573217301),(1462,990910129817329812),(1463,441397847553171511),(1464,118761685901510),(1465,69827176046639),(1466,249),(1467,69825296998447),(1469,262470492148165809933201719312),(1471,1040453574143418569),(1473,17114579127),(1474,7379562373944026071057),(1475,131404324577447),(1476,110621398517228526578941998),(1477,3837386676580274069545),(1479,247725470584791078),(1480,1121493075581255844),(1481,468430992672219143),(1484,1148555360443490494),(1485,17114521783),(1486,1148545463832150192),(1487,980480551227314684194674253890),(1488,8523702366),(1489,69825297104955),(1490,69825297129531),(1492,118211795820692),(1493,549493036716564530),(1494,572024229395554336),(1495,108312969494662),(1496,3837359656632179630088),(1497,468396903785209861),(1498,414377900465856589),(1499,1107991623487602860),(1500,824256599484776550),(1501,105011884277854),(1502,114360820310127),(1503,1144020420103487504),(1504,15101264020),(1505,69826370846779),(1506,698225990771489792647470661644),(1507,887308094182588581),(1508,17114243245),(1509,131404458352762),(1510,1107989974220161063),(1512,1837529677708247086),(1513,14905446628855839596585),(1514,571992890025566240),(1515,9076843046387410460847),(1516,981902380337037398),(1517,999917878962176183),(1518,7969961829224622252167),(1519,33539064520742),(1520,21103644601263457654040081686669410348),(1522,116010624778388),(1523,9150557956290641444984),(1525,1130539859737935992),(1526,106115624304785),(1527,140203236335792),(1528,3837386668333064380454),(1529,122060287959111),(1530,8523368657784785150088),(1531,1117012568382709880),(1532,1540283),(1533,4058752127208774099017),(1535,887266306096152584),(1536,1148542163887775922),(1538,9408947485157740609698),(1539,122408425186410819356295234),(1540,119688342092277903713206338),(1541,121502545199136),(1542,1004420928631717972),(1543,1121517267924459668),(1544,70126220825214540153864254),(1545,8560307167632947478693),(1546,1004420928095387712),(1548,12617949347),(1549,1108007568553951303),(1550,74357498236003469619675302),(1551,1040453574210543817),(1552,609136625549358428175966994566),(1553,8560262142083443769477),(1554,968389929234120836),(1555,17114505421),(1556,936844940499099788),(1558,6493974569610130817159),(1559,66801010733996155004666020),(1560,3837359659931050475552),(1561,12148088979),(1562,212945636320753039272520499204),(1563,12027664488512367419431),(1564,1044959371048943784),(1565,463901001544548359),(1566,468430992672694351),(1567,14765433005),(1568,1148538315999994054),(1569,12953551024),(1570,1076486768202145926),(1571,2040023),(1573,436900845800652817),(1574,53332622876737),(1575,515044718053547161498277707908),(1576,8302034751047723458720),(1577,1013428677307343008),(1578,8191282198221545406598),(1579,66800826099900788803485832),(1582,16711950519),(1583,1013428677709955220),(1585,123709555220628),(1586,4990042280206309504228332823380116),(1587,609136020865042665328319463561),(1588,17114800353),(1589,99517749075989),(1590,1013430876934627488),(1592,131404995559591),(1593,972877036052947077),(1594,16712122584),(1595,972895729294057607),(1596,69826370871355),(1597,7785431311700773118084),(1598,609136020532996765652469997702),(1599,74357424381469331073163398),(1600,14496702599),(1601,571992890830938160),(1602,117112082866324),(1603,54432000286740),(1606,123708011618480),(1607,67102983902949884982067334),(1608,453117490250211826354417614911),(1609,103366241132692),(1610,127558516908205),(1611,14765490355),(1612,15571148964),(1613,1004372540053184550),(1614,1892548),(1615,16711999684),(1616,1108004270019092678),(1617,12752183335),(1618,2040028),(1619,10810269458237556883522),(1620,2039991),(1621,571992890830938144),(1622,127558449963184),(1623,999903583163121799),(1625,1013431976379097248),(1626,4685909891720273322016),(1627,116560313360519),(1628,1126035162276708530),(1630,463901001544704022),(1631,140203706343614),(1632,136904097587413),(1633,4685936917166730846270),(1635,140203706294462),(1636,118760745894033),(1637,122056529363007),(1638,135252212498579),(1639,81917643251765),(1640,53332622934081),(1641,572010484829167681),(1642,140202632265903),(1645,4990047236500344315685013342699654),(1646,47834460618805),(1647,1013431976714756297),(1648,15089819494550180372486),(1649,119859586490514),(1650,792726454291046533),(1651,968378385771675814),(1652,1013431976714305681),(1653,103366241099924),(1654,74357719601440902302261449),(1655,140204511650014),(1656,137453249339580),(1657,69825498636355),(1659,17114521813),(1660,17114456254),(1661,35737685082132),(1662,46733606690866),(1663,46733606707253),(1664,571992890495377430),(1665,617050328453922884),(1666,8302034751047723368608),(1667,1148539965468762310),(1668,1040450275608510662),(1669,16711852215),(1670,1108007568822436055),(1671,10738532373),(1672,1013431976714305617),(1673,8191336258459906752654),(1674,14497095828),(1675,17114341545),(1676,118760746066068),(1677,5704802357),(1678,136904768659639),(1679,16778797229),(1680,17114341549),(1681,74961665921338909939368081),(1682,468430992672546863),(1684,11342610577),(1685,121502545084448),(1686,136904768807128),(1687,3006791),(1688,35737684967444),(1689,16712007905),(1690,127557241798831),(1691,47832447107091),(1692,999917878962151559),(1693,1126003266640560196),(1695,6308945987),(1696,123709958054086),(1697,136904768684247),(1698,38387195238940657437827113),(1699,127006882062505),(1700,35737819324436),(1701,118211795853513),(1702,119311306784854),(1704,12027736547755672788998),(1705,92919471177863),(1707,9933299848),(1708,17114652862),(1709,3173137230899041058820),(1712,35737685082148),(1713,121501739794485),(1714,114905475432480),(1715,74961665921338910543446164),(1717,16712007863),(1718,16712007893),(1719,1747425245675167748),(1721,118759403815059),(1723,945858738031591571),(1724,959369536913703059),(1725,1144041864137408686),(1728,117110941851817),(1732,10256777048639016419346),(1733,423386199433330709),(1734,999917878961578119),(1735,69826371084375),(1737,557140121031340012155456602132),(1739,53332622811168),(1740,1044935730676441223),(1741,1787970838340345860),(1742,262463237744553761983627837444),(1744,292763115588943889),(1745,144294679032498808326202026140991415001134),(1746,1182071540700742911102716243291304700766699552),(1747,9076870068535266042022),(1748,9076870067985174569126),(1749,38387232159441056772317225),(1750,792726454291169425),(1751,76775349870721431156162734),(1753,1071984268623061157),(1754,17613609726801645310645872814238875652),(1756,262460819745340580137078677510),(1757,140204444598494),(1759,572017632325853246),(1760,1008926177124515936),(1762,262470492037476332790507159556),(1763,122105418783588137889505312),(1764,4058752127205888016406),(1765,4058752127205888040982),(1766,999917878961954963),(1767,13758931132),(1768,123159531061436),(1769,1044931881915957381),(1770,1802419),(1771,1013430876867526849),(1772,14161494171),(1773,8191327264454791561351),(1774,14161526967),(1775,549710667369995835211026317444),(1776,572004986935435337),(1778,8560329705974398263431),(1779,119687567288493311217205314),(1781,123709488275639),(1782,4990062091780815668180820811907206),(1783,16322454104337234301960198),(1787,17114652847),(1788,130857387294889),(1789,963883583378350217),(1790,468400752277233669),(1792,9076870068535266394247),(1793,127006345191593),(1794,2150158271677774283444292021501996),(1795,463904850171043881),(1796,3837386668332997222408),(1797,118761551102085),(1799,35738289135648),(1800,3837386685927331012676),(1801,436895898468458528),(1802,17614096554156082342047530916287782932),(1803,7342691439533838475398),(1804,1148555359906750654),(1805,15569821733),(1807,2089053),(1808,1044959370444898472),(1809,292763115857453076),(1810,423386199232012307),(1811,8560307155533218316329),(1814,1010197459362776192571587182654),(1815,243207025469734916),(1817,123708548628676),(1818,118761551192200),(1819,262474118076930293647676858374),(1820,105007723020320),(1822,14905541226988472623148),(1823,172881056005563541084963187352185109266436),(1825,35738289143825),(1826,8191336255711127683214),(1828,752161617890566214),(1829,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613628 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bca3b3c509149d 0x2b943fb8181115e 0x1eac24a87670fde 0x17141d1491d8292) (w 0xe8e18d88c7058a 0x2bec48e8615143d 0x125426a83a30fce 0x1fd40a485510f56)) (q (w 0x1a9a1d1c04b0ab2 0x1f9c57d891d8c2a 0x25de0a485510f56 0x1b641c387670fdd) (w 0x1c441d1897701de 0x14fc0258749082a 0x233c25a87730a62 0xd2406780e101ce))) (q (q (w 0x157c2ae87eb092a 0x24c2ac87f50292 0x1c4c5e843498012 0x8d402b83a38336) (w 0x135446382c50b8a 0xac1f1453f892a 0x27da4bbc387096a 0xd240524995870e)) (q (w 0x24c66980a48693 0xea418187ee937b 0x1f9c1a986770fee 0x8d41d143038f56) (w 0x1ae44f0844d0b8a 0x134402a80090636 0xe8e04988b5092a 0xea43fb813715e5)))) (q (q (q (w 0x1eac0a487670fde 0x2bc446787730a62 0xa3c06780e101ce 0x1fd41d187e70606) (w 0x12541a484d1137a 0x4de04980a50012 0xc6c2af80090a7d 0xdc44f943038126)) (q (w 0x3ec03f87788693 0xf9a29fcd670dae 0x1341f149bd94de 0x1e0a1d5c3ab09aa) (w 0x5246a98c33139e 0xb1a4e7c411104e 0x15644e749d5915e 0x22ba4e7c1370126))) (q (q (w 0x18544a68a1f02ea 0x185411d81de93d3 0x6a42f881e493d7 0x33c38784b493df) (w 0x27a600e89e88e1f 0x27ce3bc86690f0d 0x27cc4a6834113d1 0x4dc39d89ce93d3)) (q (w 0x265420d84b4939f 0x24c18d86dd092a 0x14fa4f9c0f1014a 0xbc41ab81391aa6) (w 0x13342568c3319d6 0x27cc18d81370cf6 0x1c4e780a50606 0x1c3c049855d0abe))))) (q (q (q (q (w 0x362c29fc137092a 0x1fc20887828e1f 0x209a4e7c0fb1aa6 0x5244e749b7936e) (w 0xdcc4db89190176 0x104c2c949cf80aa 0xe1c1ea89cf0b0a 0x1334256870f096a)) (q (w 0x22d424a84d10cf6 0x4dc39d81370a7e 0x104436b88208827 0x104c09b870f936e) (w 0x4e45a787da8e77 0x2f439d85851ace 0xdcc33d84cd095a 0x22d424a84d100aa))) (q (q (w 0x1b821b9c1370a7e 0x359c09c8593088a 0x233c25a870f0b0a 0x19ec26684ad06e6) (w 0x22d424a84d100aa 0xdce20981370a7e 0x209c0a483f91041 0x3840738cd313d2)) (q (w 0x29409b841306e6 0x5ec52c41378126 0x14fc1d1813686e7 0xeac20d4137814a) (w 0x4dc2af855d100a 0xeae24a8093096a 0x33c1d586d71011 0x243f28495096a)))) (q (q (q (w 0x4dc0498559101e 0x2e4c2d481ea8757 0x108436f84d51022 0x1e5c05d8297132a) (w 0x33c07d8d5300fe 0x157c2ae8805092a 0x5241fc88090702 0x24c4008559101e)) (q (w 0xeac09b80090fca 0x111668883e48827 0x1fc3cb80bb0842 0x201407d8d5300ca) (w 0x203c0a483f91012 0x265402684448a7f 0x135409b880f100a 0x1143454445892a))) (q (q (w 0x1da422280bb0f2e 0x233c298853f196e 0x5241fc88090826 0x200400487e5095a) (w 0x203c2af855d0aa2 0xe0409b80930ab2 0xf4c3b443ab8756 0x134409b88010fca)) (q (w 0x104e00483ab092a 0x203c42c895d1291 0x202442786d71022 0x243f288050826) (w 0x134402a83a11002 0x22d425a80bd019e 0xeac24a80930962 0x144c4074413826e)))))) (q (q (q (q (q (w 0x1f9406784af0dae 0x1b8440744458012 0xebc22288cf0c02 0x1541d0884f1022) (w 0x13443b483d3116a 0x243f28801092a 0xeae1d58413026e 0x2924067848b1b25)) (q (w 0x27cc40485090292 0x15742af8303101e 0xeac1d185510ab2 0x29409b88050fca) (w 0x2960498009092a 0x51c43b413799ba 0x20fc3e9832a8607 0xeae28d881a8747))) (q (q (w 0xe841d48d470745 0x104e0a4851a8747 0xcac222c1631635 0xa54487432b90c2) (w 0x69c42786df07e2 0x11f42d143f18c16 0x4ec23b83e48a27 0x85c26a811d009a)) (q (w 0x5c44ca84210212 0x33f41518287050a 0x294004849505f6 0x1c9c3ab84af0ab2) (w 0x105438387290df2 0x24c2af855d085e 0x323a08ec38706e2 0x3ec4b78cb7115e)))) (q (q (q (w 0x11f424783e500ca 0x17fc10d85a308ca 0x15441d1814915f6 0x29414c84ad023a) (w 0x85e09b85310702 0x294210c2fb1c29 0xcac1b8842f095e 0x157c2ac8149042e)) (q (w 0x85e049855d026e 0x85c23bca170149 0x1fc40a80ec842f 0x23fc68a81470662) (w 0xf4c08e850f107a 0xa6433d84cd095a 0x24c2ac8551014a 0x10861b884208a37))) (q (q (w 0x3143c380270711 0x108441e83310262 0x32dc1b8871b0e6a 0x12b4266867b1ace) (w 0x20f2013c0a50532 0x146c01381470842 0x154405284af085e 0x24c2ac855f0aba)) (q (w 0x4dc0528217142e 0x4740ac8820804f 0x4dc01388270702 0xeaa0acc0930ab2) (w 0x11da10bc1490f66 0x1564413821702b2 0xe22013c0270126 0x47417d82a3006e))))) (q (q (q (q (w 0x1c6c39a84af014a 0x24c2ae855f085e 0x15841b3411d86e2 0x1eac3f48afb0662) (w 0x27fa0acc7e70292 0x9c3fa8159023a 0x12542a88559026e 0x9e05280930012)) (q (w 0x22d425a89c109a1 0x9c05284951a36 0xdc417d86cc823b 0x1254268813780aa) (w 0xcae2c2832a82b3 0x20dc486808705ad 0x5641d1832b02aa 0x125445a84d10742))) (q (q (w 0xe0401380a50012 0x1fea16bc585023a 0x22d2195c69f0bfe 0x566052802702b2) (w 0x213a191c7150645 0x351c3c243a392c6 0x2ec559810300f2 0x56442f8919028e)) (q (w 0xf4c1c383a90a1e 0xdc433d84cd095a 0x1541d082d7023a 0x9c45a849509a2) (w 0x10862b086a68757 0x182c04381e7033e 0x1f3c41e887104f2 0x4dc29884951402)))) (q (q (q (w 0x125445a84d10756 0xb5c08e8027014a 0x4740ac8216826f 0x14ec413411d826e) (w 0x22d208ec137023a 0x1254259802713b2 0x12d208ec0a5023a 0x154052815914c6)) (q (w 0x9c45a849509a2 0x5660aa8876826f 0x1f9c3d581370fd2 0x249209bc009023a) (w 0x298c259421782aa 0x134402a80a5026e 0x9e01388b5092a 0x9c09bca010fe9))) (q (q (w 0x2408e80a5092a 0xb043898934804f 0x125426783a90a5a 0x10b41ef411d8506) (w 0x3bc36c8995082a 0x2408e84d512ee 0xad404684950286 0x157c2ae80a5004e)) (q (w 0x170c1da411d8126 0x1c4435787450c9e 0x133c29682c30582 0xdc6e242d78abe) (w 0x36c25a829f085e 0x47416b84d501de 0xa0c004855d0abe 0xad404684950286))))))) (q (q (q (q (q (q (w 0x47601380a50126 0x1b3c38c83211c59 0x26cc01b82150db2 0x12bc21786cd053e) (w 0x23ac45a80ef10c6 0x12540a18283023a 0x29404982b5011a 0x29424a89ff004e)) (q (w 0x24e3ae8368804f 0x1ad44508313015d 0x1844307861317f6 0x9c3fc828f014b) (w 0x269442040af8012 0x1ad42ac831b1132 0x183c30987d90d66 0x47600480270ff2))) (q (q (w 0x1acc2ac86691131 0x243fc860f0c26 0x47441580af10ea 0x2282057c0271026) (w 0x183c0c481a70b92 0xd14164411d8c22 0x19cc00487f9023a 0xa3c0578143915a)) (q (w 0xb2601388131056 0x183c5fd84331141 0x2401387f90c22 0x31ac25a42d78702) (w 0x10b601a86c68757 0x154445687d901e5 0x10b446780f38a62 0x217420583ab05ae)))) (q (q (q (w 0x2bc40980090ff2 0x184c327828b0502 0x125416480270c22 0x12cc30a8a8e8817) (w 0x228434880f30e62 0x102c07884d50762 0xb2405788ad0fb2 0x184c32782810aa2)) (q (w 0x9c40984950c22 0x21d42fc8372815f 0x17241c082d71142 0x193c14082bb0756) (w 0x183c3098495116a 0x204c16480af0c22 0x2be00480270ff2 0x183c0528bfb1771))) (q (q (w 0xa0c415811d0502 0x184424a86130c9e 0x9c00487f9015e 0x3ce33487f8814b) (w 0xaee2ac897d1159 0x47415d80f31131 0xa0c41580090ff2 0x1844309864f0502)) (q (w 0x29443a8495015e 0x1acc0a14009804e 0x20ac140860f0012 0x1254309864f0506) (w 0x2601380af0c22 0x203a013ccdb0bb5 0xaa44f540a5989a 0x3ce30a82ac815f))))) (q (q (q (q (w 0x294208ecdfb03cd 0x19840ce41438bee 0xb2631485d68577 0x20d216bc1411411) (w 0x15c428943738ae2 0xec6317863c8757 0x384073809d10cd 0x10b62bc88348817)) (q (w 0x219a20dc55d0835 0x10ce6a980fb00fe 0x2b5423bc5ff0b65 0x233a257ca6902f6) (w 0x29841e545138a62 0x68404d8987015e 0x102c41a409b8c2a 0x1a942a1854b0b2e))) (q (q (w 0x236404d82ab0cba 0x39c433807913de 0x1f7c33481490866 0x12ba04dc17b1866) (w 0x26c44e853b092a 0x16ca04dc009099a 0x7a411c861515a2 0x21c30280af83ca)) (q (w 0x1bf4159440b82f6 0x12be30486848867 0x10ca28dc0790efd 0x186c2eb44338de2) (w 0x25bc057452d8d6a 0xdfc2d940af82f6 0x14fe057807f00f2 0x26c301817b1866)))) (q (q (q (w 0x205c28584ae8137 0x2a6a2fbc0090136 0x2440b89dd0286 0x143425741439032) (w 0x205c30189670286 0x26c2fb880f0012 0x50e11a86b48137 0xe7a2fbc04f0da9)) (q (w 0x3014347464f82fa 0xebc2af84d08d1f 0x1abe23289d0875f 0x5ec61985ff0a7d) (w 0x18c433789c68a7f 0x1b361c785b88c63 0x153a216c5810859 0x24e416446d78a42))) (q (q (w 0x1b8632c86950416 0x1bf62a1854b00e1 0xa5c6cc8dd310cd 0x1f7c4ea86df04de) (w 0x1eec08e470f834e 0x351c14a88c108ba 0x176208ec1a70dbe 0xdc59b47118c36)) (q (w 0x1cc654a837a8e27 0x26a0dcc2390371 0x10942c6473b94ae 0x1d5e24385a6884b) (w 0x7823b4c4850c81 0x1c423edc16102c6 0x280444e47118742 0x150c2a588348ff7)))))) (q (q (q (q (q (w 0x213e2098844902b 0x20d242cc46507bd 0x2a942d08c530a86 0x367242ec87911ca) (w 0x2a9242fc3150632 0x218644e887911ca 0x218e62985671069 0xc92055c3150155)) (q (w 0x22fc18683050612 0x121c5f54325828e 0x242d183ab0d3e 0x22bc2318134919f) (w 0x17fc23e898b0c6e 0x125457588ce91d7 0x233e06d81490aa2 0x217644e814910b9))) (q (q (w 0x2444e88cf0135 0x1a7c32c8476919f 0x246645988a4921f 0x19a443c85ff0e1e) (w 0x22744178009092a 0x2184431470f8012 0x52443c88e510ba 0x33fc387485d913a)) (q (w 0x2274427809b119e 0x11da04dc0090fbe 0x97c48081790cc2 0x26e39d809a8e1f) (w 0x198414a82c90415 0x1cee33b88af05a2 0x1a4c23e8487120d 0x1a7c48788530656)))) (q (q (q (w 0x218667f8826909f 0x2cda431c2fb14e5 0x160405f48cf8702 0x1f0c192490f8af2) (w 0x25760b08476926b 0xd9a4b1c7d30649 0x5b471f49678612 0xe16078838492ef)) (q (w 0x75a4c3c47315c1 0x118459d498b9a42 0xc224d2c6910d7a 0x26ce1b3836d1502) (w 0x2a435e49b78616 0x26524e0c3a90d22 0x210c40f499586e2 0x259e0a78966939f))) (q (q (w 0x61a4e8c2250169 0x189c31b49d58446 0xe7c1868dce93b3 0x16c42d98049178e) (w 0x219a4eec5ad0bd6 0x1f7c4d949e9835e 0x26ce40b81470616 0x27ae0048b7514ae)) (q (w 0x87435389df0b6d 0x1f7c1b6896713bf 0x27bc1788a6693df 0x27be00484950506) (w 0xd9c1b689df0651 0x277c57e856093bf 0x1f7c24a89ef105e 0x277e0aa80090b5a))))) (q (q (q (q (w 0xc2c6468a8112cd 0x22744ef881712cf 0x2445287df13d6 0x8e42ec49df96ea) (w 0x27be3ef830893d7 0x27ce5ba8a5710b9 0x27724fbc7d11609 0xa643ef832507a6)) (q (w 0x22944f98b75095a 0x373c1cf49f396ea 0x26ca4ffc18513f7 0xc224f9cb7513e6) (w 0x33843a34a0f861a 0x109624a84b3084a 0x14cc3a0844d1109 0x15421285310a72))) (q (q (w 0x12542ac89b1116a 0x241c23d8640884b 0x16c4349875d071e 0x1a845fc85338b66) (w 0x109a3a0c5e10b5a 0x24942a5854318a6 0x51c3a087cf0a12 0xa644ee8007084a)) (q (w 0x18e2212c4ad13be 0x18e23a0c5610c52 0x2fe43ae4a158bc2 0x5840b385b2943b) (w 0x2852515c5e11447 0xc142b0875d0c52 0x10964ef8a2b084a 0x28564b8838114e9)))) (q (q (q (w 0x1784043896f0649 0x10964ef8425126a 0x24d64b788e903cd 0x1a845fc86590a65) (w 0x32b450088968a67 0x178429983050eba 0x125421288730fa6 0x28ac299442593be)) (q (w 0x1d02524c5e113ba 0x17845158a518eba 0x18cc65f4a53860a 0x292252ac98b0ac2) (w 0x14cc43d4a4994a6 0x21c4b749f793ee 0x18cc2eb496f8f86 0x294e4b783248c67))) (q (q (w 0xa642f084ad1492 0x15843ae893c9493 0x1f4c2f086a1060a 0x292449ec8a70d22) (w 0x2022212c9df084a 0x14cc2d985b113fe 0x17842568a2b0b5a 0x2942524c42513be)) (q (w 0x2924182830b0f5e 0x292621289df0bc2 0xc2c3e985e10a65 0x277c52488731022) (w 0x17844fb4425884a 0x16c418589fe93ef 0x281c2d689dd0b66 0x27ec2d849dd8bc2)))))))) (q (q (q (q (q (q (q (w 0x27ee2d6847702fa 0x54421b84570921 0xdb4320863902aa 0x27742f082790d4e) (w 0x1d024ffc4ad07a6 0x258c524c2790fb6 0x10941e989dd13fe 0x27cc4ef85e1095a)) (q (w 0x36402a8204884b 0x26c445a858d017a 0x14ec2ac84950966 0x17843ec853281b3) (w 0x21d45ba88a90012 0xc145284205884a 0x178445087d9040a 0x2dd421288a90012))) (q (q (w 0x1fe452489fa840b 0x178410283d30bd2 0x109445488a10012 0x27d2102cb75095a) (w 0x21741b386a10ab2 0x262c1764425828e 0x2dd43ef84251162 0x1fbc3d5853285db)) (q (w 0x179400485e114a6 0xbb610282ed0012 0x20bc212c14715f9 0x289a45ac0db144e) (w 0xbc445a49dd81b6 0xc2c40b87df0ac2 0x18e245acb7505da 0x21c2b089350486)))) (q (q (q (w 0x32b43fa48e991d2 0x1d7452b83250fde 0x24d618280090bc2 0x24d44efc96f0f55) (w 0x242f285e105da 0x1f9249ac205116a 0x24d440487af11d2 0x1784176830b060a)) (q (w 0x81445a80090bca 0x14c432c89cc85db 0x102245ac6a70d42 0x5543fd48e98fbe) (w 0x26cc5ba88e9092a 0x27bc55147fb96ea 0x1fec1868561028e 0x223fdcb750fbe))) (q (q (w 0x81417687fb0bc6 0xbb629889cc840b 0x2bb2299c5fd0a65 0x7c3bc47fb8916) (w 0x21ea474c0230032 0x15c468249358a66 0x1a4c3138b629367 0x8746e786a10c72)) (q (w 0x16cc71085b10446 0x6ec2f2883f0b5a 0x243437249cd8bc2 0x2d8a372c837107a) (w 0x1b92486c5430a96 0x1fa440184951402 0x2dd44228009139a 0x10ec42946e5840a))))) (q (q (q (q (w 0x16c40be839f086a 0x178c41f85ad08ee 0x27343f485e107a6 0x2dd442280090dca) (w 0x18ca372c205095a 0x18ce337820b1272 0x18da49cc38f0b61 0x82c5b1862908f6)) (q (w 0x1edc3508bf90d26 0x18e41f489ea93df 0x27bc30a86290c6e 0x16b464a85b1071e) (w 0x17a42f28837107e 0x20b24f5c5e10f6e 0x18e43208b8707ee 0xc1c2f18265106e))) (q (q (w 0x16b4350883f0c2a 0x5ec34585b30cb2 0x17843db89eb0fd2 0x2dd410288450012) (w 0x1edc20542058dca 0x67400743f78fd2 0x189c5b3400f8cb2 0xcfc105440b8c4a)) (q (w 0x1b9610f86388d17 0x369a416c26b1505 0x189c67649ef8cee 0x27d611c863893e7) (w 0x27d2471c8e30cf9 0x22bc65142438486 0xfd410e864093eb 0x16b464f8e210b66)))) (q (q (q (w 0x327c6968b3f0bf6 0x1a821fac5fb0b5a 0x17ec32886531872 0x125450088e293f7) (w 0x19f449185fb13f6 0x22c2471c5fb13f6 0x8140af892399a6 0x19cc0e4881482bf)) (q (w 0x8742d949ff919a 0x23940ad4a519c42 0x18d410f846104fe 0x294432c85ad0d42) (w 0x122c31b823d13fe 0x21e42fe889d0ff6 0x56c06d815e82b7 0x238c40b82050696))) (q (q (w 0x56c67f882e82b7 0x56e4718817040a 0x82a0afc1890e21 0x196434a827f97ae) (w 0x16cc6e787608e23 0x17ec35086590b62 0x212c2988a168ec3 0xc4405486e491c7)) (q (w 0x351440c89c105c2 0x35ac400850b101e 0x238c4088a9b0bce 0x27ec1fa867d0ec2) (w 0xd2c25685fb1096 0x56e0ad83d3040a 0x27ec33e850b026d 0x12540ad87e50bf6)))))) (q (q (q (q (q (w 0x12546b186a6826f 0xfd62f58c9882b7 0xc4411188cf1649 0xd2c289869f0d2a) (w 0x36c0ad82f1040a 0x4de09b881702b7 0xcb2289c13f06b5 0x8ac4994761915e)) (q (w 0x1604474484b8886 0xc6c70348cf8af2 0x1a7c32c8e2091c7 0x27064bb829a91cb) (w 0x381a4ffc6471759 0xa144994a178626 0x2966170831094a7 0x2932530c2230b6d))) (q (q (w 0x14ac2554a4d8626 0xa544f682ef0196 0xbbe0218b5a8197 0x29aa255c5751a0d) (w 0xa3c538452b89e2 0x1b362fe86cc93db 0x2572531c4f11c69 0x19dc5eb495d82ce)) (q (w 0x27ce2f989f294d3 0x1cca1bac3751391 0xdc436347338afe 0x1b1e2f28e0886e3) (w 0x25e24e4c6751839 0xad419b49798cf2 0x29ae3788352866f 0x272537c56d14f9)))) (q (q (q (w 0x51c45f409d8036 0x29c62fd8b68917f 0x3ca539c19517e1 0x17d408e40f38de2) (w 0x27ae4f589cc823b 0x1a7a50ccba11431 0x29d654286510a92 0x29ba0abc30b02ad)) (q (w 0x107c04e4a6f89ee 0x2c2c3298a70813b 0x29f60a48c5294e3 0x29c2532ca650f41) (w 0x2a0648d8a7f895a 0x1752541c189152d 0x18bc31f4a8588a6 0x5ec23b4a8d88f6))) (q (q (w 0x194432e82d0951f 0xdce2b383729527 0x22c412f82bb1201 0x17843ef889d19a6) (w 0x4dc54082050136 0xdcc475883484bf 0x3c34f85430a96 0x17843ef825f0292)) (q (w 0x3e54081370136 0x20bc40b8d490409 0x16c2007ca81001e 0x2a04491409b8bfa) (w 0x97e540889d040a 0x1a8410586591929 0x18dc11e861517f2 0x1f7c24587fb0bfa))))) (q (q (q (q (w 0xaee12f800f1502 0xb3454e80e113d1 0x240c33b861514d6 0xa3c3ef88b3114a) (w 0x21e4007882f092a 0x32ba475ca810576 0x3844338181115e 0x185415582ad153a)) (q (w 0x23ac2a8814915f6 0x1f7c417828f04be 0x1882475ca81001e 0x18a430a49039a5e) (w 0xe7c2438dcf0c6e 0x16b41fa85b1030a 0x14dc4ca49238bd6 0x135407784b50966))) (q (q (w 0x22941d48385075e 0x22a424a84ad1246 0x22c4475800f0fbe 0x2a0412f82bb10f2) (w 0x2f243ef86988577 0x16cc154843089ab 0x10b41f786530d42 0x1f7c2fe87651792)) (q (w 0x21e400782bb0d22 0x37dc39e43ef9502 0x125448c842d8d22 0x2a0400782bb0fbe) (w 0x10c42a887028863 0xaec34887df07de 0x32aa007ca81001e 0x51407f42bb827e)))) (q (q (q (w 0x10c6215837087df 0x1b0234cc5dd04bd 0x8ec5fb88eb8a42 0x179c31c863710f2) (w 0x23aa48cc62d0bc2 0x1d9431c854f0476 0x1854316869f0bfa 0x2a5a3b2c6910d42)) (q (w 0x21e41a386c10aa2 0x22940c889190eca 0x20bc30a862d1bee 0x12b426a86a10d3e) (w 0x1a643fe87df0d22 0x2aa212fc25f026e 0xd1e2a5881506e6 0x169c2d0848706e5))) (q (q (w 0x2bea1a3c149068e 0x1f7430a869f0b2e 0x1f7c1478a31055a 0x106c45943738292) (w 0xdcc41783af070a 0xd1c452895f1162 0x125425681371246 0x2194454800f019e)) (q (w 0x161442e83d30fbe 0x346209bca8104be 0x4dc00780cf0a1a 0x36c007425f94fe) (w 0x205c29f8136801f 0x225a007c25f001e 0x334c09bc7f50bca 0x1ffc2f288a684bf))))))) (q (q (q (q (q (q (w 0x27840af86b8868f 0x25c20afc5591362 0x17842d8838104ae 0x95e2d6800f0012) (w 0x26c4442844d1431 0x1a1c10284950ab2 0x24e46e043738d4a 0x2d9a1c2c5ad13e6)) (q (w 0xebe328869313e6 0xfa61f48435073d 0x122c30a862d0c6d 0x106e34887650d42) (w 0x178406d82fb1429 0xc6c0af44d58012 0x294458282568a1b 0x16b400780090bc2))) (q (q (w 0x18543888d3a84af 0x19dc2d88381192a 0xb222cbc5ad14d2 0x14c4121869f0ca2) (w 0xe0445a84b10c2a 0x21c2121c5ad0b62 0x1fd43b286998bd2 0x95c0fb8a2b113e)) (q (w 0x12b42d685b10702 0x3c00485e1092a 0x2f402a843083ef 0x154426984d10b1a) (w 0x12c401a8381089e 0xf4c46685310966 0x7dc5038137068e 0x7de0078009092a)))) (q (q (q (w 0x1a4c3fa83850d31 0x88c69d83730ca2 0x14c41fa85bb041a 0x16b42d883810962) (w 0x7dc24a80090bc2 0x16ec06c4373801e 0xc6c08d40d9811a 0x12c41e980d9104e)) (q (w 0x7dc2d8838112e2 0x16b41b98e210b2e 0x242f082051456 0x1f9a08dc495001e) (w 0x165c28680d90bd2 0x242f082051456 0x1fd206cc495001e 0x388408d80d90d32))) (q (q (w 0x242f085ad06e6 0xb2a06cc1f7001e 0x97a08dc6530cc2 0x8140fb800901b2) (w 0x179416f40d9801e 0x150c2a5862b01ee 0xd1c24588cd0c6e 0x102a0fbc5e1140e)) (q (w 0xebc31b869f0a86 0x248c1c7848b0836 0x7dc2d682570b62 0x2451585e1095a) (w 0xfd20fbc0d9001e 0x4ca12bc5ad1826 0x1184189813905c6 0x118c1aa835b0416))))) (q (q (q (q (w 0x93410f823d0c6a 0x281c24587fb0c6e 0x1aa451585e104ae 0x173c3fd413385e2) (w 0x90c30a8a070916 0x3640fb88b50266 0x28ac10285e1092a 0xdea06cc00f0012)) (q (w 0x1eec31c41338786 0x7de6ac8625067e 0x242f081a70e75 0xb4418986b88487) (w 0x176c2ec86610c36 0x156433b89b10742 0x2004286880e84bf 0x16b426a820486e7))) (q (q (w 0x90c1b94385801e 0x12540fb83851032 0x16b40ce895d040a 0x3c00485e101b2) (w 0x274c0e98b1483ef 0xe8c08e41d387ea 0x241c24589d88487 0x213c2a1854b073e)) (q (w 0xfd42d8817d03ee 0x242f084ad0b5a 0x36400782050696 0x295c387889e83ef) (w 0x21821b9c0d912ba 0xdce102837314ae 0xd6c1268a130c81 0x14c4178813f070b)))) (q (q (q (w 0x2064396880f1222 0x242f0820506e6 0x16f42684373801e 0xdcc669880e875f) (w 0x180215cc2b9040a 0x18dc42786fd08ba 0x20442f188090916 0x17840fb82b902b6)) (q (w 0x3c102834b0012 0x14fc06c400f81b2 0x189456c400f801e 0x3660b181670fc6) (w 0x248433082950c65 0x13420adc1a7067a 0x1d143a48d510a2a 0x17ac12b86a683ef))) (q (q (w 0x15142a682de840b 0xcf613483688573 0xdce0b281630599 0xd5c14e83131481) (w 0x125665a85928863 0x1d82269c24f17a9 0x4d226ac67706e6 0x165e2b885158132)) (q (w 0x16f62a1854b0d05 0x173e2d685ef1359 0x26409a8455016d 0x18061cc85b68bb3) (w 0x18ce2a2854d1069 0x175a11dc23b0415 0x19643438a931796 0x28e234cc6770d4a)))))) (q (q (q (q (q (w 0xb4239dc5ad02fa 0x1acc189861b1182 0x156412f8645116e 0xbf438e425f8cee) (w 0x1a2428f474585ea 0x1c72344c55d0936 0xa723b0c2f705fe 0x83c1ad4765850a)) (q (w 0x1432427c2f90546 0xc6c2ac88b70bea 0x156445b815e8a1b 0xb0c02b84d682bf) (w 0x1a1c29644d781e2 0x33a2296c6510cb2 0x96c0e8414d829a 0x7c011837890bb))) (q (q (w 0x21861ce8399084e 0x97e2fa81a704bd 0x57a45ac42b07c5 0x5ac00248c18636) (w 0xd5c18b8bd2800b 0x128443048eb86b6 0x23414180049233 0x15340384005856a)) (q (w 0x248e32f89389243 0x66a490c5451241 0x7fc14d8a05037a 0x1c365870b05f6) (w 0x7fe4fc831b0506 0x2e7a49cc49d1c49 0x257e6cb85931696 0x27124b8c64d0535)))) (q (q (q (w 0x24ca4ecc3210316 0x34436a49e98a7a 0x38c0748786942b 0x29066a487829433) (w 0x1adc51986870015 0x295e63688608017 0x29fe21a8457003d 0x24e44a082330e3d)) (q (w 0x12740778d370dba 0x289c10a828312ee 0x3c45b24941924e 0x25061418941152b) (w 0x109c1be83790819 0x121c00f80190046 0x15242d38c6d0f92 0x169e0a4840d8a06))) (q (q (w 0xfc41d180810205 0x28545e943a3823a 0x1a640c481cb1766 0x288414282571132) (w 0x5a41c082a30536 0x16b41fa85eb0b62 0x23e42f4800705f6 0x1f3c1d187f5001e)) (q (w 0x12ec64e43f1899a 0x196c5b543f187e2 0x95c0b486a50546 0x1a6617d85eb07ea) (w 0x17ac5288a850c75 0x15346e086270b5a 0xe8c1f886990a8a 0xfc633b87cf099a))))) (q (q (q (q (w 0x1fd234cc71f17a1 0x5143cf825b1c06 0xbec1ab835b0626 0xcb21f8c3f10272) (w 0xc0c41e4a158652 0x7fa1f8c7cf07e2 0xa0c513829b0066 0x340436e80f105f6)) (q (w 0x209c2dd81ff8636 0x1b52510c89d07e2 0x2504542c0d101ae 0x2a5444c82f70ec2) (w 0xfd24a0c9d90506 0x2a8e14d8a9d82d2 0x20f419287f51282 0xfc441382831442))) (q (q (w 0x227c44e87cf000e 0x169c40743f18b4e 0x141c55c43f187e2 0x1fec1cf43f187e2) (w 0x16c4528854b0092 0x16b42f5820507ea 0x21fc3e384cd0746 0x22221d1c00f07e2)) (q (w 0x208c00785bb03fe 0x3c1f8880b0746 0xe8e542876083ff 0x250600787c70825) (w 0x249a510c8830745 0x28845514a85953a 0xa0c4ec8a95150a 0x25043f888771046)))) (q (q (q (w 0x1f1c00381ff1072 0xfc4405888910fe 0xfc443f8149001e 0x17bc1ff41ff801e) (w 0x28862508c009283 0x1d6e33983330eb5 0xdac1b6823f0ac1 0x17f440e8996950b)) (q (w 0x12842614aa78726 0x1ddc54b4aa98a8a 0x29544884777953e 0x239c49b86c094ab) (w 0xb7c15c89378af2 0x2b0619c8cf9184e 0x1c040678aa7119d 0x24441788561144e))) (q (q (w 0xea43bb4701984e 0xce42f281910e02 0x3dc2a289368e03 0x309c1928ac10e02) (w 0x1c0619c8cf9028e 0x33e438087c9084d 0x2332380cc270672 0x33e45b187778a8a)) (q (w 0x384441b4937984e 0x18f41c0846508f6 0x289c06784c7043e 0x230c37282f10bc2) (w 0x82c5b1862b1222 0x24dc34f833f0a8a 0x1edc41f88d1081e 0xcfe61386910e02))))))))) (q (q (q (q (q (q (q (q (w 0x25442078673121d 0x2fa380c3390ac2 0x1c0447385450eb6 0x1d6e19c8cf9184e) (w 0x59c3d98a21084d 0xce467c875b02ca 0x24da3adc33f184e 0xcfc3ad881b068a)) (q (w 0x17cc22d83cc867f 0x58c0b380d90bbe 0x309c46845df803a 0x1a4467785df14aa) (w 0x1334354866f0c4a 0x21c4c945df867e 0x243e2f582568eb7 0x1154229809d1bd9))) (q (q (w 0x1a8431e86510cb2 0xc0c0a38369066a 0x178c49a43358c4e 0x120431e49938fc6) (w 0x28741b44a218f4e 0x20c452ace070626 0x1f8c45381470606 0x11cc4394ac38ffe)) (q (w 0x247c07b4ac58f42 0x103c2a88579119e 0xce467c85610e02 0x2b046138a071222) (w 0x1ddc21347018a0a 0x33e461387010eef 0x1ddc19247018672 0xce46138cf90e02)))) (q (q (q (w 0x4b44d481348e03 0x233e04b85d90eef 0x1c41058579081d 0xc2c18683050f5e) (w 0x309c488833919f2 0x1e9c23988d49353 0x30bc2db48d597da 0xc24570c18115b3)) (q (w 0x197454787ff11aa 0x1a9c35083a90cb2 0xc2c3f18993126a 0x153420548d59032) (w 0x1a9c50e86390a8a 0xc2c46a88a70bd6 0x23564d488190fc6 0x75e18681d712a1))) (q (q (w 0x206a49ac21f0c79 0x115449a495185f6 0x12be28384ae9327 0x1a7c195869310c1) (w 0x2a3e0aa840c8657 0xdaa575ca17112d 0xc34576c309028e 0x2bc63e783050eba)) (q (w 0x2bc457cca1d1885 0x33c0bf4af18f9e 0x22ac264417f8992 0x1d741d848ab8b6e) (w 0x271a182c3050ac2 0x18ac33988f31326 0x23ce07582ac8763 0x1e7a4c9c581081d))))) (q (q (q (q (w 0x93412d863d0902 0x2bf619c8cf895f7 0x2bfe2a2854d1b81 0x34d41054b038656) (w 0x196434a819d0f76 0x34d42b04b058bfe 0x2c141954b0984f2 0x2c462a4895d0d3e)) (q (w 0x31b2589c50516bd 0x2c562a4850302aa 0x169237bc24d0ded 0x18c258ec47d0ae2) (w 0x9a42b046318ade 0xfe60aa83f8963f 0x1a2a560c7ab1581 0x22da345ccf91326))) (q (q (w 0x2a5c45e88b3057a 0x1fbc3ff8a451643 0x119c20a4b37899a 0x454344858d08da) (w 0x1b64367895f0222 0x1c513829b0066 0x44614184d71272 0x20c2344c15110ed)) (q (w 0x297a4afc8470606 0x2d0e0fd8b3f84d6 0x371a5a7c4730f25 0x14f42ca4b5b8e8a) (w 0x93c1ac4b5f88da 0x21725adcb5b0632 0xc5c707485d80da 0x33bc380883e96cb)))) (q (q (q (w 0x1c0a5b4c6910bbe 0x1edc613869111a2 0x297a381c2991352 0x1cf25b5c27d0132) (w 0xed25bcc6911326 0x171411a844d1206 0x1ae451982bf1362 0x263418d80f1116e)) (q (w 0x2b043ff43b58ab2 0xea442c444d8fd2 0x17843f78903860a 0x1fdc1c0839310c2) (w 0xc2c48788ab11ca 0x196432d8693061a 0x26363d5869f0d4e 0xcd42f08b370fed))) (q (q (w 0x2dc1828641010a 0x9f404c84810fce 0x4e409e878d10ee 0x263429882b90b22) (w 0x1fa422686a90ab2 0x240c43d43358f56 0xd1c1c0839310c2 0xc2c48788ab114e)) (q (w 0x196432d8693061a 0x233434f86a70fc6 0x194c35f434791da 0x381c0b483130b6e) (w 0xbc41418b690536 0x33bc19f84bb1222 0x1b9a226c5510d22 0x33bc19f844d0e02)))))) (q (q (q (q (q (w 0x2b0a226c5510d22 0xc1450e86410bd6 0x113442387e316ce 0x240e1a3854d0a8a) (w 0x263640189a91031 0x16442ca84651206 0x20fa481c3470a62 0x59c0eb8837123e)) (q (w 0xa6c0b485b70ca6 0x234422782f10506 0x1edc5b183b11036 0x243c19f84bb0e02) (w 0x15342a28911089a 0xda450b88a6889b 0x18f44af83050816 0x4f43d38bbf0902))) (q (q (w 0x113442387e316ce 0x4e41a3854d0a8a 0x211a1a3c98d1206 0x113614c870311aa) (w 0x28ac49e890f13ed 0xd1c4e685e50bd2 0xc7c4e04347889a 0x11361418a951272)) (q (w 0xdbe182836f0f65 0x11542c981390269 0xdbe1b7846508b2 0x20fc41b8bcd152d) (w 0x2184226836f1036 0xa640bf890f0726 0x19446ea8ba119e6 0x1a9c17886930cb6)))) (q (q (q (w 0x1a7c34386b70626 0x21621b7c3470ab2 0xe0431e88091536 0x2394455875d0bfa) (w 0xc2c186890f0f5e 0x1a5432d86590d4e 0x1204430444f8d3e 0x3ac13584c90c7a)) (q (w 0x1e4a381c13d0f26 0x18dc13585fd170a 0x1c0c2c984650c7a 0x113c3db8803123a) (w 0x1a4c359861b06de 0x156434f865b0d0e 0x2e8c4bb436f868e 0x24e4226829b152a))) (q (q (w 0x1582226cba10506 0x92227c13915ba 0x74213813d16d6 0xc342278021002e) (w 0x113e09c854d0a8a 0x5c00e813d0049 0x18f413e8a1d0042 0x1a8434386b30c36)) (q (w 0x297a227c559089e 0x4b205ac0b5044e 0x9d41888a5905c6 0x216614c8703816a) (w 0x1a1c1058bbd0d65 0x2d0c42c86a117f2 0x2d8c09e87930132 0x15142ac844f0f6e))))) (q (q (q (q (w 0x1c2227c1390a9a 0x216618587af060a 0x28740b08ad90f5d 0x1a1c359861b0c7a) (w 0x216435086590cba 0x82a42cc54d0a8a 0x2fe432c865d15c2 0x2645a186150d42)) (q (w 0x200c5b1813d0f26 0x119422788590f6e 0x15342c8858d0272 0x15641b785310a8a) (w 0xc2c710436f868e 0x1a7c3538659061a 0x1634232844e90b3 0x113e29885590b22))) (q (q (w 0x95e18582571021 0x281c47486270c71 0x113c12b8533143a 0x28ac42c85450a9a) (w 0x17842f285e913d6 0x95e19a834706de 0xc4c3f381891525 0x1fbc35b8917152e)) (q (w 0x13344778a450fee 0x25c219aca070d0e 0x6fe54b88b3037e 0x51404c824d016d) (w 0x1940df858b06b6 0xf7c1f187a708ca 0x229c43d83a9130e 0x1194126863c837f)))) (q (q (q (w 0x4d21a3c59306b6 0xc421b7c45908aa 0xd1c09c836f126a 0x1adc35983130c36) (w 0x281c19a81bf0ab2 0x5fc1c0839310c2 0x23341a58299121e 0x1a4c34a86870cb6)) (q (w 0xc4635382f10d3e 0xaa659282a90991 0xd6c126825b1441 0x4fc15488610c5e) (w 0x23bc40c87e3123a 0x1a7c349865b119a 0xd1a19ac6a705e2 0x1a1c359861b027e))) (q (q (w 0x156435382f10d3e 0x33e2188c311066a 0xae409f83359c72 0x2a7c05f444f8ffe) (w 0x23a435f83a90ce6 0x2d222ccb6701ee 0x118c3d384c9828a 0x186c2fe84590c56)) (q (w 0x1544232863d0c82 0x1654126825b0626 0xbc41ad83570b22 0x11942f0864088b3) (w 0xd6c2ca8459049a 0x1a74487844f027e 0xa642a6854505e2 0x16da227c3110a62))))))) (q (q (q (q (q (q (w 0x6fc1c0814513a2 0x18bc2f085fd0416 0x18f432080990c4e 0x93412d84650f4e) (w 0x4fc17d835b0b2a 0x19643ff87e316ce 0x113c3508bf91222 0xc44298854d0a8a)) (q (w 0x113e2ac8cd0837f 0x6fe1888531037e 0xbc440c833500e1 0xd5c2f68346866b) (w 0x2d9c21386150c5a 0x1f8c30a434785e2 0x18f222cc62f0c56 0x17b61ad824d1426))) (q (q (w 0x14c419a834708b2 0x6fc178854d0a8a 0x17f443d43358622 0x1194499863708da) (w 0xbd42c885950aa6 0x21a445685ed05fa 0x604105822b0c5e 0x2d9c40c8ad90886)) (q (w 0x244432c865d0fc6 0x4fc19a86a117f2 0xc442a685450a62 0xc44298844f037e) (w 0x95e57881bf84ae 0x33e2188c7cf16f1 0xc44407890f15d6 0x244457f83b1104e)))) (q (q (q (w 0x6fc3fa87cf119a 0xcd6135820a8623 0x2640a280b7043e 0x1194032806d0f3e) (w 0x21c41d483df07c6 0x5fc1c0839310c2 0xa644878897026e 0x196c0df87f50f9e)) (q (w 0x5fe34f86930d2a 0xc4c1b78c290f3d 0xd6c1aa81390276 0xbbc430862f15f6) (w 0x203c61f86150552 0x1a7c32d869302fe 0x95c41e87f50f9e 0x13220bfc2f1037e))) (q (q (w 0x2bec3cf845708c6 0xaa64e1824d04b6 0x1e7c24080990e05 0x203c15481390276) (w 0x21c2154c83d0fea 0x17842f4863708f6 0x1e7c2408b4285df 0x27c1ad81390276)) (q (w 0xaa430a862f15f6 0xbc40bf854d15fe 0x95c41e87f50f9e 0x192c3ac417f837e) (w 0x21c41d48bfb0b9a 0x115c44b86410bfa 0x93457d861b0c4e 0x189c17742a986b6))))) (q (q (q (q (w 0x381209bc7f5026e 0xf941f18317063a 0x1941d486b51b1e 0x2dc43888970c36) (w 0x9d42fe85eb0c7a 0x2d0c105820d1562 0x4ec3cf84810132 0x215417d82a90272)) (q (w 0xaa622187cf1132 0xc4c18d82d1104d 0x1e7c2408b3e85df 0xbbc1ac81390276) (w 0x2bec0e58189013e 0x5a40c0820b0c5e 0x4dc154880f15b2 0x1974343854d15fe))) (q (q (w 0x2fe435386510cb2 0xc4444f817f0d42 0x1f3c3fa8257107a 0x1414261409f837e) (w 0x30643d741378726 0x95e075835282ff 0x3ea154c1fd0295 0x24e410442ef80e6)) (q (w 0x232426b42099a7e 0x24e469f86d90412 0xc465d088ac8413 0x12521a3c0971685) (w 0x9541ad43538ab2 0x8dc310436f85fa 0xec632288b70d66 0xaa619882a90659)))) (q (q (q (w 0x113e3a487750761 0x11662a985350b21 0x207a264c5fd1039 0x17b64e1884f049e) (w 0x126c5fd860f0c45 0x2a5c45981950c92 0xcfe380833e8c43 0x1082311c34b114e)) (q (w 0x36434ec63f0c52 0x204206cc2790bea 0x14c431080d90c46 0x16446cb846508ce) (w 0x1e9a06cc1bf0b26 0x20c2fa813d0e02 0x5a407d80ff03c2 0x271414d80cf0312))) (q (q (w 0xdb41788283144e 0x9e409c836b0626 0x1c06c88d5037e 0x1a7206cc1bf1b02) (w 0x164c2c884650a62 0x188409c836a8c43 0x17d40af87db0626 0x9e406c8b2112c6)) (q (w 0xd2c19f40d9837e 0x58c3ad87c2867f 0x3660df80d9064a 0x45608b8115144d) (w 0x1582310c56106c5 0x2dc1b6836b048a 0x20c4678620848b 0x24541f5462384ee)))))) (q (q (q (q (q (w 0x113a34ec1391042 0x624523444f8936 0x97c41f8a971166 0x24141f5425f9036) (w 0x14141f54701906e 0x1c0e2828d1887d7 0x1c0c3accd290f31 0x2c19087608e07)) (q (w 0x23b4401811101ae 0x1d2420a820903f2 0x17fc29f88cd0622 0x119c2328d97000e) (w 0x164429a85310b26 0x35c513400b837e 0x26431a411185f6 0x5140418a5d04c6))) (q (q (w 0x9ec28682638c76 0x824088878f1032 0x14fc4668311082a 0x14d400580070bfe) (w 0x119423384730a62 0x6fc2c985911b2e 0x163423286408223 0x1e4c401827b022a)) (q (w 0x6fc2ff853f01b2 0x44406cc13d027e 0x14c40fc88528223 0x17fc2c9859108ca) (w 0x12f447642098a7e 0x20c12f8d290206 0x4fc09e83250f26 0x6fc4ae82090272)))) (q (q (q (w 0x47445341118222 0xe4c06f42099062 0x17fc0fc8837120a 0x21c302840281bf) (w 0x37a12fc3930a0a 0x119408884bd801e 0x21ea286c1bf0b26 0x14343b0c8cd076a)) (q (w 0x1644232853104be 0x36408881bf0b26 0x3c3b080de81b3 0x236a286c1bf04be) (w 0x12f23b0c505010e 0x38e44a644bd88ca 0x24a43bc82fb103b 0x21ea429c0e901c6))) (q (q (w 0x96446687491c7a 0xbec1ab875908d6 0x214c20888091386 0x365c003800f0a6a) (w 0x97c41084bd10ea 0x164429880d908ca 0x11ae0df81110b26 0x38c22286230049)) (q (w 0x1c0c198894f01d2 0x3c3808337099a 0x4e42c2813d0d3a 0x364235813f001e) (w 0xc9206cc1bf0222 0xcde6c081118f5e 0x5840b18dad0049 0x11160108017003a))))) (q (q (q (q (w 0xcde29f83371005 0x119422b8d2b0655 0x17fc13c81f90c72 0x12f613d826288d7) (w 0x188e4048d81106d 0x202449484111041 0xfae09c83ea8823 0xb766c082dd1031)) (q (w 0xbec3a480ab06ad 0x12ec10d469d96be 0x24dc48885df14b2 0x15640df88ed108e) (w 0xbc41c245df8532 0x1a4446686a10a62 0xbec44d869c870b 0xe1445682831386))) (q (q (w 0x6fc2ff846b0bbe 0x154c2ab8559000e 0xbc1c5446b81b2 0x2062017c3e507be) (w 0x14fc19b869d870a 0x3ac21943378bfe 0x10ce401884702f6 0x15640df846b066d)) (q (w 0x2b4192433781b2 0x1c062ff838488d7 0x10bc01787371bcd 0xe14373442f87be) (w 0x3642a8846b0bfe 0x1652235c1bf066e 0x12f43d3442f885e 0xea4217846508e6)))) (q (q (q (w 0x3c2ff811d0412 0x1f8c45683d3000e 0x11ac26685591062 0x47606c81bf066e) (w 0x82641f87d3031d 0x3642dd833f0bbd 0xcdc0e98208866f 0x47409f8209837e)) (q (w 0xb7409f8432866f 0x15642a881bf066e 0x211a19bc0d9023a 0xcdc3f181bf064a) (w 0x47409f80d90ab2 0xb741fb8802823b 0x6fc0dd82090c46 0x82608e80d90ab2))) (q (q (w 0xc6418a820f0e3d 0x14f41ab829b082a 0xb7614189c305f6 0x82419bc701037d) (w 0x1c54238825c867f 0x4fc19f425d9b46 0x83c12e42098412 0xa6c2ca8319062a)) (q (w 0x270c17d82dd06ae 0x40216ec13f0506 0x1d8442382dd1262 0x22b443d8505010e) (w 0x6fc0dd800f0412 0x154c2ab8559000e 0x10c216ec11d01b2 0x20743bf433f819e)))))))) (q (q (q (q (q (q (w 0x3a4071893105f6 0x1d8442383eb0202 0x21ec4188505010e 0x156408e82dd0412) (w 0x3660df800f01b2 0xa7208ecb831055 0xe842e6420994a6 0x25bc19281be85bb)) (q (w 0x6fc06c85e30bc2 0x1df4554801e87d7 0xe4c074847b090a 0x20dc55380df0e96) (w 0x6fc00783eb120a 0xc9206fc0d90bc6 0x3642f082790fb6 0x4cc1ff43eb837e))) (q (q (w 0x1414043874b0726 0x74c0df41338e76 0x2e2ac800a83a7 0x1dd420083b11405) (w 0x241441b81f7010e 0x16446cb84650016 0x156424a84d70b26 0x206c14181d3108e)) (q (w 0xfac4208803107e 0x17840df800f01be 0x1642005c08d01b2 0xcdc00540df9c3e) (w 0x173c0b0813283a7 0x97c28688208267 0x164c2c884650a62 0x333c55341f7837e)))) (q (q (q (w 0x20c443d850505f6 0x178c00581f70ab2 0xed440c41f781b2 0x178c00581f71002) (w 0x252a0fbc1d301b2 0xed418d859307b2 0xcde41488a70ab2 0x13421d8c2831ac1)) (q (w 0x164c6cb83d9089e 0x20c4410855906a6 0xfd40b483b11056 0x17840df83370266) (w 0x74c005808d01b2 0x2304408413383ee 0x178409988011032 0x7dc0e9800b01b2))) (q (q (w 0x2c29f81be8017 0x9e4542875a8017 0x178c19288368267 0x20fa0e9c0d9037e) (w 0x2d8a0fbc1bf12c6 0x4cc5898aa908f6 0xe4c4ae850504be 0x74c1c985b10cbe)) (q (w 0x257406c85e103ee 0x4ce00581bf0272 0x74e13c8a4906d9 0xa0c49381130535) (w 0xfd40b481d31006 0x2c29f81390bc2 0x44e09981bf01b2 0x44c3d983251035))))) (q (q (q (q (w 0x4fc0054113837e 0x248c589400b8226 0xffc22983d1003e 0x1414043825f1552) (w 0x153424841138726 0x1a2431c84570656 0x4ce4ae827903f2 0x74e41f85e3106d)) (q (w 0x161426681130266 0x2c06c85e1037e 0x126c1d78d8e8267 0x1cec4ae824283ef) (w 0x6fc266813303f3 0x4ce00580d90bc2 0x21ea121c95d0e1d 0x2b1219bc8a70bc6))) (q (q (w 0x9342c9846504c6 0x156440882fb06b6 0x7dc6d24263827e 0xbec1ad8b77174a) (w 0x98c2f1841110ea 0x1c2f0813f06a6 0xad400783370ab2 0x6fc00581330486)) (q (w 0x178c404413381b2 0x44c09941f79022 0x6fc06c85e1099a 0x1eec0cf81e08267) (w 0x5ec34683070c2a 0x17840df895d0266 0x13340fc800b01b2 0x2c06c85e1037e)))) (q (q (q (w 0x3666f7829a8017 0x4ce09a8275115d 0x22aa0dfc5a7013d 0x53c3f441f994c2) (w 0x98e071851a8487 0xebe23d84850031 0x1a9c1958b0911d9 0xec64ae85ff0a92)) (q (w 0x227c5818b091221 0x25742ff83b1107a 0x227c67c8b028763 0x18ac3728a58876b) (w 0x227c58183b51222 0x17fc1d8834b1622 0x44a1d8c00b0532 0xbec28b43b58c0a))) (q (q (w 0x6ec14186dd1652 0xec61d881be87a3 0xf6653d82bd0b99 0x2c3e783251079) (w 0x6fa1fbc1bf07d7 0xfde1fb84119622 0x82c5d782951af1 0x286423b819d0b62)) (q (w 0x10be4a6811b12ca 0x1f3c189831b104e 0xf461e885ff0016 0x10be2ff87cf085d) (w 0x5e41c08d0303d1 0xcec45787bb0436 0x17fc1e88827085e 0x21c400583a90f9e)))))) (q (q (q (q (q (w 0x6fc00584cd076a 0x2c441fb83b1000e 0x44c43843b1837e 0x44e2f085e31622) (w 0x44c1d8853f101d 0x2c44266800b037e 0x2c4444b4113837e 0x6fe08981bf0016)) (q (w 0x23721d8c31d06a9 0x28ec64c43b58d22 0x209a1e8c1bf0506 0x203c1f883d102b6) (w 0x17c40ce800b0f9e 0x1e1a0adc1bf0b5a 0x56c61980af00f2 0x27c2f8873b07d6))) (q (q (w 0x16da005c1bf0016 0x2a04fc185073a 0xbc4580400b8822 0x1ffc18d87e6815f) (w 0x6fe1ae82c682b7 0x4721e8c5e50b8d 0x47644788ad0afe 0x1f6418188a31081)) (q (w 0x226433c82cf1026 0x14ac271888309ee 0x19e416586630aa2 0x184c51286a90622) (w 0x2612188c82b0c1e 0x319a1f5c6110c1e 0x17ec6a143f1894e 0x10463138b1687ef)))) (q (q (q (w 0x47644783110239 0x12ca188c8610985 0x18d46d9442f935e 0x10c60fd8417090a) (w 0x36d2219c02d0395 0x9d4105444f8316 0x26409789fd05ce 0x54c23e882d0b2e)) (q (w 0x13942be83ce85cf 0x175403081b088d7 0x8fc55d44718bae 0x12562a188c48923) (w 0x12f641c800b1075 0x1992268c13b1b41 0xb4226bc16502ce 0xc34353450d80c2))) (q (q (w 0x202c007880c8a37 0x2c007877a8aa7 0x173e54788868b2f 0x5c22efc4c10d69) (w 0x15a4628460585fe 0x2c343e5461189e6 0x1a3600787c68c47 0x19e427246e58f96)) (q (w 0x2f6400786828dcf 0x56458686e48e07 0x56400586228dcb 0x317437284ad0b9e) (w 0x173e33889c682b3 0x1b96229801f079d 0x150c0aa85a509c2 0x40a387c4f70a96))))) (q (q (q (w 0x22600f80190112 0x13dc0aa870f0ad2 0x222387c5430a96 0x150c2a584f702aa) (w 0x15a41e284e08113 0x22627b870f0112 0x224387c56d0b41 0x1c3a044c4f702aa)) (q (w 0x377a387c4f702aa 0x166447a801f084e 0x150c2a584f708fe 0x1d660aa8aaa8b33) (w 0x1664044476189ee 0x8a044c7610e1e 0x32dc07683cf15b6 0x55c27b8a8f1bf2))) (w 0x224130836b048e 0x59982aa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(3,67),(4,66527433515093),(5,14295179351),(6,1148555359906676919),(7,712789),(8,7010586963918794817544),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,657604719426961424),(19,609136625549358436973267959942),(23,97926828689898649003040838),(24,1008875592206434356),(30,119989023840511190087385094),(32,1017921280006226061),(55,16712122581),(56,981897982156111924),(59,7674750854956036792455),(68,1013428127081701544),(70,1491011),(71,123709488177287),(73,7121298999747663904928),(77,15168250052),(78,122059683528839),(79,124259109609605),(82,8264952044637557104692),(83,17114652865),(84,8818012098223959105577),(85,14905446628856175190060),(86,140200685887542),(87,14764957757),(90,62871669742819887916654734),(95,981897982156128310),(101,5071174397523272421231499501068471),(108,148569127168390504817866457094),(111,140194242871328),(114,117110606307475),(121,99517749117076),(123,1035947774888738918),(130,972870438983204997),(136,106114953060404),(137,1035945020404588631),(138,51130982113313),(140,107764219953204),(141,15235268791),(142,7181353014),(147,138003609223383),(148,120960709206217),(153,67102135294169102117118094),(155,120960574963913),(161,572024227046481959),(165,7121298999747663904913),(166,123709958094993),(171,1013416031178530976),(172,15101075639),(173,9371765736939972976680),(174,107764287611028),(175,70126220505421030774784055),(184,1315075283132653572),(185,869294794445946934),(187,7084401001952498221200),(191,12617801780),(195,810742502202318980),(199,140200685936802),(204,15089679871965743341574),(205,10847144907794660253702),(206,127558516842665),(216,819750800968704134),(217,1035927981531660455),(218,1035923583082487942),(219,1035927981128999046),(220,1035927981732978822),(223,8486430125394151063735),(225,15168020649),(228,140204243165391),(233,8486403099393105141824),(235,1148553157863252130),(236,17114603703),(237,33249297426088229165522985),(245,15168209065),(247,46734747541524),(248,130857387614409),(251,8486403092796035375156),(252,559615396536329527945854353576),(255,1144041311025496151),(258,127008358432936),(260,17614096554156082120646062487361650708),(261,102266259734690),(267,123709823721665),(269,13154754729),(285,860289795288826018),(289,1013402285940146216),(290,62871263855895774569308296),(292,120960709206197),(296,13490487460),(299,1108002618603905186),(302,9683530055974472675523178019271357606829696057384),(303,117111948648617),(305,76774648619694612699709566),(307,15101239484),(312,69825498669118),(319,609136625549358421578964369570),(326,6863013048721104756898),(336,436884902143926289),(340,8523265060148270612625),(347,574468258824028433212132106404),(348,995412629463040040),(349,572010483352567863),(355,12752183462),(356,9076843046387410395302),(359,135252682399925),(362,8302007725051375820960),(363,436899746289295377),(366,896276805966422054),(367,981897982156013608),(371,8302034746096900776072),(373,972894631594926228),(374,1044959373195649106),(375,87970863521927),(385,12953510050),(386,936862534900097186),(388,106115691282594),(392,8117549295912521187534),(401,32038895686787773938122796),(402,12953395362),(403,722988416932649641539545645060),(404,869299743725289634),(405,120960574931113),(406,127006345191596),(410,837766849014022289),(411,9371981927318366920809),(414,869299194305044640),(415,74355690085702754573393952),(417,1044962119425343663),(419,936860884424458385),(420,32039854985043498058162180),(425,572010484829118496),(430,1035941177416278183),(439,35737148137504),(440,2804229396311381688324),(441,16510279843),(442,32039670540121858879045636),(443,26374619235),(444,887298196832829572),(445,896305396087570564),(446,950348591616016516),(447,124804368744580),(450,1148545454838390816),(452,1459208065542299652),(453,1459212463857246212),(454,8302007727800893153481),(456,70125667467949770584162437),(463,954875284611965060),(465,32038969464754120205443078),(469,123709823770784),(471,119860794826885),(472,571992890830880815),(473,12027664488512367419398),(474,140203236532414),(475,12027736550504854511622),(478,135254628827351),(485,1035945575865450695),(486,963883583378350214),(487,1035941177416278150),(488,4464607518428148318249),(492,33249297426088228964261943),(500,954878033323925636),(501,544994385696464934),(502,121502545199169),(503,14496727185),(504,609136020865042665327647940745),(506,1892516),(507,16711876823),(508,123708548587689),(515,869298093988085922),(516,106115489874080),(517,1076487319165960318),(518,15101239456),(519,17114579119),(520,1108013067185807558),(521,123708011520162),(522,15053020595190753755202),(524,923326993851793540),(525,9408884429267144188066),(526,932334193106534532),(528,120959232491682),(529,986377388634980484),(530,12953510063),(531,119860593524899),(534,140203236171938),(535,414377898989232148),(536,76775349870719781553152165),(537,3837138962656239099909),(546,96768365977616),(550,314465182945278272999891836969),(551,2150098843603716459575852614696964),(556,53332421566496),(565,609136020791255689033481257094),(568,609138438975003871658447847592),(570,17114652855),(571,15167987876),(572,53330676531260),(577,8560302678878136598664),(584,106114617499808),(586,1843419),(597,140202431144134),(599,16711852201),(603,1108004270019068111),(606,963875881494413376),(608,554003234286264358),(612,14161617092),(613,8117540287059636330629),(616,35737685008401),(617,571992889958408224),(618,15503646892),(619,137455463973027),(620,103908211408944),(621,105015844151461),(624,122060287959238),(627,999917878962151625),(634,136904768757975),(636,2048061),(640,972894627433259077),(646,9076694405056833142919),(649,53330676514864),(650,999912929481719953),(651,1338799984786681399450123550998534),(652,52232909922324),(653,14765531309),(654,118210252169394),(657,9076816019291618558130),(661,122060220833975),(662,9261310487120478986302),(665,110513872142498),(671,1482921),(681,117661972725812),(688,106115557081250),(689,311992929939422362203222278210),(711,14905446628856040955950),(715,657599221734514775),(716,4564074537305725441467854248648836),(723,1843413),(725,99515802632276),(734,1013431426421997652),(736,4501505510174120886311),(743,140203706269911),(748,7637807827212716613768),(750,2089209),(751,4685968447862754230310),(758,2150098845719521151874586942537734),(763,14942159958721828036612),(768,124259109806244),(770,10773173287763390537732),(771,1148545462221480112),(774,124259109773476),(776,1013428127551529120),(778,103915996954786),(779,118210990252192),(780,96768365985928),(784,7121298993149788831904),(785,12282257494),(792,140203236532431),(793,1117014217918627960),(794,1144045712428351662),(807,7822338331541218074789),(819,97311141642272),(820,15101141161),(831,1035941177416278159),(833,981901280825409620),(836,106115154329745),(837,140201625485474),(838,14228414551),(839,1148553159809269922),(844,33551602663459632861003820),(845,9076816018191838306482),(846,70124338933021911296671776),(849,123709823844560),(855,941361730507317316),(864,140203706269886),(865,113260906021007),(867,4464575966839121977352),(868,1751936540138848260),(869,1769950938648330244),(870,13758963876),(871,1787965337157812228),(872,414377898519330836),(873,1751958533056086060),(874,1823994134176776196),(875,1008928926910283980),(876,1842008532686258180),(877,945855437886095507),(878,47832917008403),(879,127005875388585),(880,75869172023864364499280034),(881,70125667499474967975755911),(882,8486484173537817460935),(883,972895731106496695),(884,972868239959949445),(885,7969952820925856006280),(887,3252503),(888,12148039828),(889,1540275),(890,3350807),(891,797212457570738214),(893,7969898762884705681448),(894,1013431426019131444),(896,1148510820222115872),(897,981902380739707084),(899,3350821),(900,77077211823232327721869353),(902,891803995416363143),(904,75869172023864365237502114),(905,3136216737647807332357),(906,1769972931565568044),(907,15503794372),(908,1783483730447679532),(909,14352044320389790793794),(910,1819512527466643500),(911,1842030525603495980),(912,32038895664264827462058000),(913,12282355881),(914,1148539963052564642),(915,14499618272979467206722),(916,14794766178158820032578),(918,120958359683124),(919,140204243271870),(920,74356280534697629862477956),(921,140202162430114),(923,3252549),(924,3318085),(925,1044962121438535813),(926,137451101601954),(928,8560329687830711632034),(929,9408947485158948569250),(930,1819512527936528430),(932,14942340130748496445506),(933,14295834771),(934,14610298737421724516418),(935,127008023060627),(936,140200686092433),(937,127005875388591),(938,262472305868950137102397882384),(939,1013430876934611104),(940,1013428677844271297),(941,110513871986854),(942,106115355779234),(943,118209647952019),(945,1013423728363954336),(946,32989308690452),(947,123708548317319),(948,127557107785904),(949,117110136520868),(951,19647332235249081842475045),(952,80273342496875),(953,756685010740740136),(955,76775054650757557179908238),(956,900800198816596040),(957,954843394345042004),(958,864771401797632064),(959,1143994578694602878),(960,963850593599782998),(961,819735405523927094),(962,1035908187637710950),(963,1008886589873487968),(964,127558449995952),(965,1148524019999588512),(970,118761551700173),(971,810728206269186100),(977,103910358917182),(980,127008023134409),(982,972895731307823287),(984,15101173948),(986,15101141125),(988,1130538761300140230),(989,102266461036706),(991,8523395679932774629508),(992,118211795869897),(994,1040449724912951465),(996,1794261),(998,66498890031610684440100996),(1000,1148544911525945506),(1002,77078097870495646521802942),(1003,9408879921819226218658),(1005,127555161366691),(1006,1130504123932049570),(1008,999917328870719671),(1014,617050326306177060),(1021,15101141168),(1027,2150098844208105591415719610859524),(1034,1117016417478754424),(1039,2150098844208105591415721020260358),(1046,936844940499099784),(1049,144296838723723621971026709771024144056324),(1050,1117012568181407864),(1057,29140078370836),(1060,1747420847360221188),(1061,512560070679870683213390626860),(1063,292763115857379348),(1067,130857454805197),(1068,127558114353320),(1069,99517144924307),(1070,3837251565841264443409),(1071,2150098845719631841347876782391300),(1072,119861063303365),(1073,90714071801876),(1075,1116972980930379896),(1077,959359089606967336),(1083,106115154329760),(1090,990895280638247006),(1096,65894390187793823386845316),(1105,53332018733109),(1111,105015642783906),(1113,463922444504809545),(1114,3837287601237500936200),(1115,69825297276990),(1116,9408812373322977894598),(1117,3837386676579804168214),(1118,463922444504735766),(1119,106115489931426),(1121,140203706269907),(1122,1802459),(1123,572017629976780822),(1125,34088551882774),(1126,2089180),(1129,123709488226505),(1131,2023644),(1132,15101264008),(1133,14497095816),(1135,136903760969800),(1136,119305065365576),(1137,4685936901221664596009),(1139,17114562748),(1140,981897982156275784),(1141,122106193731489567527477280),(1143,120957554376744),(1144,1144045712428294318),(1145,117110606307506),(1146,1013429776952729733),(1147,130855843913903),(1148,119303454752840),(1149,119303454769224),(1150,1008925072914382912),(1151,118756383391808),(1152,17114259634),(1155,981897982156251301),(1156,1040450275608510665),(1157,135255031472338),(1158,1013431426019229760),(1159,127006278058152),(1160,2089148),(1161,999917878962102407),(1163,572024229194113079),(1164,117112150016197),(1165,2040009),(1166,120958427185314),(1167,31435871762645741338026025),(1168,995412629463138356),(1170,123709823721632),(1171,30240126828564),(1172,900801844728102964),(1173,140202229817542),(1174,136904768684215),(1175,1116974629257904180),(1176,1143996227424780340),(1177,262470492037476332793191841836),(1180,51682885427219),(1181,7933005284632488460420),(1183,135252212596799),(1184,8523368650087532626056),(1185,3579051173861910544396),(1186,17114341552),(1187,990910679707459732),(1188,123314344747336099095494722),(1190,104465886945415),(1192,864791188107345973),(1193,572024230267854903),(1194,7305734904839054360711),(1195,140202229817554),(1196,103366375415956),(1197,8560262140434176327816),(1198,1384611),(1200,119305065381960),(1203,123708011618466),(1204,810736450055700532),(1205,954851638131720256),(1206,1107986125593821247),(1209,1148541612789596302),(1210,123709555400902),(1211,21103644531929143198848045331077283846),(1212,999917878961954982),(1213,1013431976446263501),(1214,140200014921894),(1215,46733808001044),(1216,17114800344),(1217,140202833805520),(1219,3837359656632179826705),(1220,106115624149152),(1221,140200686117026),(1223,118209782366374),(1224,8486470663837037428870),(1225,17114456239),(1226,262470492295739760873408970758),(1227,972894631594893460),(1228,968384431541878929),(1229,88515048603696),(1230,127558517137613),(1231,571992890495336480),(1232,118761551708365),(1233,571992890495352870),(1234,140204243017918),(1235,32989040255012),(1237,436884902009765905),(1238,1044959372659728548),(1240,572010484829143110),(1241,1013428677307252896),(1242,274854729019115366590001463342),(1243,106115020112032),(1244,15571107877),(1245,34088820334630),(1246,5903624693511881302084),(1247,572024229798355023),(1249,35737685065760),(1250,34088551882790),(1251,140204243271902),(1252,8560329703775375245478),(1253,17114652870),(1255,262463237818372264576912883718),(1257,17114652838),(1258,851279296895164548),(1259,32038674249289998237212676),(1260,571987392802971689),(1261,100617461989524),(1262,46733271162933),(1263,127554288156712),(1264,572008833883758630),(1265,792729753027379335),(1266,76774980764688875326275726),(1267,81919790981188),(1268,2150175606465544500002193808932908),(1270,12282404997),(1271,1071984270166646950),(1272,53332622876704),(1273,1108012517094449353),(1274,100616857993255),(1276,571992890495377446),(1277,136905775022248),(1278,1013406682913554568),(1279,572010484292018208),(1280,53332018872373),(1282,69822679752751),(1283,1035937876733272169),(1284,436899746289025041),(1285,97311141625888),(1286,1148555360443678935),(1287,106115691421858),(1288,463901001746030614),(1289,114905475416096),(1290,1040437629076996258),(1291,860244157368016937),(1292,1008923424519667808),(1293,4686022469615054348320),(1294,106115489996962),(1295,103366375415972),(1297,1900707),(1299,32989040254996),(1300,4058752127206357917734),(1302,123709488275637),(1303,53332018855968),(1304,99517749108884),(1305,69825297104947),(1306,53332018872340),(1307,1148553160883396798),(1308,1044959372659425413),(1310,8302025743299115614368),(1311,144297005627753958997277645950011090026500),(1312,55011511845290072835792916),(1313,990910679572709509),(1314,9371909852130196578344),(1317,38387232159450402621153321),(1318,105009870544944),(1319,118760745992327),(1320,1044959370444939432),(1322,477901680655144386133087395881),(1323,68010194902618803598303392),(1325,7674566190327676371077),(1329,118211795378312),(1330,1035946675040731152),(1331,46733271146546),(1332,1044962122311065775),(1333,135252212621460),(1334,292766963879641105),(1335,127008694263970),(1336,16711844040),(1337,468430989786751023),(1338,16711950549),(1339,8302025743298780012704),(1340,972895731307806868),(1342,123709555335369),(1343,1076480171736342663),(1344,2039893),(1345,6161680951611394547785),(1347,74357239914028594649227462),(1348,1108004270018969747),(1349,972895730301067411),(1350,1044948926493753519),(1351,15101239489),(1352,2040039),(1353,138001461469350),(1354,391843407506776071),(1355,3837386689776091471910),(1356,127558852452521),(1358,1892389),(1359,4058752127206894788649),(1360,123708548219025),(1361,126997619974194),(1362,1013428677173125280),(1365,1013428677844271264),(1366,1013428677844263072),(1367,8597155632980245651604),(1369,14496825477),(1370,990910679573217413),(1371,69827176308815),(1372,16711999704),(1374,127008023060646),(1375,69825297080375),(1379,1035937873579024425),(1380,283148828649031044570458329201318871220356),(1381,15973802160),(1382,9076843046387410083975),(1383,1121513419298078901),(1384,124807187701924),(1385,887266306565939208),(1386,124806717800596),(1387,118211795779765),(1389,1013430327178879174),(1391,127008023036070),(1393,127005875388551),(1394,463918595878494230),(1395,2040024),(1396,74357498236005667501957255),(1398,106114684649634),(1399,135252212621487),(1401,127006345191605),(1402,70126220906302428157116551),(1403,19647332235249081842548777),(1404,12953551010),(1406,17114456257),(1407,1008927826861736032),(1408,14765490299),(1410,138002602205346),(1411,532369531816794499237045960839),(1413,2040054),(1414,14429905059),(1415,1013428677710069908),(1416,15101239465),(1417,117112082899145),(1418,123709354008769),(1420,7969952822021810364549),(1421,12953510054),(1422,123709555335328),(1423,106115557105826),(1424,38387232159454252388393015),(1425,16845930660),(1426,14765555876),(1427,12953493652),(1428,468430991934283783),(1429,1013431976714764495),(1430,1148541614803321039),(1431,995412079304810661),(1432,123709488275652),(1433,103908211294240),(1434,3837386668332997222436),(1436,2150190453584585897409895756611588),(1437,140204243140798),(1438,1130538760897487046),(1440,88255421988844984502124548),(1442,118210453495989),(1443,2576128490155799620174094440783916),(1444,53332421550148),(1445,69825498669088),(1446,572010485097603104),(1447,7084198295982559535168),(1448,17114521790),(1449,140202632470718),(1450,106115690905654),(1451,14765490363),(1452,17114521793),(1453,14905446628855638204448),(1454,3837386691973973729321),(1455,53331481927712),(1456,1117015317564457080),(1457,981897982156210240),(1458,69823350923296),(1459,1144034165945630846),(1462,990910129817329812),(1463,441397847553171511),(1464,118761685901510),(1465,69827176046639),(1466,249),(1467,69825296998447),(1469,262470492148165809933201719312),(1471,1040453574143418569),(1473,17114579127),(1476,110621398517228526578941998),(1477,3837386676580274069545),(1479,247725470584791078),(1480,1121493075581255844),(1481,468430992672219143),(1484,1148555360443490494),(1485,17114521783),(1486,1148545463832150192),(1490,69825297129531),(1492,118211795820692),(1493,549493036716564530),(1495,108312969494662),(1496,3837359656632179630088),(1497,468396903785209861),(1498,414377900465856589),(1499,1107991623487602860),(1501,105011884277854),(1504,15101264020),(1505,69826370846779),(1506,698225990771489792647470661644),(1513,14905446628855839596585),(1516,981902380337037398),(1517,999917878962176183),(1518,7969961829224622252167),(1519,33539064520742),(1520,21103644601263457654040081686669410348),(1522,116010624778388),(1523,9150557956290641444984),(1526,106115624304785),(1527,140203236335792),(1529,122060287959111),(1530,8523368657784785150088),(1531,1117012568382709880),(1532,1540283),(1533,4058752127208774099017),(1535,887266306096152584),(1539,122408425186410819356295234),(1540,119688342092277903713206338),(1541,121502545199136),(1542,1004420928631717972),(1543,1121517267924459668),(1544,70126220825214540153864254),(1546,1004420928095387712),(1549,1108007568553951303),(1551,1040453574210543817),(1552,609136625549358428175966994566),(1553,8560262142083443769477),(1554,968389929234120836),(1555,17114505421),(1558,6493974569610130817159),(1560,3837359659931050475552),(1561,12148088979),(1562,212945636320753039272520499204),(1563,12027664488512367419431),(1564,1044959371048943784),(1565,463901001544548359),(1566,468430992672694351),(1568,1148538315999994054),(1570,1076486768202145926),(1571,2040023),(1573,436900845800652817),(1574,53332622876737),(1575,515044718053547161498277707908),(1577,1013428677307343008),(1578,8191282198221545406598),(1579,66800826099900788803485832),(1583,1013428677709955220),(1585,123709555220628),(1586,4990042280206309504228332823380116),(1587,609136020865042665328319463561),(1588,17114800353),(1592,131404995559591),(1593,972877036052947077),(1594,16712122584),(1595,972895729294057607),(1596,69826370871355),(1597,7785431311700773118084),(1598,609136020532996765652469997702),(1599,74357424381469331073163398),(1600,14496702599),(1601,571992890830938160),(1602,117112082866324),(1603,54432000286740),(1607,67102983902949884982067334),(1608,453117490250211826354417614911),(1609,103366241132692),(1610,127558516908205),(1611,14765490355),(1613,1004372540053184550),(1614,1892548),(1616,1108004270019092678),(1618,2040028),(1619,10810269458237556883522),(1620,2039991),(1625,1013431976379097248),(1627,116560313360519),(1628,1126035162276708530),(1630,463901001544704022),(1632,136904097587413),(1633,4685936917166730846270),(1635,140203706294462),(1636,118760745894033),(1637,122056529363007),(1638,135252212498579),(1639,81917643251765),(1640,53332622934081),(1642,140202632265903),(1647,1013431976714756297),(1649,119859586490514),(1650,792726454291046533),(1651,968378385771675814),(1653,103366241099924),(1656,137453249339580),(1659,17114521813),(1660,17114456254),(1661,35737685082132),(1662,46733606690866),(1663,46733606707253),(1664,571992890495377430),(1665,617050328453922884),(1668,1040450275608510662),(1669,16711852215),(1670,1108007568822436055),(1671,10738532373),(1673,8191336258459906752654),(1674,14497095828),(1675,17114341545),(1678,136904768659639),(1679,16778797229),(1681,74961665921338909939368081),(1682,468430992672546863),(1684,11342610577),(1685,121502545084448),(1688,35737684967444),(1689,16712007905),(1692,999917878962151559),(1696,123709958054086),(1698,38387195238940657437827113),(1700,35737819324436),(1701,118211795853513),(1702,119311306784854),(1707,9933299848),(1708,17114652862),(1709,3173137230899041058820),(1714,114905475432480),(1718,16712007893),(1719,1747425245675167748),(1721,118759403815059),(1723,945858738031591571),(1725,1144041864137408686),(1732,10256777048639016419346),(1734,999917878961578119),(1739,53332622811168),(1741,1787970838340345860),(1744,292763115588943889),(1745,144294679032498808326202026140991415001134),(1748,9076870067985174569126),(1749,38387232159441056772317225),(1751,76775349870721431156162734),(1756,262460819745340580137078677510),(1757,140204444598494),(1759,572017632325853246),(1760,1008926177124515936),(1764,4058752127205888016406),(1765,4058752127205888040982),(1766,999917878961954963),(1767,13758931132),(1768,123159531061436),(1770,1802419),(1771,1013430876867526849),(1772,14161494171),(1773,8191327264454791561351),(1774,14161526967),(1775,549710667369995835211026317444),(1776,572004986935435337),(1778,8560329705974398263431),(1781,123709488275639),(1790,468400752277233669),(1792,9076870068535266394247),(1795,463904850171043881),(1797,118761551102085),(1801,436895898468458528),(1803,7342691439533838475398),(1804,1148555359906750654),(1805,15569821733),(1808,1044959370444898472),(1809,292763115857453076),(1811,8560307155533218316329),(1815,243207025469734916),(1817,123708548628676),(1819,262474118076930293647676858374),(1822,14905541226988472623148),(1825,35738289143825),(1826,8191336255711127683214),(1828,752161617890566214),(1829,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613628 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91c24886591b51 0x1a7c0aa826106d6 0x40c25388d718ce 0x152c6eb879501da) (w 0x22427b81570b32 0x55427b80ff02aa 0x55c672810482af 0x13dc0aa82610922)) (q (w 0x58459241058112 0x1ec46eb8561086a 0x109c19241578a96 0x22424a810502ae) (w 0x41622984e08113 0x13dc0aa8aad0111 0x22441bc8e328113 0x109c00c8023003e))) (q (q (w 0x12540448aa50c22 0x2cf2044c15509ee 0x22bc16541578ca2 0x15ac59d42618cf2) (w 0xcc428e44918ce2 0x272c03089d28b33 0x1c3e2a384c28c23 0x1dd6474876190c2)) (q (w 0xbaa370c5f50dc1 0x94c5bd47958cc6 0x2094007882284a7 0x2076004883a8f63) (w 0x91c4f74853897a 0x91e0fd81ad065a 0x22ca196c2950eb9 0x36ba24dc49b0aba)))) (q (q (q (w 0x21fa2aec417086a 0x176a3aec00f0016 0xefc42ac16302ce 0x1c2434c7cb0cea) (w 0x154a43ac57b0aea 0x16c244dc80d0016 0x18243ed48ab8bf6 0x1f6e13c87da8c13)) (q (w 0x59c0b085fb0b65 0x381c3b948c18fbe 0x233e0b083f49193 0x9a468c4f70b49) (w 0x9e0b38163003a 0x173a3e9c8cf0fa5 0xc6c46348d58ad6 0x168421b8426918f))) (q (q (w 0x13dc0a984950b4a 0x5c495878091bb 0x21a2472c01d0042 0x842cb48698bde) (w 0x277a474c01d002e 0xaf445e48ed8bca 0x240e47488c0857b 0x127c33c846b0a55)) (q (w 0xaec3f1446b89e2 0x33c5878cf70f9e 0x11ac3c18a4105f6 0x5c3bd84f1093e) (w 0x584306801d0042 0x1dec3e985bb02ce 0x5c010877d0f02 0x1dac3d74905803a))))) (q (q (q (q (w 0x5840b2877b120a 0x59600e80170042 0x31523b5c5e51b55 0x255c22e8dd911ba) (w 0xe843b5877f11aa 0x13dc2b6814909c2 0x1f4c3c1877d040e 0x237600b8021003a)) (q (w 0xc4c18d8b510efd 0x23743e7813f06ae 0x7400b87830efa 0x1eba46ec2f10042) (w 0x23740bf46f18de2 0x8400e80170f02 0x77c09f8a0a91bb 0x58427b80f90f9e))) (q (q (w 0x19a4622490582c6 0x239451a87cf11aa 0x19c434884d70926 0x59448280cf0b76) (w 0x843be87d30f02 0x111226bc01d002e 0x320c1ab824d0276 0xbc426b87e30636)) (q (w 0x1df446e87ab02fe 0x5c010801d0f06 0x17842f188ec89af 0x240c26b86f08fa7) (w 0x240c3c08b0d1182 0x135e00e8021002e 0x59c0b0838f0b6d 0x23062be84268de3)))) (q (q (q (w 0x23562ba857b084d 0x23760b381610b6d 0xa0c06a80dd1869 0xa0c67e816491cb) (w 0x240c26b86230f06 0x7400b80210efa 0x178c36687c282cb 0x118c3ea44d782c2)) (q (w 0xf3a231c67108be 0x109c68684ab09f6 0x188e46a8671003a 0xf2231c4630269) (w 0x11cc4de403d81aa 0x65c1d685cc8fab 0x241624c84b29207 0x43c098491581aa))) (q (q (w 0x81c010841f0afa 0x248e1898165028e 0x1de417f83831265 0x14ec4cc8a270972) (w 0xc8405080ed01b6 0x15dc3f18135063e 0x248c21386230a22 0x80400e80170042)) (q (w 0xa642dd87d90f7a 0xc4c2568165028e 0x125c6928932884f 0x28043ec87bd0c92) (w 0x289c14f82d3042a 0x10a426b80db0506 0x8400b8781084e 0x3b45504427803a)))))) (q (q (q (q (q (w 0x138422f80a1079e 0x8427b856d026a 0x806100801d002e 0x1f7c27e80ed01fd) (w 0xc4c10087cf084e 0x5940a382990b76 0x5c00e80210f02 0x178c1f24201895a)) (q (w 0x315422f812e884f 0x12b407644d789c2 0x144614c80170042 0xdd437f8b6f0da5) (w 0x8541c3838302e2 0x170c513829f0faa 0x1f3c2f18473084e 0x13f427b806510ce))) (q (q (w 0x942888d1501f6 0x6540cb82830fb2 0x1e043d586170ef2 0x7400b8165028e) (w 0x9dc22241958042 0x65c47281950146 0x80470389c50f56 0x3912051c1650f7a)) (q (w 0x13741e7841f08be 0x656103801d0042 0x26b2100c5771181 0x1384271819507e6) (w 0x58408186010402 0x127c0b2814702ce 0x584306419589e2 0x16ec0ca420182ce)))) (q (q (q (w 0x81e09e8c4a832b 0x1e0405181950ef5 0x28e00e80170042 0x1eaa089c5bb0225) (w 0x77446441958c06 0xbc41b3836d0626 0x741418d6d053a 0x3fc06780170042)) (q (w 0x1f7c0b285070206 0x28c0b281470226 0x22051c0a30d1a 0xf3c27441138fa6) (w 0x1afc360865b0c56 0x178447641dd8ce2 0xfce22983ce86db 0x7400b8ca90f05))) (q (q (w 0x8043bd44458042 0x1e0c58687cb0226 0x8400b844510ce 0x2c6c3c14113803a) (w 0x7400b80210146 0x5fa051c16502c6 0x28c0bfc7af0616 0x5fc0b240a382ca)) (q (w 0x13f648d87c289bb 0x1e040c886170f55 0x51c32185970b92 0x5c01081130d66) (w 0x156c30e8165003a 0x13f4433836d0146 0x1f0c00e80170042 0x185c1b081de8227))))) (q (q (q (q (w 0xc4c70387ab010e 0xd860b2816302c2 0xd8459d86f111a9 0x13742cb87810ce2) (w 0x44c3bf80ad0f86 0x59400b801d0042 0x44c48d87de8227 0x9e40ef41138f86)) (q (w 0xdaa0efc16302c2 0x94189815104fa 0x77c3b9806d1c0e 0x1774433842700ca) (w 0x119c00e80170042 0x2b40518113074a 0x26fa012c4dd02ca 0xe942f185c70c86))) (q (q (w 0x943f1861d0226 0x180c3ed40ad8146 0x2e420efca9f0f56 0x5842f387ab04f2) (w 0x77c222416382c6 0x187405687df02c6 0x44c1d280250fc6 0x652012c0a302ca)) (q (w 0xe9469985e1153e 0x28c01287cf0c3a 0x28c634877e8147 0x111400e80170042) (w 0x28e27e80250f9e 0x219c47480890f01 0x8401287cf0146 0x960b2801d002e)))) (q (q (q (w 0x1e12051c56b11a1 0xc7c5e14025804a 0x172461b85c6815b 0x7400b80248227) (w 0x10dc2d040178042 0x10f421a80b8803b 0x15042d04025873e 0x65627b897482c7)) (q (w 0x77e1be837b09d1 0x77a1b0c4ef098d 0x52404e41df8aa2 0x3a4263409d8ae2) (w 0xa7406e817086db 0x109e17982850536 0x10d607080e70f01 0x111603e80730f01))) (q (q (w 0x137603c807f0f01 0x13f667e80db12fd 0x2d9a288c14114d9 0x31d22cbc47f0912) (w 0x4022e1c5070caa 0x179c41881910fda 0x265c2d7887b1a3a 0x2ae445385c3159e)) (q (w 0x5ec3ff850702d2 0x170e40c88891262 0x1042300c655155d 0x8746bd4411878a) (w 0x170c45841fb83f6 0x61c11186a08b87 0x35b42d784c701d2 0x141c34086510caa))))))) (q (q (q (q (q (q (w 0x5143d345af8532 0x185e0678d308c1b 0x3fa2d7c5af1161 0x1ba2131c10304c6) (w 0x141c0a4826301d2 0x11cc69584c48c47 0x21ec25180e30272 0x21c3bf82630f4e)) (q (w 0x141c03c803b0106 0x236c69888468077 0x5a408080cf04c7 0x188c44f803b0a0e) (w 0x249a01dc5af1162 0x127c1b045af82d2 0x222401d85c286c3 0x2edc14a820a8077))) (q (q (w 0x140c30b8b0e8b87 0x21843878b668c2f 0x188e24f85690aca 0x249c3bf8bdd1061) (w 0x127c0b489310e96 0x2ea402280cf09da 0x16c13146559112 0x20c2131c4f10f5a)) (q (w 0x24c43bf8263124e 0x2224067804501c6 0x136c564404582d2 0x42c0bd818101fa) (w 0x185c40c8149026a 0x1efc17586e502d2 0x33422f86550fc6 0x150443083c70efe)))) (q (q (q (w 0x138c32b84e1098a 0x13c426380490c46 0x42e444849f008a 0x13c40858c63108d) (w 0x1832085c889008a 0x3f409c859508e6 0x127c27884c50a62 0x222432a804510f6)) (q (w 0x241a131c10b113e 0x18ec27084610a42 0xf8c12684650742 0x5a43ff81d107ce) (w 0xe0455782eb098a 0x21ec24f84f1098e 0x1944448655008a 0x2ec43d343c784c6))) (q (q (w 0x131c1c083c70106 0x11443d849f09e2 0x42c44f88890caa 0x2182085c26300ca) (w 0x1efc272852108b6 0x42c19b867504c7 0x13c426384c50092 0x222424f803b0fc6)) (q (w 0x98a022c0450caa 0x137a085c675093e 0x98e33a85d508c2 0xf1e22e846109c1) (w 0x2a1a066c65d0199 0x1d5a26fc675078a 0x2c44a45478a8e 0xee444803b008a))))) (q (q (q (q (w 0x3272022c42b0715 0x3432306c3f50c9e 0x15dc43046178aca 0xdb61ca836c8c47) (w 0x2b9a1cac56d1bbd 0xee400c464f8a16 0x10dc03846559122 0x1c2346c52108aa)) (q (w 0x198c48545418a82 0x154a374c3130596 0x2c2a257c4cd095e 0x2032257c4af13f6) (w 0xd62257c4af188e 0x1c22a9c6b90b12 0x125455686fd0eae 0x1bc61d081948d73))) (q (q (w 0x35b2387c06d0d8d 0xf243d647798bf6 0x1ef6144844e8f5b 0x2a7a3e9c32d06c9) (w 0x15f431147d58742 0x1f6625788168c47 0x1f6e3d787d117dd 0xd2c40789690145)) (q (w 0x1f7e2fe87688147 0x1c430d87d51881 0x20042fe86070c72 0x1f643ed88110bca) (w 0x1d0a303c00f101a 0x1ebc43a860704e6 0x181e007880d0ce2 0x9340e581690d99)))) (q (q (q (w 0x179430387438fbe 0x13ec3ed88110322 0x2004007880d1032 0x1c3c3c746078fb2) (w 0x9343e8827d1022 0x28a387c7d90f5e 0x1cb2051c80f090e 0x2f428c47d5886e)) (q (w 0x1b244a482db0a3e 0x29cc10786d30e36 0x1b1c0e686ff0e0e 0x20141c383d71682) (w 0xe940c885e91026 0x2ecc05e86ce85b7 0xb6c5a484b50e9a 0x190c32483a5057e))) (q (q (w 0x37242e689030c96 0x189440881910b92 0x204c402863d0c36 0x28c3ea84290bd2) (w 0x1f64387800f101a 0x206440086071012 0xb6e3128aca8147 0x18f434b86e509d1)) (q (w 0xe1e33886bb1186 0x173403883a10955 0x6441c3861b0c56 0x20242f482db1022) (w 0x202438780a310ea 0x20643ec88010c0e 0x2e62051c00f101a 0x28c19982cb0cba)))))) (q (q (q (q (q (w 0x3c40688190ce2 0x9a42b08a1c8147 0x1f041c6854085b7 0xe1e275849f0252) (w 0x185c1c6c76100e1 0xe1c0fb867509be 0x19921c3c49f09d6 0x31e06384e30a4e)) (q (w 0x31c262810b098d 0x31e2d68675093e 0x3272085c6750821 0x31c085841190c2) (w 0x1f946f2873b0f2e 0x20240fb85e90b5a 0xfea255c5e10f5e 0x137e5bf83bf0d1a))) (q (q (w 0x1e3c09e8d2b0251 0x1f9412f8465091a 0x4a426f88110bca 0x97e2f084ab0726) (w 0x15dc08680cd0a5d 0x127c25f84bb10c2 0x1e5c08585e30232 0x1f942f08de50e76)) (q (w 0x7dc2d688090bd2 0x203a066c25f09da 0x31a066c0cd070e 0x1e8c3524015802a) (w 0x2484349880f018f 0x93431d425f9622 0x12ae09f8802870f 0x41644d868d0209)))) (q (q (q (w 0x10dc08284f10a9d 0x41644d8585083e 0x114c0828195101d 0x15846e841059136) (w 0x1e3c401812f012e 0x165409c813d027e 0x1a3429884650f5e 0x248421b80710a4a)) (q (w 0x41608286fd101e 0x7dc2f4860d0fc9 0x13ec5ed412f9012 0x272c30883cc883f) (w 0x41608287d8879b 0x1382017c737005d 0x6444f044bb8aa2 0x137e0828128897f))) (q (q (w 0x14ca28ccb931875 0x12943d4451f8ac2 0x149e4628070894b 0x1da43208a8d020a) (w 0x1ebc16d85418a3e 0x11ec29346078bc2 0x17843b48641020a 0x15dc2be80708a4f)) (q (w 0x17942d688108d1b 0x1b262f087e514a2 0x203a37fc14106b1 0xc6c34e4707892a) (w 0x5060a088010dfe 0x1a7c2a588d300e1 0x1eec34a880f0e0e 0x205c44d87af0d92))))) (q (q (q (q (w 0x98234ec527095e 0x1a740a08261852a 0x9bc13d87bb0f1e 0x200c293824d0d92) (w 0x226c3d785e10c0e 0x982293c4af102e 0x9863d787bb04de 0x226c34f88d30df9)) (q (w 0x203a303c4af102e 0x200c13086070282 0x1eec13c878f0d2a 0x205c44d87af04f6) (w 0x50612685fd095e 0x6444008a4d19cd 0xe8440785cb0312 0x13ec29384e50c0e))) (q (q (w 0x1f9425788171136 0x4a43e0892084c3 0x181e25788171136 0x16a42d682611021) (w 0x194c32c86610cbe 0x9342fe814114a2 0x5063d782db1006 0xbb2130cb330d49)) (q (w 0x1d1a34ec6490b52 0x172408980570332 0x111c358869d0b8e 0x133429885950b22) (w 0x203c2fe852707a6 0x181c40581410ff6 0x226c3e288110376 0x15e40084af102e)))) (q (q (q (w 0x1a54549819d0519 0x1ebc02b86a50cb2 0x15e40083130bfa 0x44e32c8e271525) (w 0x72c38e8dfd0bed 0x83424c84b903a2 0x3884176838102d2 0x204c40285b10b66)) (q (w 0x107a0ccc5310fca 0x16442a881990cbe 0x1f9408982610a62 0xc6c18e880100ae) (w 0xbc440c831305a6 0x226c1ad838506b2 0x1fec40785270bfa 0x205c303880b0282))) (q (q (w 0x4fc4074057895e 0x368a089c1410ff6 0x171c1158649176a 0x18ec408861b11e2) (w 0x12ec23283a1077e 0x2d944f885950ab6 0xf4c40988050a76 0x13ec40c8527169a)) (q (w 0xe1425788171136 0x1fec407811300ae 0x17f4303880b0282 0x15c2a0880280af) (w 0x15e3d785fd0282 0x1382089c08118f5 0x15ec2e741418d1a 0x17ac08541998c56)))))))) (q (q (q (q (q (q (q (w 0xf9c02883b68217 0x119c2c6426187be 0x226c3ec428d8ab6 0x40c27880ec85db) (w 0x149e009801b01f6 0x15062d281050b41 0x51c03c852705d9 0x16961e48d088a4f)) (q (w 0x1baa2e3c6791999 0x13b41e0807b09be 0x3a458c44df9012 0x1e5c0718bc08b93) (w 0x17de278849f0b92 0xe32265c0e90995 0x16c6c68adb0ad2 0xe36278849f0bee))) (q (q (w 0x1e5c0718bff098d 0x15f40a08d8d0742 0x24842a688090b92 0x334032849f00ae) (w 0x38c5b680cd89e2 0x202426f80810f2e 0x1e3c25d82068283 0x38c3cb8c8100b6)) (q (w 0x50406684cb128e 0x336278838d101e 0x303c1b0852110c1 0x12dc02d879701c6) (w 0x19ac66085c909ca 0x13c424f80cd102e 0x54413e80b8819b 0xd8646d88028283)))) (q (q (q (w 0x13c424f89a10d19 0x12ee504878e871b 0x4e40a28531101e 0x202407e84c5161e) (w 0x97c03844c780ae 0x38c3cb8d391342 0x1dac3f284c701d2 0x200406683610636)) (q (w 0x13841d08cf71032 0xe3427186751022 0x14aa066c4f1093e 0x1502066c0cd071a) (w 0x19d4271425f8292 0x3341fb881686c3 0x385c29740cd89e2 0x2ddc1ac438d8986))) (q (q (w 0x8441ac43f79c7a 0xf9402283e28423 0xa8618d82a0808b 0x672263cd4d0989) (w 0xe7a0cec5ad0be2 0x8ea021c043087a 0x110210fc2e1043e 0x392416840418082)) (q (w 0x138c27086630742 0x1106005884c8477 0x132e33b83c315d1 0x2562254c4a90a45) (w 0x3260648af305c2 0x32433282e915e5 0x32614785ad0cee 0x32464a83430415))))) (q (q (q (q (w 0x32614785ad0042 0x185410587110195 0x22bc14786770ea6 0x32e46785ad192a) (w 0x9a170c5ad1929 0x21842d840278402 0xba433284a10687 0x82c14785d305a2)) (q (w 0x9c2d68a69192a 0xba631386770196 0x137e2da8a3906f1 0x6bc26f8baf0b61) (w 0x3242d682e90bb6 0xba633b80cb004e 0x6bc1bd818509bd 0x3242d685d70baa))) (q (q (w 0xba433b80cb004e 0x19dc1e48ae8804f 0xe6c31380188197 0x77c35942e986f2) (w 0xdf4332840b0d0e 0xba42da81850832 0x186c170820b0d36 0x176c2ea8855035a)) (q (w 0x32c064828f0cee 0x9fa0d6c5ad004e 0x16d41cd80190d36 0x19dc170837b030a) (w 0x16b406580c9051e 0x288c01381ad078a 0x3261cd85b6804f 0x3220d6c1850032)))) (q (q (q (w 0x17ac01340c9830a 0x9fe00787f2804f 0x6042db42e18fe2 0x205c004880c85d3) (w 0x3c449440b9016 0x10e402044df910e 0x1072020c43f087a 0x136a291c0e301d2)) (q (w 0xde44a044db852a 0x1214201454186f6 0x327459783f48b6b 0x2d945af89328b93) (w 0x176e32389a28ba7 0x5842fbc5fd0b65 0x185c47a416182ce 0x524285810282cf))) (q (q (w 0x16f62a485bc8c0f 0x29f234dc54915fd 0x2574582469d8a12 0x118e2c084628d93) (w 0x98a370c6510dc1 0x183c34c4263878a 0x106e2fe841a8d33 0xb9a375c5e5153d)) (q (w 0x7d412942e78ae2 0x94e25b8c6483eb 0x23920fac1f51b45 0x320c41d46ff800e) (w 0x86a383c895104a 0x20a215bc179056e 0x3272387c8210bc6 0x8e42384711871e)))))) (q (q (q (q (q (w 0x20222ebc63b0bae 0x1f9238dc821004e 0x1c6c2f487e7004e 0x22042f287f08e37) (w 0xdf437387828e77 0x11b470946e786f6 0x20e4007883a8ec3 0x1f165c781ca8ed7)) (q (w 0x175a3eacb230d41 0x17540c2817b07d2 0x32741fa85ad0cea 0x17ec27a47d98bd6) (w 0x15b400e8aaa89eb 0x40c02d8394803b 0x65427b81491566 0x3c0058880872b))) (q (q (w 0x1f7e33c88288fb7 0x198414a81c30415 0x1fb600587f08fc7 0x13840068c7112f9) (w 0x107c27d865b0cc6 0x159c0b1400d8afe 0x107e12d899e82c7 0x120a2b3c5db0d69)) (q (w 0x64445d42d585aa 0x13ec60f44838bca 0xd2621583488bb7 0x215634b85790d7d) (w 0x21d64d383a3124d 0xe3c24284fb07f5 0x11c62f584709123 0xea42ac8c911985)))) (q (q (q (w 0x39c07087309177 0x93430c4731851e 0x23060a282ee8c33 0x12cc24b84991329) (w 0x13ec52748c38972 0x134c1b785d2918b 0x174e626813f0ab6 0x10545a386f51b11)) (q (w 0x232632684970932 0xf92468c48b1305 0x9d419a48b5916a 0x1e5c2428390866b) (w 0x129c08983c10caa 0x1ebc27184e11a1a 0x1e5e3258b5c8723 0x350246ac4670b25))) (q (q (w 0x812472c3c50ad2 0x205c44d88e50dfa 0x1bf640781bb095e 0x174e2e9813f1695) (w 0x201440980571012 0x1bf440c88e99016 0xe44448868c91db 0x19dc2f784fb077e)) (q (w 0x51c19887768d1b 0x28640185850142 0x50426a82270551 0x1a34050848d010a) (w 0x19dc3d789f314d2 0x132c47688030dfa 0x1632050c5ef0b5a 0x60c2d941418a76))))) (q (q (q (q (w 0x1f840d781df0ba2 0x16646ee82c7052e 0x16b433b85510662 0x1e3a0c1c7af142a) (w 0x60c0a084730d12 0x284404871b0816 0x1ebc40588ed1006 0x205c37e81bb056a)) (q (w 0x33444d40a1895e 0x12bc40b80a10283 0x17d412387e28143 0x2843f286df0f5e) (w 0x28a0c1cd590143 0xd140c140a38d52 0x17f41c840a18142 0x6be298872c8307))) (q (q (w 0x89e09c81450975 0xf3c3f086631201 0x1f82123c57f0c56 0x118c1e786c50cb6) (w 0xb5c3c78095048e 0x19e40d78227026a 0xf4c40c857f068a 0x13dc12f41af8142)) (q (w 0xe42123c57f044f 0x13ec006825f8c16 0x91c40781af1012 0x3633c88190afe) (w 0x1f920c1c6790305 0x201440981af8ba6 0x102c0c18809001a 0x22ba0c1c4af095a)))) (q (q (q (w 0x197c0c182cb0386 0x19e43d78bdb0cc6 0x60e25784ad0816 0x17fc10d855d056d) (w 0x1ebc19d88af0f76 0x28439186a9095a 0x86c3f182ca8437 0x12b420586790f5e)) (q (w 0x20240d78723095e 0x204c407818309f6 0x12b4205800d100a 0x12b42058227095e) (w 0x15b4052400d895e 0x12b4205800d0aa2 0x15c0fb400d895e 0x2842578817001a))) (q (q (w 0x340a0880a801b 0x1732006c4af102e 0x200a050c22d0462 0x21da052c00d028e) (w 0x29400688030f5e 0x9f42468076801b 0xf9c23688c880ef 0x5a459283810962)) (q (w 0x17a436381cd041e 0x10403840a58322 0x1e3c04b85d90162 0xc24052806500da) (w 0x200440288130f5e 0x205c405800d0fca 0x15c40484cd095e 0x204429d89bf0a36))))))) (q (q (q (q (q (q (w 0x108432c86870d26 0xb6c353869f121e 0x202c05188190f5e 0x34c6ad40418fca) (w 0x6444618dc91766 0x172430d88111206 0x41416d828d0c7a 0x17a40a380410a62)) (q (w 0x204c3d780571012 0x28c40c8801100a 0x205c00687e51016 0x226c40784cd095e) (w 0x172a020c4af102e 0x1c624986491836 0x1f92051c3190da5 0xc4c23c40a591d2))) (q (q (w 0x206434884f916a2 0x10440182ed014a 0x12646c44041901e 0x50440b40a58c9a) (w 0x2652020c041095e 0x2652069c0bd1726 0xb1416081970516 0x16c42f185a901a6)) (q (w 0x12c41c085ff0232 0x3440088130966 0x12bc40b880b0082 0x11b4015837481a7) (w 0x2042082c3df07c6 0x6241d085c515be 0x178c21489b48233 0x205c4028813025e)))) (q (q (q (w 0x412097c809095e 0x2654461812f0232 0xb0435a823500a6 0x19343228499057e) (w 0xa34405881301a6 0x33413880571012 0x15e0068801101e 0x200c069c1110081)) (q (w 0x15c00688010636 0x203c066880b0a76 0x15e15e8a96801b 0x12bc40b800d1135) (w 0x205c266889a801b 0x31344054105895e 0x203c082880d019a 0x46619c89888223))) (q (q (w 0x1040888d171005 0x102088c00d1032 0x203c00688190e02 0x5060c48abc825f) (w 0x19c402084fb04bd 0x3440c8105101a 0x2e720c1c1110aa2 0x7720d7c2790bea)) (q (w 0x15443d781af1316 0x149c082880d0222 0x206409788030082 0x14ec5098183001a) (w 0x41440680cd1016 0x34c255400d901e 0x524006c80f001a 0x226c27b86b88083))))) (q (q (q (q (w 0x10400684af102e 0x17945f98daa801b 0x33627987588083 0x1e02069c45f0cfd) (w 0x2d1a082cd2301c2 0x22dc35982ff0892 0x191424b842b144e 0x163406d8a010972)) (q (w 0x1dc3c041118a76 0x19ec69180e101ce 0x32040824077895a 0x1dc287410598e6) (w 0x4e409e879d020a 0x19ec62685911076 0x1de445853b095a 0x4163e5830b15f1))) (q (q (w 0x18f2097c18b0f89 0x18ac23e86c1043e 0x150c2a58bd90ade 0x1a443e5869f0d42) (w 0x6be3c5800c8307 0x19bc31285ad08e1 0xdac19682ca83bb 0x86e6ac888c83ef)) (q (w 0x89e2a1854b17b1 0x159a123c30b0019 0x324a12fc31b0322 0x325213ec3090616) (w 0x82a154c5ad0bd6 0x9c00642b785ca 0xaf614587bc804f 0x237c33d800f12c1)))) (q (q (q (w 0x3c43f42e595ce 0xcb62ba8d0c85db 0x1f4c165433b8ce2 0x33624580cc868b) (w 0x22541bac00f1111 0x102e02c82c68723 0x10ae446800f1101 0xc0a224cb450019)) (q (w 0x95c00644638f86 0x11c639e800c84af 0x340bf830b0a65 0x195427444ab88c6) (w 0x118c197851e895f 0x2232197c46302c2 0x1d7444544bb8fb6 0x13ce299846289ab))) (q (q (w 0x118c2fe811b1c41 0xc3419784ab0532 0x67c3ad430d89e6 0x118c2798561061a) (w 0x1a7a186c46302c2 0x674370832f8b92 0x134c2c788ea833b 0xe6e1cd801888c7)) (q (w 0x167a255c00f1115 0xb520b3c56d02ce 0x13bc26142d58916 0x14c37f44f3893e) (w 0x34044fc829f09f3 0xafa28fc2830636 0x13e614182c109f2 0x149e4fc81891391)))))) (q (q (q (q (q (w 0xb12255c4ab10fd 0xad404682c1057a 0x159e1418af6857b 0x1a922b7cacd15e9) (w 0x15142508cb9054a 0xa843cd42a58d26 0x9c613889328943 0xf0e1e18acd07fd)) (q (w 0x2dc05982210121 0x18a42de891c8443 0x3141bc458f8c4e 0x14be2618ab50a5e) (w 0x138a2cfc383168d 0xc5405145cd894e 0x17462b282de8147 0x1a4c2a2838d0989))) (q (q (w 0x115c15c8a70871b 0x329416d86410c72 0xb941e987ab0bf6 0x151c58e82de88af) (w 0x58e1a5824302c6 0x271a121c6231981 0x19c42bd88b908ba 0x117415c88cc88bb)) (q (w 0x1ff400587f3093e 0xe7453c445d88ae 0x117622e87fe8a8f 0x15ee0078b590fe5) (w 0x11763ff845d0fe2 0x15ec22b87ed0ff9 0x15ec3f884f10fe6 0x145222ec7ff08ba)))) (q (q (q (w 0x13fc0b1457b8b02 0x3343f9800f0fe2 0x1ff43f687f2819b 0x58e3f9800f08ae) (w 0x15f40b184fb09cd 0x13ec5b8416382c6 0x2c7c1b344e78772 0x1bec00644ff86d6)) (q (w 0x1f522c0c14709f6 0xa741c0816905e2 0x36c32684b90da2 0x1fd429d85811402) (w 0x33625682e1019a 0x1a4c2bb89130a5d 0x13b46a58b6d05be 0x1fb415c87f3093e))) (q (q (w 0x58c06687f10f56 0xb7a0b1c4570ffa 0x42c50344ed892a 0xd6405087448a5f) (w 0x243f940a188f2 0x243f645818fe2 0x21ac2788bc08ba7 0xb7c2a587568bb3)) (q (w 0x121c4bd45f5955a 0x18b447b86bc8c4f 0x1a362bf868e8cff 0x25e427080611321) (w 0x155c46a406197b6 0xb7c32a8b708aaf 0xb7a347c7ab077a 0xa4c00646b98afa))))) (q (q (q (q (w 0x8bc42782088527 0x220a104c35706b6 0x259c0ff46bd8016 0x262a360c4cd09aa) (w 0x240058d590f8e 0x1b4e0a384fe8d8b 0x1b7e004800b0f8e 0x22dc0c58de10d31)) (q (w 0x15646df8abf13c2 0xc2410683130b76 0x1f1c36288890dbe 0x1b1436080090016) (w 0x1b06004800b0f8e 0x1b042e987c70649 0x174a360c0090016 0x10941928823089a))) (q (q (w 0x158417885590882 0xc2c00680090f8e 0x14cc436430b8016 0x1a24625879a884b) (w 0x1f1c26686c10f62 0x10942ac80090016 0xc2c004800b0f8e 0x1f1c36084248883)) (q (w 0x208c18580090016 0x1f1c220813910ee 0x12fa212c0090016 0x22fc5f685d30626) (w 0x15643e3813d0f36 0x21b2220c00f0616 0x15e402b86830e86 0x64420789c50aa2)))) (q (q (q (w 0x1d442e9800d0ac2 0x1e6c57e818f0f16 0x1f1c2208889027a 0x29542e94057801e) (w 0x1f1c4b38413001a 0x1a742de418f801e 0x2204182818e8883 0x33e443681ff0bd2)) (q (w 0x13542de869d08fa 0x3c3e387f1099a 0xb6c054863c831f 0x16541618465099e) (w 0x1f1c02b81910b22 0x15e0068283001e 0x12ec21280a71111 0x14c400784cd00ae))) (q (q (w 0x21b4487853280af 0x1fc43e385e90e76 0x17ac32040a7801e 0xc2470382730976) (w 0x11f43e3818f0626 0x29c02b84d50b7a 0x133400787f1001a 0x249400787c7136e)) (q (w 0x3c26684d512d6 0xc2c29940578696 0x29e00787c700ae 0x292c25d85f302bd) (w 0x1a8a054c31b099a 0x135447c848b0882 0x1fc4053876b0152 0x29e00783d3099a))))))))) (q (q (q (q (q (q (q (q (w 0x17144d840a98cd2 0x22040c7cdbf116e 0x12ac2ac815f13c2 0x3c266831b0152) (w 0x214a054c0a70c16 0x133405380a9064a 0x32053c00f0f8e 0xaac00640a982ea)) (q (w 0xaae157800c82eb 0x32157c2cf0019 0x3ac00642ad855a 0xac6158800c81d7) (w 0x3b2159c2b30019 0x38400640ed8532 0x39e073800c81c3 0x32147c28f0019))) (q (q (w 0xa4400642a7854e 0xb3e183800c8523 0x320bdc17b0019 0x61400641818302) (w 0x61e14c8186830b 0x32182c30f0019 0x29ac0064307943e 0xc3e56b800c8617)) (q (w 0x32192ca310019 0x2bbc00644258c2a 0x12fe568800c889b 0x32267cad50019) (w 0x1f340064579964e 0x174e42d800c8b8b 0x322f9c7250019 0x33ac00646158e66)))) (q (q (q (w 0x1a0e3af800c8cd3 0x32344ca2d0019 0x1b6c00645ab8b56 0x1a8e4ed800c8d3b) (w 0x32124c2490019 0x35cc00646c59866 0x1b7e14c8cb68db7 0x32370c9ed0019)) (q (w 0x57400646fb8fba 0x3ce079800c82bb 0x3229fc53f0019 0x23cc006442d885a) (w 0x106e20d800c8dfb 0x7e20ffc29903fd 0xa6461c41f98532 0x27e04f800c8dff))) (q (q (w 0x32380c91d0019 0x2b3c006472395e6 0x1cb614c89d48e4b 0x32072c0e50019) (w 0x324006473392ce 0x6b60d6800c8193 0x3239eca990019 0xa6410242e985d2)) (q (w 0x1d463ec800c840b 0x323abcbe50019 0x1dc00647318e62 0x1d664db800c80ef) (w 0x32082c1050019 0xa647104435886a 0x9f613e800c8533 0x32154c2a90019))))) (q (q (q (q (w 0x163c00642a5854a 0x221c5488880801b 0xcb627b832c8b1f 0x15e20eec1dd1119) (w 0x89a3adc0cf01b6 0xc4c4d9475f98a6 0x125c20a86f5014a 0x214425c84b30706)) (q (w 0x89c221875f10de 0x21f444787b10a62 0x1d7e43e875b02b2 0x230c2bc804b0869) (w 0x1614447875b11f6 0x89c221853110fa 0x5a43ea45798ebe 0x277417884b90702))) (q (q (w 0x15e406d875b8da2 0x56443e87b10a62 0x1d7e12386a68af3 0x27723bbc5790d4d) (w 0x1d7c3bb878b85e2 0x5643d8887d0af2 0x1bdc07d4579829e 0x1c4c15146f786d6)) (q (w 0xc7c4bb40dd81ba 0x13ac24f83108e27 0x1dde0748a428ebf 0x1d2423c836f1c79) (w 0x365c5f0478f827e 0x1eee0b286e68f5f 0x19523dec5490251 0x21b23e1c5430a96)))) (q (q (q (w 0x193c44347c59166 0xea43cb82be8f9b 0x1e5e0c885e510da 0xc4c18d83b51111) (w 0x35640538888876b 0x20e418986c110da 0xfe402b40a7876a 0x1fc202bc58f0b0a)) (q (w 0x15c43685e9033a 0xed6440858f0f8e 0xed4360805710d9 0x15e2c7888110fa) (w 0x19c434b85750d75 0x1d7420984bc876b 0x56425e43f9899a 0x13343ae800b0f62))) (q (q (w 0x20e46f584bc8d77 0x125452b46c182b2 0x13ac5988549029e 0x1b0441188251036) (w 0x1a6c2a88884829f 0x19e42b084b709c6 0x209c27887cf093e 0x53c445883d10fe)) (q (w 0x2242bc414f8d76 0x7f42e146bb895a 0x73c036879f0296 0x19e418687cf0bd2) (w 0x222c41387f50ac2 0x52e00786bb0f9e 0x19e42e1826d06c9 0x1f3c44588270ac2)))))) (q (q (q (q (q (w 0x158413c83688d77 0x1aec0ac87b302e6 0x52e0a7800f0296 0x24320b9c51d1035) (w 0x198c6ea84e908be 0x15b409a867902e6 0x12b441e881b0ed6 0x53c0a5883d0292)) (q (w 0xc841178233046e 0x52e189822b063a 0xaaa0a7c26b0c79 0xe3c04d41738cae) (w 0x1f2c13484068137 0x604148820b1076 0x3ac3e582b3055a 0x1022117c83b048e))) (q (q (w 0x1a02119c4ff141e 0x193c449426b82e6 0x35b4300826a8523 0x2122037c0eb00de) (w 0x3534342426b8146 0x101e48d85fb14e2 0x5143ce825b1335 0x1cbc10f86388813)) (q (w 0x13fe2038892843f 0x1e7228ec1690555 0x1806126825b0162 0x7763f985e503b9) (w 0x1bda08cc1191129 0x22345138191019e 0x9a43e882f103ba 0xad43e5836b06ce)))) (q (q (q (w 0x225427f87f30672 0x22543e581af0232 0x24444c984248233 0x15142a68bd90f96) (w 0x21720d7c87d119a 0x2304437879d0bd2 0x6143318781190a 0xacc15680e502d2)) (q (w 0x39627f822f01d6 0x8bc075840901fd 0x160a0eec0e505e2 0x92c09a81af0c5e) (w 0x624189820b012e 0x11e4171810d049a 0x128c34e81d1039a 0xbbc07d878100ca))) (q (q (w 0x17a4288879d028a 0x140c282888b10de 0x5a4111818503ba 0x8bc07584ad0f96) (w 0x6be07282f109fe 0x77628189ab1115 0x5242988a091115 0x77407f84c50272)) (q (w 0x1e04460879d04b6 0x3214149809f10de 0x6bc26787570556 0x8bc07580e505e2) (w 0x3961ce815c813f 0x77412689e30849 0x1e0469481010f3a 0x1b1417884dd01ca))))) (q (q (q (q (w 0x27c3f9817b0cd2 0x27e11780eb0f96 0x2442072c2930559 0x17940e5415d85e2) (w 0xb1c44681690312 0xc6c4128723060e 0x13fc189815d112a 0x23ec52741af85e2)) (q (w 0x6bc1ac8139027e 0x22520d7c3d3086a 0x4e41ac831b1222 0x20943c0807b01f6) (w 0xab40c2828f0526 0x6be17881af0566 0x2dc04a843501f5 0x7762468145010a))) (q (q (w 0x6bc126825b0f3a 0x230442e879c835f 0x5a40c282930f02 0x17a417882b3055a) (w 0x8be27f81af10de 0xd6406181170965 0x209418d82bd089e 0xf2c4738ae3112a)) (q (w 0x3204287809d044e 0x1ac0c4879d0e1a 0x7440e5806500da 0x21444478169054e) (w 0x21bc2f482f10cf6 0x10d406784ff10fa 0x5d2036c2fd05ea 0x6bc178806d0de6)))) (q (q (q (w 0x143a036c22f013e 0x25464080c393fa 0x93412d879d088a 0x8bc21a80e100da) (w 0x27c27f867b035e 0x5ec25f847680db 0x1b6178806d0fe6 0x253404a89730e0d)) (q (w 0x4fc189879d1116 0xd6c1aa81390276 0x1b421a86190696 0x45e36284dd02f6) (w 0x5ec36284dd0c31 0x8be09d835a835f 0x45c0d7899b01f5 0x45e36284dd00da))) (q (q (w 0x11140e682930a39 0x30a0d7c0fb00ca 0x10d404a8c8100e6 0x17a44468191035e) (w 0x15ec0ee886f079a 0xc6c3ce8895028a 0xd5c126825b0626 0x13fc04f867b06b6)) (q (w 0x30e08b87f300da 0x8e409a859b016d 0xf2c03181b3047e 0xba404841b3812a) (w 0x2c405b80250872 0x1c1c1898972804b 0x16b4012824d06aa 0x222c284809d0366))))))) (q (q (q (q (q (q (w 0x2546408073027e 0x1b41a5809f0026 0xcba048c139022e 0x17ac4e988950a5a) (w 0x6440e8888d069e 0xaac0d781690312 0x111443782930bd2 0x1fcc07d8065010a)) (q (w 0x13fc04f8139022e 0x2c404884348163 0x1e72048c0c3056a 0x24606180910276) (w 0x6ba058c25b045d 0x1cc21a832513ea 0x2c43ce828f0f96 0x2094013888d0bca))) (q (q (w 0x1b408b87f30122 0x11fc11040c389fe 0x46c2db41af882e 0xd540e5831302d2) (w 0x2dc059824d0086 0xf2c0318189091e 0x22342f28509035e 0x1802021c10309fe)) (q (w 0x14ec1ad81250116 0x254021888b027e 0x30c07d80cf086a 0x2c43ce887d0dc2) (w 0x1fcc0488825004e 0x51404f806d022e 0x45c3f980b10f3a 0x41441d404380da)))) (q (q (q (w 0xa2c07a40438086 0x2e2c4d182c500aa 0x1a6437781910bca 0x462031c31b0e32) (w 0x7da036c1470d52 0xce403688250ce6 0x20ec036c7cb028e 0x24629a89e88117)) (q (w 0xdea04fc3930991 0x2c620183fb00f6 0x10dc059c545003d 0x17f4058847b026e) (w 0x27c100874b06da 0x16c2058c3930a0a 0xdb42fe80b106fe 0xe4c3a58505013e))) (q (q (w 0x2c630d8386813f 0x1fb205bc1f506b5 0x14bc20840c3801e 0x363446c4105940e) (w 0x45e275856d0bb2 0x45e08b80c30fe5 0x1ae2028c0510db1 0xe0453c41258aee)) (q (w 0x3f41d0806507c6 0x6be67b87fe826f 0x41606181050fe5 0xe840ad80a10fed) (w 0x2dc43a4852b0cea 0xae46188125096e 0xc3c12483810876 0x1aa45af84f1093e))))) (q (q (q (q (w 0x1fbc3fc813f1696 0x1fcc3f581170fea 0x27fc10440a18186 0xbec09f8b4b19f6) (w 0x33c17581248367 0xd5c0ad81b317b6 0x1fe435480a105f6 0x1fcc278849f0fd6)) (q (w 0x1fbc09f8b5f0186 0x1fcc0d781170fea 0x1bfc15240a18186 0x16b42a286930d4a) (w 0x281c082867507ea 0x41606187f30bc2 0x17c0a383090259 0x38c08788d709ca))) (q (q (w 0x1084262820310d6 0x1f2424f87ab0a36 0x41405087e909e2 0x340a02fc0c30fe6) (w 0x51c5b880fd0742 0x34e42918a790702 0x1fa402f82b90afa 0x1fbc27881050142)) (q (w 0x17e06187f30f56 0x30c3f987c10571 0x30c3f9812900be 0xae4188405f80be) (w 0x13bc24f85770afa 0x127c271805f0ffa 0x17c3fe866b09de 0x17c32787fc8143)))) (q (q (q (w 0x233431582b88187 0x41602f87fd1b76 0x1fa409f8c0b1949 0x291402f87fd08ae) (w 0x30c3fa80a1020a 0x115423086368143 0x2842fd8ca50572 0x1d9202fc05f0ffa)) (q (w 0x31343f840a185e6 0x196c48540c380be 0x1fd4082c69f11ae 0x1fc400787f30186) (w 0x121c2e8410f80be 0x13dc6eb85a1155a 0x16ec503858102aa 0x1ff402f87f1019a))) (q (q (w 0x45e08787e908ae 0xc0c12381110fcd 0x1fac3d587f90d4e 0x4463f4805f0fe2) (w 0x43e08781170fea 0x1fa208bc4fb0d1d 0x30e087845d0186 0x15ac24384f70b39)) (q (w 0xcb459682de824b 0x1ffc092867109ee 0x9fc06187f5021e 0x1c02061c05f0fe2) (w 0x1e2431b8205047a 0x13b42d685eb133a 0x1eac00787f30216 0x30c3fb805f0fe2)))))) (q (q (q (q (q (w 0x1fd462681108187 0x23bc02f87f10186 0x43e10789a68187 0x19d400d8a8b1841) (w 0x4461d78c228037 0x1dcc1e18a7f0add 0x17bc2d6801b0222 0x13ec1df81f10cea)) (q (w 0x12c612401b894a 0x13341d083b709d2 0x1c6a088c6750b76 0x1ff402688c71146) (w 0x49602f87f11522 0xa4015813f1285 0x1fac05d81090d9e 0x3d2014c05f0fe2))) (q (q (w 0x124c46384b5017a 0xf2406584e90fce 0xf8409280290ee6 0x19d42dd84cd04c2) (w 0xe0442c87e918f2 0x1ca437c86ed0e9a 0x10a4393873f0222 0x16c41fa8049073e)) (q (w 0x1fc43fc87eb0aaa 0x16b400d87ef00be 0x1eac06185510ab6 0x9c10682988053) (w 0x191435a815b1c7a 0x301c01485870962 0x1241c0839f0852 0x1fe435483f50b62)))) (q (q (q (w 0x17c3f880c30fd6 0x6c30d88590fd2 0x18943ff40298b5a 0x9c3a840298052) (w 0x14ec25c80db0223 0xa42d685b10702 0x3732014c05f0fe2 0x2ebc1f485d709ee)) (q (w 0x15442d885b30092 0xa43fa805f0186 0x19d42d68e010baa 0x49627b8bda8093) (w 0xf246ef86170359 0x1eac27b84e1078e 0x30c2a886750b5a 0x12401487f50036))) (q (q (w 0x2eac393401b840a 0x14c0cd870b06ee 0x6a014c2bf0582 0x299c224401b8bd6) (w 0x1fa43f382d305b2 0x1fc463c80ad1786 0x1eac210404980be 0x8b426c40ad8456)) (q (w 0x1ad434384c10d4a 0x187c05687e9063a 0x31a056c01b0fee 0x48a094c6b50d0e) (w 0x51409881070a76 0x24cc10982590f1a 0x1fac3fc834f0ec2 0x144c189805f0fe2))))) (q (q (q (q (w 0x62416e410785e2 0x1a9432d8a930fc2 0x4a4189815b020e 0x1ff42f186a90092) (w 0x11b41ef40498fee 0x8441ab41078706 0xe840838933027e 0x15443f587f909d2)) (q (w 0x17c3f887f70bc6 0x1944358855b0aaa 0x268a091c7fd0cb6 0x29614480a50b82) (w 0x2943f387310615 0x1bbc09181ed084e 0x41c6038c090e0a 0x194432d84e90742))) (q (q (w 0x15443f587ab0ff2 0x1fdc3fe85e3099a 0x1ac4355805f0fe2 0x154402486b1018e) (w 0x10ba024c55b0aaa 0xbc412380a581b6 0x1243f486a70a76 0x2b402f87f10186)) (q (w 0x1fdc65287fd0bc6 0x19340f740498036 0x49a056c0db19fa 0x1243fa869f09ee) (w 0x45a024c0c30aa2 0x1a9432886590136 0x1302063c0490fde 0x31a083cb73045a)))) (q (q (q (w 0x13ec11d40c785e2 0xc4c358815b0cf2 0x1aa42a8858b06ae 0x48e3f781630fd2) (w 0x1fd4091813f145d 0x31c0b187e919be 0x6c3fb80c30aa2 0x17c3f880490fde)) (q (w 0xd6405886b48037 0x1a4c04d84ae8163 0x45a063c6590cb6 0xbc41ad81f50852) (w 0xc5c33c80c70d4a 0x4fc35487ab02b6 0x337c3fa85550ab6 0x58c3f480c30aa2))) (q (q (w 0x1fe43f580490fde 0xd5c05780b0818f 0x4fc2f08465018e 0x30c2a88cdf0fea) (w 0x1243f781630fd2 0x1fd409f8a2f0036 0x1fc40b187e919be 0x1fbc061855100be)) (q (w 0x1fc413f88ef0092 0x5242fa401b80be 0x1fcc27b801b0a86 0x12602f87f1001e) (w 0x2be33c84a709d1 0x5c424b8383194d 0x14c46540b1806e 0x19fc21240c3938a)))))))) (q (q (q (q (q (q (w 0x4fc2ca84650d42 0x1fd400d85310f56 0x1fcc33886910092 0x1fa402f87f1001e) (w 0x10ba063c6a908ba 0x1fc408bc0db05f6 0x1aa422e87e900be 0x31e00d8531018e)) (q (w 0x2c2091c03d1185 0x85450084b9051a 0x1fe406d86d1085e 0x1fd400d85310fd6) (w 0x17c3f887ef0092 0xa2058c0c70ffe 0x7cc1698bdf032e 0xd2c22483010fce))) (q (q (w 0x3c3f987eb0ff2 0x1d12014c05f0fe2 0x1fa409f8e3d1436 0x8ca014c7f90052) (w 0x4243f4811f0272 0xa40f6821905fa 0x193446180b10f56 0x1be43a484990c8a)) (q (w 0x12e41c187290e56 0xa343fc8a35092e 0x1243fa801b0a62 0x31c3ff805f0fe2) (w 0x1fa2014c7eb0fde 0x48409c813f0466 0x4263d581ed0212 0x1fa408fce3d08f1)))) (q (q (q (w 0x42446487e70892 0x1ca43a486f90052 0x12e424c84970706 0x1fcc3f587f9146a) (w 0x14c414680b1001e 0x1fbc02487f50036 0x17c3f880c70ffe 0x42633c830a8053)) (q (w 0x9f409841218fce 0x4e409f85250fd2 0x10a43b086d70a9e 0x1fd400d80b10f56) (w 0x17c3f887ef0092 0x4a60a38232824f 0x1d12096c7e90f56 0xaec6038359140a))) (q (q (w 0x4b409f8c4d0636 0xa40678121024e 0x3c3f987eb0ff2 0x1ffc02487f50162) (w 0xa602f87f1018e 0xbf417a8a0504b9 0x1f9c0ad82bb06b2 0x2d2c35487eb0ff2)) (q (w 0x17c3f889f10ab6 0x13841df8061027e 0x13ec4f885950aa2 0x17c3f8813f05c2) (w 0xa41e9801b0a62 0x16dc06d88628093 0x153c3b9843b0192 0xcec4898dcd0cbe))))) (q (q (q (q (w 0xa43f884fb17b6 0x154402f801b05c2 0x1fc402487ff13e2 0x18609f805f0b0a) (w 0x1843f38cff0835 0x1243ff80290f56 0xac2024c05f0fe2 0x3343f4406193ce)) (q (w 0xa402f87f10092 0x17c00787f08093 0x150c46982de80bf 0x1243fa801b0a96) (w 0x6e014805f0fe6 0xa6256800f0af1 0x2240148441042d 0xd2c2c283f88093))) (q (q (w 0x22401487c70af2 0xe4435888b280bf 0x1bac5ae87090c92 0x15c402f801b0f2e) (w 0x21b402b83a90bc6 0x12404480290af2 0xa43e640b1962a 0x2c658a80b10112)) (q (w 0x127c27584950ee9 0x21e2063c00b10de 0x21ba063c0c714ea 0x31c436800f0112) (w 0x1832063c0b10092 0x6c13c87890092 0x32606385e10bd2 0x1e24064849501ed)))) (q (q (q (w 0x178c2f080b104f2 0x2c4406385e90036 0x32606385e90036 0x33641a8a9101ed) (w 0x137c40a832b10b1 0x152c2a180cc81ef 0x178400d88590bce 0x3345888a70819b)) (q (w 0x32404485e101ee 0x31e0588049018e 0x7e2064c00f0f99 0x196432d869310c2) (w 0x16f406486a70d3e 0x3260588291001e 0x33613c86090825 0x324066832b09bd))) (q (q (w 0xa44058800f0b7a 0x1c4c1c840c98112 0x3bc07888cd10ea 0x1bac5c58483046e) (w 0x21b402f83a90036 0x15e42de80571106 0xad404680890052 0x32406380b10092)) (q (w 0x5fc3994029951e 0x16f447340298052 0x3425d40498c62 0xd3c3cb848f0c7a) (w 0x12f400587c7049a 0x5d2006c029001e 0xd5416082f10502 0x1b1c0b484bb014e)))))) (q (q (q (q (q (w 0x12f4005800d03a2 0x12ea02bc029001e 0xa0c4658cbd014e 0x17e00785e90016) (w 0x17c09d80570f35 0x3c25e85e907a6 0x12ea02bc00b0052 0x744363816907ea)) (q (w 0x1dbc43a405f8bd2 0x93c1a8834f001a 0xf4c15a808d00be 0xa400784bd0d7a) (w 0x1e6a006c05701e2 0x12f4005800d0276 0x12ea006c029001e 0x190430d85eb03b6))) (q (q (w 0x96c3cd848f0c7a 0x12f42f4800b049a 0x1c2202bc029001e 0xe4425d85730752) (w 0x17a4005831b014e 0x17e014800f097a 0x1d1417e818b064d 0x12436a81ff0e0a)) (q (w 0xbc425d806b00d2 0xd641aa8797001a 0x17a402b805f0dba 0xf4c2c282b5011a) (w 0x3c25e86bd0016 0x7fc39e400d8052 0x29c1aa82f10092 0x12f400585850be2)))) (q (q (q (w 0x16f2024c029001e 0xbc435386a10d92 0x3400d835500af 0x17e014800f097a) (w 0xf641c8861b198d 0x17c053c3130636 0x2c02484bb0752 0x6c014800f097a)) (q (w 0x67425d4049801a 0x2c3e383d30bc6 0x1f1c0ce405f801e 0x145a058c00f0016) (w 0x14fc15a808d0506 0xf4c05884bb1652 0x1241a786dd06a2 0x12f4006801b00be))) (q (q (w 0x29a024c029001e 0xa400784bd0016 0x29c02b8356814f 0x12405884bb0752) (w 0x12f4006801b00be 0x3600783d30052 0x12619081431389 0xbe3a68755005d)) (q (w 0x2d7c60388d50829 0x15e38e871f1696 0x17e0d5834119cd 0xf9c1ef802b00a1) (w 0x14629d88228057 0x29e3cd800f0f39 0x2092058c17b0035 0xb42063c02902b2))))) (q (q (q (w 0x17fc19a81770472 0x2f6424388570c7a 0x1acc189861b0756 0x1a1c34986950d6e) (w 0x1f2c34f88d71baa 0x3260638183112a 0x18f4056862f0849 0x89c23e835b049a)) (q (w 0xbc4063883b0f96 0x32448b8824819b 0x32624385a30aa2 0x1a1c34983ab17b2) (w 0x20ec43e80cd0d3e 0x10340c18895018e 0x31c064883a819b 0x1a7c3438183112a))) (q (w 0x3241d58bd88193 0x1092064c69f0d26 0x4ec3ce8347014a 0x14c42a5822708fa) (w 0x334206887d0192 0xbc4063883b0f96 0xc98292 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(3,67),(4,66527433515093),(5,14295179351),(6,8301998670015848063031),(7,712789),(8,7010586963918794817544),(10,69823546729544850930417811),(11,1884323),(12,119860593524869),(13,1376296),(14,1013428677844246688),(15,119860593524871),(17,119860593524883),(18,37554991246989061917488783521007829044),(19,15503646772),(20,15101075511),(21,1012666387158558897180176982034),(23,144297005485757288962770558487691243569168),(24,1008875592206434356),(29,139649050722388),(30,14647097636781151133702),(32,4503229787092090940668270696914985),(33,14362001460),(34,97926828689894800309157892),(36,572024226576769071),(40,954863183070994486),(43,2576128492271235292018562939846688),(47,968374537145409671),(48,56826081301418733940015156),(49,1416262035217472893586792406134290453312667689),(54,140202095419478),(55,136903694917684),(56,74357129228999522687541286),(59,67707741649870019202031668),(68,15101255873),(69,140202094542912),(70,1491011),(71,123709488177287),(72,262472608211071987804788867116),(73,7121298999747663904928),(77,15168282825),(78,15101190279),(79,1745097),(80,35738087759892),(81,14352044306644888641580),(82,50583239622709),(83,117661972430864),(84,95119098552372),(85,14905446628856175190060),(86,5704785973),(87,999917328065290387),(88,11073388584),(89,995412629463335047),(90,62871669742819887916654734),(91,144294679032498808326202026140991549292576),(95,981897982156128310),(97,34088551882759),(99,123709421002838),(100,123709420970070),(101,8560329705974398378119),(105,126457260597391),(108,148569127168390504817866457094),(110,46733271146501),(111,140194242871328),(112,10000425012),(114,103364026327092),(115,10000310324),(117,14295408692),(118,954845044417790005),(121,97868213026868),(130,15101296855),(131,4685968447862754123823),(132,118209782120500),(133,15503909071),(135,270246217769164845),(136,1071983719337328692),(137,950370033166598281),(138,51130982113313),(139,50583239663669),(140,7896075746245157240887),(141,15235268791),(142,7181353014),(143,122106193731507160049221676),(145,8052379083746471807875246555832326),(146,1013431976379170999),(148,1581218),(151,3837170492802037260324),(153,67102135294169102117118094),(155,534855084593297844771541024841),(160,127008023060519),(165,572023679572500527),(166,123709958094993),(167,130855843782801),(171,138003206561990),(172,15101075639),(174,2089021),(175,70126220505421030774784055),(176,1646755),(178,1573027),(179,609134509523300706301399670917),(185,135800693096500),(191,12953346100),(192,11611185204),(194,11074052148),(195,774711505958502453),(199,38387195238944507204976679),(202,15101255878),(204,17114521807),(216,819750800968704134),(218,1035923583082487942),(219,1035927981128999046),(220,1035927981732978822),(223,8486430125394151063735),(225,15168020649),(228,140204243165391),(233,8486403099393105141824),(235,1148553157863252130),(236,17114603703),(239,74356870735914802328141919),(245,15168209065),(253,1144041864137384101),(255,1144041305388277813),(259,53332622778385),(260,17614096554156082120668584334258864148),(261,102266259734690),(269,1148535565475168342),(271,9408947493957658976418),(289,136903627808965),(290,62871263855895774569308296),(292,120960709206068),(296,13490487460),(297,609136020532996765652469678228),(299,1108002618603749428),(303,4685968447310448222249),(305,70126220951342823417462991),(307,15101239484),(309,262462935697606831461552660484),(312,21103644608687471038461504957935108140),(326,572010485164662857),(327,12282388532),(329,12013690932),(336,4685909879623900274705),(340,15503564852),(341,97867541938228),(342,103366039601204),(343,135252682399796),(344,846774597487591476),(347,1130507421997170850),(349,572010483352567863),(355,12752183462),(356,9076843046387410395302),(359,12685107252),(362,70125999545369695217778824),(363,436899746289295377),(365,12953460898),(370,2039880),(371,1013423726484660360),(372,124257968693300),(373,972894631594926228),(374,123159530176599),(385,12953510050),(386,12684992564),(387,103366375276596),(388,106115691282594),(389,135252212351028),(390,12953509960),(391,118211795779636),(401,32038895686787773938122796),(402,97868145918004),(404,869299743725289634),(410,102266460979345),(411,9371981927318366920809),(413,140202431152343),(414,869299194305044640),(415,74355690085702754573393952),(417,1044959372995371214),(418,9076667383459404505250),(419,936860884424458385),(420,32039854998555396451901444),(425,572010484829118496),(430,1035941177416278183),(432,1040453574210543826),(439,35737148137504),(440,2804229396311381688324),(441,16510279843),(442,139652204838999),(444,887298196832829572),(446,950348591616016516),(447,124804368744580),(450,1148545454838390816),(452,1459208065542299652),(453,1459212463857246212),(454,549711574101285565027759440006),(456,139652339761278),(458,1013428127484412066),(461,119860593467525),(463,954875284611965060),(465,32038969464754120205443078),(472,571992890830880815),(473,12027664488512367419398),(474,140203706245335),(478,135254628827351),(483,131406136795343),(485,1035945575865450695),(486,1148544912935469256),(487,1035941177416278150),(488,4464607518428148318249),(501,544994385696464934),(502,121502545199169),(503,14496727185),(504,609136020865042665327647940745),(505,1035942826683719814),(506,1892516),(507,1000293939048493144323469443104),(515,16711090262),(517,104465886683271),(518,15101239456),(519,17114579119),(520,127008224485582),(522,15053020595190753755202),(524,923326993851793540),(525,1148534466702229556),(526,932334193106534532),(527,4685765758937326682129),(528,120959232491682),(529,986377388634980484),(530,103915527094324),(533,126458200227942),(534,140203236016180),(535,414377898989232148),(536,76775349870719781553152165),(537,3837138962656239099909),(538,963852242866847796),(550,135252212572212),(556,53332421566496),(561,122106193731489567057715232),(565,8486470664937690030214),(568,137450631741492),(570,17114652855),(572,53330676531260),(577,4464575975085928947734),(584,140202833797310),(586,1843419),(589,572013783632502857),(592,524930102672417253277450035241),(596,9076816019291618295955),(597,123159665344608),(603,1108004270019068111),(605,126458199482470),(606,963875881494413376),(607,124807187562548),(608,554003234286264358),(611,8117526774611486638166),(613,8560329705973458854023),(615,124805576818740),(616,35737685008401),(617,571992889958408224),(618,123159664599136),(619,67103352950413652873314438),(621,860288146155643045),(624,122060287959238),(627,14430101705),(633,1121517267924459716),(634,16711950551),(636,3173222820734921252885),(638,46733808115765),(639,14362280022),(640,972894627433259077),(646,9076694405056833142919),(648,436884902009708561),(649,53330676514864),(650,999912929481719953),(652,3837386691972967055367),(653,14765531309),(655,38386567995586860485615652),(659,4706091023448653364388929567383605),(661,122060220833975),(665,110513872142498),(672,571993587560425658023180025988),(675,972895731307413637),(681,38387453493360987906490416),(683,436896997912944672),(686,76775349870719781284741294),(688,106115557081250),(689,311992929939422362203222278210),(691,2398355985748178935849),(711,116556286443604),(715,9371959419221404950654),(716,118210453495986),(719,172881056492408227286786146725565334741036),(722,1040450275608510599),(723,1843413),(725,81922609545268),(727,90713400713236),(730,8560262140434176311432),(734,123709890871380),(737,9076667379610174193826),(738,66498890031600237200572468),(739,118209782268051),(740,127008425803976),(742,1108007568621101203),(743,140203706269911),(745,92918665863220),(749,127008492937417),(750,2089209),(751,4685968447862754230310),(758,2150098845719521151874586942537734),(761,1148539963052408884),(763,15168250020),(770,10773173287763390537732),(771,16711950472),(776,17114652807),(778,140202162274356),(779,1108009218089877719),(784,7121298993149788831904),(785,122609976647877),(787,123709958062285),(793,1117014217918627960),(794,1144045712428351662),(807,2040033),(810,8043748802220925706402),(819,97311141642272),(831,1148555360443433135),(833,118207835955252),(836,123709488275508),(837,140201625485474),(838,1148553159339507874),(845,121510330744928),(849,100616321007668),(855,941361730507317316),(862,66527634841684),(865,113260906021007),(867,4464575966839121977352),(869,1769950938648330244),(870,13758963876),(872,414377898519330836),(873,12953567394),(874,1823994134176776196),(875,1008928926910283980),(877,118757994422324),(879,116558232870965),(881,70125667499474967975755911),(882,8486484173537817460935),(883,65289927088805083517845558),(884,1108009217821171775),(888,15101255751),(889,1540275),(890,3350807),(893,1130504123327987764),(894,117110606282804),(897,981902380739707084),(900,77077211823232327721869353),(902,891803995416363143),(903,8486403093895547002934),(904,15503827145),(905,21103644531930654356122563617545666566),(906,1769972931565568044),(907,15503794372),(908,1783483730447679532),(910,1819512527466643500),(911,1842030525603495980),(912,32038895664264827462058000),(914,1121513419298078772),(916,14794766178158820032578),(918,851272699623800885),(923,3252549),(924,3318085),(925,8486457129394494054484),(928,8560329687830711632034),(929,923348431509200934),(930,1819512527936528430),(932,14942340130748496445506),(935,127008023060627),(936,8781690628811397709876),(937,127005875388591),(940,106113745027124),(941,414377898653687828),(942,123153423269975),(943,8302025744948517314766),(944,436895898267099168),(945,1013423728363954336),(947,123708548317319),(948,127557107785904),(949,117661972824128),(952,80273342496875),(955,120960776315013),(956,2040021),(957,954843394345042004),(958,864771401797632064),(959,1143994578694602878),(960,963850593599782998),(961,819735405523927094),(962,1035908187637710950),(963,1008886589873487968),(965,103909553528885),(967,21103644608691097889752363336064270377),(970,972894631259168916),(977,103910358917182),(980,127008023134409),(982,8523368657785120546951),(983,172881056634407381060016889311419118747680),(984,117661972742198),(986,15101141125),(988,1130538761300140230),(989,65289927223913072338960438),(990,123709488275657),(991,8523395679932774629508),(993,8302030246897937604770),(994,64080447601127274584899666),(1000,1148544911525945506),(1002,13154877604),(1003,9408879921819226218658),(1005,126451958202455),(1007,1112515566226948150),(1008,999917328870719671),(1021,15101141168),(1027,2150098844208105591415719610859524),(1034,1117016417478754424),(1038,7896071221203576725568),(1039,2150098844208105591415721020260358),(1046,936844940499099784),(1049,144296838723723621971026709771024144056324),(1050,1117012568181407864),(1057,29140078370836),(1061,512560070679870683213390626860),(1063,292763115857379348),(1066,140204243116222),(1071,2150098845719631841347876782391300),(1075,1116972980930379896),(1076,127007083225174),(1082,32038969437732522441342982),(1083,106115154329760),(1105,53332018733109),(1109,16711958724),(1111,105015642783906),(1113,463922444504809545),(1114,468416697343721480),(1115,69825297276990),(1117,55313042188794999574552649),(1118,463922444504735766),(1121,32039928803546089866297350),(1122,118210990178439),(1126,2089180),(1127,1892515),(1128,140202833805513),(1129,123709488226505),(1130,436900846203641888),(1132,15101264008),(1133,14497095816),(1134,1605795),(1136,119305065365576),(1137,4685936901221664596009),(1138,127008694264015),(1148,119303454752840),(1149,119303454769224),(1150,1008925072914382912),(1151,118756383391808),(1154,50583239294995),(1156,1040450275608510665),(1158,1013431426019229760),(1160,2089148),(1161,999917878962102407),(1162,50583239565331),(1164,117112150016197),(1167,31435871762645741338026025),(1171,30240126828564),(1172,900801844728102964),(1173,140202229817542),(1174,136904768684215),(1175,1116974629257904180),(1177,262470492037476332793191841836),(1180,51682885427219),(1181,7933005284632488460420),(1183,135252212596799),(1186,17114341552),(1188,123314344747336099095494722),(1192,864791188107345973),(1193,572024230267854903),(1194,7305734904839054360711),(1195,140202229817554),(1197,8560262140434176327816),(1198,1384611),(1206,1107986125593821247),(1216,17114800344),(1219,3837359656632179826705),(1223,118209782366374),(1225,17114456239),(1230,127558517137613),(1233,571992890495352870),(1234,140204243017918),(1235,32989040255012),(1240,572010484829143110),(1244,15571107877),(1245,34088820334630),(1247,572024229798355023),(1249,35737685065760),(1250,34088551882790),(1253,17114652870),(1255,262463237818372264576912883718),(1257,17114652838),(1259,32038674249289998237212676),(1260,571987392802971689),(1262,46733271162933),(1264,572008833883758630),(1266,76774980764688875326275726),(1272,53332622876704),(1273,1108012517094449353),(1276,571992890495377446),(1280,53332018872373),(1286,1148555360443678935),(1288,463901001746030614),(1291,860244157368016937),(1292,1008923424519667808),(1299,32989040254996),(1300,4058752127206357917734),(1303,53332018855968),(1305,69825297104947),(1306,53332018872340),(1307,1148553160883396798),(1308,1044959372659425413),(1310,8302025743299115614368),(1311,144297005627753958997277645950011090026500),(1317,38387232159450402621153321),(1325,7674566190327676371077),(1329,118211795378312),(1330,1035946675040731152),(1335,127008694263970),(1337,468430989786751023),(1338,16711950549),(1339,8302025743298780012704),(1340,972895731307806868),(1344,2039893),(1345,6161680951611394547785),(1348,1108004270018969747),(1349,972895730301067411),(1351,15101239489),(1352,2040039),(1354,391843407506776071),(1355,3837386689776091471910),(1358,1892389),(1359,4058752127206894788649),(1361,126997619974194),(1365,1013428677844271264),(1367,8597155632980245651604),(1369,14496825477),(1370,990910679573217413),(1371,69827176308815),(1374,127008023060646),(1375,69825297080375),(1379,1035937873579024425),(1385,887266306565939208),(1391,127008023036070),(1393,127005875388551),(1394,463918595878494230),(1398,106114684649634),(1406,17114456257),(1408,14765490299),(1411,532369531816794499237045960839),(1413,2040054),(1415,1013428677710069908),(1417,117112082899145),(1421,12953510054),(1424,38387232159454252388393015),(1428,468430991934283783),(1429,1013431976714764495),(1432,123709488275652),(1434,3837386668332997222436),(1436,2150190453584585897409895756611588),(1437,140204243140798),(1444,53332421550148),(1445,69825498669088),(1446,572010485097603104),(1447,7084198295982559535168),(1448,17114521790),(1449,140202632470718),(1450,106115690905654),(1451,14765490363),(1453,14905446628855638204448),(1454,3837386691973973729321),(1455,53331481927712),(1456,1117015317564457080),(1457,981897982156210240),(1464,118761685901510),(1466,249),(1473,17114579127),(1476,110621398517228526578941998),(1481,468430992672219143),(1485,17114521783),(1490,69825297129531),(1492,118211795820692),(1495,108312969494662),(1501,105011884277854),(1504,15101264020),(1506,698225990771489792647470661644),(1513,14905446628855839596585),(1516,981902380337037398),(1517,999917878962176183),(1520,21103644601263457654040081686669410348),(1523,9150557956290641444984),(1530,8523368657784785150088),(1531,1117012568382709880),(1532,1540283),(1533,4058752127208774099017),(1539,122408425186410819356295234),(1540,119688342092277903713206338),(1542,1004420928631717972),(1544,70126220825214540153864254),(1546,1004420928095387712),(1555,17114505421),(1558,6493974569610130817159),(1562,212945636320753039272520499204),(1566,468430992672694351),(1571,2040023),(1574,53332622876737),(1575,515044718053547161498277707908),(1579,66800826099900788803485832),(1583,1013428677709955220),(1595,972895729294057607),(1598,609136020532996765652469997702),(1599,74357424381469331073163398),(1601,571992890830938160),(1603,54432000286740),(1607,67102983902949884982067334),(1611,14765490355),(1613,1004372540053184550),(1614,1892548),(1616,1108004270019092678),(1620,2039991),(1625,1013431976379097248),(1633,4685936917166730846270),(1635,140203706294462),(1636,118760745894033),(1637,122056529363007),(1639,81917643251765),(1640,53332622934081),(1642,140202632265903),(1649,119859586490514),(1651,968378385771675814),(1656,137453249339580),(1659,17114521813),(1661,35737685082132),(1662,46733606690866),(1663,46733606707253),(1669,16711852215),(1671,10738532373),(1673,8191336258459906752654),(1678,136904768659639),(1679,16778797229),(1684,11342610577),(1688,35737684967444),(1689,16712007905),(1692,999917878962151559),(1696,123709958054086),(1698,38387195238940657437827113),(1700,35737819324436),(1701,118211795853513),(1702,119311306784854),(1707,9933299848),(1708,17114652862),(1709,3173137230899041058820),(1714,114905475432480),(1718,16712007893),(1719,1747425245675167748),(1723,945858738031591571),(1732,10256777048639016419346),(1739,53332622811168),(1741,1787970838340345860),(1744,292763115588943889),(1749,38387232159441056772317225),(1756,262460819745340580137078677510),(1760,1008926177124515936),(1765,4058752127205888040982),(1766,999917878961954963),(1767,13758931132),(1768,123159531061436),(1773,8191327264454791561351),(1781,123709488275639),(1795,463904850171043881),(1797,118761551102085),(1804,1148555359906750654),(1805,15569821733),(1809,292763115857453076),(1815,243207025469734916),(1819,262474118076930293647676858374),(1822,14905541226988472623148),(1825,35738289143825),(1829,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613628 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31c41d80ad0085 0x326064826710fa 0x6a066c1450a29 0x174c00d40ef83d2) (w 0x2b7c56340f18bd2 0x38414982aa81ef 0x49e43485408243 0x4b60a3817f0eb1)) (q (w 0x13ec46286db10cd 0x39607080e48263 0x50e3b085630b21 0x21c20adc65d0559) (w 0x27c4434163813e 0x5d6654888682e3 0x5de45883370011 0x101a03cc0790035))) (q (q (w 0x179c48f417b8cf6 0x2bb20c1c55902ff 0x70c13c8a91002e 0x34cc43f81830036) (w 0x17742fd86531112 0x163c172817b1616 0x2a0465488230cf6 0x60e04f882082f7)) (q (w 0x6a0bdc77902f5 0x79400d418b8c06 0x2ce2a680b2832f 0x13ec266874f024d) (w 0x1f44229863e824f 0x17ac4e58625079a 0x15f42bb8dc08337 0x1a443388a0c833b)))) (q (q (q (w 0x352c1c686548357 0x8a20d6c3c1093e 0x15345ec41af84e6 0x4fc3c341b38a42) (w 0x3ac09d80a68387 0x1cc205834101e6 0x4e43b38395051e 0x3ce04e834b02ca)) (q (w 0x4ca0e8c00f0085 0x16a43e280250aa2 0x24a41d485cb0c92 0x21f449788810e76) (w 0x1c344aa818903a2 0x3ac09d80a7012a 0xf2c07980fb0c0e 0x2745718767072a))) (q (q (w 0x59409c828f0026 0x3c21a40138696 0x40c2d584f7004b 0x1eec012409581f6) (w 0x39c07080f90b56 0x13dc0e84025856a 0x5a4457801081e7 0x4614786a3064a)) (q (w 0x3cc0ba886d0bd2 0x4ec0538d290036 0x2f04281850909ee 0x4c04a8065004a) (w 0x4e1a581650272 0xa3c2058325115d 0x4fc09d879e804b 0x4e407380fb00fa))))) (q (q (q (q (w 0x3c400840958026 0x594012878700ca 0xc2a008c01b0696 0x21c4008889d0cda) (w 0x1e7c07d8d29010a 0x4c09c80950276 0x9d41128b068023 0xabc4578425060e)) (q (w 0x70c255867900be 0x1e7c00880eb01c2 0x59409c828f0276 0x4fc04a80130696) (w 0x122c2fe86368023 0x209400587b08027 0x13e406188c2804b 0x564014878280bf))) (q (q (w 0x3c64ae801a812b 0x25b200bc8cf002d 0x5c1bc40f38cf2 0x2442099c8dd01f3) (w 0x16bc2db416583ae 0x29e406780f906fe 0x4cc07c84f10dce 0x2c455883482eb)) (q (w 0x3e41bf81750f02 0x4cc20c8423083a 0x1e04005886682eb 0x3e40ba830f0e4a) (w 0x6a0bac13306fa 0x77c5dd41c38c16 0x51c32886870126 0x108c0ba87031a3e)))) (q (q (q (w 0x7f4099841d0832 0x24c451877c8127 0x1cb40c389110efe 0x3e41bf81eb0b6e) (w 0x1b9a049c1750ef6 0x2543be84f719fe 0x1c0c3bd80930f0e 0x107420c842302ea)) (q (w 0x3c35e40938266 0x860108132812b 0x672099c57d1a71 0x584299419d8ada) (w 0x74628488d082c3 0x106a0edc4170821 0xdcc2e141dd813e 0x796338868c83bf))) (q (q (w 0x59a083c231020d 0x5b400241678cf2 0x7a60038d5a800b 0x197419282b702b5) (w 0x7ae136801a82b7 0x6a0f6c26f0035 0x9dc00d40a98152 0x7c613c801a83df)) (q (w 0x6a0f9c5ff0035 0x17e400d41f58be2 0x7e613d801a83ef 0x6a0fec2650035) (w 0x21c00d40838106 0x1fe03f801a810f 0x6a03ac0750035 0x68400d419f833e)))))) (q (q (q (q (q (w 0x68e0d1801a8343 0x6a0d4c1a90035 0x5e400d41a7834e 0x5f60be801a82f3) (w 0x6a0eac1d50035 0x78400d41a5834a 0x79e0f3801a83c3 0x6da00dc1e30035)) (q (w 0x6ec0d841b78376 0x6d60dd81b48363 0x4b20c3c1bb030d 0xa2403141bb8126) (w 0xc6c4d189e10896 0x18543bf8dab04be 0x6440e5825514e6 0x108c381800f0ee2))) (q (q (w 0x5a40108419083a 0x7cc0dd877d0b6e 0x5d43bd8c9d0f0a 0x16c42f085fb10ce) (w 0x6ee049837f01f2 0x1a5410586790899 0x1e0c33c828f0cca 0x3e41bf82e90376)) (q (w 0x108c381837d0126 0x8420c8175083a 0x13ec04383fe8043 0x3e604f88388127) (w 0xccc1a24175906e 0x78e11f81b08377 0x34ca100c28f0df9 0x3426a42038316)))) (q (q (q (w 0x171c0104205899a 0x2a44450420d80fe 0x5ec41f42119152 0x7f410542179522) (w 0x15442f421983da 0x100202ac2c3138a 0x1c62110c0870386 0x21f2112ce231b36)) (q (w 0x22f441042278ada 0x21b2114c8251052 0x1e446d422b8016 0x8be0d282c6845b) (w 0x127c65084b7037d 0x20c08141bf8cf2 0x8ce07180208463 0x382a0a0c141112d))) (q (q (w 0xe74187423780fe 0x8fe63e8ca08477 0x7d42d6817d1471 0x91e63b88da82fb) (w 0x138412ec0d30269 0x996218818684c3 0x263c0f382950431 0xe3c2fe85b48433)) (q (w 0x10664d804084cf 0xd72134c18b0d09 0x127c11f426d88b6 0x9be0d3820c847f) (w 0x6e607781b9032d 0xb1c16684db03cd 0x9a428382ec84e7 0x19b43e7825684d3))))) (q (q (q (q (w 0x1e7a12bc4cd0956 0x3fc09c8145083e 0x3c43f850701d6 0x5ec41e8257104e) (w 0x95e2ee889f04d2 0x9de54888e3112d 0x9dc4138d0b0955 0x9a42ee889f04ae)) (q (w 0x95e266817b107a 0x95e12b875d1139 0x79e0d381f503cd 0xd601b8035124d) (w 0x26ea01bc1f11289 0x2ae12a8bd30156 0x65a03ac0751859 0x178c0b1419784e6))) (q (q (w 0x7540fd4163912e 0x69c2358dd083ab 0x1bcc21f82cd034a 0xd94194851b035e) (w 0x75a0d7c67903e2 0x1f3c30a41fb8ce2 0x10dc33f426989aa 0x1a44488869f084a)) (q (w 0x2b42a2887e84e7 0x2b443f4277919a 0x66413b8dc1184e 0x9a641e826909aa) (w 0x9de0cc869b1199 0x9dc43f80ad1079 0x18b41da40ad89aa 0x19c4139842516c6)))) (q (q (q (w 0x20e213bc1fb0332 0x14c42a28279814a 0x9dc0fd88cd05e2 0x309c13c427b9222) (w 0xbc4298827b16c6 0x9dc0fd8199119a 0x10141d941fb9222 0x2ce41b8873f0b96)) (q (w 0x12e448286cb0c92 0xbdc368816d1402 0x179406d842f05fe 0x82c05480ee84ef) (w 0x5fa054c1a100b2 0x6861d487090aa2 0x1d0435381610b91 0x7c40fa84ad02c3))) (q (q (w 0x9e401d83f484f3 0x2a2c1368dcc84f3 0x77c0ea81ae84db 0x6be33c819f0ac2) (w 0xb1c32e835f0d41 0x19e41e981af059a 0x1d6a0d7c30d10ee 0x75609680db0a76)) (q (w 0x13c453182370041 0x11cc5698a7883bf 0x843d380e3046f 0x77c032807f0106) (w 0x8b404f833710f6 0x20c40ea888909e2 0x5820eac279035e 0x1f520b0c2db0bd6))))))) (q (q (q (q (q (q (w 0xbc40b48dd11b9e 0x14ec06d842f0da2 0x27c43d41df895a 0x7d40d182c884f3) (w 0x9ee0c88a288347 0x6400f80230041 0x7e2a585430033 0x1b1a011c199119a)) (q (w 0x15a4595427d84b6 0xa40ac882284ff 0x2c42dc40299072 0x23c010415983e6) (w 0x2a40f0408f8f6a 0x78645188228153 0x5e42d9428f9036 0x1e403f80208523))) (q (q (w 0x20e214cc29700f3 0x95c44542a5903a 0x208c0048824854f 0x3c607886148557) (w 0xab609f81f30709 0x178c15287b703f5 0xabe1568837107e 0x2444580ad01e1)) (q (w 0x21fc43888970bc6 0xabe01180f1855e 0xace078800f0192 0x7260e485bd1199) (w 0x21f400681d91045 0x3c4159886d055e 0x228c41340f1806e 0xabe544802083b3)))) (q (q (q (w 0xcec32a81ed0ed1 0x70c27d892b03ca 0x620f2c01701e2 0xace27d84e70676) (w 0x29da0fdc01703f5 0x83c13542b78916 0x79445182a68573 0x100c1c084fc857b)) (q (w 0x70c04385090916 0x7943b582bd01e2 0x20e4156887e83cb 0x74407841e583ca) (w 0x154466841e583ca 0xc4c42a42ad9706 0x16cc329854f08f2 0x208c4d381690d9a))) (q (q (w 0x23341788531055a 0x182156c87f1222 0x16e42d983810cc2 0x3c400b81dc80c3) (w 0x4fc22c40f183ca 0xaf62ba801883cb 0x65a01bc03701e1 0x16b406581a704de)) (q (w 0xe5c09340cb83ea 0xefc0fb80870126 0x2442049cabd0352 0x3c6312866f043e) (w 0x49e01b801703ea 0x7d42d680b10b65 0x6ae31281aa8353 0xc4c1d087b90d7d))))) (q (q (q (q (w 0x87e3388e070e12 0x9be14f8e1b0971 0x201a0dac2410369 0x5c537403d807a) (w 0xa0c09788748483 0x17602e81b4825f 0xe220dac433039d 0x126448a84b50a72)) (q (w 0x2b2001c00301aa 0x35617d834b0a26 0xc409f815d06b5 0x22a018c0d50d52) (w 0x3c01880d583f6 0xb064ce863a8063 0x2a7a164c12d1035 0xf741eb859308a2))) (q (q (w 0xd3400184b51292 0xf439a8499122a 0x1c6438f883303d2 0xfac0e5816b0146) (w 0x1b1c5088191009a 0xc6418a82b5011a 0x2d42001c2831c96 0x9cc15e403d8626)) (q (w 0x9ce3388b530332 0xa051c0a31add 0x85428940038bca 0x72c01680030146) (w 0x223c2f286c70322 0x49c189800f0436 0x352001c03d0062 0xe001802d801e)))) (q (q (q (w 0xb0a018c04d03d1 0x2b201ec28b017a 0x222c139867102ca 0xc4c0018017001e) (w 0xc18984908007 0xe001800f0192 0xd52026c21d030d 0x78a001c00302ba)) (q (w 0x352051c9d30c22 0xc01640ad8012 0x2f65cd81d88007 0x2f605e801704e5) (w 0x2f418987a31221 0x2f60fd834b04d2 0x228c62685510be5 0x222c004808b002e))) (q (q (w 0x2f600480bd0556 0x96c3d0848d0c81 0x17842f28ac7005a 0xc1268127017a) (w 0x5c67f8614805b 0x15441898cd481ab 0x33fc212807708f2 0x2400b891105e2)) (q (w 0xb41a5826901aa 0xbc44d340ad815a 0x3c44689110c2a 0xb405685e5038e) (w 0xb60018127002e 0x42c51b82c10031 0x49c2f585ad0146 0x18943378003049a)))))) (q (q (q (q (q (w 0xe05e82b5005a 0x16ec00180a30435 0x2f415a8009005a 0x5c0784003824e) (w 0xe001802d0bc2 0xc00780c90046 0xc5c188228007 0xc3548c0d0047)) (q (w 0x186c189827a805b 0x303409385cf16a6 0x220401680030d52 0x4fc06f402d8006) (w 0xc43f80230aa2 0xc2fe82ac8047 0x6844368471015b 0x220400b8691081e))) (q (q (w 0xb443e81270046 0x2b40ee40bd8006 0x15440bf886d002e 0xb443e8023017a) (w 0xb600181271102 0xc4c056c2fb0acd 0x49c011802d1ab2 0x8e0168017085a)) (q (w 0x19cc01180030391 0x1c22016c0031046 0xb401185730de2 0x74443640bd824e) (w 0x1c2405e887d0752 0x49c01180030ae6 0x28c66340bd805a 0xad405e88810c4a)))) (q (q (q (w 0x8c0938003005a 0x179423a88808047 0xb600181270046 0x28dc00c84850c75) (w 0xb405181b10472 0x274c312866f0bc2 0x21b44e583bb0c22 0x8c2f288810bd2)) (q (w 0x20e2011c003024e 0x19cc00b802303ae 0x20e400b81bb0006 0xb600186730046) (w 0x17940968c0d043d 0x8c41c81270d52 0x26e409740a38006 0x2bf400c88550ca6))) (q (q (w 0x381c18987430bfa 0x20e44268883025a 0x6442f280030046 0x684594886d024e) (w 0xb441180a310fa 0xc09388810bca 0x66a051c1ab005b 0x5c57e80190fae)) (q (w 0x20e419c8e190d2e 0x28c01686250046 0xbc467840038006 0x8e17580cf144e) (w 0x6fa016ccf70005 0x151400c40a389e2 0x3561e787e0817b 0x8206fc0e90a8d))))) (q (q (q (q (w 0x3ac17540e981d2 0x62078c49f09e2 0x76c563412785d6 0x211c4518888825f) (w 0x59629d888882bb 0x2ba0cdc1a71635 0x19403c83e50742 0x686198822e815f)) (q (w 0x2f820d5c5c700f1 0x7520d8c74907ee 0x1614016815d002e 0x1b44302842e8377) (w 0x161c091800101b6 0x1d246048705145e 0x15542ad8761000e 0xc4c36941238376))) (q (q (w 0x4744a986b51082 0x133409186130c1e 0x912091c0170376 0x48c4f8415182a2) (w 0x35c1c5802a8247 0x1cdc17d820901a2 0x21342ad84151812 0x22245af8b4b1106)) (q (w 0x5c094402b805a 0x3441098bc48253 0x8242c383171c7a 0xbec4e1802b06ae) (w 0x1ca437c81291072 0x21344418c070ab6 0xb44448b4b16be 0x213c0a28d0e8057)))) (q (q (q (w 0x2d2c42688830362 0x6c6041802d1112 0x7e40d881511071 0x11cc233879b0106) (w 0x2d7c015859308ca 0x20da015c123002e 0x28043268cfb0252 0xac091c86d01b6)) (q (w 0x183c4a9811c8057 0x32c41f41518c26 0x2be05780fa8363 0x1bb425c80350d95) (w 0x1c0618d8909f2 0x15820ddc9150506 0x7bc1638363033e 0x4f442387a716aa))) (q (q (w 0x4e40168831027e 0x4a440d41bf802e 0x6c633c81b0838f 0xcc43d080cd079d) (w 0x13c2e581b10336 0x1f841d083e500ce 0x321c25988c30926 0x4e405780cf0dbe)) (q (w 0x162c0e3855b0aa2 0xac0df813f0b12 0x352027c4cd023a 0x6843cc8493019a) (w 0x4f4500819b0662 0x15440e3804f106e 0x24fa027c02b027e 0x12cc07688b7052e)))))))) (q (q (q (q (q (q (q (w 0x3ec05c80cf007e 0x7e4033c6790106 0x7ac31040af8f26 0xb1c14a819f0416) (w 0x119405783310b32 0x4e429d858d08e6 0x6fc09f804f038e 0x19a057c0170056)) (q (w 0x20dc09e879903de 0x14ec2c68465015e 0x6fc09c804f038e 0xaa027c02b027e) (w 0x7bc1b14067827e 0x6ec3d382f10626 0x5940ae813d13ba 0x2be09c802d099a))) (q (q (w 0x2e60158115009d 0x12e424b82ff0b3d 0x36c50089dd00be 0x23441b8841051a) (w 0x2bc05c8129056a 0x1334015804f00ce 0x4fc0948838809f 0x32a015c02b009e)) (q (w 0x32c0e9404f8cea 0x58440d405f8cf2 0x6ba033c70f002e 0x2be2c28017005a) (w 0x2bc0d381ab03cd 0x228c033805f03e2 0x36c137405f8056 0x19e14185e10a76)))) (q (q (q (w 0x20e202fc02b00be 0x5a421089a705f6 0x13c41183f50b92 0x220433a85ad0346) (w 0xac02f886d0bc6 0x3cc519402b802e 0x190c1e8404f8502 0x17e4df861d074a)) (q (w 0x2be03481930399 0x20d205cc58503bd 0xe645b040cd83b6 0x2f6c15d882e81ab) (w 0xbec27884c301aa 0x221c46688b1093e 0x38c2d2802081ab 0x14ec06a40f3893e))) (q (q (w 0x90c27940d58a62 0x82c14a82ca822b 0x3320aec017115e 0x311c06a40cd8216) (w 0x11fc244801881ab 0xa440cf815c8337 0x620d0c11b058e 0x6ae313849504fe)) (q (w 0x4120a9c1530461 0x354623889d0a62 0x6c629d883881ab 0x6fe2b285690ebd) (w 0x131c55a822d0465 0x1334443849f1a9a 0x14c406a88450a76 0x285c12e41c7913a))))) (q (q (q (q (w 0x22940a3862317ce 0x13346a68247105e 0x3cc0108399013e 0x131c55a84c301c6) (w 0x1334443849f1a9a 0x14ec06a88450a62 0x20d2079c89d038e 0x71e25b84e30a52)) (q (w 0x3cc06a80891089 0x14ec08a883881e7 0x5ec06a883d0a62 0x35607984f501e6) (w 0x3ce0cc86331199 0x73a08accff110d 0xef400c41998e42 0x198c02e8ce68393))) (q (q (w 0x82a02ec0d30fc2 0x5c18441cb802e 0x75600b842483a3 0x11c20ebc01706f9) (w 0x5c3df41d9802e 0x77600b86fa83b7 0x10820efc017115d 0x5c18141e3802e)) (q (w 0x7a600b82e683cf 0x44a00ac0170029 0x5c3734113802e 0x7be00b82da83d7) (w 0x17120f8c0170669 0x5c3e141fb802e 0x82e00b893a8413 0x1a2a0adc01702b5)))) (q (q (q (w 0x5c0d64213802e 0x85600b8218835b 0x582054c0170151 0x5c0d74161802e) (w 0x5e00b8614835f 0x13ac2a481bf0355 0xbfc17b89d6837f 0x36c4ee829f0092)) (q (w 0x188c26140498506 0x86e00a80208433 0x1e202ec05d0269 0x21c46d421d81c6) (w 0x8be17d82ba843f 0x185c0a48d1300b9 0x34c27b8dcd0cf2 0x4a4422405d9a82))) (q (q (w 0x33406f821a81a7 0x127c2668d4d0b4a 0x34406b8c34819b 0xaec45840df8506) (w 0x34c08a82fb01e6 0x3cc0df889c81e7 0x862079c0d3022a 0x13346a6849f0166)) (q (w 0x127c2668d4d096e 0x20bc235852b0cf2 0x15741cf40b381e6 0x5e407785b900fe) (w 0x6841a081df03da 0x45c44340ef83e6 0x2ce05980d301aa 0x35408b80cd110d)))))) (q (q (q (q (q (w 0x412059c0b301a6 0x8bc45840cd902a 0x18d40f6863a81ab 0x21c10a819f02ba) (w 0x3ce33c84e70386 0x99c366808104c9 0x20d407981058bfa 0x20bc33c83bd17ee)) (q (w 0x2cc27d84e701aa 0x1734089826681ab 0x13ec2bf89570566 0x34c06a86710166) (w 0x44c5fa40d5913a 0x13ec1de890917ee 0x2cc06a874f0cea 0x35446980cc81ab))) (q (q (w 0xee411040b38166 0x73a066c4fb08f6 0x208a06ac18d020e 0x7437241079952) (w 0x760a481951556 0x2ca08ac5a916b9 0xd043b140b3988e 0x5e62f38a96822f)) (q (w 0x1f6039807d03ad 0x146c0f181d10679 0x22c411780d2837f 0xb3414c81968387) (w 0x65e33b81f5034e 0x330a074c0e301d1 0x69e43c88b10ab2 0x72c5d780e31aed)))) (q (q (q (w 0xa442d985b10cae 0x22cc2f084930342 0x6940c4811b152e 0x69c18982c7033e) (w 0x3c4438197114a 0x224c43c88b10ab2 0x46e0e1882f0166 0x64c326849d01b1)) (q (w 0x2d2c2ab878e81b3 0x219417d813f16be 0x224c43c88b11152 0x46e069811b0166) (w 0x2cc449800f02e1 0x14c416b411b8236 0x2d44884171919a 0x84c240809904ea))) (q (q (w 0x23343d28633028a 0x46c4438c2702e2 0x2cc4498879001e 0x221a05ac09f01a6) (w 0x224c05a80d3801e 0x21c46c40b58166 0x52444e411b8a12 0x333c07f4171816a)) (q (w 0x3c20688868327 0x22740b880b31126 0xe8c14f40b5816a 0x5ec42341718536) (w 0x6860bd8838833f 0x820d2c2d50801 0x8bc41441a78096 0x229c4408d1d0387))))) (q (q (q (q (w 0x2d40c58a91042e 0x2d40c58d6c839f 0x74605a81a10317 0x13fc2ac831b1985) (w 0x62c44481070166 0x62e05a81cf03a2 0x17ec496817f1035 0x156410b817b0a0e)) (q (w 0x2cc27f80b5033e 0x5ee0c580b50342 0x2a440bd8ca90385 0x3644d8417f816a) (w 0x2a444a881790452 0xea41a583d3016a 0x2cc27f85591a8a 0x62c0bf80b51a16))) (q (q (w 0x351408340d982f6 0x2d406c8a911102 0x2cc27f817b0316 0x16cc329867c81b3) (w 0x2224283803b0bf6 0x2d42ee80d9016a 0x2d206cc0b505ca 0x2cc06c82a714ea)) (q (w 0x238c4c0888882f3 0x2a4444081070342 0x5e405a82030a16 0x3c05980d9054e) (w 0x38da059c0b309fe 0x2e444440b58186 0x41e33a87de81b3 0x21f2063c0c71075)))) (q (q (q (w 0x5e6059887f0056 0x5ee453802d1119 0x227a045c08b1129 0x2cc00188890172) (w 0x2094016883082ff 0x67e05c88808317 0x686423802d1075 0x73e445802d113d)) (q (w 0x1d220cccb390331 0x2d7c5a58c0711aa 0x78a0ebc13f03a3 0x16b40d183430a8a) (w 0x58433a81f50216 0xbec0eb811e8347 0xbe40878c82823f 0x77e0858410821f))) (q (q (w 0xa7205ec54d0179 0x222a0f1c28505ee 0xa443f40c7818e 0x12ec5d4888083db) (w 0x2d44fc420390e6 0x154460840b58636 0xc6c4fc85270312 0x21bc007886c8427)) (q (w 0x25604a888e842b 0xa210bc0030721 0x1354063800f0016 0x6340a585de8053) (w 0x21fa063c5e50c3e 0x8ac437414b82c6 0x227c3de888882c7 0x1aca10cc02d10f6))))))) (q (q (q (q (q (q (w 0x63630f818d0982 0x86e437802d10f5 0x208a110c0031111 0xa9a114c8250f7a) (w 0x125400e422b8192 0x1c06f8cfa8463 0x30e18d80c30506 0x390a06fc6790dd1)) (q (w 0x54c3d080df05f6 0x30c41440df89ee 0x37e059817b01be 0x8ac06f8089107d) (w 0x62a044c22b0482 0x30c0e740df99fe 0x225c33a80cb104e 0x54e0598089054e))) (q (q (w 0x20f415381a3112d 0x40a044c08902a6 0x5240a9c0ff043a 0x68e04482570a06) (w 0x2cc0d1800303fd 0x133405984bb0112 0x65c41241a38112 0x8ce1f78790843b)) (q (w 0x3a400a82eb017d 0x98c2d280cb03d6 0x874278849f020e 0x16ec0be85ad03ea) (w 0x65c01280b2802b 0x2ca00ac015099a 0xa0c55140cb8016 0xd8200ac01505f6)))) (q (q (q (w 0x682083c4f1093e 0x12dc05e417d8252 0x19d42d280e9098a 0x5441d84f1093e) (w 0x147a00ac1290196 0xc6c0af8179153a 0xc0fa876b0722 0x542dd81a30b0a)) (q (w 0x8d42a941798166 0x28400d80b5049a 0x147c27c81bb02d2 0x268c0af818910fa) (w 0x1dac1c8831b021e 0x5e404381f7012a 0x5400185bb0346 0xaa00dc0b30506))) (q (q (w 0x68c00d80938126 0x4a405980150b76 0x6c0cb80248037 0x139c0e4401b8166) (w 0x24c00d40b589f6 0x2cc2dd81a3002a 0xcc1358478802b 0xa0c17d829d134e)) (q (w 0x144a00dc0cb111e 0x6c17c89a7041e 0x6e065883b0456 0x32c00d81470231) (w 0x26940d988cc8127 0xbec23c83131676 0x2094087c83b0ce6 0x8ac06588950126))))) (q (q (q (q (w 0xd2c04540938196 0x2c82049c0cb0126 0x4f40e841198ab2 0x6e094801a82f3) (w 0x33c3ce80831aad 0x47c4e1884f04b2 0x223c0498007027e 0x32c11580cb10de)) (q (w 0x6c0f380248127 0x2cc06580931076 0x5dc444401b813e 0x8142f181188127) (w 0x2cc25d8215004a 0x6c01b867b0126 0xdd2049c0b3002a 0x2cc00a801b006e))) (q (q (w 0x15640c789e0806f 0x33c67d40cb8636 0x23e414180ff0233 0x32c26a814907a6) (w 0x3c012876b0166 0x6c05980150976 0x24e09480370126 0x2da065c5e31175)) (q (w 0xbec1a985931b2e 0x2e94065813f1696 0xdc04980070ab2 0x1dac04a80150976) (w 0x38f205bc0b30036 0x4ec1ad835704b2 0x11bc234874905f6 0x19404183e5014e)))) (q (q (q (w 0x178c24d8095000e 0x12ec007886d0752 0x2cc3b58037002a 0x5bc6dc413b8036) (w 0x2b9430f80531c5e 0x19341438bfb0b96 0x178c6988cfb0c96 0x33c05980a10752)) (q (w 0x21b40a4813b01f6 0x12ec01b8093056a 0x1dac0078095002a 0x2cc00d80b709aa) (w 0x2cc05b84d50236 0x7b4065830c80a7 0x14c1a584bb001e 0x5400d8093006e))) (q (q (w 0x228c43e40378166 0xdc115801b006e 0xdc094876a806f 0x79c3b5401b8036) (w 0x11e415c835a806f 0x289c01988ad027e 0xb40d082fb134e 0x2cc00d84cd0316)) (q (w 0x6540a481368067 0x12b401981cf0432 0x68417d8a27019e 0x6c266818b09e2) (w 0x8dc3c940338166 0x19403c808301c6 0xf7a029c01b09e2 0x3f41c08145169e)))))) (q (q (q (q (q (w 0x1a92041c4f114f2 0x289c69c82f1017a 0xe8404180cf01d2 0x13c427184e10ca2) (w 0x10f403a4083893e 0x130c07481f9028a 0x81c05e82eb0f26 0x20c2a8857d182a)) (q (w 0x6c24f84f100a6 0x30540d684e080a7 0x14c41b8b1300eb 0x206c00d849f09e2) (w 0x133401980c300a7 0x33c11940838036 0x60a049c84f04b2 0x4fc1ad8093023e))) (q (q (w 0x14c0a8808312a2 0x6c27884cd000e 0x1abc51e40538066 0x2cc41c081950292) (w 0x1ef441b85490107 0x20c4104093907a 0x2de26680c28107 0x8a404140cb8036)) (q (w 0x24c06588270a92 0x12b400d84cd00a6 0x13c403a40338066 0x782029c49f1626) (w 0x222203ac0330196 0xb4266807501be 0x1d605980330036 0x12e432280350091)))) (q (q (q (w 0x210406d853b1402 0x206c00d802d108e 0x2cc01980751072 0x5242b68cb28093) (w 0x6c041c82700eb 0x32c41384f70462 0x24e00d8049002a 0x6aa065c209056d)) (q (w 0x98418981bb0a62 0x13dc0a4856d00ea 0x24c41c881b107a 0x13340248033002a) (w 0x33fc0d040498036 0xb402488890316 0x6c26680330166 0x5467f814a8067))) (q (q (w 0x52465940498166 0x33fc3de84cd044e 0x21c2024c01b0092 0x178c47d80490462) (w 0x54059822f0112 0x126019801b099a 0xcc387809f051d 0x209a044c0150166)) (q (w 0x33405f8089092a 0x1c3c27d808704ce 0x6c00a80b30092 0x19c0ba40498066) (w 0x2cc00a883f0bc6 0x19c24a883c80cf 0x21c06682670032 0x12440d81d309f6))))) (q (q (q (q (w 0xcc059801b002a 0x27c67f88888093 0x1240c581a1066e 0xb426680150066) (w 0xce09480b30036 0x5405a848501e5 0xcc33c80b3005a 0x124c51a40498036)) (q (w 0x19e4f8855117b6 0x54c051812b0a55 0x2cc00a802b09e2 0x1e2044c01b0066) (w 0xcc33c801507e2 0x4e419f40938036 0xcc33c81030202 0x31fc03c40a38036))) (q (q (w 0x20f417d80a318ee 0x6c0198679002a 0x28a05fc0490112 0x2fc04988ff05f6) (w 0x3ba044c0490112 0xb4024808909e2 0xcc33c80b3002a 0x22610f80498036)) (q (w 0x224015822d08d5 0xcc00d80150166 0xd2c47e402b8092 0x9b410640898092) (w 0x87c0448c7700f2 0x6c01980150056 0x21c049402b8092 0xac02481550206)))) (q (q (q (w 0xb400a81ae8057 0x12401980b30036 0x5600d802b09ee 0x6e41184a11071) (w 0xae411822f1071 0x210440d80350691 0x2d342ca84b90ab6 0xac29d89f11146)) (q (w 0x40c09c83d3013e 0x682019c101019e 0x1334019818b1a92 0xce0598101019e) (w 0xbec01ac5110f21 0x1260298015045e 0x1934324851904ed 0x14ec41f88411036))) (q (q (w 0x6c06d88a3146a 0x5426680070092 0x1d3c04283d30166 0xcc040807b0042) (w 0x68413e87a68037 0x1d3c00d88a70316 0x214040807b0042 0xb4266803300ca)) (q (w 0x50200dc0b3002a 0x73c41e89f911c6 0x54266801b104e 0xbec4e7401b8166) (w 0x54003815109a6 0x20dc4ec80568067 0x78c01988411036 0x33c074804b1086))))))))) (q (q (q (q (q (q (q (q (w 0x1c08181010272 0x238c41c4033802a 0x540cf80b91046 0x4fc1b7811e8093) (w 0x54405b882100a7 0x15e00a84cd000e 0x13840ab80231829 0x1c7439c80450742)) (q (w 0x73418f816b02da 0x20dc06a81911c0e 0x15c41f88411036 0x12b424f803300ca) (w 0x8e00a84cd0092 0x118c05b81d11041 0x3a400380ff0272 0x540a8849f0b4a))) (q (q (w 0x14041f14033899a 0xe8403281390b22 0x328408080ff0aa2 0x16940748675020e) (w 0x8c0198837093e 0x2e4015401b8036 0xfbc3d3401b8036 0xbec5138511019e)) (q (w 0x133400d818b0342 0x6e0598015005a 0x73c41e831b0159 0x2cc00a84cd104e) (w 0x2e401580d88047 0xb4011801b09e2 0x4ac286401b8166 0x328429582530f2a)))) (q (q (q (w 0x12dc1de8019047e 0x464011c679093e 0x12dc650835d009e 0x14ac2a88679093e) (w 0xef4093402b813e 0x12dc01587ad01d2 0xae00d8679093e 0x9c2019c4ad01f1)) (q (w 0x33c42181e30646 0x17c60a80230852 0x474003883f031a 0x2cc00a84cd056a) (w 0x20dc00d852b0aa2 0x3052011c02b0066 0x8c3d680e905d6 0x6c24f852b0056))) (q (q (w 0x546d0879a8047 0xae664813f1146 0xb4019c1050029 0x6c33c80b50166) (w 0xff409f8d648093 0x154401580ed008e 0xefc3d485db0226 0xae01180490e9e)) (q (w 0x1e4c09e80db00cd 0x1ea408240499992 0x1240678a350926 0xb40158839016a) (w 0x2cc00a801b0cf2 0x1c029402b8046 0x48c41c8049802a 0x8c015804f8172))))) (q (q (q (q (w 0x133400d82b5023a 0x3324268879e8047 0x31c44b402b802a 0x13f406e82250e22) (w 0xac06780a105f6 0x2d4214809f10fe 0xad408e867907a6 0x2cc00a84cd0036)) (q (w 0x672015c023107a 0x14e24f852b05d6 0x15e00a824f0761 0x1a41d38ab707c9) (w 0x14dc02b89cf1266 0x28471183830c8e 0x36c27e8cfd085e 0x1c17d805310fe))) (q (q (w 0x133400d82b5023a 0xac438883d002a 0x30f444b40538046 0x17e1d383e507ea) (w 0x10bc1c185371266 0x1a450c887f09fa 0x192c0b489cf0096 0xbec67d8d3100ae)) (q (w 0x14c06780a11c46 0x8c41e802b10e2 0xad408e8015000e 0x292011c4cd0036) (w 0x10ba015c88902ca 0x49a029c88902ca 0xac33c849f096e 0xef4016889f05f6)))) (q (q (q (w 0x8c05984cd0342 0x17b2015c01b0cf2 0x5400380e90096 0x33c26682b5023a) (w 0x4fc17d805305f6 0x68444f802b019e 0x2cc01684cd0046 0x47402740238036)) (q (w 0x13ec0bf801b056a 0xae01184cd09e2 0x14dc499806900bd 0x388c1c189cf02d2) (w 0xa8c217864b050a 0x33f406d84fd00ae 0x12e00a800705f6 0x388c0038057103d))) (q (q (w 0x12c43f404f802a 0x5fc015883d11f6 0xad408e802309e2 0x5200dc4cd0036) (w 0x192c51f402389a2 0x33ec41480bb0002 0x8402780a11c46 0x16c06782fb0186)) (q (w 0x90446c80ff1566 0xe840a484f7000e 0x540a8801b032a 0x1d4c6474001899a) (w 0x135c02e8ce311ca 0x3f46ed807d0226 0x185c6e68149002a 0x49433184f70cf2)))))) (q (q (q (q (q (w 0x117c361402b8ada 0x135c671813519ce 0x26400f404b9b9a 0x59c0cd801f98ae) (w 0x1b7c07680390096 0x49430b86630056 0x433c8deb1b9a 0x15b40a4819509ee)) (q (w 0x64c0c540018036 0x165c00f404f8166 0x3b4025803902ce 0xac30b86630dbe) (w 0x19e46f58dcd024a 0x15b400082fb009e 0xb426681950292 0x600d84f70166))) (q (q (w 0x8470380c51995 0x3fc559883f00b6 0x13dc40d824111b2 0x5240ca80150002) (w 0x243200fc01b0ada 0x59c0cd8a5b0132 0x84331804b007e 0x373409286170dbe)) (q (w 0x7c33c8deb0056 0x40ca81490ada 0x3da000c01b09ee 0x2cc02d807b00b2) (w 0xf24109401b802a 0x13ec563821b1042 0x542f485e1099a 0x27c563401f8166)))) (q (q (q (w 0x54059849f0b4a 0x6c00f81010dbe 0x225c0e188a6803f 0x82015c0b3005a) (w 0x208201cc0810e9e 0xfe438821b045e 0x19d41df895b0169 0x2cc2f285e10056)) (q (w 0xe4015404b802a 0x5405985e50096 0x17a4266803f003e 0x2b1a00fc0b3002a) (w 0x5240ca82410196 0x540598001003e 0x147c0e089f8803f 0x13ec10d882110da))) (q (q (w 0x17a4266801f09e2 0x7e05980150002 0x6e2f0801b0dc5 0xcc01c83bf12b5) (w 0x2cc01680b50036 0x21b200dc6790bc2 0x542f4802b9146 0xe6c64e40338166)) (q (w 0xcc438856d03b6 0x42c1de8019025e 0x42f4801b158e 0x7c33c80b3002a) (w 0x13ec01588fa8037 0x17a4266801b09e2 0x6e05980150002 0x16b433a809b0169))))) (q (q (q (q (w 0x6c41b883f003f 0x2cc00085e90bca 0x2ca000c129002a 0x11200dc001097a) (w 0x1ce40e281bd00aa 0xdbc4d380d101ae 0xbec67d8b5b1386 0x2540038163027e)) (q (w 0x12b400d809f0506 0x2cc00a8001004a 0x6c2d382a68037 0x140b8401b8002) (w 0x2a542ac8abf1272 0x2cc0008095000e 0x1600a89d90506 0x1db41468e071711))) (q (q (w 0x1c5429883130d0e 0xbdc0df83690d42 0x27640a382f105fe 0x662015c1ef002a) (w 0xc418f871d02f2 0xfd425d8a111c0e 0x34406b816902d6 0x21bc0158a27134e)) (q (w 0x276404a8007013e 0x2cc00a834b000a 0x2c045402b8002 0x2cc00080250056) (w 0xa9a015c01b0696 0x400d802b151e 0x147c54e842a8037 0xc1c8801511c6)))) (q (q (q (w 0xae000887d0166 0x381c189878b06d1 0x51c0f781610976 0x2cc00a802b0ed6) (w 0xaac015c00110fa 0x1400d80010166 0xa9c15580030722 0x1605980010036)) (q (w 0x7fc018c0010455 0x5401488e30856 0x141c885850556 0x4059801b0006) (w 0x1240f3883a800b 0x223c002809f10de 0x6e00082a710fa 0x6c44a806d021d))) (q (q (w 0x4153887d000a 0x317c48c8b0e8037 0x4064801a8053 0xa9c45180368037) (w 0x400d84ad000a 0x6c2c280308037 0xc6059800b0037 0xdbc1a980910b21)) (q (w 0x1c17d813f00ae 0xa9c2ac8ba51106 0xc44480150002 0x2cc00d80090062) (w 0x52404281a48067 0x17f42458023014e 0x1614000816311f2 0x2cc00d80090062))))))) (q (q (q (q (q (q (w 0x2e4c06b8e2e806f 0x1934324849d19f6 0x1415a87c5117a 0x6c004803107a6) (w 0x19445a40398166 0x53401785bd03d2 0x29c01c85510abe 0x10ac1d4849b0046)) (q (w 0x4003803703fe 0xc444180031112 0x1614059801b0012 0x79c15240098066) (w 0xc40048001000a 0x27c0b140058166 0x2cc00285e90002 0xac004c4ad002a))) (q (q (w 0x24e438981708037 0x6c2ac815f152a 0x2542f0800713b2 0x5400285e50976) (w 0x2cc0008009042e 0x1343fd401b8506 0x6c15387b507ea 0x179400084bb004a)) (q (w 0x6e00a80b3000a 0x5400285e90429 0x8e00080b30012 0x12a4352401b8036) (w 0x1c0c11182970d26 0x27cc1cb8187175e 0x24388871707ea 0x6c2d684cb0cee)))) (q (q (q (w 0x179400084bb0046 0x142f080b3002a 0x7cc26785b28003 0x102002c0010162) (w 0x2dc2004c31b0322 0x60c1018dab0742 0x2f427880eb095a 0x1e3a00ac0010492)) (q (w 0x2d2c0eb801b8e8a 0x165423684d302a2 0x1334003813f002a 0x92405e84430a62) (w 0x75200ac001158e 0x195c3d382b1029e 0x12dc1e3846508e6 0x9e401d813f0b2a))) (q (q (w 0x13c407584ad002a 0x92405e8531093e 0x279200ac001005a 0x188c0a28099068e) (w 0x20dc4c387930902 0x77c0028ac7002a 0x3c404f812d01d6 0xe0412480bd0a8a)) (q (w 0x56000802d061e 0x3ac0588173096d 0x8e000849f09e2 0x209c44f8009112d) (w 0x13c40ef8015107a 0x8c01685450d12 0x40968249017a 0x16941e282ae802b))))) (q (q (q (q (w 0x42400a40238cea 0x18ea00ac00101d6 0xbc41588aaf0cce 0xfcc15d80010636) (w 0x127c09f8be70266 0x12dc1e38657108a 0x5c62388b1105e 0x3c404f812d01d6)) (q (w 0x8ec12480bd0046 0x227400084f1093e 0x19e40008c470d12 0x92405e8015096e) (w 0x5600084f1093e 0x1bb412a81b50d95 0xa2406080f500c6 0x187c4d182c5075a))) (q (q (w 0x97c30e81911b56 0x8e18d85e9000e 0x23340ea89930179 0x274014402b9222) (w 0x10a014c77703f6 0x2e00080150016 0x1600080eb0009 0x12b4470806f10f1)) (q (w 0xbc415d402d8002 0xbf417a884a805f 0x20d40e5853d0a6a 0x1a4c34a859106ae) (w 0x4fc1f6802f0d4a 0x22941548c9d0732 0x84418d8559000e 0xbe00080051a8a)))) (q (q (q (w 0x11e41898a83058d 0x156401388a50bce 0x20bc10082f10002 0x27c0168779005e) (w 0x22c2002c001000a 0x400287790056 0x1524014400589fe 0x3ac00282a70a06)) (q (w 0x2dd442240058002 0x4b400a800b000a 0xb3c5fc40058002 0x4021400b8002) (w 0x9e0fe80a8802b 0x7f405480e10041 0x133c0ea82cf008e 0x2c42d98159097e))) (q (q (w 0x6e2014c00103e6 0x2cd2015c02100fe 0x8c440402d8bca 0xbe444888310da) (w 0x17dc36686530169 0x3d437a87468063 0x16fc1458b930766 0x36ac4d182c50c3a)) (q (w 0xc6c0c8825f0046 0x75c5ad403382a2 0xe64398037827e 0x16da01dc00502c9) (w 0x2d241c083d5022a 0x31342ca84470286 0x17a4456803b027e 0x2d5c0e5403b8436)))))) (q (q (q (q (q (w 0x2d2c269801a807f 0x6e09f81d716be 0x71c27286830415 0x944329865f072e) (w 0x427d85f70d9a 0x10e15087a48083 0x11643c88a9006d 0x1234070820b0801)) (q (w 0x96c03287a70202 0x644004802d039a 0x11e00084fb0bca 0x11c0bd82a114c9) (w 0x13ec0188169030a 0x14001801f0bfa 0xbc401a40478002 0x8407080e51992))) (q (q (w 0x15440188913030a 0x11c411813f13e2 0xd6000800509f6 0xbc56380330075) (w 0xee002800307ea 0xe6450803902f5 0x241201dc3f50076 0x2bc03586d5007a)) (q (w 0x2ac01981650436 0x64401683eb039a 0xe45638003005e 0x18a40ea803e805b) (w 0x60401685c90222 0x14046803b02d2 0x6a016c001006a 0x62c4108051051a)))) (q (q (q (w 0x1401a802d1056 0x514021401b811a 0x10445881850262 0x22c2016c001002e) (w 0xb40008017008a 0xa4046801b105e 0x9342148c4e8037 0xd646038181030a)) (q (w 0x14ec09f8b5b00c2 0x123441681d500ee 0x51418d85fd010a 0x225441282a10f3a) (w 0x1614014888f0006 0x234449800510fa 0x21ba016c0010036 0xc44a802d006e))) (q (q (w 0x6c4498825111e 0xe014808d000a 0x75416780270055 0x6a42d984bf0242) (w 0x6e00081f30162 0x244c010810d0d05 0x1941338019182a 0xc40b48185039a)) (q (w 0x20fc2f2819109ce 0x4096801f09f6 0x4b400281b08033 0x1ab415f40218002) (w 0x230a013c6470982 0x33c07380e1034e 0x1c4258402b8002 0x10ec36b802d8702))))) (q (q (q (q (w 0x195c3308c970b6e 0xbe00080050562 0x20b41258073036d 0x11943c981f1012e) (w 0x81c18981390c36 0x27844f886b30b1a 0x4b441f8191004e 0x16da013c0010bd2)) (q (w 0x42678173005a 0x75416780270aa2 0xfd441f8191005e 0x84146802b0b0a) (w 0x20e441b88410bd2 0x9e0008005025a 0x120c35883db0b19 0x1bb407a8dcb058a))) (q (q (w 0x230c035803d0d96 0x17a40c880af039a 0x56c352402d851a 0x1d442e4862903aa) (w 0x9c0b4802d107e 0x2104010828d0056 0x640968839106e 0x140be801b0592)) (q (w 0xc00a8001011a 0x6409688448033 0x1f6a001c0010006 0xc6c525801982be) (w 0x842f280188043 0x8200cc31b0bfa 0x35142f487db0bd6 0x13340028019042a)))) (q (q (q (w 0x6c10b84cd004a 0x660018005099a 0x64001800501a5 0x4b400788388033) (w 0x640018001000a 0x13dc004400396ea 0x4c43682050192 0x88400d825f0c36)) (q (w 0x4b441c800310fe 0x85200cc001000a 0x44400980c9001a 0x1400581cb0c52) (w 0x2204006c0010552 0x21fc32788870032 0x38200cc003000a 0x414940218002))) (q (q (w 0x9e0008180804b 0xc1a015c0010609 0x40ea402d8002 0xc600081d8805f) (w 0xc92019c00103b9 0x43a840358002 0xe600082a8806f 0x1132008c0010021)) (q (w 0x4088403b8002 0x60008016807b 0x72a004c0091139 0x8f40128021006a) (w 0x13ec03a8008802f 0x8c4384009988e 0x8c2010c899113a 0x24010802389ee)))))))) (q (q (q (q (w 0x3c1158c470b76 0x2600d80030032 0x1fec0098017011d 0x5e24a801d0027) (w 0x2441e84f70016 0x16ec00181290456 0x5a004c019001e 0x8ac000889f09ee)) (q (w 0xc005800f0b76 0x2c02000c0090032 0x186c31486b5005e 0xc6c002803d0b92) (w 0x227441e81cf003e 0xa9c12b8a910252 0x260008003112e 0x2c009800d0039))) (q (q (w 0x72a006c4f7092a 0x1401c80370c52 0x4c00688a48027 0x3c064800b09ea) (w 0x600c80010012 0x209c01180030106 0x2600085bb0006 0x209c00482411051)) (q (w 0x143d880010006 0x88444340018002 0xb4013815c8007 0x433c803b005e) (w 0x1eba005c0150013 0x362ac835303ca 0x1a7c01881170b79 0xac01640138002)))) (q (w 0x5240098033004e 0x134c1b7800d10fe 0xa4441800b0022 0x140018001000a) (w 0x2dd4005800f000e 0x4004883a8003 0x40028839001e 0x252)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h15 h28 h44 h58 h59 h62 h64 h75 h76 h78 h79 h92 h114 h120 h122 h126 h128 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u118 := (R u126 (R u120 (R u114 Z2790 114) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4034,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1065 85),Z1869,(R u114 Z2687 114)⟩,⟨⟨(R u76 Z182 76),Z4117,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1235,(R u120 Z2047 120),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨(R (R u76 (R Z615 u75 75) 76) u92 92),(R Z1522 u62 62),Z2261,Z3489⟩,⟨(R u114 Z927 114),Z1712,(R u79 Z2428 79),Z3868⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4053,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1105 85),(R u101 Z1896 101),(R Z2829 u56 56)⟩,⟨⟨(R Z349 u69 69),Z4148,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1313 u58 58) u154 154),(R u121 Z2096 121),(R (R u126 (R (R Z3206 u118 118) u122 122) 126) u128 128)⟩,⟨(R (R u14 Z694 14) u142 142),Z1571,(R u101 Z2304 101),Z3545⟩,⟨Z968,Z1765,(R Z2484 u128 128),Z3911⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4073,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1167 85),(R Z1957 u118 118),(R (R u120 (R Z2911 u118 118) 120) u128 128)⟩,⟨(R u1 Z420 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2161,(R Z3261 u128 128)⟩,⟨Z797,(R u79 Z1596 79),Z2356,Z3645⟩,⟨Z993,Z1800,Z2607,Z3993⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4093,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1213,(R u101 Z1998 101),(R u121 Z2943 121)⟩,⟨(R u76 Z488 76),(R u85 Z1475 85),(R Z2218 u75 75),Z3359⟩,⟨(R u85 (R u65 Z862 65) 85),Z1640,(R Z2406 u15 15),Z3756⟩,⟨(R Z1037 u92 92),(R (R Z1840 u44 44) u164 164),Z2647,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4038,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1073 85),(R u37 Z1875 37),(R u120 Z2691 120)⟩,⟨⟨Z190,Z4123,Z190,Z190⟩,(R u57 Z1248 57),Z2052,(R u57 Z3117 57)⟩,⟨(R (R Z644 u5 5) u15 15),Z1537,(R u76 Z2267 76),Z3498⟩,⟨Z936,(R Z1735 u50 50),Z2439,Z3898⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4058,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1128 u118 118),Z1905,(R u120 Z2839 120)⟩,⟨⟨(R Z375 u136 136),Z4156,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1331,(R u121 Z2109 121),Z3211⟩,⟨(R u79 Z754 79),Z1580,(R u101 Z2317 101),Z3560⟩,⟨Z972,Z1773,Z2488,Z3981⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4079,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1171 85),(R u37 Z1961 37),(R u57 Z2926 57)⟩,⟨(R u65 Z441 65),(R Z1389 u92 92),(R Z2168 u122 122),Z3318⟩,⟨(R u79 (R u76 Z810 76) 79),Z1601,(R u126 Z2367 126),Z3661⟩,⟨(R (R Z1010 u28 28) u148 148),Z1811,(R (R Z2616 u59 59) u179 179),Z3997⟩⟩,⟨⟨⟨Z151,Z4101,Z151,Z151⟩,(R u120 Z1217 120),Z2018,(R u121 Z3027 121)⟩,⟨(R u76 Z500 76),(R u85 Z1488 85),(R Z2222 u75 75),Z3412⟩,⟨Z883,(R Z1656 u128 128),Z2413,Z3773⟩,⟨(R Z1041 u92 92),Z1845,Z2667,Z4019⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4043,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1078 21),(R u37 Z1882 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4128,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u121 Z1268 121),Z2059,(R u126 (R u121 Z3132 121) 126)⟩,⟨(R u14 Z672 14),(R Z1547 u78 78),Z2276,Z3505⟩,⟨Z945,Z1751,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3902⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4064,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1133 21),(R u37 Z1911 37),Z2849⟩,⟨⟨Z400,Z4166,Z400,Z400⟩,(R Z1339 u122 122),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3231⟩,⟨(R u79 (R Z773 u75 75) 79),(R u79 Z1585 79),Z2329,Z3612⟩,⟨Z983,Z1785,(R (R (R u114 Z2588 114) u118 118) u122 122),Z3985⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4083,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1188,(R u37 Z1972 37),(R u121 Z2935 121)⟩,⟨(R u14 Z465 14),(R Z1393 u75 75),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3322⟩,⟨(R u76 Z820 76),Z1620,Z2382,Z3668⟩,⟨(R (R Z1015 u28 28) u148 148),Z1817,Z2630,Z4003⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4105,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1222,Z2026,(R u121 Z3037 121)⟩,⟨Z532,Z1500,(R u76 Z2253 76),Z3427⟩,⟨(R Z906 u50 50),(R u37 (R u1 Z1666 1) 37),(R u79 Z2417 79),Z3822⟩,⟨(R u21 Z1049 21),Z1853,(R u114 Z2677 114),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4049,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1084 21),(R u101 Z1890 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u79 Z335 79),Z4135,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1288,(R u57 Z2074 57),(R u121 Z3144 121)⟩,⟨(R u14 Z689 14),Z1558,(R u37 Z2287 37),Z3521⟩,⟨Z957,(R u114 Z1755 114),Z2463,Z3906⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4068,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1156 85),(R u101 Z1935 101),(R (R u120 (R Z2907 u118 118) 120) u128 128)⟩,⟨Z405,Z1353,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z777,(R u79 Z1589 79),Z2340,Z3639⟩,⟨Z988,Z1796,(R (R (R u114 Z2593 114) u118 118) u122 122),Z3989⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4089,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1196,(R u101 Z1988 101),(R u121 Z2939 121)⟩,⟨(R u14 Z477 14),(R u21 Z1458 21),Z2201,Z3327⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2388,Z3694⟩,⟨Z1022,Z1824,Z2643,Z4007⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4111,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u120 Z1226 120),Z2042,(R u121 Z3041 121)⟩,⟨(R u76 Z606 76),Z1511,Z2257,Z3446⟩,⟨(R u114 Z922 114),(R u101 (R u65 Z1692 65) 101),(R u79 Z2424 79),Z3854⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1859,Z2683,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4035,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1066 85),Z1870,(R u114 Z2688 114)⟩,⟨⟨(R u76 Z184 76),Z4118,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u57 Z1239 57),Z2048,(R (R Z3102 u92 92) u122 122)⟩,⟨(R (R u76 (R Z616 u75 75) 76) u92 92),Z1527,(R u76 Z2262 76),Z3491⟩,⟨(R u114 Z928 114),Z1723,Z2429,Z3870⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4054,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),(R u101 Z1898 101),(R Z2830 u56 56)⟩,⟨⟨Z353,Z4149,Z353,Z353⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2100 121),(R (R u126 (R Z3207 u122 122) 126) u128 128)⟩,⟨(R (R u14 Z695 14) u142 142),(R Z1574 u15 15),(R u101 Z2310 101),Z3546⟩,⟨Z969,Z1770,(R Z2485 u128 128),Z3913⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4074,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1168 85),Z1958,(R u57 Z2923 57)⟩,⟨(R u1 Z421 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2164 u122 122),(R Z3262 u128 128)⟩,⟨(R (R Z802 u12 12) u15 15),Z1597,(R u126 Z2358 126),Z3647⟩,⟨Z995,Z1801,Z2610,Z3994⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4094,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1214,(R u101 Z2000 101),(R u121 Z2944 121)⟩,⟨(R u76 Z489 76),(R u85 Z1481 85),(R Z2219 u75 75),Z3378⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1653 u92 92),(R Z2408 u15 15),Z3765⟩,⟨Z1038,(R (R Z1842 u44 44) u164 164),Z2655,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4039,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1876 37),(R u120 Z2692 120)⟩,⟨⟨Z247,Z4124,Z247,Z247⟩,(R u57 Z1251 57),(R u120 Z2054 120),(R u57 Z3118 57)⟩,⟨(R u79 Z656 79),(R u126 Z1539 126),(R u76 Z2268 76),Z3500⟩,⟨Z941,(R Z1737 u50 50),Z2444,Z3899⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4059,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1129,(R u37 Z1906 37),(R u120 Z2840 120)⟩,⟨⟨(R Z376 u136 136),Z4157,(R Z376 u136 136),(R Z376 u136 136)⟩,(R (R Z1336 u92 92) u122 122),Z2112,Z3225⟩,⟨(R u79 Z760 79),(R u79 Z1582 79),(R u101 Z2320 101),Z3602⟩,⟨Z979,Z1774,(R Z2511 u50 50),Z3982⟩⟩,⟨⟨⟨Z88,Z4080,Z88,Z88⟩,Z1180,(R u37 Z1969 37),(R u57 Z2927 57)⟩,⟨(R u65 Z450 65),(R (R Z1390 u75 75) u92 92),(R Z2169 u122 122),Z3319⟩,⟨(R u79 Z811 79),Z1606,(R u126 Z2369 126),Z3663⟩,⟨(R (R Z1011 u28 28) u148 148),Z1812,(R (R Z2618 u59 59) u179 179),Z3998⟩⟩,⟨⟨⟨Z157,Z4102,Z157,Z157⟩,(R u120 Z1218 120),Z2020,(R u121 Z3028 121)⟩,⟨(R u76 Z501 76),(R u85 Z1490 85),Z2250,Z3417⟩,⟨Z894,(R (R Z1657 u92 92) u128 128),Z2414,Z3774⟩,⟨(R u21 Z1044 21),Z1846,(R u120 (R u114 Z2674 114) 120),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4044,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1079 21),(R u37 Z1885 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4130,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u121 Z1271 121),Z2064,(R u126 (R u121 Z3137 121) 126)⟩,⟨(R u14 Z683 14),Z1553,(R u37 Z2278 37),Z3506⟩,⟨Z946,(R u114 Z1752 114),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3903⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4065,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1140 21),(R u37 Z1912 37),Z2850⟩,⟨Z401,(R (R Z1340 u92 92) u122 122),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z774 79),Z1586,Z2330,Z3613⟩,⟨Z984,Z1787,(R (R (R u114 Z2589 114) u118 118) u122 122),Z3986⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4084,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1190,(R u101 Z1985 101),(R u121 Z2936 121)⟩,⟨(R u14 Z466 14),(R u21 Z1449 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3323⟩,⟨(R u76 Z821 76),(R (R Z1627 u28 28) u160 160),Z2383,Z3670⟩,⟨Z1016,Z1818,Z2639,Z4004⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4107,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u120 Z1223 120),Z2029,(R u121 Z3038 121)⟩,⟨(R (R Z533 u12 12) u15 15),Z1501,Z2254,Z3428⟩,⟨(R Z908 u50 50),(R u37 (R u1 Z1672 1) 37),(R u79 Z2418 79),Z3823⟩,⟨(R u21 Z1050 21),Z1854,(R u120 Z2679 120),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4050,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1102 u150 150),(R u101 Z1892 101),Z2806⟩,⟨⟨(R u79 Z343 79),Z4136,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2076 57),(R u121 Z3150 121)⟩,⟨(R u14 Z690 14),Z1560,(R u37 Z2290 37),Z3522⟩,⟨Z959,(R u114 Z1757 114),Z2466,Z3907⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4069,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1157 85),(R u101 Z1936 101),(R u120 (R Z2908 u118 118) 120)⟩,⟨Z406,Z1355,Z2154,(R Z3258 u128 128)⟩,⟨(R u14 Z791 14),(R u79 Z1591 79),(R u14 Z2342 14),Z3641⟩,⟨Z989,Z1797,Z2594,Z3990⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4090,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1199,(R u101 Z1995 101),(R u121 Z2940 121)⟩,⟨(R u14 Z478 14),(R u21 Z1461 21),Z2207,Z3328⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2390,Z3752⟩,⟨Z1028,Z1825,Z2644,Z4008⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4113,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u120 Z1227 120),(R u120 Z2043 120),Z3052⟩,⟨(R (R u76 (R Z612 u75 75) 76) u92 92),(R u14 Z1512 14),(R u76 Z2258 76),Z3470⟩,⟨(R u114 Z924 114),(R u101 (R u65 Z1698 65) 101),Z2425,Z3865⟩,⟨(R u85 Z1060 85),Z1865,(R u120 (R u114 Z2684 114) 120),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4036,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1068 85),(R u37 Z1873 37),(R u114 Z2689 114)⟩,⟨⟨(R u76 Z185 76),Z4119,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u57 Z1242 57),(R u120 Z2049 120),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨(R (R u76 Z617 76) u92 92),(R u126 Z1530 126),(R u76 Z2264 76),Z3495⟩,⟨(R u114 Z929 114),Z1725,Z2435,Z3871⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4055,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1108 85),(R u101 Z1901 101),(R u120 Z2837 120)⟩,⟨⟨Z370,Z4151,Z370,Z370⟩,Z1319,(R u121 Z2102 121),(R u126 (R (R Z3209 u118 118) u122 122) 126)⟩,⟨(R (R u14 Z697 14) u142 142),(R Z1577 u15 15),(R u101 Z2311 101),Z3550⟩,⟨Z970,Z1771,(R Z2486 u128 128),Z3915⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4076,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1169 85),(R u37 Z1959 37),(R u57 Z2924 57)⟩,⟨(R u65 Z437 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2166 u122 122),Z3263⟩,⟨(R u79 (R u76 Z808 76) 79),(R u79 Z1598 79),(R u126 Z2361 126),Z3649⟩,⟨Z1001,Z1808,Z2613,Z3995⟩⟩,⟨⟨⟨Z141,Z4097,Z141,Z141⟩,(R u120 Z1215 120),Z2011,(R (R u121 Z2945 121) u122 122)⟩,⟨Z495,(R u85 Z1482 85),(R Z2220 u75 75),Z3384⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1654 u92 92) u128 128),Z2409,Z3767⟩,⟨(R Z1039 u92 92),(R (R Z1843 u44 44) u164 164),Z2656,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4040,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1076,(R u37 Z1878 37),Z2700⟩,⟨⟨(R u14 Z261 14),Z4126,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1256,(R u120 Z2056 120),(R u57 Z3124 57)⟩,⟨(R u79 Z657 79),(R u126 Z1541 126),(R u76 Z2269 76),Z3501⟩,⟨Z943,Z1749,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3900⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4060,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1130 21),(R u37 Z1907 37),(R u120 Z2841 120)⟩,⟨⟨(R Z377 u136 136),Z4160,(R Z377 u136 136),(R Z377 u136 136)⟩,(R (R Z1337 u92 92) u122 122),Z2117,Z3226⟩,⟨(R u79 (R Z771 u75 75) 79),Z1583,(R u101 Z2322 101),Z3606⟩,⟨Z980,Z1775,(R u121 (R u114 Z2516 114) 121),Z3983⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4081,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1182,(R u37 Z1970 37),(R u57 Z2928 57)⟩,⟨(R Z455 u75 75),(R (R Z1391 u75 75) u92 92),Z2170,Z3320⟩,⟨(R u79 Z812 79),Z1609,(R u126 Z2372 126),Z3665⟩,⟨(R (R Z1013 u28 28) u148 148),Z1813,(R (R Z2619 u59 59) u179 179),Z3999⟩⟩,⟨⟨⟨Z160,Z4103,Z160,Z160⟩,Z1219,Z2022,(R u121 Z3029 121)⟩,⟨(R Z510 u78 78),(R u85 Z1493 85),Z2251,Z3424⟩,⟨Z897,(R (R Z1658 u92 92) u128 128),(R u79 Z2415 79),Z3820⟩,⟨(R u21 Z1046 21),Z1847,(R u114 Z2675 114),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4045,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1081 21),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u79 Z331 79),Z4132,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u121 Z1274 121),(R u57 Z2067 57),(R u126 (R u121 Z3138 121) 126)⟩,⟨(R u14 Z684 14),Z1554,(R u37 Z2281 37),Z3517⟩,⟨Z954,Z1753,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3904⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4066,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1142 21),(R u101 Z1932 101),Z2858⟩,⟨Z403,Z1341,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 (R Z775 u75 75) 79),(R u79 Z1587 79),(R u14 Z2333 14),Z3632⟩,⟨Z985,Z1788,(R (R u114 Z2591 114) u122 122),Z3987⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4085,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1193,(R u101 Z1986 101),(R u121 Z2937 121)⟩,⟨Z469,(R u21 Z1452 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3325⟩,⟨(R u76 Z822 76),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2385,Z3689⟩,⟨Z1019,Z1819,Z2641,Z4005⟩⟩,⟨⟨⟨Z173,Z4108,Z173,Z173⟩,(R u120 Z1224 120),(R Z2034 u56 56),(R u121 Z3039 121)⟩,⟨(R (R Z534 u12 12) u15 15),(R u14 Z1503 14),Z2255,Z3430⟩,⟨Z920,(R u37 (R u1 Z1677 1) 37),Z2420,Z3824⟩,⟨(R u21 Z1052 21),Z1855,(R u120 Z2680 120),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4051,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1103 85),(R u101 Z1894 101),Z2823⟩,⟨⟨(R u79 Z344 79),Z4138,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2080 57),(R u126 Z3194 126)⟩,⟨(R (R u14 Z692 14) u142 142),Z1562,(R u37 Z2296 37),Z3524⟩,⟨Z962,(R u114 Z1758 114),(R Z2482 u128 128),Z3908⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4070,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1159 85),(R u101 Z1938 101),(R (R u120 (R Z2909 u118 118) 120) u128 128)⟩,⟨(R u1 Z408 1),Z1358,Z2156,(R Z3259 u128 128)⟩,⟨(R u14 Z792 14),Z1592,(R u14 Z2344 14),Z3642⟩,⟨Z990,Z1798,Z2600,Z3991⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4091,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1205 u56 56),(R u101 Z1996 101),(R u121 Z2941 121)⟩,⟨Z479,(R u21 Z1462 21),Z2213,Z3351⟩,⟨(R u21 (R u1 Z847 1) 21),Z1634,Z2394,Z3754⟩,⟨Z1034,Z1831,Z2645,Z4011⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4114,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u120 Z1228 120),(R u120 Z2045 120),(R (R Z3099 u122 122) u128 128)⟩,⟨(R u76 (R Z613 u75 75) 76),(R u14 Z1514 14),(R u76 Z2259 76),Z3471⟩,⟨(R u114 Z925 114),(R u101 (R u65 Z1703 65) 101),(R u79 Z2426 79),Z3866⟩,⟨(R u85 Z1062 85),Z1866,(R u120 (R u114 Z2685 114) 120),Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4037,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1069 85),(R u37 Z1874 37),(R u120 Z2690 120)⟩,⟨⟨(R u76 Z187 76),Z4121,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u57 Z1245 57),(R u120 Z2051 120),Z3105⟩,⟨Z618,(R u126 Z1533 126),(R u76 Z2265 76),Z3496⟩,⟨Z930,Z1727,Z2437,Z3872⟩⟩,⟨⟨⟨Z35,Z4056,Z35,Z35⟩,(R u85 Z1110 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2838 120)⟩,⟨⟨Z372,Z4153,Z372,Z372⟩,Z1322,(R u121 Z2106 121),(R (R u126 (R (R Z3210 u118 118) u122 122) 126) u128 128)⟩,⟨(R u79 Z753 79),(R Z1579 u15 15),(R u101 Z2316 101),Z3557⟩,⟨Z971,Z1772,(R Z2487 u128 128),Z3917⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4078,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1170 85),(R u37 Z1960 37),(R u57 Z2925 57)⟩,⟨(R u65 Z440 65),(R (R Z1388 u75 75) u92 92),(R Z2167 u122 122),Z3317⟩,⟨(R u79 (R u76 Z809 76) 79),(R u79 Z1599 79),Z2366,Z3651⟩,⟨Z1002,Z1809,(R (R Z2615 u59 59) u179 179),Z3996⟩⟩,⟨⟨⟨Z148,Z4098,Z148,Z148⟩,Z1216,Z2016,(R u121 Z3026 121)⟩,⟨(R u76 Z499 76),(R u85 Z1487 85),(R Z2221 u75 75),Z3385⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1655 u92 92) u128 128),(R u79 Z2412 79),Z3769⟩,⟨(R Z1040 u92 92),(R (R Z1844 u44 44) u164 164),Z2657,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4041,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1077 21),(R u37 Z1879 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z270 u5 5),Z4127,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1265 121),(R u120 Z2057 120),(R Z3129 u62 62)⟩,⟨(R (R Z669 u69 69) u78 78),(R u126 Z1544 126),Z2270,Z3503⟩,⟨Z944,(R u114 Z1750 114),(R (R Z2457 u44 44) u176 176),Z3901⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4062,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1131 21),(R u37 Z1910 37),(R u120 Z2842 120)⟩,⟨⟨Z398,Z4161,Z398,Z398⟩,(R (R Z1338 u92 92) u122 122),Z2135,Z3227⟩,⟨(R u79 (R Z772 u75 75) 79),Z1584,Z2325,Z3608⟩,⟨Z982,Z1782,(R u114 Z2583 114),Z3984⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4082,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1187,(R u37 Z1971 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z459,(R (R Z1392 u75 75) u92 92),Z2188,Z3321⟩,⟨(R u79 Z813 79),Z1614,(R Z2377 u78 78),Z3666⟩,⟨(R (R Z1014 u28 28) u148 148),Z1814,(R (R Z2620 u59 59) u179 179),Z4000⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4104,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u120 Z1221 120),Z2024,(R u121 Z3036 121)⟩,⟨Z528,Z1496,Z2252,Z3425⟩,⟨Z900,Z1659,Z2416,Z3821⟩,⟨(R u21 Z1048 21),Z1848,(R u114 Z2676 114),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4047,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1082 21),(R u101 Z1889 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u79 Z334 79),Z4134,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1277 121),(R u57 Z2070 57),(R u121 Z3143 121)⟩,⟨(R u14 Z687 14),Z1557,(R u37 Z2284 37),Z3519⟩,⟨Z956,(R u114 Z1754 114),Z2462,Z3905⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4067,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1144 21),(R u101 Z1933 101),(R (R u120 (R Z2906 u118 118) 120) u128 128)⟩,⟨Z404,Z1352,(R (R Z2142 u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 (R Z776 u75 75) 79),Z1588,(R u14 Z2336 14),Z3635⟩,⟨Z986,Z1791,(R (R (R u114 Z2592 114) u118 118) u122 122),Z3988⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4086,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1194,(R u101 Z1987 101),(R u121 Z2938 121)⟩,⟨(R u14 Z476 14),(R u21 Z1456 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3326⟩,⟨Z830,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2387,Z3690⟩,⟨Z1021,Z1822,Z2642,Z4006⟩⟩,⟨⟨⟨Z174,Z4109,Z174,Z174⟩,Z1225,(R Z2035 u56 56),(R u121 Z3040 121)⟩,⟨(R u76 Z604 76),(R u14 Z1506 14),(R u76 Z2256 76),Z3445⟩,⟨Z921,(R u37 (R u1 Z1678 1) 37),(R u79 Z2421 79),Z3825⟩,⟨(R u21 Z1057 21),Z1857,Z2682,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4052,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1104 85),(R u101 Z1895 101),Z2824⟩,⟨⟨(R u79 Z346 79),Z4140,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2093 121),(R (R u126 (R (R Z3205 u118 118) u122 122) 126) u128 128)⟩,⟨(R (R u14 Z693 14) u142 142),Z1566,(R Z2299 u173 173),Z3525⟩,⟨Z967,Z1760,Z2483,Z3909⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4072,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1166 85),(R u101 Z1940 101),(R (R u120 Z2910 120) u128 128)⟩,⟨(R u1 Z414 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2158,(R Z3260 u128 128)⟩,⟨(R u14 Z793 14),(R u79 Z1595 79),(R u14 Z2347 14),Z3644⟩,⟨Z992,Z1799,Z2606,Z3992⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4092,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1206 u56 56),(R u101 Z1997 101),(R u121 Z2942 121)⟩,⟨(R Z483 u12 12),(R u21 Z1467 21),Z2217,Z3357⟩,⟨(R u21 (R u1 Z849 1) 21),Z1635,Z2399,Z3755⟩,⟨(R Z1036 u92 92),(R (R Z1839 u44 44) u164 164),Z2646,Z4012⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4115,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1229,Z2046,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨(R (R u76 (R Z614 u75 75) 76) u92 92),(R u14 Z1517 14),Z2260,Z3488⟩,⟨Z926,(R u101 (R u65 Z1704 65) 101),(R u79 Z2427 79),Z3867⟩,⟨(R u85 Z1064 85),Z1868,(R u120 (R u114 Z2686 114) 120),Z4033⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
