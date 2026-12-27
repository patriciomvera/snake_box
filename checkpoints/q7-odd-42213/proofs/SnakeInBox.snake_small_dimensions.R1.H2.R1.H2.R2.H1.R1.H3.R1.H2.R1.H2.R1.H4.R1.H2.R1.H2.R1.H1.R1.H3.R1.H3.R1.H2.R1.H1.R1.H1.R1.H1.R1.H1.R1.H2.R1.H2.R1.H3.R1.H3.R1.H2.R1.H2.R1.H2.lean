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
private def s2613066 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879702697) (lf 14832853147) (lf 14227767331)) (node (lf 1216014783430647814) (lf 12685107381) (lf 1908841) (lf 983104)) (node (lf 414364153214615572) (lf 118210990497927) (lf 16779018428) (lf 414364153214615572)) (node (lf 22542605918217) (lf 16040845519) (lf 3342661) (lf 22542605918217))) (node (node (lf 873787397950718084) (lf 12550856883) (lf 121510666338508) (lf 98967321215016)) (node (lf 3422740499) (lf 35738356260913) (lf 909419) (lf 983107)) (node (lf 303139) (lf 468414498119122952) (lf 3293443) (lf 303139)) (node (lf 1044931881915941000) (lf 5704933395) (lf 3318163) (lf 1044931881915941000))) (node (node (lf 1543577607) (lf 30239992635415) (lf 53332689952801) (lf 12080144436)) (node (lf 12147925139) (lf 1859779) (lf 1908913) (lf 15772319828)) (node (lf 12148088997) (lf 12175328519692063703106) (lf 3244315) (lf 12148088997)) (node (lf 3288702989) (lf 121510599237829) (lf 3219847) (lf 3288702989))) (node (node (lf 9740061023700435124228) (lf 8254906427) (lf 61029942616135) (lf 117659958689846)) (node (lf 14496825480) (lf 7822338331541218279556) (lf 1859795) (lf 15436021862)) (node (lf 88859811120685952352403462) (lf 14832771277) (lf 3244331) (lf 88859811120685952352403462)) (node (lf 11745419407) (lf 1108004270019068102) (lf 9664659472) (lf 11745419407)))) (node (node (node (lf 548871) (lf 11879653521) (lf 16846119067) (lf 786467)) (node (lf 927837190414786694) (lf 69823350956091) (lf 66527500509225) (lf 14227767363)) (node (lf 122056529363086) (lf 127008023044231) (lf 69826438225983) (lf 122056529363086)) (node (lf 468396903785332744) (lf 53331750395977) (lf 3293511) (lf 468396903785332744))) (node (node (lf 4630585349) (lf 32988906012692) (lf 53332690001999) (lf 13087604776)) (node (lf 14161191059) (lf 35738289143856) (lf 1925347) (lf 116561655005256)) (node (lf 1351843) (lf 119310502125705) (lf 3178761) (lf 1351843)) (node (lf 483375) (lf 14698586323) (lf 3309923) (lf 483375))) (node (node (lf 4764917767) (lf 30239925518358) (lf 53332622835744) (lf 117659824472116)) (node (lf 14295408773) (lf 46734143692805) (lf 1007667) (lf 126458199326806)) (node (lf 6641602578041397330052) (lf 1695939) (lf 3195173) (lf 6641602578041397330052)) (node (lf 12684992677) (lf 972894631594852500) (lf 9663963152) (lf 12684992677))) (node (node (lf 11342520455) (lf 16845873339) (lf 61029808136231) (lf 15772074038)) (node (lf 12550627475) (lf 43435608825863) (lf 16577781975) (lf 1032299)) (node (lf 127005875314855) (lf 5436465223) (lf 3178801) (lf 127005875314855)) (node (lf 8781505959783715618958) (lf 14564384981) (lf 12080021539) (lf 8781505959783715618958)))) (node (node (node (lf 1204357) (lf 3959857203) (lf 6510321755) (lf 876579)) (node (lf 2951695242168969052172) (lf 69823216705591) (lf 15638257865) (lf 786499)) (node (lf 1318945) (lf 1646665) (lf 69826371108926) (lf 1318945)) (node (lf 92919941079177) (lf 12396644407632502292496) (lf 3244363) (lf 92919941079177))) (node (node (lf 4630814725) (lf 103366241173668) (lf 69825364418639) (lf 11275075624)) (node (lf 3556941843) (lf 1597507) (lf 69826438291503) (lf 13422649416)) (node (lf 1351717) (lf 8560262142083443769480) (lf 3211535) (lf 1351717)) (node (lf 1433773) (lf 14698569875) (lf 3260783) (lf 1433773))) (node (node (lf 11208351879) (lf 135252682399922) (lf 1892579) (lf 15772057652)) (node (lf 47832446984199) (lf 13758963909) (lf 67076786634802) (lf 14362329174)) (node (lf 56628003282983) (lf 1925339) (lf 3162407) (lf 56628003282983)) (node (lf 3288719399) (lf 52232641372183) (lf 9664200720) (lf 3288719399))) (node (node (lf 13490004101) (lf 1548349) (lf 495453140528185382) (lf 1597504)) (node (lf 6241624091) (lf 56630687948871) (lf 8523833435) (lf 6241624091)) (node (lf 127005875298439) (lf 7449731143) (lf 3227955) (lf 127005875298439)) (node (lf 35737416622097) (lf 6376104027) (lf 524323) (lf 35737416622097)))) (node (node (node (lf 1335431) (lf 92484965266054652776169490) (lf 6510321741) (lf 983075)) (node (lf 7674638256168252833928) (lf 11732696719070832541742) (lf 1908905) (lf 876611)) (node (lf 53330676293649) (lf 44535120453641) (lf 3219847) (lf 53330676293649)) (node (lf 1044931881915957412) (lf 14027399313) (lf 3178833) (lf 1044931881915957412))) (node (node (lf 11074183301) (lf 103366241058964) (lf 14967038159) (lf 11275272232)) (node (lf 5704425477) (lf 811075) (lf 16040911023) (lf 117661971955796)) (node (lf 10773096719422698307588) (lf 745549) (lf 3227927) (lf 10773096719422698307588)) (node (lf 1053944579064430754) (lf 50583239802948) (lf 3252619) (lf 1053944579064430754))) (node (node (lf 1122313) (lf 4228358203) (lf 127558517031076) (lf 12214362166)) (node (lf 10738630792) (lf 13490495621) (lf 2023603) (lf 983136)) (node (lf 56628540203047) (lf 6241787981) (lf 3309863) (lf 56628540203047)) (node (lf 7449600047) (lf 51682885550102) (lf 117657408552976) (lf 7449600047))) (node (node (lf 1155085) (lf 35738221977645) (lf 8781695141208057757862) (lf 786496)) (node (lf 6241296397) (lf 98531217821735768159698950) (lf 2056411) (lf 6241296397)) (node (lf 8486322021408760414342) (lf 14966989007) (lf 3350935) (lf 8486322021408760414342)) (node (lf 35737416572945) (lf 8255135771) (lf 1335363) (lf 35737416572945))))) (node (node (node (node (lf 155653) (lf 11879702673) (lf 16846151899) (lf 14228414548)) (node (lf 9731956871) (lf 12685058221) (lf 66527500755017) (lf 1032256)) (node (lf 414364153214615564) (lf 127007083520135) (lf 69827243663455) (lf 414364153214615564)) (node (lf 57727112241189) (lf 1712209) (lf 3162439) (lf 57727112241189))) (node (node (lf 872488965) (lf 12282388627) (lf 1826911) (lf 100066832859176)) (node (lf 3025491222364862709779) (lf 35738356162593) (lf 876643) (lf 1597560)) (node (lf 319523) (lf 468418346611163144) (lf 3318163) (lf 319523)) (node (lf 385069) (lf 6107619411) (lf 3162467) (lf 385069))) (node (node (lf 2617319431) (lf 34638307581975) (lf 53332622934096) (lf 13087703092)) (node (lf 14295408787) (lf 1613893) (lf 130857454665904) (lf 14228062292)) (node (lf 11342749829) (lf 1695949) (lf 3277083) (lf 11342749829)) (node (lf 4094009381) (lf 119311307415701) (lf 3277179) (lf 4094009381))) (node (node (lf 9740205138888510980100) (lf 8254873627) (lf 61029808365639) (lf 12214599734)) (node (lf 118757994430600) (lf 1630279) (lf 1859763) (lf 15436071014)) (node (lf 100617059377319) (lf 14832738501) (lf 3260715) (lf 100617059377319)) (node (lf 16040452263) (lf 1108007568621101254) (lf 9664708624) (lf 16040452263)))) (node (node (node (lf 548883) (lf 797232803100295312) (lf 9224371956933029675162) (lf 1335392)) (node (lf 44533509398537) (lf 35738356211759) (lf 1908967) (lf 14228676692)) (node (lf 122058542678170) (lf 7896134315035445444742) (lf 69827176546398) (lf 122058542678170)) (node (lf 468400752277372936) (lf 53331750395921) (lf 3342663) (lf 468400752277372936))) (node (node (lf 4630618117) (lf 29140413874196) (lf 69825498701911) (lf 109962437656616)) (node (lf 14161240211) (lf 35738289143840) (lf 2056427) (lf 117661166649416)) (node (lf 1368227) (lf 8560262142083443769540) (lf 3293449) (lf 1368227)) (node (lf 876591) (lf 14295916691) (lf 3342691) (lf 876591))) (node (node (lf 4765048839) (lf 34088551759894) (lf 53332488618016) (lf 12080382004)) (node (lf 14295670933) (lf 11953832472922519257092) (lf 811091) (lf 14362173526)) (node (lf 1368103) (lf 1794255) (lf 3227941) (lf 1368103)) (node (lf 11611185293) (lf 990909030104334484) (lf 92368640737296) (lf 11611185293))) (node (node (lf 13490004103) (lf 12819325083) (lf 495453140528414790) (lf 12214796342)) (node (lf 14698111123) (lf 56630687899719) (lf 16577781943) (lf 1925246)) (node (lf 127004935774343) (lf 6376005711) (lf 3211569) (lf 127004935774343)) (node (lf 1450033) (lf 14564384969) (lf 12080930868) (lf 1450033)))) (node (node (node (lf 1335429) (lf 3557187603) (lf 6241869909) (lf 1925155)) (node (lf 6493974569610265067656) (lf 69823216672815) (lf 15638257833) (lf 1597536)) (node (lf 4362346513) (lf 44535120453701) (lf 3162371) (lf 4362346513)) (node (lf 97318121824393) (lf 14027448521) (lf 3260747) (lf 97318121824393))) (node (node (lf 13221568645) (lf 103366241173652) (lf 12913288357932669026382) (lf 126455112319016)) (node (lf 5704425491) (lf 565315) (lf 13503516619794991923246) (lf 15772221512)) (node (lf 29140078370853) (lf 8560262142083443753096) (lf 3244303) (lf 29140078370853)) (node (lf 1925293) (lf 8043744303020015894674) (lf 3285391) (lf 1925293))) (node (node (lf 13355835527) (lf 135252212596902) (lf 15637979301) (lf 12080578612)) (node (lf 1252030384766599174) (lf 112713432342661) (lf 2056439) (lf 15435874400)) (node (lf 30239321546759) (lf 1053962173398220994) (lf 3211559) (lf 30239321546759)) (node (lf 4228259887) (lf 51682885648454) (lf 9664225296) (lf 4228259887))) (node (node (lf 11342585993) (lf 35738222026805) (lf 131407143297191) (lf 13422362688)) (node (lf 4093911061) (lf 56630687883271) (lf 8523833403) (lf 4093911061)) (node (lf 6715398561535624495238) (lf 5302181903) (lf 3309875) (lf 6715398561535624495238)) (node (lf 35737416605737) (lf 6241869907) (lf 1335360) (lf 35737416605737)))) (node (node (node (lf 1597575) (lf 12282405043) (lf 6241820749) (lf 1335416)) (node (lf 1204243) (lf 12819325111) (lf 15638012073) (lf 1925187)) (node (lf 1297089473536073744) (lf 44535120437257) (lf 3227907) (lf 1297089473536073744)) (node (lf 8560081976655523119240) (lf 1728595) (lf 3211601) (lf 8560081976655523119240))) (node (node (lf 13221666949) (lf 1499191) (lf 122610177982670) (lf 11275321384)) (node (lf 5704687637) (lf 1614019) (lf 16040714415) (lf 14227865684)) (node (lf 10773132750418740527108) (lf 876621) (lf 3277079) (lf 10773132750418740527108)) (node (lf 1417261) (lf 50583239802900) (lf 3162491) (lf 1417261))) (node (node (lf 40134925950983) (lf 4094124083) (lf 15168209060) (lf 13087719478)) (node (lf 118757994430600) (lf 14295867589) (lf 2056419) (lf 1032288)) (node (lf 56628540137479) (lf 6241755205) (lf 3326247) (lf 56628540137479)) (node (lf 11879702695) (lf 9076798002144061571270) (lf 9664462864) (lf 11879702695))) (node (node (lf 9887797121270329483268) (lf 4362575925) (lf 9076843046387410583718) (lf 15435874368)) (node (lf 6241624085) (lf 118211393167559) (lf 2056379) (lf 6241624085)) (node (lf 8486322024707295297670) (lf 16040730831) (lf 3178821) (lf 8486322024707295297670)) (node (lf 11215841098488869093392) (lf 4501428942933745877018) (lf 1597603) (lf 11215841098488869093392))))) (node (node (node (node (lf 548869) (lf 11879686313) (lf 14967070875) (lf 14362001443)) (node (lf 11745239183) (lf 1564735) (lf 66527500754985) (lf 13422362691)) (node (lf 414364153214566412) (lf 127008023109831) (lf 69827243663423) (lf 414364153214566412)) (node (lf 26940786663433) (lf 53331750412361) (lf 3211591) (lf 26940786663433))) (node (node (lf 1409359877) (lf 1482805) (lf 53332690034775) (lf 11274813480)) (node (lf 10403094675) (lf 35738221944865) (lf 1007723) (lf 1032259)) (node (lf 417827) (lf 468418346611146760) (lf 3326211) (lf 417827)) (node (lf 483373) (lf 5839151123) (lf 3195235) (lf 483373))) (node (node (lf 4764803079) (lf 34088551858214) (lf 436900847076114464) (lf 109963242962996)) (node (lf 117110136283283) (lf 46734412161093) (lf 1007715) (lf 14228111444)) (node (lf 12148121765) (lf 1679555) (lf 3244321) (lf 12148121765)) (node (lf 3020201997) (lf 990910679573217476) (lf 3309947) (lf 3020201997))) (node (node (lf 9731907719) (lf 12819341499) (lf 61029808365607) (lf 126456051843126)) (node (lf 1269787) (lf 47834058006599) (lf 1728691) (lf 983147)) (node (lf 96218610196615) (lf 13758931085) (lf 3309867) (lf 96218610196615)) (node (lf 12819226767) (lf 1108007568553951430) (lf 11274616867) (lf 12819226767)))) (node (node (node (lf 9518817198302440767492) (lf 1466419) (lf 1810525) (lf 15435874339)) (node (lf 2951623176328392572936) (lf 69823350956087) (lf 15638257865) (lf 14362001475)) (node (lf 122058542678158) (lf 8486430125394151096454) (lf 69827176546366) (lf 122058542678158)) (node (lf 468400752277356552) (lf 53331750363153) (lf 3162443) (lf 468400752277356552))) (node (node (lf 2483200005) (lf 32988905898004) (lf 69825498701903) (lf 116559507521576)) (node (lf 945853788618653843) (lf 35738289045536) (lf 1957999) (lf 13422559304)) (node (lf 1466531) (lf 7969930299079227113608) (lf 3326217) (lf 1466531)) (node (lf 876603) (lf 14698602707) (lf 3211631) (lf 876603))) (node (node (lf 11208302727) (lf 104465887019174) (lf 1859683) (lf 126455917625396)) (node (lf 954862087049461892) (lf 11953868503918561476612) (lf 811059) (lf 15772336214)) (node (lf 30239724216359) (lf 1925327) (lf 3309861) (lf 30239724216359)) (node (lf 12684992653) (lf 990910679573102740) (lf 98965710602256) (lf 12684992653))) (node (node (lf 9731907717) (lf 16845889723) (lf 495453140528414758) (lf 12214845494)) (node (lf 119859250946194) (lf 47833655336967) (lf 16577650871) (lf 1032312)) (node (lf 100617059360903) (lf 7449747535) (lf 3309873) (lf 100617059360903)) (node (lf 35737416622121) (lf 14564368585) (lf 12214255651) (lf 35737416622121)))) (node (node (node (lf 1597573) (lf 3959873587) (lf 53332555767885) (lf 1335403)) (node (lf 7674638256168252850316) (lf 11732417495893935570990) (lf 128108608430249) (lf 15435874371)) (node (lf 6509830161) (lf 40136939708425) (lf 3187075) (lf 6509830161)) (node (lf 128104984289447) (lf 14027448465) (lf 3293515) (lf 128104984289447))) (node (node (lf 10000375941) (lf 99517749035156) (lf 12913288357382577635406) (lf 11275165736)) (node (lf 46732801122323) (lf 581699) (lf 13503584176538449985582) (lf 13422755912)) (node (lf 29139809902597) (lf 647245) (lf 3277077) (lf 29139809902597)) (node (lf 1925295) (lf 1744981) (lf 3309935) (lf 1925295))) (node (node (lf 13356032135) (lf 135252682399910) (lf 15571108036) (lf 12080627764)) (node (lf 1252047976952643590) (lf 14295834821) (lf 2023651) (lf 876640)) (node (lf 56628540153895) (lf 1679437) (lf 3227943) (lf 56628540153895)) (node (lf 7449485359) (lf 51682885648406) (lf 109960827043856) (lf 7449485359))) (node (node (lf 13490069641) (lf 4362575931) (lf 9076870068535266394310) (lf 14227767360)) (node (lf 6241394709) (lf 98530627489893313900199942) (lf 8255135803) (lf 6241394709)) (node (lf 8486322024707362447522) (lf 7449862223) (lf 3211583) (lf 8486322024707362447522)) (node (lf 26941055115281) (lf 8255152219) (lf 548899) (lf 26941055115281)))) (node (node (node (lf 1335443) (lf 12550840499) (lf 14832853205) (lf 1032227)) (node (lf 1543675923) (lf 12819292335) (lf 15638012073) (lf 1597547)) (node (lf 1319057) (lf 468418346611163204) (lf 3252619) (lf 1319057)) (node (lf 1044928033423917192) (lf 5839167571) (lf 3293521) (lf 1044928033423917192))) (node (node (lf 13221798021) (lf 34638307680295) (lf 53332690051153) (lf 100067638165556)) (node (lf 46732801122309) (lf 1630403) (lf 1076488969238724782) (lf 126458065109076)) (node (lf 99517413531813) (lf 647235) (lf 3293463) (lf 99517413531813)) (node (lf 3288703013) (lf 46734747664404) (lf 3187075) (lf 3288703013))) (node (node (lf 40134925950981) (lf 8254890043) (lf 15570862244) (lf 109963377180726)) (node (lf 14496825492) (lf 13758931077) (lf 2056403) (lf 15435915366)) (node (lf 88858040197222780681601030) (lf 5167947789) (lf 3162411) (lf 88858040197222780681601030)) (node (lf 12819243183) (lf 999917878962176198) (lf 126453501706256) (lf 12819243183))) (node (node (lf 112711552868493) (lf 4362575917) (lf 9076870068535266164902) (lf 876608)) (node (lf 270233571573268492) (lf 127007486189767) (lf 16846119099) (lf 270233571573268492)) (node (lf 1384489) (lf 14966972615) (lf 3227973) (lf 1384489)) (node (lf 11215908654132681342992) (lf 14967087323) (lf 13422362659) (lf 11215908654132681342992))))) (node (node (node (node (lf 155655) (lf 11879686289) (lf 14698569883) (lf 14362632278)) (node (lf 13892722831) (lf 35738356244535) (lf 57731273269289) (lf 13423370312)) (node (lf 14966841505) (lf 118211393151111) (lf 69827243532351) (lf 14966841505)) (node (lf 468400752277372964) (lf 53331750412305) (lf 3227975) (lf 468400752277372964))) (node (node (lf 2483101701) (lf 32988906012708) (lf 69825498701915) (lf 11274838056)) (node (lf 12013707411) (lf 292768064666468384) (lf 1958123) (lf 1597566)) (node (lf 811043) (lf 114912455614661) (lf 3350935) (lf 811043)) (node (lf 876589) (lf 14430150867) (lf 3228003) (lf 876589))) (node (node (lf 2617434119) (lf 34088551858198) (lf 53332622934048) (lf 116560312827956)) (node (lf 12147925125) (lf 42336097181701) (lf 1007699) (lf 14362083414)) (node (lf 12148056197) (lf 1925325) (lf 3178789) (lf 12148056197)) (node (lf 11879686309) (lf 990910679573217428) (lf 3342715) (lf 11879686309))) (node (node (lf 92918464454791) (lf 12685107355) (lf 56631493189671) (lf 12214689846)) (node (lf 1270064576834265106) (lf 56630151028807) (lf 1126035161941164210) (lf 1925240)) (node (lf 100616656707719) (lf 1695823) (lf 3326251) (lf 100616656707719)) (node (lf 16040583343) (lf 119311441764553) (lf 11275624488) (lf 16040583343)))) (node (node (node (lf 1106053) (lf 3691421747) (lf 53332555817045) (lf 15436374118)) (node (lf 2951695233922430500872) (lf 69823350956079) (lf 15638257833) (lf 14362894422)) (node (lf 122058542629006) (lf 8486466157489704943750) (lf 69827176415294) (lf 122058542629006)) (node (lf 97318121824421) (lf 12396576851988690042896) (lf 3195211) (lf 97318121824421))) (node (node (lf 4630683653) (lf 103915996995749) (lf 69825364451415) (lf 117659019165736)) (node (lf 1220629) (lf 35738154827808) (lf 69826438291535) (lf 126457259802696)) (node (lf 1859747) (lf 8560262138234951729288) (lf 3293453) (lf 1859747)) (node (lf 10994736881380318609442) (lf 14430134419) (lf 3244399) (lf 10994736881380318609442))) (node (node (lf 13355786375) (lf 1107989974220161190) (lf 13060772241828601151522) (lf 12080472116)) (node (lf 47832446984211) (lf 117111747322053) (lf 679987) (lf 14362280022)) (node (lf 25841275035655) (lf 1794243) (lf 3326245) (lf 25841275035655)) (node (lf 1433647) (lf 1761367) (lf 100065222246416) (lf 1433647))) (node (node (lf 11342520453) (lf 9224227824150620029082) (lf 468430992672604198) (lf 548928)) (node (lf 2214813717) (lf 56629748359175) (lf 2056315) (lf 2214813717)) (node (lf 127005875364007) (lf 6375989319) (lf 3326257) (lf 127005875364007)) (node (lf 26941189333009) (lf 119311374647496) (lf 12215148598) (lf 26941189333009)))) (node (node (node (lf 1204359) (lf 3691405331) (lf 6510321749) (lf 1925283)) (node (lf 7674638256168252850312) (lf 11732696719620923932718) (lf 1908937) (lf 15436636262)) (node (lf 6510092321) (lf 57729796874311) (lf 3195139) (lf 6510092321)) (node (lf 792726454291169416) (lf 14027432137) (lf 3342667) (lf 792726454291169416))) (node (node (lf 13221601413) (lf 846776247694688404) (lf 14967070935) (lf 15771959336)) (node (lf 3556941829) (lf 680003) (lf 16040911055) (lf 13422805064)) (node (lf 29140078338053) (lf 630851) (lf 3211543) (lf 29140078338053)) (node (lf 1925307) (lf 51132995510293) (lf 3342703) (lf 1925307))) (node (node (lf 891803995215036551) (lf 1107989974220161190) (lf 15571108004) (lf 12214337590)) (node (lf 14563942549) (lf 117111478853765) (lf 2023635) (lf 1925216)) (node (lf 56627600613383) (lf 5436448837) (lf 3260711) (lf 56627600613383)) (node (lf 7449468967) (lf 47834259308566) (lf 116557896908816) (lf 7449468967))) (node (node (lf 13490266249) (lf 4094124085) (lf 9076870068535266394278) (lf 14362001472)) (node (lf 6241624097) (lf 98531217785703672605851654) (lf 13946306040904549089338) (lf 6241624097)) (node (lf 8486285992611741450374) (lf 14027448519) (lf 3326271) (lf 8486285992611741450374)) (node (lf 35737416605713) (lf 6376087635) (lf 1597475) (lf 35737416605713)))) (node (node (node (lf 1597587) (lf 12148170899) (lf 14832804045) (lf 1335422)) (node (lf 3422724115) (lf 105015844192430) (lf 1925227) (lf 1925315)) (node (lf 1335331) (lf 360328107062231048) (lf 3260675) (lf 1335331)) (node (lf 1044931881915957384) (lf 6107603027) (lf 3211615) (lf 1044931881915957384))) (node (node (lf 1105927) (lf 34638307680279) (lf 53332690051105) (lf 12080119860)) (node (lf 10182981059645083369476) (lf 1728707) (lf 1908945) (lf 14227955796)) (node (lf 11611218085) (lf 745551) (lf 3326231) (lf 11611218085)) (node (lf 4094042157) (lf 50583239688212) (lf 3195259) (lf 4094042157))) (node (node (lf 40134926016521) (lf 4228341811) (lf 1892455) (lf 116560447045686)) (node (lf 14496727176) (lf 14295801989) (lf 2056371) (lf 15772467302)) (node (lf 88859811084653856798556166) (lf 14027432133) (lf 3195179) (lf 88859811084653856798556166)) (node (lf 12819226791) (lf 1108007568621101266) (lf 15771762704) (lf 12819226791))) (node (node (lf 112161729912964) (lf 4094074925) (lf 9076870067985174806694) (lf 1925184)) (node (lf 414348759649124364) (lf 127008023060679) (lf 1810621) (lf 414348759649124364)) (node (lf 26940786663461) (lf 16040714439) (lf 3293509) (lf 26940786663461)) (node (lf 97318524493969) (lf 16846135515) (lf 13423108168) (lf 97318524493969))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4a27bc4a509ed 0x136412a46ef85d6 0x86c128424d849a 0x1bc61ce83d484ab) (w 0x922379c4c70a1d 0xf6237ac46f099a 0x53412246f785d6 0x158409c81af0526)) (q (w 0x146c28a851d0a8e 0x11da37cc00d0a26 0x91a37dc4d909c6 0x133c1ea46fd8992) (w 0x1c0610782468dff 0xf8a381c39d0775 0x155a1eec3dd09ae 0x5040ce43e38b66))) (q (q (w 0x1c1606583c68aaf 0x163a383c39d07a5 0xd0429887098b82 0x14c600280010102) (w 0x1c2e35683ed0d75 0x1c3635683eb0d8d 0x1c3e33983ed0ce9 0xbfc274816908f5)) (q (w 0xfe413180e68e23 0xfe617f83e084c7 0xf4c389c4c70a15 0xb3e16783c48e2b) (w 0x143a38bc30107b9 0x14dc0694719851a 0x1c7629b80d48e37 0xa6238fc20f0455)))) (q (q (q (w 0xa6626482110a16 0x1c8635480cb0c89 0x1b12291c5230a79 0x165229ec6550196) (w 0x6bc1a085650b42 0x31410f82328e47 0x1c961808020818b 0x3fa393c28504a1)) (q (w 0x149c2b34729882e 0xe9c1e34567835e 0x1cb637983d28e57 0x14e2397c1670499) (w 0x86c11945398b72 0xcbc1af83308e63 0x14fe293853e8e67 0x71c0dc473581a6))) (q (q (w 0x186c35180208e6f 0x1ce611180208d47 0x1c9239dc1630499 0x4ac0ce4725857a) (w 0xe741de473d8252 0x1d06278850e8e7f 0x1d0e26b84e504a5 0x6ba3a2c4cf0779)) (q (w 0xdfc25e45658aca 0xc0c39c82528e8f 0xf5239cc16909d6 0x13b412947498de6) (w 0x4ac09685ef0e97 0xffe1ff84e68e9b 0x36a3a7c2d50791 0x444157475180ea))))) (q (q (q (q (w 0x1d5616d83c48ea7 0x37a3abc28d0489 0x83c1134759815e 0x1d7608c82ae8eb7) (w 0x139a3afc2d508b1 0x2bc11644fd89fa 0x1d8e26782288ec3 0x1d523b2c42b07a5)) (q (w 0x1c242d64755883e 0x1da625987678682 0x1dae0c3813108ad 0x1d5c3b6c4c90e31) (w 0x9ec157476f8856 0x1dce10782448ee3 0x15843bac5b90a35 0xb0c22a4777801a))) (q (q (w 0xa0414181b88ef3 0x343ba85908507 0xc40c447758682 0x145c28c871a8ef7) (w 0x3b40874519801a 0x1df610d8234821f 0x115a3bfc39d0ec9 0x45c22547818282)) (q (w 0x424135829e8f07 0x149c2924109821a 0x149610f80ac84d7 0x6e2293c0af077d) (w 0x8d4119829b0392 0x139a3c2c21b04aa 0x1de41dc47878442 0x14542bd82ca8ef3)))) (q (q (q (w 0x1e2e1a0858d0f13 0x1dca3c6c2210371 0x13e4273478f851a 0x1e4e05d83ba8f23) (w 0xb8c3b24795882e 0x1e6626482448f2f 0x323cdc38d0895 0xeea28dc51d0a36)) (q (w 0x4c422e451d899e 0x147628e822a8f3b 0x16da27ec3ad09f9 0x754156479f8ace) (w 0x1e3412847a18a1a 0x8c23c6c12b02de 0x86c32847a38436 0x1e9e142850c8f4b))) (q (q (w 0x8a23bbc777035d 0x15840d747a9841e 0x1eae26682448ac3 0xefa2c8c5910681) (w 0x105c22547ad882e 0x1ec60e482328f5f 0x323d9c4c90a1d 0xeea28ac5150a26)) (q (w 0x1e2428947b5882e 0x105c2234513801a 0xa562ba82948f13 0x76425982890f3d) (w 0x11622bac50b0a1e 0x63c22b479f85be 0x1ede1068250831f 0x1ee6317842b0c75)))))) (q (q (q (q (q (w 0x1c0a3ddc1170559 0x1efe05d87bd882e 0x1fa3e0c073012d 0x1f0e04b809500da) (w 0x1d43e2c11d01c1 0x1f261d383de8f8f 0x167a3e5c1f9055d 0x10d621a83410e12)) (q (w 0x1f020f0c1e10111 0xe9c1e447098412 0xf5c265846a8f83 0x1f3e04280968f9b) (w 0x13b43e8c3af07c1 0x1f5602a82528fa7 0x11da3ebc4cb08dd 0x77c0bb47d988a2))) (q (q (w 0x13943a182510fb7 0x1f7e0aa84708fbb 0x94c12887d50fb5 0x12b423847db87c2) (w 0x1f6e3a687da8fc3 0xf323f1c4530791 0x2140f447e5881a 0x1fa626f82328fcf)) (q (w 0xf5a3f5c16f049d 0x121435747ed8fae 0x77439b47ef8912 0x1cde027847a83bb) (w 0x8c23f8c0cb0791 0xb0c19247f389c6 0x1fde27182348feb 0x323fcc3a70fe1)))) (q (q (q (w 0x13a423d426b84d6 0xc923fdc4510916 0xbac1eb47fd80be 0x93e0f1824e8fff) (w 0x86c12a81df04a5 0x2006275825483bf 0x8d2401c3030661 0xa1412647b18f62)) (q (w 0x201e2778500900b 0x24a3c2c1df0f09 0x1d32404c04d00a2 0x114423a480b8476) (w 0x203e01983c8901b 0x5e20f0c05103c1 0x4ac0ba41798256 0x12f625384bc82eb))) (q (q (w 0xc32187c2bd061d 0xaf4185430d857a 0xece15f83b28617 0x5ca170c2bb05c1) (w 0x4ac0bd41738256 0x5de095817682f7 0x1d1a0a4c1290291 0xfa43fc4747894e)) (q (w 0x77609481dc8ff3 0x5820aec12302b9 0x48c0af41618246 0x866092821882bf) (w 0xb2a166c2b30599 0xad417a42cb8566 0xbe615a82f885eb 0x12d217bc2b505ed))))) (q (q (q (q (w 0x128425944b58942 0x113e251844e8967 0x4ea09cc1210271 0x13ac3c6413b8242) (w 0x1f7626b87dc8f1b 0x1f6a39cc2bd0e71 0x83c14c47db8476 0x1be609086f88533)) (q (w 0x32290c5210019 0x147c00645178a2e 0x147e2ae81ae801b 0x6ba2aec55f035d) (w 0x15c410c41af8ac6 0x8662b982188abf 0xd022b1c58d0681 0x164c1a045718b1e))) (q (q (w 0x16362ca83408ae7 0x113a1a0c5970681 0x16ac227458f8b4e 0x16562d2844e8b27) (w 0x113a2cbc5a9089d 0x170c27b444f8b46 0x16962e384f68b47 0x13da2d3c5bf09ed)) (q (w 0x16ec27b45a98b8a 0x15462de855089ef 0x147a2c1c5bd0b05 0x16f42b1451f8b7a) (w 0x113e2de844e8ac7 0x152227bc5bd09ed 0x170428b45498b82 0x15762e0855c8a2f)))) (q (q (q (w 0x16522b8c5c10ae1 0x17042d345958b82 0x152e2dc854a8b4f 0x15f22aac5b90aa9) (w 0x16e42c3457d8b72 0x157e2dc855e8b0f 0x16c22c7c5b90b1d 0x16cc00645ab8b66)) (q (w 0x6be2d981ae801b 0x14aa2b9c5b30ae5 0x1684297452b8b42 0x15fe2d0857e8a5f) (w 0x16722c4c5a10b11 0x1684290459d8b42 0x16362d0858c8a43 0x153a2bbc5790aed))) (q (q (w 0x15e42ad454f8af2 0x14b62bc852c8ab7 0x822b7c5790add 0xd2401045798d3e) (w 0xafe15f80208693 0x8215dc2bb0041 0x1a7401045a18bee 0xac615880208b63)) (q (w 0x8215ec2bd0041 0xd1401042c18582 0xd3e1a78020868b 0x822d9c6290041) (w 0x1a2c01045b98d0e 0x16f633880208b77 0x822dfc6a70041 0x196c01045c18d1e))))))) (q (q (q (q (q (q (w 0x171634b80208b87 0x822e3c6930041 0x7c1a940218c86 0x17de2fd8352803f) (w 0xd4a00ac01506a5 0x185c2fb401b8036 0x15e630b857886a7 0x16c22d0c11f0b41)) (q (w 0x17e415845b18c2a 0xb0609782c08563 0x165a2c9c1270b25 0x49c2274597824e) (w 0x16560938594889f 0x16ca2c7c1270b1d 0x17fc2dc45b38bce 0x16ee30185ba8b73))) (q (q (w 0x16fa2dec5f30b79 0x181c2e045bf8c3e 0x170e2f785c28b83 0x171a2e2c60f0b89) (w 0x17ac01045c78c16 0x17be3c6824c8043 0x1dda2fbc4ed0fb5 0x8a409a82130422)) (q (w 0x7c35145f9845a 0x17ee37380150036 0x17fe0b484eb08f5 0x180e0a0821f0469) (w 0x193230ac0bb0779 0x11da314c64505d6 0xb0c1e5464382d2 0x13b440482528cb7)))) (q (q (q (w 0x1a1e13882ae8ce3 0x1a2e1d0839f0ee9 0x1dda347c7450451 0x1d02349c15102ae) (w 0x13741f04697884e 0x48c09081868d3b 0x1a9e10b82468d3f 0xee23bac0af0779)) (q (w 0x109c2234777881e 0x2523edc40f0f1b 0x10443c64095810e 0x20261b2807e8f1b) (w 0xb3a408c15508dd 0x10dc2fd42cf883e 0x7c2de48138872 0x92240ac0150036))) (q (q (w 0x6c2df481782a6 0xf1a40cc6eb002a 0xf9c1e3481b815e 0x207e10a84d0903b) (w 0x1432410c43907b9 0xee2411c1d303aa 0x1442412c2b70566 0x1432413c1d303aa)) (q (w 0x208a414c4a50942 0x1e660e981d10f32 0x7f42b4c51f0ad1 0xe3c2b185989057) (w 0x13a417f83da8b33 0x1f9e14e87e6905b 0x92a417c4cd08dd 0x11ba418c1d303a2))))) (q (q (q (q (w 0xa5a419c0470092 0xe142c8429784c2 0x20761d3881c906b 0x20de25284a10a15) (w 0x20e614484f30a1d 0x11d241dc3990985 0xdb4285483d85fe 0xaea41fc42d0892)) (q (w 0xe341924841807a 0x211601681889087 0x2102423c3570771 0x19fc40a48418252) (w 0x2126156866e902b 0x40a425c4f30a19 0x12b43d3484d81ce 0x21460a58256909f))) (q (q (w 0x12ca429c01f0579 0x7cc2b245b78b6e 0xa3c156485583da 0x12e40b7847690af) (w 0x5400d85c090b3 0xf7a42dc6cd003e 0xc041f0485d89da 0x20e4391485f89da)) (q (w 0x218e27d850090c3 0x91a432c81307b9 0xe9c416476d8eda 0xb8c1ee482d87ce) (w 0x124417f833090cf 0xe4c1cb85fa90d3 0x21b6161832090d7 0x1632437c01b1081)))) (q (q (q (w 0x1642438c42d084e 0x1dda439c42d084e 0x7c40c4777873e 0x12b428848198dd6) (w 0x10dc21c881490eb 0x4b4094823090ef 0x21e617183e48463 0x21ee1f284e108f5)) (q (w 0x214e17d830110a5 0xf72169c2d30665 0xa343b6487d85fe 0x11d40f181728edb) (w 0xcc195487f88f6 0x1d343ee48818662 0x5540c3474d8476 0x220e1d782be8fbb))) (q (q (w 0x24a3f5c29d0fd5 0xdbc22448858106 0x1a22443c385063a 0x15540af4889904a) (w 0x222e02582f48aab 0x9222b4c56903f5 0xda4235488d82b6 0xc74342488f86da)) (q (w 0x1122448c2b50566 0x45c3c44893871a 0x225e03f8098912b 0x1cda44cc04f0619) (w 0x1b40714737809a 0x226e3a183e081c7 0xc3244ec06b057d 0xf8444fc3df06fa)))))) (q (q (q (q (q (w 0x1943e248a1875e 0x229621187169147 0x229e31584830c65 0xbda454c7f708b1) (w 0x1f5c37748ab86e2 0xa14126814b0faf 0x22be0a28456915b 0x115a458c4df0a01)) (q (w 0x114422a48b388a2 0x93e0f3824e916b 0xf3245bc3a707c1 0x52c12648b985aa) (w 0x22f62a585909177 0xeea45fc3a70789 0x139a1f8c3f107ee 0xa3435243f788a2))) (q (q (w 0x230e05282b09183 0xae415b820f09a1 0x231e08b8446918b 0x230a464c42b1129) (w 0x2ec39f48c38192 0x1a2420b88889197 0x9c446082aa9113 0x102408b88cd8a02)) (q (w 0x19bc32c86910802 0xbf617e84748803 0x8cc10e821f01d9 0xaac138827b0c82) (w 0x50411c421d9186 0xadc15a87648813 0x230410e88889187 0x1964200866f022e)))) (q (q (q (w 0x100612e881e843b 0x209240fc2b9056e 0x8743484825882e 0x2226274883c843b) (w 0x230615b82b507ad 0x233e00f80150561 0x2ec468c27b0451 0xc8246ac20f11a7)) (q (w 0x13a41f048d780b2 0x236e05780d891b3 0x237615982b70c29 0x20421fcc4e907f1) (w 0x134246fc2b9056a 0x238615c82b709de 0xf82471c54b0271 0x1d42472c3df06fa))) (q (q (w 0x1cc06c48e7823a 0x230c35248e9823a 0x23ae14682aa9187 0x23b61e383630791) (w 0x7ea477c4b90985 0x121c46f48f18ad6 0x23ce0fc82ac91bf 0xf4a47ac30707b9)) (q (w 0x115247bc2b7056a 0x5543b748f985aa 0x139427f823291f7 0xfb406587f1079a) (w 0x23f610788d08fe3 0xf1c20688a5088d 0xb3a452c3e7074e 0x1ea47fc3a707ce))))) (q (q (q (q (w 0x1a1422580ff071a 0x32c38288a5081a 0x14bc13d8641017e 0x6fc0d785650a6a) (w 0xab41558799103e 0x2c00286990bea 0xe9c14680e5066e 0x1a34412868907d2)) (q (w 0x36a03dc6a5022e 0x2fe15982b70eea 0x874461807b0cdd 0xc04399407b8cb2) (w 0x1ee03d869081ff 0x189a0d7c0cb1171 0x126434a868511be 0x2b210ec48b092e))) (q (q (w 0xcde060821f075e 0x14be34d801b119d 0xc8229ac3ab0e9d 0xaa2382c2b3056a) (w 0xb541954775851a 0x83c1468246903f 0x22e61d683de914b 0xfe2467c40d0895)) (q (w 0x17d42b448df875e 0xb5445a45698d32 0x240605787a88d33 0xbec1c98497103d) (w 0x1c7c10e879c903f 0x1fe41e48641015e 0x1e761d383e90cb2 0xf7421188c70cdd)))) (q (q (q (w 0x87432c49038d22 0x190408b8770843b 0x130c19b81eb0cde 0xc1c1bf83770562) (w 0x1e7416f821d1206 0xfa4206869100f6 0x1ee20f841d0a5e 0xaaa10ec8c30d21)) (q (w 0x874346479d822e 0xac203dc07b1207 0x1a22482c06900de 0xadc206807b0772) (w 0xfb40d7407b8566 0x241e0b98476835f 0x15a2484c2830a01 0x20943484569837a))) (q (q (w 0x32c1f4872a904b 0x209641286889217 0x874346807b1216 0x7440bf8568843b) (w 0xa343c781190552 0x9c43378227119a 0x2384352850109e6 0x874320820f118a)) (q (w 0x1ee03d86590d22 0xf7a10ec2d5117d 0x3822b4c3ad086e 0x13b41ef8251020e) (w 0xa1412b465980f6 0x88c1d78658917f 0x1ec19783010562 0xebc1fc85f68cb3)))))))) (q (q (q (q (q (q (q (w 0x1dc03582b10446 0x1a222fbc07b0cb2 0x37c05780c90f5a 0xacc2fb80710d22) (w 0x51c30a86408bef 0xc1c22c86890562 0xf7427083a7075e 0x13b415982b707be)) (q (w 0x138422a42b180f6 0xac41be83e1060f 0x1e22158c07b09da 0x1a2205fc0bf0222) (w 0xff434880bf078a 0x14bc1d683df0846 0x2fe03d84ed0562 0xac61d3841f0789))) (q (q (w 0xacc15b87590779 0x2fe05f82b10d12 0x94a158c0c10c05 0x5a448286598446) (w 0x120c24486950c4e 0x2fc02c870500f6 0x13b435085f70d0a 0x230c34640bf80f6)) (q (w 0x14d205fc691017e 0x1ac07045358186 0x1d6624b80be8bef 0x17c070811d0ba5) (w 0x1264313870500b2 0x1d6434280bf0902 0x174e24588b4817f 0x93408882851091)))) (q (q (q (w 0x95a3acc07b01b2 0x14ac2ac484989da 0x614045815d00c2 0x1ec11d8009000a) (w 0x2bc0a581d70eb2 0xef4237846b1122 0xadc15a870500b2 0x120c18882b90566)) (q (w 0x11ac0eb84b4800b 0x34c29d85ab08de 0xadc19e82b507ae 0x8ec15c800b0012) (w 0x1a343b2848300f6 0x1434483e90d22 0x240a002c2b7056a 0x2fc002868507d6))) (q (q (w 0x1635085d30d2a 0x94a004c0770665 0x32c11a400b82d2 0x134027889a80c3) (w 0x13b43e4408b89da 0xcf61f48902817f 0x10dc21c82db0a5d 0x1a3427683a707be)) (q (w 0xadc15a86a50eca 0xcf4348800500f6 0xee42068500800b 0x160028824867b) (w 0x1df2295c07701c1 0x122c23a452f8282 0x5400f85ba8b57 0x220a342c6c10036))))) (q (q (q (q (w 0x13a41ee83df0612 0x1a56178877e8d1b 0x11dc23c84e90615 0x1d6627587868e0b) (w 0x1e1e14882930e45 0x7243e4c03d0291 0x224622b882588aa 0x11ac23781d702b9)) (q (w 0x17fe22885fe9137 0x146245ac29d1211 0x8b410782130062 0x17fa28cc3b70452) (w 0x205c09c48c3891e 0x1584290854b01a2 0x12c1eb48c58aca 0xbda466c0d10492))) (q (q (w 0x10ac3a448e186d2 0xbac2374749851a 0x241608e80d89207 0x2426242852f0bc9) (w 0x240a486c2c308b9 0x1eb2481c1270246 0x18142768785015e 0x18342378903062a)) (q (w 0x47c24b848b0bfa 0x48c0c481270c26 0x12642f284810242 0xf2c26b87848f5b) (w 0x18142158447081a 0x17c408b84530ff2 0x1eb430080cb00c2 0x187410d8613023e)))) (q (q (q (w 0x1a42ab47ad8c12 0x30406385a102ce 0x16822abc52f0f5a 0x1722487c0c1018e) (w 0x7ac0fc84ad0fce 0x48c2f8869f08da 0x24242ab85e5024e 0x1f9e30c84eb0c1a)) (q (w 0x17f42e4c83b0b91 0x17c434f890303f2 0x17943d681e303b6 0x242427686050aae) (w 0x1f9c30c84eb0c1a 0x5bc3ec47e783be 0x86c127c4eb049e 0xb8c02b47d98f5a))) (q (q (w 0x7940c4846f00b2 0x30406385a1049a 0x1f9c09381210246 0x18643ec860d090a) (w 0x243a02bc5570bca 0x15e3f3805702da 0x17f40f2c2ff0ff5 0x161c2d745a18912)) (q (w 0xebc3c8801e8b0f 0x115c22a884105a2 0xbfc0b88475096e 0x114427586130b42) (w 0x12242fe84850c1a 0x13ec1ce833c8b43 0xb0c16a81b90c02 0xa0c22b8455028a)))))) (q (q (q (q (q (w 0x184c08f85a10c0a 0x11443d680570436 0x12242fe84850c1a 0x15e30c85570bca) (w 0xe7c18a83570b31 0x45c1dd83bf0896 0x17c40fc8609082e 0x1834237846d06e2)) (q (w 0x243c06581710c02 0x18442fa8127015e 0x48409181890d3e 0x94c2ab85e500ae) (w 0x9c4119411f8436 0x36408885f10556 0x86c12a8285023e 0x484091818900b2))) (q (q (w 0x47e2ab85e500ae 0x12b42f881f90b91 0x1834481846d0bfa 0x47c27684eb0c0a) (w 0x1a7c0f587ad024e 0x155c2f280570246 0x47e38983d480af 0x48e09281230ead)) (q (w 0x49e1d383e70e9d 0x20f22abc2710a01 0x48c2f845a188a2 0x15e02b85ed0c3a) (w 0x110a091c48508d9 0xfb43a745c98626 0x11dc1bf830a8bcb 0x17d613d82268bdb)))) (q (q (q (w 0x37406c807707dd 0x180613887608bfb 0x15c2f481210be9 0x3a40564057824a) (w 0x1f3a090c3ab01d3 0x15c2f8412583fe 0xda4263876480af 0xe0c22441ff907e)) (q (w 0x17c622887108bd3 0xfe2302c03d05c1 0x164192460987d6 0x165e15c85968c1b) (w 0x164a2c7c2b90b1d 0xae422745938572 0xae615c8594889f 0x14d210ec3e70439))) (q (q (w 0xfac46f453587da 0x184627587ea8b2b 0x207a309c4ed116d 0x123c2f8461987ce) (w 0x187627683e48be3 0x11e623c84d508f9 0x11f620784150681 0x229a34fc01f10dd)) (q (w 0x164c26847118fde 0x144e02b85128e27 0x11b23b0c3630c09 0x1e460ea81d30f56) (w 0xf4c18e839b0cb5 0x1eae26583ba8cb7 0x1eb600b800f0199 0x1ba42b8859f0865))))) (q (q (q (q (w 0x85c12446a58d4a 0x6f409d47d9819e 0x38e06380e28fcf 0x3523f5c0c101b9) (w 0x207e1238245008e 0xf7241dc05507b9 0x10bc285483d809e 0x1bf4286486f89e2)) (q (w 0x229e2c582f68dfb 0x111a46fc4e10795 0x15d2481c44906b2 0x15c2fc457580ae) (w 0x1a4e02b86928bf3 0x3228ac0570a29 0x15c28b400d80ae 0x1a2e02b868a8a2f))) (q (q (w 0x146a135c05704d5 0x15c290451b80ae 0x159602b85648a43 0x15822b3c0570acd) (w 0x15c28f456180ae 0x157602b855c8a3f 0x1c8a430c05710c1 0x15c42a472380ae)) (q (w 0x20ae02b882a90ab 0x14623c3c0570f0d 0x15c462451980ae 0x23161f486ce80af) (w 0x1682484c57d0595 0xbbc23745a1891a 0x12cc28d85ae921f 0x1bbc3b2837105da)))) (q (q (q (w 0x24460fb87228b5f 0x112448189138b32 0x245e37d8252922b 0x11440b4848f08ed) (w 0x246e25e84c29233 0x14a248ec1c70985 0x14842a645298a2a 0x10ac288491f8272)) (q (w 0x5400d85c69243 0xd02491c6d7003e 0xa1c42a492584d6 0x11b2493c2ab055e) (w 0x24a60aa8249099a 0x89c114802d123d 0x1c6e28b871a923f 0x13a40b5830908f5))) (q (q (w 0x1d461f587509257 0x24b621484250b21 0x2492497c1d50965 0x13ac0054931858a) (w 0x11fe0b4847e8017 0xd1c22a860508ad 0x13ac48c46058952 0x23e2499c6691233)) (q (w 0xc2a49ac4a9091a 0x13ac3214937809e 0x364057871e8c87 0x60602c87730302) (w 0x11d249cc48b08ed 0x12a4253847700aa 0x24d649a86b29277 0x9122c7c58f0b21))))))) (q (q (q (q (q (q (w 0x5540c5493d82aa 0x24f6107893c927f 0x1acc4a0c4a911f1 0x251608a844a9287) (w 0x1e4a4a3c24d0cd1 0x30c2bc4949873a 0x253624d89409297 0x12ac1d384ed09cd)) (q (w 0x254610d894f8952 0x254e3c580310459 0x24324aac94d0d81 0x9ac45349578262) (w 0x115c3e48454914f 0x256e25481b312b3 0x1b024aec14b0ed5 0x33c1ea495f816a))) (q (q (w 0x304063857892c3 0x5c029810e92c7 0x5c028810e80a7 0x3b606080ec80a3) (w 0x37a087c4210a01 0x1df432849658186 0x9ac1de80b5015e 0x1ddc1c283410d16)) (q (w 0x1b04486831d0712 0x16c02e813107d2 0x1acc244818b030e 0xb8c34d849f05fe) (w 0x1dfc1f686c0921b 0xb8c1a686cd0616 0x7ac375890d0eff 0x52c37386d70c6e)))) (q (q (q (w 0x11dc0da893b02e6 0x1dfa486c4a70952 0x1bac14f843b00a6 0x6dc48684eb09d2) (w 0x1b5c0da8351069a 0x5cc21d80508eff 0x11e427584e9053e 0xd340db84a708ea)) (q (w 0x24360da84a906a2 0x6dc14f835100a5 0x29415e4967836a 0x42c47380a58076) (w 0xe6408e80750666 0x10ec0a589670e0a 0x185c25383cf0ede 0x1b5c2548351069a))) (q (q (w 0x1dfc33f81b30416 0xa7c33486eb121a 0x241a30bc1b5036e 0x185c36684e90612) (w 0x243425481b5094e 0x62c02c87c48c2f 0x7ac17f86b30912 0x6cc10586e70c6e)) (q (w 0x52c486877f036a 0x12a430b84eb08ee 0x1f1c105476f894e 0x1dbc18581b50366) (w 0xd3430b84eb1276 0xc2e245890d0efe 0x190a30bc4a90f01 0x912321c4a9094e))))) (q (q (q (q (w 0x185c185476f8f66 0x7ac13d82a88eff 0xa3437547818cfe 0x1dfc3c086508f8b) (w 0xc2c247867f0f8a 0x1d0e3a183de8eff 0xc2c253877f1265 0x129c275847e8617)) (q (w 0x3244a5447f8952 0x82408985de8eff 0x19fc0f5828d055a 0x241e10485de8f03) (w 0x19fc0f581130559 0x1e043348805120e 0xf4412547818dd6 0x24362418942920f))) (q (q (w 0xcc2499c6f30ddd 0xa144a3493b80ea 0x55441787569287 0x252e135858a928f) (w 0x1b5c4a088c90d81 0x21224a0c6cd0cfe 0xab414287710f4a 0x1e9633f81eb022e)) (q (w 0x19a24b3c21b12b5 0x18dc24289470f4a 0x19fc373830b0dbe 0x1e964a087810dae) (w 0x1e9417183eb1275 0x6cc10583991282 0x94a3d2c781036a 0x24ee3c084ed12ce)))) (q (q (q (w 0x85c38ec5170e39 0x92c3ab805b00ba 0x19a40aa828d127e 0x1acc34d83cf1276) (w 0x1b7c31b84850f4a 0x19fc37387810616 0x4d40c6493b83d6 0x251c4a186f29283)) (q (w 0x1b3421582eb0dde 0x1b5c3d286b31276 0x1b7c33f86e7090a 0x1e063c086370616) (w 0x18a3d2c2eb0fad 0x3443f645298a52 0x1e0437542f385e6 0x1f5e0f582ac8f03))) (q (q (w 0x1fb60aa882f0489 0x1dba417c8050de5 0x226406d493b8846 0x13043c0489987c2) (w 0x251c483876e8f03 0x5da483c155051a 0x184a0c9c04d0326 0x250e0bb817500aa)) (q (w 0x1e042548195031d 0x4c43d18650831f 0xaa40c3827104f6 0x63c284863702ea) (w 0x11bc23884cb07a6 0x52c0f581b505d6 0x120c33f86eb0f02 0x5d618586df0d66)))))) (q (q (q (q (q (w 0x1b340c783e91285 0x1e0418581b502ea 0x250e16a832c82eb 0x6cc10583990326) (w 0x6d40ba817700aa 0x5d41f6830b0f02 0x1541864175831e 0x12140c786368327)) (q (w 0x4c4170845a8417 0x18dc0bb8187001e 0x12a41a381b5032a 0x120c3c0814b03d6) (w 0x5d418586df0d66 0x18da007c1750c0a 0x7ac25486170ed6 0x256a0bac7810296))) (q (q (w 0x3c24b8175031e 0x1b9c18586df0416 0x5d648586c0801f 0x1f920c7c2710551) (w 0x4c422d41958586 0xc2e30b86368417 0x142a302c2150489 0x142a3b5c42d095e)) (q (w 0x130a1b6c36d06d6 0x253c3664781892e 0x1b043778669041a 0x1f6c1f9871909a2) (w 0x212a3f2c44707ea 0x13a42d0494f8512 0x1b7c171847e8b43 0x259e0b4824c88ff)))) (q (q (q (w 0x112a4b4c42b0dd5 0x12ac087496b882a 0x154a087c351068e 0xa1415544ab8aba) (w 0x12ae255815e92db 0x25be14782890ac9 0x7844b188e902ed 0x93408684eb00a2)) (q (w 0xd340db81b504aa 0x1d9c497405186a2 0x344013851a82ef 0x92c3ec81870316) (w 0x16b4259892f03ae 0x1a6c24f85910ae2 0x364034808883c3 0x3b41a681b511d2))) (q (q (w 0xa7c1a881090216 0xf32044c1b5036e 0xdc41a040338066 0x5762ad815c81db) (w 0xc2a1e6c14b08e1 0xc2e24086e70912 0x177a3b3c1bd044d 0xe0c1cc84490232)) (q (w 0x1e063c089718dae 0x1b5c215800f094e 0x1b7c27585aa92e7 0x1bcc3b286ef05c6) (w 0x129c02882850b57 0xd441a6843b0952 0x1b5c375842b079e 0x11241c685de92eb))))) (q (q (q (q (w 0x1acc4ba8111023a 0x1b5c375842b12e6 0x78408b890292eb 0x144434b876506e2) (w 0x19a4483828d0de6 0x1b5c375842b12ea 0x130a4bac67f0c6e 0x1e04359497792e2)) (q (w 0x14414286f30dde 0x2c36f800f094e 0x10ec21589750436 0x1bac1e78351069a) (w 0x127435940518dae 0x177c1c1838d0986 0x144088811d0892 0x1bac215800f094e))) (q (q (w 0x177a028c9750dae 0xdc448182ad1222 0x75c3b28111023a 0x1bcc28886970112) (w 0x144334828d0ede 0x10ec34d849f1072 0x10ac1e78351069a 0x19fc4ba86d70dd6)) (q (w 0x22608b86d680a3 0x13c41d186ef0ae9 0x9ec15781f30e46 0x2242248903070a) (w 0x20e434d849f051e 0x25cc35986d70856 0x1bac02886510c6e 0x12a425385aa8f03)))) (q (q (q (w 0x1acc3c086d70856 0x1dc22d5c6eb12e6 0x4742ef878183f2 0xb1c19249118222) (w 0x1acc0f085af0712 0x6043b2897306e2 0x53437985110d2e 0x1db43c7828d019e)) (q (w 0x24442d58669120e 0x1bac215869b0c6e 0x60602886510dae 0x25da0f0c4c508d9) (w 0xb1e00784a7093a 0x259c0a587a50dbd 0x1bbc23f45ab849a 0x16ac14286f30eca))) (q (q (w 0x1b5c21582c70d66 0x9e409b8226858f 0x57c2a9855d0a2e 0x14443b281d708d2) (w 0xa3406780d10de6 0x127c107876d0f1e 0x1b5c21588390d36 0x4dc1638668826f)) (q (w 0x1944375818102fa 0x1582028c67f00a2 0x56c179418191c6 0x11fe04482aa858f) (w 0x1b342768255050a 0x83442845ab80a2 0x22622d7c227030e 0x2d427286c107d2))))))))) (q (q (q (q (q (q (q (q (w 0xd340a586931092 0x1b7c276869b093e 0xfa44af4851815e 0x16402d80db0a36) (w 0xd02471c0af0d36 0x112448183850822 0x238c0c582a3088e 0x144366869b10a2)) (q (w 0x15842b38911050a 0x16ac32886d71072 0x2146359849f051e 0x17e42668157121d) (w 0x1b7c35988510452 0x4cc4ad848b092e 0x194434d849f026a 0x1bac14786370b56))) (q (q (w 0x1f941c748518cfe 0x159c2ce85750682 0x215441f84491206 0x133415181f903e6) (w 0x214411385af0992 0x127c3758839051e 0x14436684ed0d36 0x16ac32886d7050a)) (q (w 0x68224fc6370cfe 0x4c403785af8932 0x88c0b382270af2 0x127c128824d041a) (w 0x14436684ed001e 0x19fc14285ab0ca2 0x11fa24fc67f08fe 0x19fc24f86690f8a)))) (q (q (q (w 0x127e0bf822688ff 0x14ea2bcc2a90ee6 0x24e22d5c81f001a 0x52c0aa86df09d2) (w 0x14436684a9094e 0x1b0404487888fcb 0x238e36b895110a3 0x214636b80cb10a1)) (q (w 0x177a487c7890dad 0x1b5c08881190ea2 0x243c20681748ea3 0x214436b8751088e) (w 0x1f9431b41758ca2 0x14436688e30cd2 0x16c02e871c8ea3 0x85c48782a50316))) (q (q (w 0x1a6c3a8824b048a 0x19a43e2863708fe 0x144366865111c6 0x1a6e20688c6854b) (w 0x1acc15286c11216 0x1b5c02886cd02ea 0x214420441758ca2 0x19440ba847f04e2)) (q (w 0x5d413d847e82eb 0x125c3af41758cfe 0x20ec06b8670854b 0x6cc063896300fe) (w 0x144366800f068e 0x8cc10d81750846 0xab413881f90bbe 0x94c14280890556))))) (q (q (q (q (w 0x1b34276821b04aa 0x43a03fc63700a2 0x9c43ce4089876a 0x2243e286d701af) (w 0x19fc328807f0cd2 0x22608c88f280ff 0x43e46984cf0f29 0x1fe36b867f00fe)) (q (w 0x14c3bf874f0619 0xd340db81b5053e 0x108c05f83a706a2 0x5d402886cd07d2) (w 0xfa41ee83df09d2 0x1b3403f86c1074e 0x1fe0ba842300a2 0x112c1c184990985))) (q (q (w 0x45c03f800f094e 0x6ce36b84170cfe 0xd1e1a6894d0619 0x13a41a3829f00a5) (w 0xfa405f83dd07be 0x1fc0d986c1074e 0x1b341a881b7036a 0x1460ba842300a2)) (q (w 0x2224366896912e1 0x122436f86b30986 0x12a42538637090a 0x1b9c0288481001e) (w 0x43c328400f8dae 0x1b5c02884810c2e 0x2f428d400f801e 0x3e007867e80a7)))) (q (q (q (w 0x243436f84891269 0x1204373800f0d82 0x3c4aa407f80a2 0x1baa0bac07f0c6e) (w 0x1acc1858651026e 0x18dc321866902ea 0x1b0448686df00fe 0x1b340288481001e)) (q (w 0x259209bc67f0dce 0x115422b88410322 0x24ac1f488890e0a 0x1b7c03f8637026e) (w 0x120400786c1121a 0xd3425486e700a2 0x12c0c5400f894e 0x25ba028c2f7008a))) (q (q (w 0xaa203fc2af04fa 0x238209bc2ad01e6 0x34413541759296 0x6ce1fa84d08323) (w 0x25bc218892f1095 0x16420dbc561036b 0x240c2238369081e 0xa7e1ce844907a6)) (q (w 0x58212fc25f0431 0xc2e0c4818d03a2 0x8621a3c04b0311 0x142a1a6c13b034a) (w 0x5821a8c50109de 0x1f9c09d818b0346 0x1194268447f8616 0x129e1ab844a88cb)))))) (q (q (q (q (q (w 0x12a627984690a19 0x13422efc28d0a19 0x153423f46178b52 0x18de28b85210aa6) (w 0x54c1a082c5114d 0x241c37e824b0942 0xdbc460842f051a 0x622321c39d07ae)) (q (w 0x15340aa893f0fce 0x62a328c521114e 0x144a334c1890fce 0xab233fc029062a) (w 0x20e442a807f80fe 0x1b0613d822c8d67 0x1c8a366c4690a21 0x148410c46d785e2))) (q (q (w 0x1b9e1ab85128dbf 0x143c28883f501d9 0x1342076c52112de 0xfd443782f708c6) (w 0x44c031433f867e 0x1e2c17886b308fe 0x160c2a7852d067e 0x15ec2c0857f0aa2)) (q (w 0x1428982cb0142 0x18e1e9804906b6 0x156c13580cf08fd 0xc5417583410a9e) (w 0x156c23f452d85ca 0x134422785930a8e 0x18c050831505d6 0x12400287190e36)))) (q (q (q (w 0x33c031444f87a6 0x1241ad80050a26 0x113c1fa852d07a6 0xf4c024835b000a) (w 0x18e1ce86f10cf2 0xa1427586cd0cf5 0x52c10d824d04a6 0x113e43a847887eb)) (q (w 0x90c0aa867b091a 0x18fc33983f50cae 0x52c1ce83d305c6 0x58419f86d687eb) (w 0x15742a985610abe 0x241c455851082c3 0x21542c48161051a 0x7441fa883903e6))) (q (q (w 0xa4018818d0312 0x1403180030592 0xe741e9804906b6 0x14e406940638de2) (w 0xcfe29180d282c3 0x61a031c0630db5 0x1dec28943f58276 0x148e33f82eb02aa)) (q (w 0x14b616482e51249 0xe741dd80630779 0x9ac07640638daa 0x154612e84d081db) (w 0x1e2c29f800301a5 0x103c1ad800508fa 0x11442468454881f 0xeec20b80628abf))))) (q (q (q (q (w 0x5c423d4063873a 0x104c20d89248b03 0x94422441b8172 0x1ace05c871a8b07) (w 0x1b36012802d0319 0xa3428883710835 0xf4c024809d000a 0x1b5e41b86f1073a)) (q (w 0x1b3419fc33f10a9 0x1b5c38d8049013a 0x1433c88371072 0xf4c0248063013a) (w 0x1aca36bc6f1073a 0xf4c024809d000a 0x1342359c6f1073a 0x249a375c4a50946))) (q (q (w 0x148407d80f50dd2 0xbc42c947058172 0x16a437584d10836 0xe741538287047e) (w 0x9ac20980fb01ea 0x12404e80b90a42 0x12404e8704854f 0x14378839d07a6)) (q (w 0x18c36b86790d66 0x1c6a382c2250daf 0x1c6600283d30092 0x20e41468855026d) (w 0x148438c8679106e 0x1c141dc802f013a 0xe741e98049000a 0x1c1611280630de2)))) (q (q (q (w 0x1d020f7c1ef0ac1 0xb14334852d0486 0xf4c02485210a9a 0x8b238cc6f1073a) (w 0x1eca38ec13304f2 0x8ac116818d0542 0xd6c07680290062 0x192a076c3bd0e3a)) (q (w 0x13c41a042a18e0a 0x1c16288850f06e2 0x1243a0c0050e35 0x3b410988d28ea3) (w 0xf4c02480050cf2 0xe741dd88370de2 0x3b405d82a081db 0xbc31b40ed8542))) (q (q (w 0xf4c18a87188543 0x2f438d4637873a 0x24429447198092 0x1be23bdc18d0123) (w 0x1b9a37cc20f0266 0x105c1dc84430c6e 0xf4c0248837000a 0x1acc378809d073a)) (q (w 0x14441b881768c6f 0x1ddc1218155082a 0xb436681890772 0x1acc31b8025005e) (w 0xf4c378800500c6 0x5de0768837073a 0x13ce27982590a1d 0x3b41ce879502ed))))))) (q (q (q (q (q (q (w 0x1409a871a81db 0x63231bc04902ef 0x8443a88029067e 0x1a0c02486370456) (w 0x1bc41ce83d3077a 0xb94175858e867f 0x163c2c686168b1f 0x165c268461785ca)) (q (w 0x15ec2bf82f109ee 0x9dc30b82cb0f16 0xc10982290826 0xef41ad8005067e) (w 0x1b541ce83d30776 0x7ba19fc0ed00c6 0x125c22e41ef83ea 0xbac18a82a083eb))) (q (q (w 0x13de04e87188543 0x2340fe4637800a 0x246048818a811b 0xaaa31bc63707a5) (w 0x2743a046e784ea 0xcfe359833e8e33 0x6ca048c0050121 0xef41ad852d0b2e)) (q (w 0xe7410786eb0776 0xd6c28941b385d6 0x1c7a3a8c3bb077a 0x1d423bfc0bd026a) (w 0x1dfc290839d0366 0x143bd47c58176 0x33c00287c48ef7 0x1bac20d47c581a2)))) (q (q (q (w 0x61c18a82410772 0x44c08147e5831a 0xce432880e70a52 0xa9c1dc8513066a) (w 0x33c28d8541073a 0x36219cc00501a2 0x144c1ab80910222 0x106c0aa80590772)) (q (w 0xf4c45386510102 0x146c29980af073a 0x1437880d1019e 0x98613084d08fcf) (w 0x98c081483b848a 0x90415484d10236 0xc4c334808f0486 0x20420d83b9062a))) (q (q (w 0x70c0e281a3034e 0x150429987e50276 0x14842a6851b0a8a 0x13d42964081800a) (w 0x90437584d110aa 0xee418a82c50cd2 0x165c040854d0dae 0xb94002852105d6)) (q (w 0x3441e987c500c6 0xe7419f86f1019e 0x70408d8102811f 0x13d42b081ef037e) (w 0x53412084d104c6 0xc54162852d0cd2 0x23c36a841b0772 0xb9417585970102))))) (q (q (q (q (w 0xe741e987c500c6 0x153428d85450a82 0x34400280cf0a42 0xce2040c33f0de2) (w 0x1bac2b0835d0386 0xa2c1438513030e 0x4dc1dc8243047e 0x33c28d839d054e)) (q (w 0xfd2047c00501a2 0x229c3f381550346 0x144c19a833b06ba 0x14842a6839d07a6) (w 0x1bc40688005019e 0x13440d285a48237 0x1dec2cb82410276 0xda41b982f10122))) (q (q (w 0x104c07a867d0836 0x23c08d83b901f2 0x1534135839d07a6 0x34400280cf0a42) (w 0xcd4289408f8de2 0x14a436b86510772 0x344067800503f2 0x1f140318081011e)) (q (w 0xcfc378839d07a6 0x18c05c867901da 0xcfc37883d30f8a 0x15441144081873a) (w 0x163c29682130c2e 0x19fc4a0408f873a 0x7d433940918a26 0x3e63df808081db)))) (q (q (q (w 0x1c6208dc4170101 0x14a20d1c049005e 0xd5c3288445022a 0x17240028513066a) (w 0xf4c01780490346 0xe74378809d0772 0x46c07c80630102 0x206108885480c7)) (q (w 0x8aa047c2ed011d 0x409a80910102 0x23e047878b0006 0x140411584db0415) (w 0x146406982710426 0x246161840d000a 0x402083230595 0x2461ad83d10122))) (q (q (w 0x15f4048808f07ad 0x10f4496858d0a72 0xd6c37486db0852 0xe741dd83bd07e2) (w 0xbb4296408f800a 0x2ec0474091858a 0x1141a3408f80c6 0x11c020818881f3)) (q (w 0xaa207cc0f907ae 0x25bc13d88d30102 0x1c741ad86d50b1a 0x10c405d83bb077a) (w 0x23c031842b085e 0x19e2047c39d000a 0x23c341811b8856 0x16c191408f80c6)))))) (q (q (q (q (q (w 0x69e2ab82288347 0x82e099827f0459 0x165a051c0cf0145 0x534268837508e2) (w 0x15c2d181b30682 0x14843a8826b0df2 0x9dc07880a3001a 0xfc446686eb0efe)) (q (w 0xef41ad820f0452 0x1c7c099839d0776 0x28e283871280af 0x18c00280bb00ad) (w 0x16c1904057811e 0xc5423f408f85da 0x284078c3d70ffe 0xf5a0d9c2cb04d6))) (q (q (w 0x14dc06984330952 0x156418585710b3e 0x8fe0c480050b1a 0x10fc29882ab0119) (w 0x6a412d823f087a 0x86412f818d034a 0xc01880290056 0x15642b6857b0366)) (q (w 0x16342b183410a9a 0xef41ad83f1000a 0xc2a015c39d0776 0x14ec018802907c6) (w 0x11ac05080d30e36 0xac1b7837507ae 0xe741de84cd000a 0x2362a6834c8057)))) (q (q (q (w 0xb2c1b7836b0345 0x3e4046857f0b1a 0xd6c01580070002 0xe741dd83bd07e2) (w 0xae02b8063000a 0xe741dd84170da9 0x44c03f402b8056 0x25bc425407f83f2)) (q (w 0xf5c0f9885508d2 0x34c185818d0312 0x156400180310052 0x38c45185c68007) (w 0x192c1f785db023a 0x1fc02b83cf076a 0x9ac04d878b0622 0x16342b885370006))) (q (q (w 0x18c2188341073a 0x1bac36d835b000a 0xef403183f10056 0x1532001c39d0776) (w 0xc8c33482cb0afe 0xdac1eb8041008e 0xf5a03fc00106de 0xbb402d8669008e)) (q (w 0x1fc2c6878b0a9a 0xc33c407f8002 0xfc41dd835b00fe 0x15c01586eb077a) (w 0x1ef41ce800500c6 0x15342ac80f08007 0xa841eb402b813a 0xbc002839d0e36))))) (q (q (q (q (w 0xb1403f858d0056 0xae002839d005e 0x23601780050f16 0x1b7c3be813101f1) (w 0x140d686eb013e 0x136c22a40d3815e 0x1e1426a845481c7 0xac30586ad092e)) (q (w 0xb0c057839d01a6 0x10bc331800f005e 0x2cc20d402b8862 0xe7411a813101f2) (w 0x1b54002821b015e 0xe7401583b90cc6 0x18c32586db0862 0x1952015c00300ae))) (q (q (w 0xd5c3c140b38856 0xe74069808d811a 0xbc1db84250852 0x34c333808c81a7) (w 0x2362128429076e 0x234069c4170771 0x10ac34180b3073a 0x15c03180030056)) (q (w 0x1f7c2e986e28007 0xae352836f06ea 0x2152046c0cf0d4d 0xa40c681f3036a) (w 0xd042da826b0062 0x20a4218807f0b1a 0xac1468907011a 0xa40c4402b8586)))) (q (q (q (w 0x2ce3ec826b0062 0xd6c1f8802b0cf1 0x141ce83bb077a 0xbc04888a68057) (w 0x68e022866881e3 0x68c1eb41a982a6 0x152428b80d102a6 0x92c0a9826a8347)) (q (w 0x6b6146808d0c86 0x24bc0db84a50a19 0x148409b81ed03e6 0x16b40d680d10a36) (w 0x141ce802f0346 0x241c146808d0862 0x3ec07a82aa835b 0xa340d683b901f7))) (q (q (w 0xc36d802b073a 0x1932015c06300ae 0x3c0dc41ad8ba6 0x6d600785ee8367) (w 0x7720dbc00f0f09 0x3c14141b9801e 0x56007801483bb 0x7a00dc00f0035)) (q (w 0x3c429401f801e 0x8fe00788b48433 0x20aa007c00f0d3d 0x152c41881ef037a) (w 0x3e40d48051042a 0x16140788091119a 0x3e6017839d0346 0x3b2015c02b0cf1)))))))) (q (q (q (q (q (q (q (w 0x3b612081870262 0x13420d4c2151075 0x6a42d281ef01da 0x146c13586690a52) (w 0x3b600285150a8e 0x45429481fd0319 0x69412e813b0206 0x90426885a504c6)) (q (w 0x150c13580ed029a 0x1428a8547001a 0xd041eb82c506ba 0x10a413580f10b26) (w 0x18c01584250856 0x68c2b583b70586 0x1402b8003005e 0x3e41eb400d873a))) (q (q (w 0x15c1ce800d01a2 0x10942148003000a 0x10ac37480630056 0x1342006c0630056) (w 0x162c15c8577052e 0x98430b40ed8b0a 0x3b417b82c50b1e 0x2341eb86eb029a)) (q (w 0x1c067809f0fb2 0xc002839d001a 0xac212842b0852 0x2514294400d80c6) (w 0x10a41a08357058a 0xedc031802b084a 0x14542a386690166 0x15c00287d905e6)))) (q (q (q (w 0x3b6001802f02aa 0x3c625085230fbd 0x1f6417980ed0676 0xc002800d02aa) (w 0x1ed4015839d01a6 0xd02006c02b073a 0x141358117094e 0xa8c02840ed805e)) (q (w 0x92c1ab82c50896 0x3440a9807f07ae 0xe740d1858501da 0x10a4001800500ae) (w 0xac0068063084a 0x1342028c02f076e 0x185a076c2b90b4e 0x3b42c282f7058a))) (q (q (w 0x27c04683d7050e 0xe740288007019e 0x10ac2148003000a 0x34031802b084a) (w 0xab411e84d0800f 0x14620088550b52 0x1ba41ce800701a5 0x1e031802b0856)) (q (w 0x165c49380510165 0x105423e858d00fe 0x1c1dd83bd087e 0x1402b839d0dd2) (w 0x109421584290006 0x1e015800d00c6 0x19a41ab831b0a25 0x45c2a383b90896))))) (q (q (q (q (w 0x142c18515082e 0x2cc078834080a3 0x1441dd83bd082a 0x1c0aa87d905e6) (w 0xac2148425001a 0x15c031839d0006 0x22ec0c44003800a 0x3600a8020800f)) (q (w 0x1592015c7310cc5 0x7c2e140518516 0x83c4664057802a 0x50424c88a880c7) (w 0x7c00d800c80ff 0x27e09f8456801b 0x4fc22e40b38932 0x1bc0d040ed8932))) (q (q (w 0x7c2d940f185c2 0x20cc44d40f9802a 0x247c0de82a88277 0x119c0af4153844e) (w 0x9cc13c85648347 0x7be24c845c8353 0x7f609681290469 0x2bc03f80030c75)) (q (w 0xe741dd83b90586 0x58c14e824c847b 0x8f43c986548483 0x1e8a11ec417073a) (w 0x5040f7425b8282 0x2bc39f825d8586 0xb8c461862884bf 0x80410281b284c3)))) (q (q (q (w 0xa0e2a3813884c7 0x6ca0d1c1a309a1 0x1b6a14bc29d0536 0x234c341423d847a) (w 0x4442fe42a1841e 0x1c0c0578447054f 0x192a15cc3cf076a 0x6c07c42cb8a5e)) (q (w 0x15e00d805681f3 0x1892176c4950bfd 0x58c0d942f38006 0x141c14981a28617) (w 0x67a0d1c2470492 0x46c11e431584c6 0xc6e20b82b88237 0x65e0b28069032d))) (q (q (w 0x46c179831b0cf1 0x57c2ad85b68237 0xef4012832085e7 0xb24498431b8592) (w 0x8f4464811a8673 0x11a40eb82f28677 0xa34288876f06e2 0xe741e980490006)) (q (w 0x18c2179c23d0de2 0x1e2a19dc0030676 0x14bc331433f8566 0xd1e19d823d0856) (w 0x1cbc3d1813d052d 0x9741de434d83ba 0x641a6425d815e 0xd362e3872f053a)))))) (q (q (q (q (q (w 0xd1e19d825f068d 0x102413882a70555 0xa3419d83cf076a 0x97411e83470236) (w 0x1acc12ec33b073a 0xb2e1658662868f 0xc4c16582a70891 0xf3c1da8347077a)) (q (w 0xcec12e839d07a6 0xcea12fc33b04be 0x58414f42a78596 0x27415385fd0222) (w 0x12415a83cf076a 0x974378839d07a6 0xda420741618676 0xb2c2fe81110892))) (q (q (w 0xed40b08703077a 0xe741e98049079e 0x97c19d825d0de2 0x23241a6866282c3) (w 0xcec0b080c1018e 0x974179823d0236 0x10ac32541618236 0x97e0b0823d04bb)) (q (w 0x18f4310831104c1 0x97c1ce83d302c2 0x1cd423e429f8006 0xbb4326864b0d2a) (w 0x1884320829f0c8a 0x124171863d0006 0x1bc41de809d07a6 0x97c1ce823d0772)))) (q (q (q (w 0xae4325429f82c2 0xa9e0018621076e 0xa9c381840f0c95 0xb8c176864d05e2) (w 0x98418886f10092 0x188431e839d07a6 0x97c14f81610006 0x97c12e82f284bf)) (q (w 0x46e11e811b02c2 0x88418a41619196 0x5a4176800b0652 0xe44191425d893a) (w 0xf5c07e80410226 0xce404880e7038a 0x8b410982110272 0xc1ce827b11a6))) (q (q (w 0x166c1db842b0236 0x153c2b985430ae2 0x10c4217835b0682 0x24616482b3047a) (w 0x19e207ec27b12a5 0x24611e842b0122 0x46c33c82b301f9 0x10bc1db835b0122)) (q (w 0x252411e842b0862 0xf4a048c1610236 0x237437883bd09ee 0x3f6048811b073a) (w 0x124159827b0a31 0x7162ae829482c3 0x19e2109c73905d9 0xf4c0b0839d0f2a))))) (q (q (q (q (w 0x24408d839d0de2 0x18dc37840fd81fa 0x3f41ce83bb0122 0x156c05140918236) (w 0xf4417581a3048e 0xc72051c20f073a 0x9ac19c834106b2 0x28c1eb831b019e)) (q (w 0x1ec1ce80630006 0x10bc08d80910476 0xbda051c23d0862 0x141c2c484d108ce) (w 0x68c12482470ab2 0x249207ec43107a2 0xef4115835b0062 0x3f41eb80cf0176))) (q (q (w 0xc21784310146 0x1ec1ce8063041e 0x24408d823d0476 0x158414987048007) (w 0xc40e1826b0a36 0xd6c28c822b09e6 0x1bc40678615076e 0x18c10780030e0e)) (q (w 0x8f411d807b073a 0xe743c980910236 0x10ac36a40038236 0xc25084a50a16) (w 0x11ea001c0030dd2 0x225432540638bda 0x28e49b819e8123 0x115a067c49908ad)))) (q (q (q (w 0x6840ed81dd0fe6 0x1dc24d80fd833a 0x1cf407e411b8282 0xb0422b40fd8282) (w 0x58607e806f00d2 0x14820d1c1d70a19 0x50c170423d8086 0xac424c816084bf)) (q (w 0xb4422e41618282 0xa5622880ce84c3 0x28a14fc3fd0841 0x88437d837f04c6) (w 0x28e0b4800b1186 0x1a3a153c4ad08f1 0x1f5415e42b58062 0x5ee0ed817a8573))) (q (q (w 0xc72153c2e3054d 0xa1c02842c98706 0xb2e09480ce80a3 0x1ff2176c1350df1) (w 0x1efc31f42f1871a 0xc56159833885e7 0x115a18dc20b0bf1 0x1204194c129025e)) (q (w 0xa560a082948673 0x27405c804902e9 0xeec3b286f10886 0x2e620b842b073a) (w 0x1de20bac0bb0f51 0xb4422a433b881a 0x18942f9811a868f 0xbcc33c411b8ce6))))))) (q (q (q (q (q (q (w 0x122433780b885e7 0xc24286830cf2 0x5c42de434d8d02 0x86c11982530182) (w 0x46c179435989d6 0xa5433d411b869a 0x1a04001811b0906 0x46e1a6862505e6)) (q (w 0x1f3a14ac4b71031 0x13ac48b42f38406 0xbf625b82fc869b 0x1bb21aec2971175) (w 0x71c22b43699192 0x52c153437392b2 0xdd642c81b2854f 0x22ca1dbc4db09f6))) (q (q (w 0x45c15743d18916 0xf8e29081a887af 0xfc61b381cf0e45 0x20fa1fac28d1279) (w 0x84439144018992 0x105614287ba881f 0x9bc05584070765 0x2022055c2210eb2)) (q (w 0xfa405f4037806e 0x98624b8260817f 0x2162137c12f0595 0x124417e42cb89d6) (w 0xade15b868a85fb 0x24fa159c2b30a25 0x13a443d43b3890a 0x106e2768742880f)))) (q (q (q (w 0x1e420fec1fd036d 0x124c051415982b2 0x108641b85748147 0x1e92219c7c70bb9) (w 0xddc23a44458296 0x134c26f825688cf 0x46c1b486d888fb 0xb0c071850086d3)) (q (w 0x125c22a40e3881a 0x12462c384b288ff 0x372253c11711d5 0x11c3a044a9823a) (w 0xeea268c7cd08e2 0x12041ce873f01c6 0x121436940e38006 0x13d646484f38c62))) (q (q (w 0x13de31d84850dc5 0x1d943b782a70a21 0xdc421042a78856 0xe74215876506a2) (w 0x141e28084ef0236 0x114417e83471245 0xc9c1af82e08a27 0x145614682a6864f)) (q (w 0x22bc0ee83b70679 0xb2c27584550586 0x1224356451988a2 0xb0c06986da8a47) (w 0x12041ce845108aa 0xda400184f70006 0x18c4289852281a7 0xcf428384d309f2))))) (q (q (q (q (w 0xf4422f81bb0392 0x115416183b9081a 0xe74001848108a2 0x2e219ec36901a6) (w 0x3ea05cc07b08be 0xc4405c8663051a 0x1154161873f0772 0xcf44ac851901a6)) (q (w 0x120408d833908a2 0x188a07dc39d0006 0x146428a80b90912 0xc240811b0672) (w 0x18c205cc39d06d2 0x256407d80b90a46 0xc2408451067a 0x94205cc0d306d2))) (q (q (w 0x13d207dc4d509c6 0x46c06980030172 0x20941e840b986d2 0xc0c15e40d388a2) (w 0x95c1428510867b 0x11ec23c84e3095a 0x10ac275876505c6 0x11e610980a286d3)) (q (w 0x13d632a87bf0db5 0xb0c116813103dd 0xe7407183bd04e2 0x11841e940e38172) (w 0x38e05d80e283df 0x46c27a88c90c95 0x58405c40e381c6 0xfcc1e940b981c6)))) (q (q (q (w 0x38e2c4858d11c2 0x46e20e841f01f1 0xaac11482850f6d 0xfce0ff8448873b) (w 0x1d7a230c1ed10ad 0x11da27ac451091a 0x136c277847d109e 0x1e7a283c4eb0a02)) (q (w 0x95a289c4510286 0x142c14284ad0df6 0x10ac1b484c70de6 0x9f42b2436989d6) (w 0x13c41fd451984ea 0x15921fdc42f0746 0x8a2291c27704fe 0x6f415745298422))) (q (q (w 0x1452296c279045a 0xa3421586f30926 0x10ac37982a68a2b 0x92402583d8854f) (w 0x12b438a453181a2 0x14ce461891905c6 0xaea29dc1f90319 0xb6c1a9801b003e)) (q (w 0x5a41b4435385be 0xa3415345418926 0xaac14488548a8b 0x107c0064547855e) (w 0x152e27083468a93 0x57a2a4c41d0a91 0x4dc113879902fe 0x1428b855304f6)))))) (q (q (q (q (q (w 0x4de3c7828d041e 0x25820afc02d044d 0x1e3441a417f874a 0x1dca2a7c9030892) (w 0x1c8a2a8c293029a 0x2c429045538832 0x30c06485c68aaf 0x1ecc27781a68ac7)) (q (w 0xdec00d41a78a1e 0x34440b437b86be 0x84c03880e08a1f 0x2152109c0a304ba) (w 0x52c0c385830aae 0x84406986d50a0e 0xb0c1168227011e 0xf4424584550262))) (q (q (w 0x1224002827b08a2 0x84c31880b90e16 0x174a12ec3cf0c16 0x206a12ec25d0782) (w 0x4c4280822d09ba 0x9ec24583d101a6 0xdcc23384c28a0f 0x248c25b84510916)) (q (w 0x974283841d083e 0x13ac30583cf0426 0x9762b385b68427 0x176c0fc89670c61) (w 0xaac1578285023a 0x19e4109811104f6 0x89c01681368427 0x34413d820f0f52)))) (q (q (q (w 0x117c14688a5011a 0x4de36c82130cc6 0x84e05880b70a41 0x89c233c13107a1) (w 0x1b6c09b86788a0f 0x84c29141378c96 0x155e246832e8427 0xb5424b83070e9d)) (q (w 0x10741d483c48ad7 0x15d624580d28adb 0x15ee2ee838d0d5d 0x8ca2c1c27b0cad) (w 0xe542ed45878196 0x107420f89228b13 0xb3e1f682ce8b1f 0x110c1c483850681))) (q (q (w 0x153c07780f507f6 0x89c016826b0a36 0x14c40bf80050f52 0x80c3e140ef841e) (w 0xe342e843fb8362 0x1bbc0eb85548b27 0x1bcc288876f0a9e 0x1db4146811701a2)) (q (w 0xf3c31a863b0f72 0x155628c89268a9f 0x165e1c484190895 0x155414581ed0559) (w 0x13c437784208aab 0x17c29d44218746 0x14ee14486e689e3 0x75c1b8849105ed))))) (q (q (q (w 0x1ecc122876508d2 0xa3406886f30a22 0x6ca068c42b0e92 0x2542e842038406) (w 0x110c08881150706 0xfb41e24095888e 0x8c42f542f785aa 0x1634210838e8463)) (q (w 0x240c4b781ff0b3a 0x7cc0fc82ab0892 0x6da0ffc42b055e 0x32c01541b78196) (w 0x3dc07a822c8057 0xe3e03280d886e3 0x64647b817f0321 0x9ac0c886ff0a61))) (q (w 0x1ba20c8c17f11ee 0x13ac0db4421906e 0x167604283fa8923 0x9f4230878d10c1) (w 0x45c21581ff07e6 0xb3f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6980034645),(2,67),(3,7010586963918794817544),(4,8560262142083443753129),(5,127005875388585),(6,981897982156111924),(7,981897982156251301),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,810728206269186100),(21,959370086870417462),(25,8117540287059636330629),(27,13221855373),(40,14905446628856175190060),(41,119989023840511190087385094),(43,981897982156128310),(48,117110136520868),(49,609136625549358436973267959942),(61,1491011),(63,107764287611028),(64,122105418783584289330438185),(68,436884902143926289),(69,972895729294057607),(70,47832917008403),(71,3837314620635906121735),(72,810699615677980724),(74,62568405049528286008016960),(79,127558516842665),(81,8523359642337515217058),(82,7342691439533838475398),(85,5071174397523272421231499501068471),(89,15168020649),(92,712789),(95,122060220833975),(98,117110606307475),(103,15167987876),(104,4685909891719669227575),(105,1044962119828013224),(107,103910358917182),(113,4516045199375589387113056489969447148821430278),(116,945858738031591571),(118,13154754729),(119,2576128492272010149853498192617525),(120,574468258824028433212132106404),(124,981897982156013608),(125,15235268791),(126,127555496910984),(127,70125667499474967975755911),(132,999899184512630926),(135,53332018733109),(141,995412629463040040),(143,572017632124526614),(144,959369536913703059),(145,4464607518428148080678),(146,7674633757517434462344),(147,118211795820692),(155,1040448623991324759),(156,1315075283132653572),(157,727940178971584252433408524311),(164,810742502202318980),(169,1338799984786681399450123550998534),(172,468430989786751023),(174,15089679871965743341574),(175,270245118055981061),(176,1482921),(185,819750800968704134),(186,46733271162933),(187,16322454104337234301960198),(188,1035927981128999046),(189,1035927981732978822),(191,51682885427219),(192,32038674249289998237212676),(199,103908211408944),(200,1842023930479960068),(201,1035941177416278183),(202,972894627433259077),(203,792729753027379335),(209,572024227046481959),(211,8117139401266086453268),(212,14905446628856040955950),(214,107764219953204),(215,120960574890165),(217,102266259734690),(218,127006345191596),(219,1108002618603905186),(220,105015844151461),(226,32038895686787773938122796),(238,103915996954786),(239,135252212621487),(240,554003234286264358),(242,127008023060646),(247,4095650118955552137298),(250,13490487460),(254,135252212621460),(255,2576128492271751800856476037488672),(257,837766849014022289),(261,29140078370836),(265,32038969464754120205443078),(268,65894390187793823386845316),(270,120960709206217),(280,12617801780),(286,14942159958721828036612),(287,9224362933788440174754),(288,12282355881),(294,12752183462),(295,1044962119425343663),(298,135252682399925),(301,103366375415977),(302,33551602663459632861003820),(303,7822338331541218074789),(304,13758963876),(305,102266461036706),(309,1842008532686258180),(311,1384611),(321,1747420847360221188),(330,1076487319165960318),(331,105015642783906),(332,96113661366432238636785710),(335,122610379292876),(336,69274937253941),(338,124259109773476),(339,70126220505421030774784055),(344,12148088979),(345,2804229396311381688324),(346,3136216737647807332357),(347,32039670540121858879045636),(348,74356280534697629862477956),(349,887298196832829572),(350,896305396087570564),(351,950348591616016516),(352,124804368744580),(355,468430991934283783),(356,941309501624598596),(357,1044962122311065775),(358,1459212463857246212),(359,117112082899145),(361,70125667467949770584162437),(368,954875284611965060),(374,21103644531929143198848045331077283846),(376,3837359656632179826705),(377,936844940499099784),(378,12027664488512367419398),(379,120960574963913),(380,12027736550504854511622),(382,1108012517094449353),(387,15570985156),(389,6863013048721104756898),(390,1035941177416278150),(391,1035945575865442438),(394,262470492295739760873408970758),(397,262463237818372264576912883718),(403,954878033323925636),(404,1900707),(411,118209647952019),(412,1335401),(413,1044959373195649106),(414,8523301094991194112132),(415,32039854985043498058162180),(416,15053020595190753755202),(418,923326993851793540),(419,127558517104841),(420,932334193106534532),(422,1071984270166646950),(423,986377388634980484),(424,990895280638247006),(425,119861063303365),(428,8523242539401220227136),(430,100616857993255),(436,70126220757660545743331415),(438,69827176308815),(440,51130847756321),(441,1044959370444939432),(442,609136625549358421578964369570),(445,1076480171736342663),(455,87970863521927),(462,74355689707397636625268756),(473,4464575966839121977352),(475,75869172023864365237502114),(486,752161617890566214),(488,1892516),(491,53330676514864),(494,122060287959238),(497,2150098845719558045365482201071620),(504,512560070679870683213390626860),(505,4685909895568966672416),(506,4685936901221664596009),(507,1126035162276708530),(508,1040450275608510665),(509,7674764365205163090062),(511,9076816019291618558130),(512,572010484292018208),(515,8560329703775375245478),(516,103366241099924),(519,2150158270771006118239079124811820),(522,105009870544944),(525,999917878961954982),(528,876638),(537,1035946675040731152),(538,311992929939422362203222278210),(546,6161680951611394547785),(551,70126220825214540153864254),(560,571992889958408224),(562,4501505510174120886311),(563,1892389),(572,8523359632990726799492),(574,138001461469350),(575,15168250052),(584,1040448624193347746),(591,2213848007116476194855),(595,572010483352567863),(596,14496727185),(597,262474118076930293647676858374),(601,1648378493358686254),(602,1648386740299874350),(606,131407076245678),(616,272378244514514771674629554180),(632,3837251565841264443409),(633,1035920281392980064),(634,127007888842916),(635,1035920281728655465),(638,9076816018191838306482),(643,126997619974194),(647,391843407506776071),(649,1044962121438535813),(650,69821701654252233496731703),(651,1769950938648330244),(652,1819512527936528430),(653,1787965337157812228),(654,414377898519330836),(655,1751958533056086060),(656,1823994134176776196),(657,1819512527668027438),(658,945855437886095507),(659,81919790981188),(660,32989308690452),(661,118760746066080),(662,292763115857379348),(663,100617462030484),(664,423386197420032007),(665,8523220013702877790295),(666,14295834771),(668,3252503),(669,69823350923296),(670,81922072674356),(671,3350807),(672,8523220013702877814871),(674,70126220505421030774808631),(675,122106193731489567527477280),(676,995412629463138356),(677,127557510471881),(679,415977172861075695010098634792),(680,571987392802971689),(681,2150175606465544500002193808932908),(682,14905446628855638204448),(683,8523368650087532626056),(685,3350823),(686,1769972931565568044),(687,15503794372),(688,1783483730447679532),(689,117107988676704),(690,1819512527466643500),(691,1842030525603495980),(692,135254628827351),(693,118761551634580),(694,120411020501188),(695,3350833),(696,14499618272979467206722),(697,14794766178158820032578),(698,127006278058152),(699,3350847),(700,19647332235249081842548777),(701,8486403073003550941265),(702,3252549),(703,3318085),(704,74357498236005667501957255),(705,100059652210741),(707,117110606307506),(708,114912857423888),(710,14942340130748496445506),(711,121510330744928),(712,14610298737421724516418),(713,648571678091714624),(714,127008023060627),(715,53331481927712),(716,262470492148165809933201719312),(718,936860884424458385),(719,314468810091766582750613086249),(720,130857387614409),(725,212945636320753039272520499204),(727,96768365985928),(728,80273342496875),(729,756685010740740136),(732,900800198816596040),(733,954843394345042004),(734,80273342496832),(735,80273342496894),(736,963850593599782998),(737,819735405523927094),(738,1035908187637710950),(739,80273342496864),(745,1892548),(751,572024230267854903),(754,117112082866324),(756,114905475432480),(760,1040449724912951465),(762,35737685082148),(763,118760745992327),(764,2150098844208105591415721020260358),(765,119860593524856),(768,103913848479780),(769,99517144924307),(770,34088820334630),(772,127008023134409),(774,617050328923709508),(776,127005875388591),(777,972895731307823287),(780,118211795869897),(782,999917328870719671),(812,135252212498579),(813,4462657519994195737160312458649670),(824,532369531816794499237045960839),(834,981901280825409620),(835,103908211294240),(838,8523395679932774629508),(841,2150190453584585897409895756611588),(843,69825498669118),(844,127558852714697),(845,121502545199169),(846,1130538760897487046),(849,80273342496888),(864,35737684967444),(870,468400752277233669),(887,463922444504809545),(889,69825297276990),(890,3837386676579804168214),(891,463922444504735766),(894,572017629976780822),(896,34088551882774),(900,936841641964216462),(901,119303454752840),(902,119303454769224),(903,119302649348160),(904,1035937876733272169),(907,999917878962102407),(910,292763115857453076),(911,30240126828564),(912,900801844728102964),(913,262470492037476332793191841836),(914,7933005284632488460420),(915,135252212596799),(916,3579051173861910544396),(917,990910679707459732),(918,572008835561603134),(919,104465886945415),(920,103366375415956),(921,8560262140434176327816),(923,9076843046387410083975),(925,104465886994601),(928,243207025469734916),(930,46733808001044),(931,131407076188334),(933,118209782366374),(934,8486470663837037428870),(937,88515048603696),(938,118761551708365),(939,571992890495352870),(941,32989040255012),(942,436884902009765905),(944,995412079304810661),(945,45633759518740),(946,572010484829143110),(947,270245118056210477),(948,274854729019115366590001463342),(949,572024229798355023),(951,572008833883758630),(952,35737685065760),(953,34088551882790),(954,571992890830938160),(955,53332421550148),(958,100617461989524),(959,382836208453361669),(960,292763115588943889),(963,2576128490155799620174094440783916),(964,53332622876704),(966,69825498669088),(967,571992890495377446),(970,53332018872373),(971,896286151345365074),(972,69822679752751),(973,436899746289025041),(974,53330676531260),(975,1044959372659425413),(976,4686022469615054348320),(977,103366375415972),(978,3837386689776091471910),(979,105011884277870),(980,32989040254996),(981,54432000286740),(982,116560313360519),(983,53332018855968),(984,99517749108884),(985,69825297104947),(986,53332018872340),(988,963862685744357416),(992,972895731307806868),(996,887308094182588581),(997,292766963879641105),(1000,1108004270018969747),(1001,972895730301067411),(1003,97311141642272),(1005,572010485097603104),(1006,3837386668332997222436),(1008,1076417492458979366),(1009,8597155632980245651604),(1012,138001327235220),(1013,118759403815059),(1014,3837386676580274069545),(1015,1035937873579024425),(1016,117111478845621),(1017,124807187701924),(1018,887266306565939208),(1019,124806717800596),(1020,118211795779765),(1021,127008023036070),(1024,127006345191605),(1025,70126220906302428157116551),(1026,12282282047),(1027,14765490299),(1029,14429905059),(1030,1108016365787996358),(1031,7969952822021810364549),(1032,3837386691973973729321),(1033,122609976574072),(1034,119860593524800),(1036,119860593524862),(1038,990910129817329812),(1039,10256777048639016419346),(1040,118761685901510),(1041,69827176046639),(1043,69825296998447),(1046,1040453574143418569),(1047,824249999797502035),(1049,468430992672219143),(1052,69825297129531),(1054,999917878961578119),(1056,108312969494662),(1057,3837359656632179630088),(1059,414377900465856589),(1060,968378385771675814),(1062,698225990771489792647470661644),(1066,14905446628855839596585),(1069,981902380337037398),(1070,999917878962176183),(1071,7969961829224622252167),(1072,21103644601263457654040081686669410348),(1073,14765490363),(1074,972895730703843448),(1075,122060287959111),(1076,8523368657784785150088),(1077,119860794826872),(1078,887266306096152584),(1079,69826371084375),(1080,122408425186410819356295234),(1081,119688342092277903713206338),(1083,122609976574016),(1084,1108007568553951303),(1086,1040453574210543817),(1087,609136625549358428175966994566),(1088,8560262142083443769477),(1089,968389929234120836),(1090,6493974569610130817159),(1091,3837359659931050475552),(1093,12027664488512367419431),(1094,463901001544548359),(1095,468430992672694351),(1096,1044959371048943784),(1097,436900845800652817),(1098,53332622876737),(1099,515044718053547161498277707908),(1100,4990042280206309504228332823380116),(1102,7785431311700773118084),(1103,609136020532996765652469997702),(1104,74357424381469331073163398),(1105,14496702599),(1106,571992890495377430),(1110,453117490250211826354417614911),(1111,127558516908205),(1112,14765490355),(1115,1108004270019092678),(1116,1108007568822436055),(1118,10810269458237556883522),(1119,1107986125593821247),(1122,119311306784854),(1127,121502545084448),(1128,35737685082132),(1129,46733606690866),(1130,46733606707253),(1131,617050328453922884),(1132,1040450275608510662),(1133,10738532373),(1135,1022438075987951764),(1138,1108004270019068111),(1139,118760745894033),(1140,11342610577),(1141,571992890830938144),(1142,972894631594926228),(1143,1044962121103048879),(1144,14462468055461750177808),(1146,999917878962151559),(1148,127558517170377),(1149,38387195238940657437827113),(1150,35737819324436),(1151,118211795853513),(1152,81917643251765),(1153,53332622811168),(1154,9933299848),(1155,38387232159450402621153321),(1156,1787970838340345860),(1157,120960709206197),(1161,144294679032498808326202026140991415001134),(1162,1182071540700742911102716243291304700766699552),(1165,8560325192478562320558),(1166,1071984268623061157),(1168,572017632325853246),(1169,119860593524832),(1172,4058752127205888040982),(1173,8560329705974398263431),(1174,119687567288493311217205314),(1175,1648378493358686257),(1177,4685936917166730846270),(1181,1004372540053184550),(1182,463904850171043881),(1184,3837161484502867968005),(1185,7969952820925856006280),(1187,38387232159441056772317225),(1191,69826370871355),(1195,15569821733),(1196,1044959370444898472),(1198,8560307155533218316329),(1205,436895898468458528),(1206,105007723020320),(1207,14905541226988472623148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613066,get4 s2613066 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613066 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7fe08b827b03fd 0xaba2d1c42b07e5 0xc6a2d2c27d03e6 0xe94291851b02be) (w 0x1bdc0a88047099e 0x130a0afc7a50dde 0x15d41b98351095a 0xf121a8c48b08a2)) (q (w 0x1c3c16a8497060e 0xd4433d815f0ce6 0x19f433780b90c7e 0x195a0afc6830856) (w 0x52c0aa86f3100a 0x1a0c21587a50dde 0x624121811e8aeb 0x644149805d0966))) (q (q (w 0x77208fc42b054e 0x47c32b83590596 0x11441e88131028e 0x19cc2ba867b0916) (w 0x16342d6815f035e 0x1e342b885910682 0x19f42f9866f0c4a 0xe0c223840d07e6)) (q (w 0x47e341842b0892 0x1bcc28581d90965 0x10ac341415f898e 0x47e08f8903035f) (w 0x122433986990cf5 0x47c2408359890a 0x15d40af411f8c4a 0x57a259c58d0b6a)))) (q (q (q (w 0xb942d3c58d0b6a 0x18fc06585750cb6 0x3dc07a84190452 0x19f40028443081a) (w 0xb961d184cf0d06 0xb941c483850965 0x1a0c33e80050746 0x18fc06580d885cb)) (q (w 0x110c192837100b2 0x90c15344b38222 0x6240a583690cae 0x4c416184b30632) (w 0x122c22883d108aa 0xf4c37783d50cf6 0x189408f868305ca 0x25440a4243835e))) (q (q (w 0xb3c1b881c70396 0x32c270863f0292 0x15b422a81310072 0xb5424b81f50ad6) (w 0x1a0c21586730e1e 0x256121811f0172 0x25424083590c49 0x11ac0a884b4812b)) (q (w 0x1bbc17587a50996 0x132c09d83d8823f 0xd4209dc6ef05d6 0x188c09d86330922) (w 0x142f3854f0c76 0x140427c8294838f 0x1f2416d80d3123a 0x13ac1e88455036e))))) (q (q (q (q (w 0x19b4371848b08a2 0x167c2aa811f0c3e 0x16342ac85b5038e 0x10441c183850842) (w 0x1404a84470892 0x127c238411f8b2e 0x7b442a84b50422 0x71e2da827b0ee2)) (q (w 0x73c0a584b508e1 0x8cc11f81dd049a 0x19540db821b09a6 0x2e417581c70a7a) (w 0x71e2da861f0dd2 0x9ec3b88081044d 0xf440db81310caa 0x19b40e386e309d6))) (q (q (w 0x1ba430f858d0aaa 0x10ac21484250f72 0x1404a83cf023e 0x7b428c40818b2e) (w 0x43414282ab055a 0x178c2c68087023a 0x10943dc86e91032 0xe341c284230856)) (q (w 0x107420f844b088e 0xf3c2cb8081081a 0x111a040c005012a 0x1ada08fc4250822) (w 0x71e35889030b3e 0x18ac0e3842b0d6d 0x20604a80050102 0xbdc0e3c497060d)))) (q (q (q (w 0x8fe16a8447081a 0x1dc429681ed0bf1 0x2bc360853c8487 0xb540fa856b0262) (w 0x20411f842b07da 0x25408b80950172 0x184447586228103 0x9c4069822f03ba)) (q (w 0x24740d940d387a2 0x21c1ca84b707f6 0x140427d84f906a6 0xb6c1e8811d01a6) (w 0xe342e5845108aa 0x1c442238449081a 0x20419c84810622 0x34e04a81170c76))) (q (q (w 0x45c069823f0c55 0x13ac0fe40d3812a 0x34439086450cba 0x1c4435886b703fe) (w 0x2e411f8489000a 0x45c04080d3012a 0x23e435b4095812a 0x1ee427b848908a2)) (q (w 0x20404a842b0902 0x3d43d44081879e 0x34e221809581ee 0x20ba07ac3a30b4d) (w 0x19ec3d286ef0296 0x14aa07bc6570a82 0x14aa0ffc6730e1e 0x23a42ea423f87da)))))) (q (q (q (q (q (w 0x69c149852285cb 0x1a0c31f80ef016e 0x10842c683410322 0xe14481800502c2) (w 0x111c208840d0892 0x2dc3d441a78102 0x21c25e430784f6 0x4740398709024a)) (q (w 0x82428a81258986 0x64418385cd0caa 0x12640b084210682 0xe3420881a7000a) (w 0x111c4818383070a 0x1e1a0c8c0810892 0x3bc288886f04fe 0xe142618683095a))) (q (q (w 0x25422183830712 0x19f42e8863f0412 0x14040849902c2 0x3be0c88115022e) (w 0x195c34185330cf5 0x18f4051864c8323 0x7ec14c8766860f 0x1dc415581d3125e)) (q (w 0x4ec0c8830704f6 0x15dc2ad856f0b5a 0x104421083410ae2 0x111c4818385071a) (w 0x140be83cf0892 0x4ee13781610622 0x4ec08b80f70d05 0x1b8a077c0ef0102)))) (q (q (q (w 0x2207bc66d0146 0x1264339870f05aa 0x1dc24d83328013 0x2209dc2d507da) (w 0xe0c07781918172 0x1ada0fdc0810892 0x4ec0fd829981a2 0x3bc04084490706)) (q (w 0xe0c069863e83f7 0x20405c81610012 0x34e0fd811701de 0x4ec05c82990011) (w 0xe0c0c841fb8102 0xa664b6872e8323 0x30c39085b904f6 0x25bc35b43078192))) (q (q (w 0xb941c381f70b1a 0x19143b8827b0556 0x2e420883070a5e 0x6443588903000a) (w 0x34c1c1813b0cba 0x2040778449088e 0x44405c81fe81a7 0x20407780d3022e)) (q (w 0x3be104812481a7 0x1914390852f0cb9 0x7fe088823e8323 0x9ec2c680510555) (w 0x1dc413d87670b2e 0x140d786e9041e 0x34c21284290856 0xc7401482cc847f))))) (q (q (q (q (w 0x58432a40298646 0x34c2158081047e 0xa42be892c847f 0xa6225831d06b6) (w 0xe0c1c680ef0bc5 0x28c07b82eb0052 0xc4400280b90932 0x10ac336861f0dd2)) (q (w 0x34c040823f079e 0x45c0d780d28053 0x6f42b340298052 0x89c1a0828b050e) (w 0x1dc413d84190556 0xe2c47840a3841e 0x6f4077c9130aba 0x89c225828b050e))) (q (q (w 0x1dc413d80a30556 0x37a051c117041e 0x1dc34180a30a7a 0x2e437486b707da) (w 0x10ac002808102fa 0xa406984250852 0x3de057839c8147 0x14f413d82990b7d)) (q (w 0x7fc06f80c90186 0x19b41f680770d06 0x10ac01480a30d6e 0xa604080b901a6) (w 0x11c2051c40f0451 0x15b400d40d385c6 0x3241c983970b7a 0x15ac004853505aa)))) (q (q (q (w 0x20405c870f0ce6 0xcba004c0290906 0x1dc29a82d5067a 0x69a0d7c51307da) (w 0x57c3cb41a78856 0x38c03b85b50662 0xe0c0d3870f0ce6 0x14c422484471206)) (q (w 0x83c341842b07e6 0x2433e863f0cae 0xa424080810172 0x4a40d7400980f6) (w 0x7ec32e40e389ea 0x20422483830276 0x9ec480856a82bf 0x10ac33686b707da))) (q (q (w 0xa4241800902be 0x18f4068865482bf 0xa4241800902be 0x112418b872c82bf) (w 0x1b8c21580d1051a 0x83c2fa40d18cca 0xc5c07a83d2834f 0x10ac2d184491206)) (q (w 0x69c333866d0cba 0x34407183d10262 0x1ec01484810102 0x1932068c15f0012) (w 0x34431e86550a8a 0x57c00480290902 0x240b080808013 0x34624186728013))))))) (q (q (q (q (q (q (w 0xe4c40a40e38052 0xfb409d82cf0ada 0xb5422a84e105aa 0xa4240867b01c6) (w 0x3cc11340e38102 0x4c431f820f0e3e 0x204004816107a2 0x22079c65701c6)) (q (w 0xb3a004c0f3022e 0xddc187801b0a96 0x1dc09d856d065e 0x19ea079c2d507da) (w 0x7bc43740d181a2 0x9bc23c40f58746 0xf3c071815f8a26 0x2401484810102))) (q (q (w 0x1b8c24186b681c7 0xe0c092857a834f 0x9ec15781eb0892 0x49608b842b0c9a) (w 0x209c41c80f51229 0x644358827b055e 0x45c2d181250906 0x69c21580050902)) (q (w 0x24071823b0172 0x1912071c0290102 0x140207ac64d0906 0x49626d88df0c02) (w 0x12041e780f301c5 0x662071c0810052 0xa040ee826302c6 0x9bc071814104b6)))) (q (q (q (w 0x2401484810102 0x120404083cf02be 0x492004c0090052 0xa622a845d0262) (w 0x198c33c89070db5 0x24369863109e6 0x1bdc1d287408103 0x26c2e340e38dde)) (q (w 0x142408684d10106 0x130a092c423050a 0xaa40f581850fc2 0x17c2ed80e3024a) (w 0xc74190838300ba 0xbac16182df011e 0xa600480290d5a 0xa5c0d982670215))) (q (q (w 0x26404b81cd010a 0x38c2ed8423024b 0xc8402c805d00be 0xbac305823b011e) (w 0x20cc0bb822681c7 0x1bdc26784cb074a 0x7e44a0415f8dde 0x166c2be8391059a)) (q (w 0xc8c1ab85710b22 0x17c09285da82ef 0x12fc071817700b2 0x1a4405c80290982) (w 0x108c175860b0daa 0x9c40af842f0862 0x1b6c11d86ad0cf2 0x7e42ed40e38012))))) (q (q (q (q (w 0x38c088811d055e 0x38e004867904e2 0x21c0d9807d1245 0x176c04c8097010a) (w 0x1f6305805900be 0x1f2092c1770641 0x47401484c1097e 0x10bc092805f0bb6)) (q (w 0x1a4405c815f0862 0x1b6c35682eb0daa 0x13e413d80090cf2 0x8ec071850109f6) (w 0x2433c864b0c62 0x43410382968053 0x4741ca8087012e 0x49402c805f0bb6))) (q (q (w 0x9ec0af8423085e 0x2e4014858f06ce 0x182c36a86910476 0x192c35682eb0c62) (w 0xa600486790db6 0x8b4057870b0ad5 0xb540fa813104f6 0x2e432580290622)) (q (w 0x130a014c0090cf2 0x78c16184530592 0x77412683cb03b6 0x8cc26b829709fe) (w 0x32c03081b70f62 0xbac004821b0c16 0x1f601480090d5a 0x1462071c2d50fe1)))) (q (q (q (w 0x38c03e41258a42 0x2436984f30052 0xe5c00a40298102 0x2436d407d8726) (w 0x38e24d80f28103 0x234163827b02a5 0x19e20a9c17d041e 0x884090415f8012)) (q (w 0x27c22a81b31082 0x3ec39d8563019e 0xa3433181218e5e 0x1264004860b050a) (w 0x182c090415382a6 0x235c0d041218932 0x98c076813f0586 0x198c090829b052e))) (q (q (w 0xbac305849902a6 0xf3c07186ad0012 0x20400280290012 0x3cc356408182be) (w 0x192a071c4810906 0xa4071808102c2 0x1b4a014c3cf0012 0x772014c0290012)) (q (w 0xa3c154408191de 0x2409b802881c7 0xe0c306809281e7 0x2060ee8081010a) (w 0x47404087e90a01 0x182c0f581f90bb6 0x17409240818c62 0x6341548121829a)))))) (q (q (q (q (q (w 0xdc0478081030e 0x115404681310586 0x122c14688af08ae 0x1a4401484510db6) (w 0x18c424480f30daa 0x24356815f0012 0x13ac0ef81dc806f 0xae30586630056)) (q (w 0x2401480f3006e 0x61c090818c806f 0x130a040c4890eea 0x2040f581f90b12) (w 0x4c404682c3011e 0x12dc1e8828d08aa 0x1a4422886db0916 0xdc2c784890daa))) (q (q (w 0x57c07980290056 0x32c00486ad0c62 0x1a42e3402b81e6 0x144c07982b101fa) (w 0xa4004802b091e 0x51c16f845a8013 0xa424686988057 0x9c440340098012)) (q (w 0x18ec14686228053 0x2060c9824c806f 0x19f2046c48508d5 0x13b412a864f021e) (w 0x108c05f86bf0daa 0x128425287a70842 0x1284091408f8cce 0x12dc40640f38946)))) (q (q (q (w 0x1b2c04786e881fb 0x4863b183ba811f 0xd0c1cb84bd1239 0x9c0c341238362) (w 0xf8421c830c804f 0x11d402a8172824b 0x44c3c0413788ee 0x54e02a8256829b)) (q (w 0x57e32380b90c91 0x58600480b90b75 0x62a0b9c1e10a19 0x4e20a7c14f1046) (w 0x202c303417784fe 0x64627683e0830b 0x6be42d80b90d09 0x9420dbc4d30d39))) (q (q (w 0x23b20e6c4ed052e 0x7c42cc41ef89ca 0x198405c865e83e3 0x7fe001867683f7) (w 0x5bc0da81e70699 0xd7c48d41b18362 0x2435d41b58686 0x4bc23d423f8172)) (q (w 0x13a417f825b8256 0x240af426f8c0e 0x4a41e8415f8c92 0x4ac00c80628533) (w 0xa643074063825e 0xaa614686fc8257 0x582137c48d04dd 0x186c00c8013003a))))) (q (q (q (q (w 0x13b409280be82c3 0x187a092c3e9074e 0x170c13d860b094e 0x7400985bb024a) (w 0x4bc09482a50032 0x17042dd812b08be 0x64009801d0b7a 0x4ac03085ea8257)) (q (w 0x74094812d0b76 0x16fa030c0190026 0x182c08b82ab051a 0x6400985c30b7a) (w 0x202c1188271003a 0x7400981610b82 0x2f42d5412b8032 0x182096c20f016a))) (q (q (w 0x6142e1820f11a6 0x1862de81610256 0x64009812b803a 0x6605a80528027) (w 0x2d4029c3a10775 0x4bc09482a4816b 0x4be08a88928253 0x11aa0b0c3770619)) (q (w 0xf920c2c46d1116 0x8c621182bf057a 0x4e2152c0c90791 0x8441138229017a) (w 0x31c2e042c784e6 0x1942e042c98182 0x1bc2e042e580da 0x2ec3a2430780d2)))) (q (q (q (w 0x4643e5430d91a6 0x3f618280fc861f 0x1a0a18bc11d0bc5 0x4c438f43398d82) (w 0x16fc42f866c867b 0x4c429e85350e3e 0xe405783e7074e 0x14f201cc6c5024e)) (q (w 0xce609880af0672 0x444225838d062d 0xfa41e3840d01b6 0xe419c86b7074e) (w 0x3a18bc6db0d8a 0x130c1ee838107fa 0xc840f5838305c6 0x4c431d818d064a))) (q (q (w 0xb0c3f188ed078e 0x1adc1d383e90792 0x16436280390672 0x210c2f1400f862e) (w 0xf24161800f00e6 0xce435b83a707d2 0x16436d86c50072 0xdf41a9400f862e)) (q (w 0xc5e34683e107fa 0xf400781a709d2 0x187c1f483c9078e 0xe436283a70dda) (w 0xe9c18b400f8672 0xe041ed403989d2 0xf7218bc4e908ea 0x2b219cc37f0702)))))))) (q (q (q (q (q (q (q (w 0x2436840ad89be 0x3e36286ed001e 0x174a1a6c3570599 0xd4a12fc3d104be) (w 0xb5c1524351886e 0x86417d8014854b 0xde41b0800c8433 0x10fc15642d787fa)) (q (w 0xc2430943598a22 0xd4621c835086b7 0x29c1ef840309cd 0xf1c01c83c8814f) (w 0x114427483a7014e 0x29e27480fc8073 0x29c07ec3530ba5 0x24ac28980210072))) (q (q (w 0x3d424484510c42 0xd7e24085eb0c8a 0x20b417f82d70655 0x454467821c85af) (w 0x4ec1c183990b9a 0xb5c32684850c42 0x12041af82d5043a 0x3ac056840a8277)) (q (w 0xf0c1e08353086e 0x29c24181ad074e 0x120449585130042 0x114432284890c42) (w 0x192c09d83e701ea 0x460088038815b 0x192c01cc0d70a01 0x130a06bc54909f2)))) (q (q (q (w 0x45c31f413b83d6 0x192c20683830896 0xd7e1f583de85af 0x3d4244825f0c41) (w 0xfac42e425f8c8a 0xdc621183dc86d3 0x223216bc2d70439 0xeb430443779066)) (q (w 0xdf6329815f06f3 0xe642e681190f5d 0x191c325863f0706 0xdfe329815f015a) (w 0x12143108077033d 0xdf425e81e30c9a 0x12041bf84c30696 0xfac1ee434b8ca6))) (q (q (w 0x341c085eb0432 0x12041bf84c30696 0xd7a1a5c65302be 0x18f414685110846) (w 0x12f40f181e704ae 0x135427184e108a2 0x12b41a58343068e 0x120432a837f0986)) (q (w 0x78e31f865302be 0x79e21b84390019 0xdcc24284510c99 0xab21a3c4810c42) (w 0xa3432a41198232 0x73208cc63d0232 0x192c08c81cd8442 0x81410482630b9a))))) (q (q (q (q (w 0x18fc0f181eb068e 0x78e329815f0bd6 0x17ac13182050399 0x73408c864a839b) (w 0x57c10485cd0c7e 0x212208cc1eb0ca6 0x52c0aa863d082a 0xf84171864b08de)) (q (w 0x194c0af83eb03c6 0x18642a441cd8c42 0xd1e329815f043a 0x113422881cd0c99) (w 0xdcc26a84e309c2 0x18fc0f584970232 0x73634385008233 0xd2e265844d0675))) (q (q (w 0x614025815d0b15 0x14241a5846b08da 0x1034225844706d6 0x125c0f18311079e) (w 0x5f41a386470c96 0x194c0af85f10c9a 0x27c185404b8c7a 0x140426d84fb08fa)) (q (w 0xa1424b85eb0096 0x257423e404b8c7a 0x1b3411e409f89b6 0xefc0c681870aca) (w 0xb0c09881bb0742 0x115422b89590676 0x1034310864f0c82 0x574270836882bb)))) (q (q (q (w 0x73420684470846 0x18f40258621013e 0xa1412c828d051e 0xabc15682710caa) (w 0x192c0f1849702be 0x12e32983470c8e 0x244a04fc1170c95 0x11ac0e784cb108e)) (q (w 0x130c32684ad0e8e 0xdc41c182e305fe 0x14ec3c4844b085a 0xc443278641082e) (w 0xfac32a81e30fb6 0x27c025865302be 0xd1c32381190c96 0x2272025c63f092e))) (q (q (w 0x79c1ee409f80e2 0x29e24580a68233 0xc74192804505f1 0x10b41c2844282bb) (w 0x73618488d8830b 0x250a0e7c4ed0cb1 0xf9c180806b05ae 0x32440741e38c8a)) (q (w 0xce0648032847b 0x84061886d0791 0x10e408c883d05c6 0x152420f8645047a) (w 0x2b402c83a70096 0x30c40e80ad87d2 0x19140f180710042 0x17341b8812e8233)))))) (q (q (q (q (q (w 0x30c01088a3009e 0x46405680330e56 0xce32983e90c96 0xfa41d3875503cd) (w 0x192c3cd85cc815b 0xf1c088811d081a 0x466025864501b6 0x23d43aa80d70019)) (q (w 0x46406480c30042 0x18f4019863f051a 0xfa41d380ad0caa 0x3405680be801b) (w 0xce27483de801b 0x2961e280a50815 0x2b64b788270559 0xc8206bc1bf0559))) (q (q (w 0x22208cc323069a 0xf3412b4089851a 0xf7c1ee84e505c6 0x13ac1818580837f) (w 0x79e1d883fe83c7 0x2a440082650e61 0x139c13688008153 0x86c22884eb0152)) (q (w 0x22bc12781b28153 0x86c228801d0152 0x6cc1db80aa803b 0x86c275861103ba) (w 0xa6422888af052e 0x2ae22888ae8153 0x1152031c12900c5 0x9b427383a906a6)))) (q (q (q (w 0x6cc10d847304ae 0x18c22882cb115e 0x8f625b84eb0152 0x93e22c879f0575) (w 0x5c4127884108a9 0x74228823d08f6 0x8f627580a900c6 0x5c415e8147049d)) (q (w 0x74228847708ea 0x8f427580a900c6 0x13ac184858080c7 0xb7425b80148153) (w 0x8c428541718576 0xafc273829509de 0x5c422c8147068a 0x12b405581b309fa))) (q (q (w 0x11ec23a825b02de 0x2a400e821b09d6 0xdd20b7c45100c6 0x116416e801509fa) (w 0x13ac05582bd028e 0x1144054801d0436 0xca4031816f060a 0x18e20f8500803b)) (q (w 0x18ba00ec48b0039 0x5be31680ab8172 0x19220b8c14508b5 0x6e2118c6470006) (w 0xaec2ab41b98442 0xe5c199423d857a 0x174c3b083d0849f 0x14ec2cb872284af))))) (q (q (q (q (w 0x96e264875684b3 0xc5a132c49708ad 0x128412e426d860a 0x6ae0d581f084bb) (w 0x244a0f8c8e51131 0x1409641ab8356 0x4fc07880ec825b 0x1974241866481e3)) (q (w 0xa6616885d2852b 0x130c23b81db026d 0x197400e8644826f 0x188c00e862083b7) (w 0x170a0edc1db0912 0x64615e82bf0322 0x19da165c38912d5 0x4da16bc6750172))) (q (q (w 0x11d40a38141064e 0x174c1e8845109d2 0x2435e41378916 0x13b433242dd8172) (w 0x88405981b28617 0x24316431789c6 0x96e12d850c864f 0xca624281550de9)) (q (w 0xcfa19dc3eb10f9 0x22b4499433f86ae 0xae2175c2eb0856 0xae610d80c70182) (w 0xe3a1a3c1eb0b5d 0xe8418a434b823a 0xd361df83bb073e 0x9621a9c3eb0bed)))) (q (q (q (w 0x45c21684610b4a 0x14fc40f4259912a 0xe7c1d083410f0e 0x81c1014357899e) (w 0x841cb82d28407 0xebc04f83010432 0x17ac1ef83dd1172 0xb4e1c284488043)) (q (w 0x96612c81170f19 0x1904327804b0c8a 0x192c32a835f8c8e 0x340af43698c7e) (w 0xda6329836906e3 0x17ac24981b1062d 0x2e1b486210016 0x8627684970041))) (q (q (w 0x193c0d8c2590c41 0x8432286550c82 0xa5a010c3b50462 0x138401082510166) (w 0x13b42f5885d09ca 0x3c2010c3b50462 0x98c24c80ed036a 0xed42f5829b052e)) (q (w 0x942059c00b0482 0x13b42f580b3062e 0x6c412083b50462 0x192c01083eb0c8a) (w 0x8c432a86410c9e 0x108c0484021876a 0x12c07a40218042 0x2e00586530042))))))) (q (q (q (q (q (q (w 0x194c00583710c8d 0x7440ea84708017 0x2e005863e8043 0xe6c265887908dd) (w 0x2ce145851e8123 0x18fc32a835f0c41 0xe8440f40ed8c96 0xdc432940f1899e)) (q (w 0x20cc18a40ed81da 0x85c18a40f5813a 0x3d4125824702b6 0x6b422a8483089a) (w 0xeec1dc82c30932 0x3b4005863d0c9e 0xada076c6530c8e 0xc741908389004a))) (q (q (w 0x11a43fd864c81eb 0x1da20adc14b05c6 0x193c12f848306aa 0x6b632286530c82) (w 0xd340d6815b01e9 0x14340eb8047062a 0x131c1d08245048e 0x191c32780ed099e)) (q (w 0x1a5c0258645030a 0x2c31e864b001a 0x18f4146863e8097 0x191c20b804b0016) (w 0x194c0af864b001a 0x52c0f2400b8caa 0x12144338946801b 0x1b1c44a86768097)))) (q (q (q (w 0xa340aa825a81db 0x114424588ae81eb 0x57e13481b282b7 0x1b1200ec01d0015) (w 0x6c636881ad8172 0x1af2118c04d0499 0xf92120c6c90172 0xb7436442598432)) (q (w 0x97e11f86c684b7 0x6a623081a90a8d 0x4b2131c0b90d8d 0x1e3c115812d808e) (w 0x9a6107828d114a 0x83c123812d0489 0x1e3c0a58406825b 0x98e13186ba848f))) (q (q (w 0x200a145c20f0af1 0x8bc280429b8e6e 0x13e420e83a907ee 0xade04485d6845f) (w 0xcba18ac6970e45 0x1e1a181c3030e6e 0xa1c0594317858a 0x107405283c68167)) (q (w 0xb7c3e040a589f2 0xbec1f58820850f 0xd7e053871085f7 0x1e7415680210a31) (w 0xf7402a874c8043 0xb4a02ac85d0836 0x86441043698852 0xdc62f3856901f2))))) (q (q (q (q (w 0x2a07cc43901f1 0x14b4051421f843e 0x28e15582af03a6 0x1d920e9c0090d7d) (w 0xdce49086f308d2 0x2a09ec13d0015 0x9540054235846a 0x8ce119800a84ab)) (q (w 0x2a065c0cb0015 0x8e40054237846e 0x33611280cc8473 0x2a060c0c10015) (w 0x86c00540c7818e 0xa06140800a8437 0x2a0a0c1410015 0x51c0054145828a))) (q (q (w 0x5261128148828f 0x2a1bac7a30015 0x1fe400541fd83fa 0xdfe3d8800a86fb) (w 0x2a0eec1dd0015 0x1fcc00541df83be 0xe1e3fb800a8703 0x2a1c5c6030015)) (q (w 0xcdc00543918812 0xe76292800a866f 0x2a1d1c77d0015 0xac400543a59216) (w 0xea63f5800a8563 0x2a1d6c2250f59 0x161c005407f80fe 0xede11288908763)))) (q (q (q (w 0x2a015c02b0015 0x31400543c19002 0x5c60b8800a818b 0x2a09bc1370015) (w 0xb2400542b98572 0x89611289588593 0x2a0adc15b0015 0xad4116400b845e)) (q (w 0xa4417640bd817a 0x1e742d2896e845f 0x218215ac1170b1a 0xa3c33c42ed9206) (w 0xf2626c82348787 0xa0a1e5c2d108fd 0x7e43a940b38166 0x8d2141c11d0bb2))) (q (q (w 0x24c2ec43cd8262 0x13c2049c1eb03f2 0xd2c35585d90912 0x51c27285c10bca) (w 0x8e411980c50262 0x31636786770196 0x19dc065828301b9 0x10ea141c0c504e2)) (q (w 0x2140f4810d0976 0x7ac0a582850366 0x6243ce826701d6 0x1641d5839d031a) (w 0x4741c780d90b82 0x1aac244830f0bb2 0x51c14183ed0d8e 0x32c30381310392)))))) (q (q (q (q (q (w 0x31413886cf0cee 0x99e3ae86c6821b 0x17041a585d903f2 0xe1c11a821f0056) (w 0x32c0628271021a 0xb7c03f402b8cee 0x7ac0cb81dc80ff 0x170447485d904ce)) (q (w 0xe44158827100fe 0x181c015862f0282 0x8ca015c6770196 0x12140c3407f843e) (w 0x93436481310296 0xa3433083c106ea 0x9c436782850da2 0x45c38685f6818b))) (q (q (w 0xb2406282ad0222 0xa3436840c58622 0x36408882ad021b 0x87c33085c100d6) (w 0x8e411981470436 0x362062c271018a 0x1d404b80830592 0x7e42ec8399023a)) (q (w 0x176204bc0c503d6 0x87c2e0834b09e2 0x8e41198131028e 0x25c355848904e2) (w 0xfbc45140c58d9e 0x17c11cc5d9032f 0x1aac2448131031a 0x1b220c6c2c90d9e)))) (q (q (q (w 0x176402f83b307a2 0x6341ba8661032e 0xac04b86ab04e2 0x17e06282c90d9e) (w 0xb2402f81f90471 0x17e0158097018a 0x18bc0a08381019d 0x1b1a02fc27100be)) (q (w 0xd1c1578097822e 0xac4183814100be 0x33e08982ae818b 0xb940c4821f0799) (w 0xaaa0c6c0d900b2 0x25e04b805f021a 0x632067c1f9019d 0x194164837f06ba))) (q (q (w 0x33c2ec821b0c0e 0x198400e86c9090a 0x17c062862f012e 0x1e404940978d9e) (w 0x45c20b82af020a 0x2bc16480830d8e 0x176435c809701b2 0x17c062862f019e)) (q (w 0x33c2ec811d0056 0x19dc02f80c50c5e 0x12410b80d48057 0x12143f687570496) (w 0x158412e853902aa 0x10442a94049851a 0x1e616a81c680bf 0xccc195806b0579))))) (q (q (q (q (w 0x24e20e801a8107 0x20c1c982f706c2 0x4a429a82a5092e 0x20e16a83ed00f2) (w 0x125c04182c108a9 0x14d41f68079054a 0x12b409d407985aa 0x25e0d582ae8107)) (q (w 0x3f2062c0b9064d 0x9aa067c71106be 0x10dc07c4045808a 0x314067862e81f3) (w 0xdc0108632819f 0x163405f84e905c6 0x221c07c88e51042 0xe9416183630236))) (q (q (w 0x165c1f483a706fa 0x18ac31a81170f1a 0x31431786270c62 0x234420080a28043) (w 0x41613d81170f1a 0x217405788ed01f1 0x9ec1558037020a 0xe9c31386350042)) (q (w 0x165c062862f07d2 0x18ec318862b022e 0x14041db800a8043 0xf44228841d09f2) (w 0x120438880cf09d2 0x1892005c0c50c5e 0x46a005c00b0042 0x2c062862f0c32)))) (q (q (q (w 0x2c062862f043a 0x9cc294400b8c72 0x3161f583708043 0x18b431888950c49) (w 0x6f43ad40cf8016 0x5c3e9887e81f3 0x1f4440401789d2 0xc0c1bd829a80fb)) (q (w 0x114400b807d0b66 0xbfc2d084e9091a 0x220a00bc37907d6 0xb8c17c83e5007e) (w 0x1f6274845f079e 0x104154810f03b5 0x106005862d0c72 0x8c01281170e51))) (q (q (w 0x189c04d80e70a36 0x352011c00b0c5a 0xe6c15483bd013a 0xc2405483e50c46) (w 0xc7c02080230b66 0x13a422f83cf02ba 0x16441618625129e 0x1f42b985430a6e)) (q (w 0xb841aa85710b0a 0x109c22a83d1007a 0x2c31686350c4e 0x10b422880170c56) (w 0x8e2f380cf0846 0x25bc00e81bb0449 0xee4263850d006e 0xd544388023087a))))))))) (q (q (q (q (q (q (q (q (w 0x115401e82c305c2 0x33c313863507a2 0x12b4312800b0c5a 0x5e31d8451002e) (w 0x2ec011c01d026d 0x11541618417077e 0x2c316801708a2 0x189200bc48b0c62)) (q (w 0x7440c7403d929e 0x143427781e10a02 0x18cc2588625051e 0x13bc01c4041802e) (w 0x105c081407d8a1a 0x172c08e810b01ca 0xb2c39181c103ee 0x18b431386350546))) (q (q (w 0x9c41eb82850016 0x18740a580d28137 0x26c28084dd08fa 0xf403e8285006e) (w 0xf631986390906 0x1f616283890639 0x1c8c08b80d70555 0x18d41f282e300fa)) (q (w 0x18cc24184230c4e 0x10b4213800b0c5a 0x18e426e84d30a12 0x3c423287568137) (w 0xae40fe40d3842a 0x69416380d30c46 0x21cc2a685390136 0xf94171807d10e2)))) (q (q (q (w 0x179c31a84d309ba 0x120c1e784230c4e 0x2c31686330c72 0x142401c85090a06) (w 0x10b42138423007a 0xf605d81208073 0x10406780390c49 0x5c31986390906)) (q (w 0xf2c06240398c62 0x18ac28084d309b6 0x7440f040418072 0x9c4020407d9046) (w 0x13b41f581be8083 0xaac1428509006e 0x18ac31284230882 0x26c08b87ae8137))) (q (q (w 0x33c02086250c62 0x18b401c80170c66 0x20c28640178016 0xf2c12c4041855a) (w 0x20e26d84dd09f2 0xabc0d583550189 0x13b4041850104e2 0x45c2f380370512)) (q (w 0x108c3188427085a 0xe43158625019e 0x10201cc6350c4e 0xe0c01c82ab0052) (w 0x189431881170902 0x18c408b87af002e 0x18ec005862d0c4a 0x5e005862d0156))))) (q (q (q (q (w 0xa627683af07c9 0x4e41cf82c51179 0x11c38040398062 0x9ec09040418ee6) (w 0x641a640478176 0xefc0c280388033 0x147409081c30f2a 0x103431386350176)) (q (w 0x18b43158631002e 0x146201cc63b0016 0x189408b896f0f42 0x9f431240838c6a) (w 0xb142c684c70106 0x18d43da839f077e 0x18c400b840d030a 0x18ac31d800b0c5a))) (q (q (w 0x45c31240838c4e 0x69407381010137 0x3164b7879c8157 0x150c04180ab0c4a) (w 0xe7c16285730b1a 0x18d43da83bf0742 0x5c20681850c4e 0x18b431d862b0c62)) (q (w 0x13b40fe40838016 0xb2a067c6230157 0x18b431586310136 0x1e6428c409b8016) (w 0xa342538871055a 0x26c3128117112a 0x18d404180af019e 0xe405c862f0c4e)))) (q (q (q (w 0x2c316863b0c62 0x9d43cc80ee8073 0xdc25382ad04fa 0x1e3431386350c46) (w 0x2c3168789085a 0xf7417f8055022e 0xfac3c4844b0846 0x2c316811702de)) (q (w 0xe41888017081a 0x149c11b400b8c76 0x18c40058624802f 0xa4c0d187728017) (w 0x21c41698340806f 0x15942b3878d0b2e 0x5b414e88488073 0xc74012804480ab))) (q (q (w 0x105c32f4025864a 0x20e0a0800a808b 0x2a04dc1a10015 0x1fba067c4890716) (w 0x87c11a40d38ff6 0x9bc11e40d78182 0xd4c1d486a281cb 0x30403f40e787d6)) (q (w 0xb2c21a844680ff 0x3c626f823281df 0x1b0a080c0790d59 0x1a4005410380f2) (w 0x41603c865c80d3 0x24a085c19d0015 0x16540724093883e 0x248a072c3eb079e)))))) (q (q (q (q (q (w 0x862086c439086e 0xc041d388ff014a 0x46e08b85c6814b 0xdfc0988297000d) (w 0xa5a003c21b0746 0x4a610d823106fe 0x1b408b81130bb5 0x1b608880c701b2)) (q (w 0x171c02c80cf000d 0x1b6400580130252 0x36447480750d5a 0x44403681130bb6) (w 0x81c0e58670800f 0x95414b81dd06ea 0x46c13184ed00aa 0x176c00380cb0182))) (q (q (w 0x4c088821b0226 0x7ea003c11700da 0xd3202ac6610012 0x22fa036c12d0082) (w 0x4c15d40cf89da 0xb0419e845a8227 0x6443e080af0226 0x46e030811307d2)) (q (w 0x46c2e080090bf5 0x1841a2834f0692 0x170400486a280c3 0x186089806106fa) (w 0x16f208dc49d0015 0x171c03085bb021e 0x4e605c81d28253 0x3f209dc43911e9)))) (q (q (q (w 0x75403e41418686 0xdfc0af80f080fb 0x81400540f189be 0x4f609e800a82bb) (w 0x2a0afc4990015 0x1254005416d891e 0x636104800a82df 0x2a0c7c2010015)) (q (w 0x1dc005407380e6 0x1be037800a80ef 0x2a033c0670015 0x594005416382c6) (w 0x5ae0b5800a82cb 0x2a0b4c1690015 0x50c005413f827e 0x59e0b3800a8287))) (q (q (w 0x2a0cbc1990015 0x66c0054199833e 0x5e60be81788017 0x1220a4c17d0291) (w 0x1d5c3b7836f042a 0x16fc4a380f5051a 0x5540c381f302b2 0x116c09880b90b62)) (q (w 0x174c2e2815f0b7a 0x120435180610b76 0x566160811308aa 0x13ec0d984ed03bd) (w 0x170c276821b09ce 0x44c160817102b2 0xd3c0d782bf0252 0x4ac1a280610692))))) (q (q (q (q (w 0xfac03b832e80c3 0x4a603c86748227 0x86c1d8412b8ce6 0x1bc0e7806082b3) (w 0x5740c781b282e3 0x1c74484856082fb 0x22dc4728080830f 0x1b4a040c4ed074e)) (q (w 0xb7c1be400d801a 0x67644f88b68337 0x5b422881430f3d 0x48e09181488287) (w 0x1d2c0cc822102f9 0xb4424b824e82fb 0x12e49d804a833f 0x5c20cec3a70339))) (q (q (w 0x5ec085417182d2 0x6e40cc417b8136 0x1b620ccc24d04a6 0xbc38f41a1847e) (w 0x144302402f8062 0x2212018c1f310aa 0x664085405180ce 0x1b4c241810080cf)) (q (w 0x11bc19a82f48203 0x132c34982b30b0a 0x1e541df80530a2e 0x9fc13b851d026a) (w 0x42e24280bb0242 0x1340d9813d0135 0x1fd43e0413d82ca 0x7c0304165871a)))) (q (q (q (w 0xeca00ac0150036 0x20c22e401b83f2 0x4f40cb401f82be 0x65e087865e827b) (w 0x4fc22b41998cae 0x1a403780608347 0x19d20d2c22300d3 0x68436341ab83fe)) (q (w 0x6ee3e880608373 0x5a059c1bd0165 0x117422b82c309c6 0x47e08b811e802f) (w 0x2a40b4817100cd 0x392054c16d08a2 0x5bc03b811305b2 0x3960f2816b05fe))) (q (q (w 0x5b4228808308ad 0x8ac4ab83be8227 0x9e013818a82d7 0x27610b809d0491) (w 0x18a0b8c27b0515 0x23b405787a904e2 0x2061f4808080c7 0xa1a0dec41d0029)) (q (w 0x32403041bf8192 0xfa406588ec8193 0x23b400a41c3874e 0x72e0a087ee838f) (w 0x73e341810f0d89 0xa20e8c4170d89 0x164034832305c6 0x163405688608053))))))) (q (q (q (q (q (q (w 0x14740bb8120815b 0x10f400c80010176 0x1634439854d0f5e 0x109c21682cb000a) (w 0x177c33e4001839e 0x425284a1011e 0x63c481cf079e 0x2c405b82cd0049)) (q (w 0x21cc2be827b0146 0x1afc344842d0682 0x6636285970f1a 0x25bc05881c11099) (w 0xaac051843d0512 0x19d413d87710032 0x21c421685730a86 0x1e342cb86890d7e))) (q (q (w 0x47446d40198d8a 0x1a2435f80ad0a5a 0x19d403986c50f1a 0x11241c683850bae) (w 0x600085970032 0x1e5426788d10ce5 0x435480198176 0x12842ef808e8003)) (q (w 0x2a433d4025894a 0xa601480d88147 0x14dc1df802f0a2d 0x14020881f025a) (w 0x1a0a056c0b5041e 0x13b40514177822e 0xb8c191804308de 0xeec1a6839b0c3a)))) (q (q (q (w 0x44401480af0f56 0x110432b842d0846 0x40bb8117087e 0x45c33983cf011e) (w 0x88c39340298002 0xd41dd80cd0de6 0x1cc06c8099015e 0xe0c2e8818d09da)) (q (w 0x44420b8443071a 0x5dc08b80290cae 0x408b86730002 0xd608b80008053) (w 0x10e00080950051 0xefc1cf827f062d 0x2ec3ca817500da 0x1ec339867d030a))) (q (q (w 0xb141ab406d8476 0x73c021806c812b 0xa61e78029006a 0x401481170ce9) (w 0xa627480a88003 0x195c27680a901a1 0x5aa01ac001021e 0x83c24084170176)) (q (w 0xd600080350087 0x4c43ad827b0ce9 0x1af4014865f07a2 0x401a86a90906) (w 0x83406787b28003 0xb9c262808c8053 0x62201ac76b095e 0x1c8a036c05b02ae))))) (q (q (q (q (w 0xb1413b805b029e 0xefc090834d098e 0x109c05d820b0f2a 0x142c0ec81c4811b) (w 0x48426386f304ee 0x23405d820b0f2a 0x43c1e7808f030a 0x40e78005082e)) (q (w 0x1041f140198032 0x942a8828d0516 0x1e5404a83be811b 0x19f40c280bb0416) (w 0x105c05a81cf011a 0x643bf8005079e 0x2354339408d8002 0x17ea00cc019011a))) (q (q (w 0xb6c409408d8282 0x2174253866a812b 0x9ec1f483c5012a 0x105c36186ed074e) (w 0x8841284095881a 0x26600982970366 0x262046c0a70119 0x3ec12681a302c6)) (q (w 0x25604a86d88147 0x1a0205ac4170ce9 0x10142fd4095812a 0x52067c8e507be) (w 0x4c0d940d18ad2 0x50600981dc81b3 0x420a7c013052d 0x4c04f40118026)))) (q (q (q (w 0x55e0098190813f 0x1c920b5c0130405 0x4c07841778026 0x29600980a481e3) (w 0x4f20bec01302f9 0x9dc0c040138026 0x5d4115803704fe 0xf1201bc20f0176)) (q (w 0x44030413d86a2 0x606061806882eb 0x5d20c8c27b094d 0x23140e6808d037e) (w 0x16aa046c3a7079e 0x2c610780b1016e 0x2de13d84a70dd9 0x6ce36c81758d02))) (q (q (w 0x23141d380930279 0xf3c46288e5079e 0x49405f84ed074e 0xb82049c1b30cd6) (w 0x26c22e806f036a 0xa740a7815d027e 0x1b0a04dc15f0146 0x24c3408095008e)) (q (w 0x11c04686c28127 0x11e0498681012a 0x26425e815d0985 0x46c03b817d02c6) (w 0x48a046c4ed05f6 0x125c0cf826100e2 0x21ac2fd808d0127 0x2dc33584ed0ad2)))))) (q (q (q (q (q (w 0x1a0402383eb05f6 0x27c43440958db2 0xfac2b483f910d6 0x11c04a859509d2) (w 0x54403e818a808f 0x256226881080fb 0x5a412981a500cd 0x322033c4eb02da)) (q (w 0x10ac49940b78186 0x3a2064c6b50dda 0x136406c88410186 0x28c0d1845708aa) (w 0x1e9437784810736 0x58c0b3814b01f6 0x1b840648285049a 0x10ac05c86c300ce))) (q (q (w 0x11c36786b50dda 0xad2051c1750cd6 0x45c2cb878d06d2 0x1bb437286a104f6) (w 0x28c02386cf0d6a 0x2e408140a38d02 0x11e05180470d9e 0x1b62051c0b90d85)) (q (w 0x84c1154047808e 0xfc03040c9844e 0x3ee0c8866481d3 0x1b12081c0410955) (w 0xc2a08dc0470032 0x435c412389d2 0x1b42092c0470d76 0x11c36286db0032)))) (q (q (q (w 0x11c00c86bc827b 0x21c4169858c827f 0x45c0a7c5970f1a 0x31613d80c502bb) (w 0x3e613c80f90ee9 0x6f207ec0a701f9 0x9dc1144163883e 0x49c35e41678422)) (q (w 0x1e3a093c6af04b6 0x113a081c28d0206 0x1e3c123814b0846 0x643544169851a) (w 0x2e43544175808e 0x4e4365417d8d56 0x5441e181728273 0x1aea0b9c4850962))) (q (q (w 0x78428541018202 0x23420a8c4b102a2 0x10410780050162 0x23543364041851a) (w 0x198c02086da8163 0x6e436984e90152 0x604070418b8cf2 0x6840c5418181ba)) (q (w 0x68603386608317 0x15a0d1c4a90b9d 0x55c05b801111da 0x48c13681cd0152) (w 0x5b40d083e9074e 0x4622f814308a2 0xf3c0338055008d 0x2402340118022))))) (q (q (q (q (w 0x9ec107850680af 0xe9c01940118022 0x23940b1403387d2 0x13a40e680b7078e) (w 0x4433b83e9074e 0x119c134401180ae 0x6c414682a7024a 0x117c0c5816d05ae)) (q (w 0x75c1ac40a98022 0x84005810303d6 0x9a409680ad0262 0x1d5c153814b0d72) (w 0xb5c0d8828d01f2 0x2a403b816f0272 0x83c008845f0316 0x394000400b808e))) (q (q (w 0x117c0c5800b00ef 0x152005c0470022 0x2e023800b00ce 0x19e1f582fb01a1) (w 0x62c00880770015 0x1b42005c04708be 0x1cc482401180ae 0x14b40fb80af0bb2)) (q (w 0x1408b80c50ee2 0x15c35586cb0022 0x1e402b86770372 0x1dba02bc1ad0023) (w 0x1de146842b06e6 0x97a054c0af11a1 0x15416b804700ee 0x44023800b04b6)))) (q (q (q (w 0x120c175407780ae 0x11244818096815b 0x45c3c6827b0b46 0x142158839015a) (w 0x2c12d805700ee 0x11c00882d70272 0x1ae202bc04704be 0x6e40088057021e)) (q (w 0xaba008c01105ae 0x1ba408b879d0166 0x9ec3ad87a9005a 0xb636d866d0d06) (w 0x1cc06181650ba1 0x441f4805900d2 0x4742c9831c80af 0xfa43e080db0586))) (q (q (w 0x9c40b1850080e7 0x2bc05b87a911ea 0xf7426982e300e6 0x1ce1d383e907be) (w 0x63408e836500a1 0x23b42e883c5016e 0x10e443b812f02c6 0xfa402b80730846)) (q (w 0xf72028c011074e 0xb3c02bc877014a 0xe9c1f480510ce6 0x104028c6570022) (w 0x1ce00883cf005a 0x14b40fb80af0345 0x1dc062810480ef 0x1cc2c18117055e)))))))) (q (q (q (q (q (q (w 0xf3c0028051004a 0x146016801107d2 0x44020c3cf0081 0x19e403bc66300e7) (w 0x15a016c02d00a2 0x1461d382cf07d2 0x15e0168073032d 0xb402b80b10d89)) (q (w 0x131c017803680af 0x2ec20b8795077e 0x19d432b86830cfa 0x1dc01bc02d00ae) (w 0x19b201bc0370cf2 0xb401b86c50542 0x2c46a8100805b 0xde0168191008e))) (q (q (w 0xb414a80790331 0xdc331800b008e 0x120c021812a806f 0x19e4023800b0cf6) (w 0xde01680370cae 0x69c03c88d50d89 0xb401b866d0d06 0x232016c0470016)) (q (w 0x13b40058067072e 0x1ed201bc011005a 0x1e24211885d0736 0x20408380be8087) (w 0x2c00083e90302 0x6008802d008e 0x38406f811101ed 0x15e008802d09da)))) (q (q (q (w 0x15c04588a100d1 0x13b4005867904f6 0xdc0008011005a 0x41f4809a8003) (w 0xb4276800b006e 0xadc33a40018022 0x64433a400b8cbe 0xbc19f40118cbe)) (q (w 0xefc216867d0cae 0x1e2408787db0896 0xc4403c8011082e 0x37c05780e10222) (w 0x19b447e8682805b 0xb606f80af005a 0x9ec017c30f0b9d 0xde02880010322))) (q (q (w 0x133c26583770215 0x105c33d867d0cae 0x2c05d810f0f6a 0x41e78005006e) (w 0x165403a8311008e 0xb4038806b00c2 0x1a0c00d85e28017 0x165400586e30cda)) (q (w 0x1d4038806b00c2 0x11c000802d00b2 0x1e3c1fa800c8017 0x2c33186db0cf2) (w 0x9ec18d400b8002 0x4002802508c2 0x19cc2a88038801b 0x59c006867d0cae))))) (q (q (q (q (w 0x2bc05b803f0416 0x1407080df0222 0xfd433a400d8002 0x409f80190cbe) (w 0x1694062401b808e 0x10432e802d822e 0x41e78005004a 0x6dc0318876806f)) (q (w 0x15fc08c82e307ba 0xa4409981350aca 0x1f40aa893d0312 0x19ec33e86570ce6) (w 0xe9c0068059006e 0x41e7801b076a 0x1040a7865c801b 0x1406e81110352))) (q (q (w 0x941d381cd016e 0xc8200dc3cf0002 0x1640888447032a 0x37c06e842305c6) (w 0x2dc2748033116e 0x6c33983a7039a 0x42006c00b001a 0x2c023800d0032)) (q (w 0x2bc25485e28017 0x1a0c13d87a9061e 0x2e000800b0cda 0x1b6c33c828d02e1) (w 0x46a006c0010cc6 0xfa41f580190022 0x2e023800d0016 0x7c40f7810702a5)))) (q (q (q (w 0x540ce88b7017e 0x13b41d388e50ad2 0x64c01480a9001b 0x13b41d388e5116e) (w 0x4603c80bf0846 0xd6c05b8569038d 0x13b41d388e50022 0xed409440118016)) (q (w 0x59c0e283148037 0x341aa80af0416 0x19ec0a8803510ee 0xf3c11d808f000a) (w 0x2fc21180470002 0x4400d86730016 0x2dc4768876801b 0x2fc008800d06b6))) (q (q (w 0x175a006c00b074e 0x45c08780010f02 0x24c000401191ce 0x2c27680670037) (w 0xcb408b85e88053 0x108c00880cd0076 0xbfc304833b013e 0x4600680290b2a)) (q (w 0x174408a80bb0085 0x1824049402991ce 0xa405787b50736 0x13b4008867500ce) (w 0x4600680010016 0xa600080050059 0x6600c81750cea 0x8ec047800d0022)))))) (q (q (q (q (q (w 0x3602383cf0016 0x4473814d0bb5 0xa640b986d28023 0x9ec18680bd030e) (w 0x1aec00880af0042 0xc44033835500f2 0x2c11d808f09da 0x19e40238001079e)) (q (w 0x23b40864011801a 0x38a016c3a7017e 0xc8a019c00103da 0x1c8c02d82e906da) (w 0x132420980330636 0x484010871d058a 0x1aec05d830d11a6 0x23c002827b005a))) (q (q (w 0x41e7800b0476 0x3400886ad0cf2 0xf4444786d2805b 0x1c8c01ac2e90646) (w 0xc3409082c50826 0xfc02d85630d76 0xcc26681310636 0x1c7413d88d10d82)) (q (w 0x1ab401680af0042 0x1400686790022 0x2c11d808f0002 0x74401e400d879e) (w 0x74409040118d8a 0x23940e340218d8a 0x9ec00884ed074e 0x3434185690db6)))) (q (q (q (w 0x90a008c00b09da 0x400280b7007e 0x2bc1e7823b011e 0x45c13d802104f6) (w 0x1a0c36d8011015e 0x62006c00b001a 0x4f4005823b011e 0x341e783e907d6)) (q (w 0x16c01a4011808e 0xc6c09884130e46 0x1334108871d058a 0xc34019822d0242) (w 0x1413d88d30176 0x19e438686bb0002 0xfa41f5813d0022 0x2c11d808f001a))) (q (q (w 0x134069400b879e 0x4023804f00d6 0x19741848168801b 0x12041f587ef0d6e) (w 0x4602380010912 0xe9c0e680790fdd 0x37c1d68001008e 0x1b8a008c00d0022)) (q (w 0x18200cc6d301f6 0x1972010c0710b2a 0xb635686b70322 0x13a417f873300cd) (w 0x11c24284810032 0x8400c40358002 0x40238485006a 0x4244802d0022))))) (q (q (q (w 0x1e3a008c00b008e 0x197435482690306 0x441f483eb0d6e 0x40058489079e) (w 0x3407f4011808e 0xbfc399400d8902 0x19c006801b0042 0x1aa2006c4ed0902)) (q (w 0x42448019821e 0x540e586ad008e 0x343f780a70ad2 0x11c000800b0912) (w 0x1c32006c01109da 0x341f483eb0032 0x40058489079e 0xf2c033400d808e))) (q (w 0x19ec008c45109d2 0x1224242800d0ce6 0x2e00080470016 0xfd413484670481) (w 0x2c35c81b10002 0x6c00b05ae 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,434216),(1,6980034645),(2,67),(3,100609676443681),(4,14295179351),(5,1761333),(6,116554004357173),(7,11073994836),(8,15503909065),(9,70124560519167615516966952),(10,14631420108),(11,8560136017097305792564),(14,15503646772),(15,13153763368),(17,1071983719337328692),(18,69826169716801),(19,468400752277372933),(20,4685950429613940809781),(21,14362001460),(23,55011437891643757809811497),(24,122105418783585388707782694),(25,571992890830921775),(34,954863183070994486),(35,983093),(36,1416262035217472893586792406134290453312667689),(37,35893516918730857462395918892006711334),(41,50583239294995),(42,117659958976566),(47,262472608211071987804788867116),(48,9798992004),(51,135254360293577),(54,3837386678228132069383),(55,9195003944),(60,1745097),(61,1491011),(63,12617670708),(65,11073388584),(68,4685909879623900274705),(72,74357129228999522687541286),(74,8375290240454929866793),(76,135252212564140),(78,30239120072723),(81,14228062295),(85,118209782120500),(90,116554742865984),(92,712789),(96,10000425012),(99,10000310324),(100,32038969428723673919160326),(101,14295408692),(103,74356907868128919067779192),(107,11007057972),(108,12483674284),(115,7933005263189998239796),(116,9798975495),(118,117654053109845),(119,171519927166718675446301482841313359970336),(120,138000387440692),(121,544994385696464934),(122,4685968447310448222249),(126,127008224501973),(130,117110202761270),(132,999899184512630926),(135,53332018733109),(137,15502573608),(143,53332421566529),(147,8486168873178543849544),(151,53332622778385),(155,8781690628811397709876),(156,14362288235),(157,118761685901447),(160,12685000756),(162,11611185204),(163,11074052148),(164,774709854475821097),(172,117110606323764),(173,15503564852),(174,122408425186410817879818305),(175,1908776),(176,1035942826683719814),(177,14832804046),(181,12483698833),(187,968384434159108228),(188,1035927981061619753),(189,70126183859667699789512744),(190,117661972889672),(191,51682885427219),(194,572010485164662857),(199,11879702568),(205,118211795263540),(207,118761014763656),(213,117661972103232),(215,981902380739707084),(216,14363033726),(220,1753184),(221,9076770979995400061060),(225,118211795853364),(230,1040450275608510599),(232,116556689055837),(239,135252212572212),(240,554003234286264358),(241,8560329705973458854023),(243,9076816019291618295955),(250,13490487460),(279,21103644531930654356122563617545666566),(283,846774597487591476),(294,12752183462),(299,127008425803976),(301,126458199482470),(304,13758963876),(306,15168250020),(320,12685107252),(332,15503827145),(335,122610379292876),(339,70126220505421030774784055),(346,21103644608691097889752363336064270377),(363,14363033664),(366,126451958202455),(374,172881056634407381060016889311419118747680),(376,3837359656632179826705),(377,936844940499099784),(378,12027664488512367419398),(381,14430101705),(382,1108012517094449353),(404,4464575975085928947734),(411,118207835955252),(412,131406136795343),(422,32039928803546089866297350),(424,122609976647877),(442,103366375276596),(446,118211795779636),(448,124807187562548),(451,124805576818740),(466,120960709206068),(484,135800693096500),(488,1892516),(504,512560070679870683213390626860),(537,1035946675040731152),(546,6161680951611394547785),(560,571992889958408224),(595,572010483352567863),(647,391843407506776071),(651,1769950938648330244),(652,1819512527936528430),(656,1823994134176776196),(671,3350807),(680,571987392802971689),(682,14905446628855638204448),(687,15503794372),(715,53331481927712),(718,936860884424458385),(721,572010484829118496),(722,35737148137504),(745,1892548),(765,119860593524856),(845,121502545199169),(907,999917878962102407),(939,571992890495352870),(951,572008833883758630),(955,53332421550148),(964,53332622876704),(966,69825498669088),(974,53330676531260),(1003,97311141642272),(1006,3837386668332997222436),(1009,8597155632980245651604),(1015,1035937873579024425),(1027,14765490299),(1040,118761685901510),(1049,468430992672219143),(1052,69825297129531),(1056,108312969494662),(1073,14765490363),(1074,972895730703843448),(1080,122408425186410819356295234),(1083,122609976574016),(1098,53332622876737),(1099,515044718053547161498277707908),(1112,14765490355),(1138,1108004270019068111),(1139,118760745894033),(1149,38387195238940657437827113),(1155,38387232159450402621153321),(1172,4058752127205888040982),(1187,38387232159441056772317225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613066 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1e435580290ced 0x2c0dc86b90d96 0xb5a00cc00b0da2 0x641da81b9021e) (w 0x11c00480198016 0x168c02f84468037 0x9ec08b80330b4a 0x10ac41c86bf000a)) (q (w 0x1b14000800b0372 0xe00c80030036 0x6c001800b0355 0x3600d800c8007) (w 0x143c0bf822f0191 0x1544006842b054e 0x96c09c8481000a 0x6c40008003090a))) (q (q (w 0x83c023800b0036 0x11c00580550372 0xc244817c801b 0x2c023801b0002) (w 0x13e40f385008033 0x21040d781c90446 0xf4417e82d90292 0x13ac00d82990abe)) (q (w 0x64006845103c6 0x4242800b04b6 0x60018481008e 0x20c0af838708ad) (w 0x55402540038002 0xb8c410400b851a 0xed40828127128e 0xe940b183e90196)))) (q (q (q (w 0x146415a400d8002 0x943c6815d0033 0x34225838908c2 0x10341e78005022e) (w 0x1fbc1d2816306ce 0x13fc11b400d8002 0x3400788e509b2 0xe9c1f480cb076a)) (q (w 0x3600083a502c6 0x474043859d0211 0xbc42e8839506a2 0xc3f7800d0ce6) (w 0x70c03c80cb01fa 0xb0c1d28163083a 0x2392006c00106fa 0xfa406580830792))) (q (q (w 0x1b4a007c001074e 0x19e433186db0016 0x10741f480fd001a 0x41d28163001e) (w 0x73418281ba801b 0x2ac006400f89d2 0x130a006c0010196 0x9c411b87e30fae)) (q (w 0x5842538001051a 0xe9c08b88650276 0x239419c84d90d02 0x1e406586ed0cd6) (w 0xe940b1800f0386 0x41f483a70336 0x3447284ed0db2 0xfa41d383a502c6))))) (q (q (q (q (w 0x9c28b400d8002 0x354024853703e6 0x92c17782150142 0x5544a384b10eae) (w 0x122400280f5095e 0x24015400f851a 0xa004c001001a 0x129a001c0010196)) (q (w 0x9d41f8401b84e2 0x36420c841104fa 0x13ec22382ab0bf6 0x1a6c00d850109f2) (w 0x56c2e982db022e 0xa3421580050dc2 0x400188fb0dca 0xa14222824c8037))) (q (q (w 0x7437084870f3a 0x56413880010856 0x1e435a801b0cd6 0x1b3c37680010006) (w 0x3400486810372 0x26000802a8007 0x182006c18f0025 0xec0c780130182)) (q (w 0xe041c381410502 0x57c0418457003e 0x1bc0bd40138002 0x12143ee401b80c2) (w 0x1aa400786bc803b 0x19a00fc6c50d7e 0x86132826109aa 0xbd406a853f0b15)))) (q (q (q (w 0x12bc23182171066 0x3c4a387570496 0x94146815501ea 0x45c0ae8554804b) (w 0x742014c6af004f 0x25422d402b8006 0x3bc3bb82c30626 0x45c44a844b06d6)) (q (w 0x1adc24486e90056 0xb643180d88057 0x165c3c684610031 0x5da00cc11702ba) (w 0xb6406783e1066e 0x9840fa84d509c2 0xce00083eb04ca 0x9a01ac0890bc1))) (q (q (w 0xcc201bc6b50dca 0x37c1cc80c102ee 0x6240fc80590bc6 0x12140aa800b003a) (w 0x10ca01cc00107d6 0x51c01c86e30112 0x125c1f580210262 0xba01cc0010022)) (q (w 0x30403f88e704e2 0x8438b814700c2 0x197c08b87890846 0x400183eb0072) (w 0x1fbc012802a805f 0xae00183d1003e 0xa636e80290dc5 0x14a015c3d10056)))))) (q (q (q (q (q (w 0x1b402e8521013a 0xc401281d10d6e 0x55400e80f30312 0x7601487ef003e) (w 0x8c25c81410059 0x4c40a2801d04ae 0xbc001807b0056 0x61400c401d8002)) (q (w 0x199c336865d008a 0x1ec001802f003a 0x39c08e80348033 0x401986ed028e) (w 0x7401b86ec803b 0x4c03d80190cd6 0x7ac1aa88968033 0xab44388145028e))) (q (q (w 0x105c08b8555002e 0xe64179814101da 0x474146849700ea 0x1b4433080890bb2) (w 0xc35c80130d96 0x5e000801900f6 0x1b4400b80270d55 0x1ec00c86610d96)) (q (w 0x3400d40178026 0xe0406b81410502 0x57c041811308ae 0x3ac19b400d8002) (w 0x5443b871700c2 0x51c0c48059033e 0x55417d80210262 0x441f5867b090a)))) (q (q (q (w 0xc05a40158002 0x78428282448033 0x3a41a6401b8992 0x405780c70182) (w 0xb0c04883b8803b 0x116c1b1829f003f 0x8dc26c84e31162 0x5e2010c0010006)) (q (w 0x21417981e900ca 0x12b41c185d102d6 0x110c09782850222 0x6c3b787890a16) (w 0x6e244867b02aa 0xe1c1e4801f08b5 0xa0400d84230002 0x19ec0aa80210282))) (q (q (w 0x640c2801d07a2 0x19d4339867d0912 0x110a00dc0010006 0x92c19485090632) (w 0x145c29b80d51252 0x6241a6805d013a 0x614244815500da 0x5040788500803f)) (q (w 0x19ec09b82570972 0x7400d8131003e 0x19cc33e8019030a 0x3432b80150cea) (w 0x403d80030d06 0x5c34080170012 0x5e15382dc802b 0x5a00cc28d120e))))) (q (q (q (q (w 0xa3424b8019090a 0xb742458018802f 0x5c0be88fb0912 0xf3c02a83cf0006) (w 0xc1e7800d0362 0xc0514017802a 0x19d200bc017002a 0x5c00a80030172)) (q (w 0x5400186ba802b 0x660008144802f 0x50200dc00106e9 0x4003401d8002) (w 0x7e00081de800f 0x1b62000c0010045 0x1ab2005c3eb0016 0x2c36a86d9001e))) (q (q (w 0x5400b80b90372 0x2e00a8679001a 0x2e00580150db5 0x12e4286801d100d) (w 0xc0008257095a 0x19e436d8011051a 0x2c00a86d30372 0x400a86628003)) (q (w 0x6c00c80988003 0x4276801f003a 0x47c17640098012 0x169435d842b0b46) (w 0x1afc004800708c2 0x1b1400080030026 0x2405c80050006 0x19d405c80088003)))) (w 0x10006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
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
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2613066 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z1215 120),(R u101 Z2311 101),Z3995⟩,⟨(R (R Z326 u5 5) u15 15),(R u126 Z1533 126),Z2647,(R (R Z4076 u96 96) u124 124)⟩,⟨(R (R u14 Z694 14) u142 142),Z1800,(R u126 (R (R Z3209 u118 118) u122 122) 126),(R (R u14 Z694 14) u142 142)⟩,⟨Z992,(R u101 Z1998 101),Z3641,Z992⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1274 121),(R (R Z2377 u78 78) u112 112),Z4017⟩,⟨(R u1 Z420 1),Z1608,(R u37 (R u21 Z2716 21) 37),(R Z4097 u124 124)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1842 u44 44) u164 164),Z3325,(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1041 u92 92),(R u57 Z2074 57),Z3756,(R Z1041 u92 92)⟩⟩,⟨⟨(R u1 Z90 1),Z1355,Z2444,Z4036⟩,⟨(R u76 Z488 76),(R u101 (R u65 Z1704 65) 101),(R u128 (R u120 Z2903 120) 128),Z4119⟩,⟨(R u114 Z924 114),(R u37 (R Z1888 u5 5) 37),Z3445,(R u114 Z924 114)⟩,⟨(R u21 Z1079 21),Z2154,Z3868,(R u21 Z1079 21)⟩⟩,⟨⟨(R Z162 u12 12),(R u21 Z1462 21),Z2600,Z4055⟩,⟨(R (R u76 (R Z616 u75 75) 76) u92 92),Z1760,(R u121 Z2942 121),(R Z4151 u124 124)⟩,⟨Z962,(R u101 Z1933 101),Z3521,Z962⟩,⟨(R u85 Z1167 85),(R Z2220 u75 75),(R Z3915 u124 124),(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u120 Z1227 120),(R u101 Z2322 101),(R Z3999 u112 112)⟩,⟨(R Z349 u69 69),Z1557,Z2667,Z4081⟩,⟨(R u79 (R Z772 u75 75) 79),Z1811,Z3231,(R u79 (R Z772 u75 75) 79)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2022,Z3649,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z39 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2387,Z4021⟩,⟨(R u65 Z441 65),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u101 (R u85 Z2745 85) 101),Z4103⟩,⟨(R u85 (R u65 Z862 65) 85),Z1853,Z3351,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1050 21),(R u121 Z2096 121),Z3773,(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4040⟩,⟨(R u76 Z500 76),Z1727,(R u57 Z2925 57),Z4126⟩,⟨Z930,(R u101 Z1894 101),Z3489,Z930⟩,⟨(R u85 Z1107 85),(R Z2167 u122 122),Z3898,(R u85 Z1107 85)⟩⟩,⟨⟨(R u76 Z175 76),(R u85 Z1482 85),Z2613,Z4060⟩,⟨(R u79 Z656 79),Z1772,(R u121 Z3039 121),(R Z4160 u127 127)⟩,⟨Z971,(R u37 Z1959 37),Z3545,Z971⟩,⟨Z1180,(R u76 Z2253 76),Z3983,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 Z1242 57),(R u14 Z2333 14),Z4005⟩,⟨(R Z377 u136 136),Z1566,(R u120 Z2679 120),(R Z4085 u112 112)⟩,⟨Z777,Z1818,(R (R (R Z3236 u59 59) u64 64) u191 191),Z777⟩,⟨Z1018,(R Z2035 u56 56),Z3665,Z1018⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1336 u92 92) u122 122),Z2399,(R Z4025 u112 112)⟩,⟨(R u14 Z465 14),Z1659,Z2824,Z4108⟩,⟨Z883,Z1869,Z3384,Z883⟩,⟨(R u85 Z1060 85),(R u121 Z2109 121),Z3822,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1390 u75 75) u92 92),(R u121 (R u114 Z2516 114) 121),Z4045⟩,⟨Z532,(R u114 Z1750 114),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4132 u127 127)⟩,⟨Z943,(R u101 Z1901 101),Z3498,Z943⟩,⟨(R u21 Z1130 21),Z2188,(R Z3903 u96 96),(R u21 Z1130 21)⟩⟩,⟨⟨(R u76 Z182 76),Z1500,(R (R Z2619 u59 59) u179 179),(R Z4066 u96 96)⟩,⟨(R u14 Z681 14),Z1782,(R u57 Z3117 57),(R u14 Z681 14)⟩,⟨Z982,(R u37 Z1970 37),Z3557,Z982⟩,⟨Z1190,(R u37 Z2278 37),(R Z3987 u96 96),Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1256,(R u14 Z2344 14),(R Z4011 u124 124)⟩,⟨Z405,(R Z1579 u15 15),(R u120 (R u114 Z2686 114) 120),Z4091⟩,⟨Z797,Z1825,Z3320,Z797⟩,⟨(R Z1037 u92 92),(R u120 Z2056 120),Z3689,(R Z1037 u92 92)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1340 u92 92) u122 122),(R u79 Z2426 79),(R Z4031 u124 124)⟩,⟨(R u14 Z477 14),(R u37 (R u1 Z1678 1) 37),(R u120 Z2839 120),Z4114⟩,⟨(R Z906 u50 50),(R u37 Z1875 37),Z3425,(R Z906 u50 50)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3854,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z141,(R u21 Z1449 21),(R (R u114 Z2591 114) u122 122),Z4051⟩,⟨(R (R u76 (R Z612 u75 75) 76) u92 92),(R u114 Z1754 114),(R u121 Z2938 121),(R (R Z4138 u112 112) u124 124)⟩,⟨Z954,(R u37 Z1907 37),Z3505,Z954⟩,⟨(R u21 Z1144 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3908,(R u21 Z1144 21)⟩⟩,⟨⟨Z247,Z1511,Z2643,(R (R Z4070 u96 96) u112 112)⟩,⟨(R u14 Z689 14),Z1791,(R u126 (R u121 Z3137 121) 126),(R u14 Z689 14)⟩,⟨Z986,(R u101 Z1986 101),Z3613,Z986⟩,⟨Z1199,(R u37 Z2296 37),Z3991,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z1218 120),(R u101 Z2316 101),Z3996⟩,⟨(R u79 Z331 79),(R u126 Z1544 126),Z2655,(R (R Z4078 u96 96) u127 127)⟩,⟨(R (R u14 Z695 14) u142 142),Z1801,Z3225,(R (R u14 Z695 14) u142 142)⟩,⟨Z993,Z2011,Z3642,Z993⟩⟩,⟨⟨(R u1 Z36 1),(R u121 Z1277 121),Z2382,Z4018⟩,⟨(R Z429 u137 137),Z1614,(R u37 (R u21 Z2719 21) 37),(R Z4098 u124 124)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1843 u44 44) u164 164),Z3326,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1044 21),(R u57 Z2076 57),Z3765,(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1358,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4037⟩,⟨(R u76 Z489 76),Z1712,(R u120 (R Z2908 u118 118) 120),(R Z4121 u124 124)⟩,⟨(R u114 Z925 114),(R u101 Z1889 101),Z3446,(R u114 Z925 114)⟩,⟨(R u21 Z1081 21),Z2158,Z3870,(R u21 Z1081 21)⟩⟩,⟨⟨(R Z163 u12 12),(R u21 Z1467 21),Z2606,(R Z4056 u112 112)⟩,⟨(R (R u76 Z617 76) u92 92),Z1765,(R u121 Z2943 121),(R Z4153 u127 127)⟩,⟨Z967,(R u101 Z1936 101),Z3522,Z967⟩,⟨(R u85 Z1168 85),(R Z2221 u75 75),(R Z3917 u127 127),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R Z1229 u96 96),Z2325,(R Z4000 u112 112)⟩,⟨Z372,Z1558,(R u120 (R u114 Z2674 114) 120),Z4082⟩,⟨(R u79 (R Z773 u75 75) 79),Z1813,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u79 (R Z773 u75 75) 79)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2026,Z3651,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z42 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2388,Z4022⟩,⟨(R u65 Z450 65),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u101 (R u85 Z2746 85) 101),Z4104⟩,⟨(R u85 (R u65 Z868 65) 85),Z1865,Z3357,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1052 21),(R u121 Z2100 121),Z3774,(R u21 Z1052 21)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4041 u112 112)⟩,⟨(R u76 Z501 76),(R Z1735 u50 50),(R u57 Z2926 57),Z4127⟩,⟨Z936,(R u101 Z1895 101),Z3491,Z936⟩,⟨(R u85 Z1108 85),(R Z2168 u122 122),Z3900,(R u85 Z1108 85)⟩⟩,⟨⟨(R u76 Z176 76),(R u85 Z1487 85),(R (R Z2615 u59 59) u179 179),(R Z4062 u124 124)⟩,⟨(R u79 Z657 79),Z1773,(R u121 Z3040 121),(R Z4161 u127 127)⟩,⟨Z972,(R u37 Z1960 37),Z3546,Z972⟩,⟨Z1182,(R u76 Z2258 76),Z3984,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 Z1245 57),(R u14 Z2336 14),Z4006⟩,⟨Z400,Z1571,(R u120 Z2680 120),(R Z4086 u112 112)⟩,⟨(R u14 Z791 14),Z1819,Z3317,(R u14 Z791 14)⟩,⟨Z1021,(R u120 Z2043 120),Z3666,Z1021⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1337 u92 92) u122 122),(R Z2406 u15 15),Z4027⟩,⟨(R u14 Z466 14),(R u37 (R u1 Z1666 1) 37),(R Z2829 u56 56),Z4109⟩,⟨Z894,Z1870,Z3385,Z894⟩,⟨(R u85 Z1064 85),Z2112,Z3823,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1391 u75 75) u92 92),(R u114 Z2583 114),(R Z4047 u124 124)⟩,⟨(R (R Z533 u12 12) u15 15),Z1751,(R u121 Z2935 121),(R Z4134 u112 112)⟩,⟨Z944,(R u101 (R Z1904 u69 69) 101),Z3500,Z944⟩,⟨(R u21 Z1131 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3904,(R u21 Z1131 21)⟩⟩,⟨⟨(R u76 Z184 76),Z1501,Z2639,(R Z4067 u96 96)⟩,⟨(R u14 Z683 14),Z1785,(R u57 Z3118 57),(R u14 Z683 14)⟩,⟨Z983,(R u37 Z1971 37),Z3560,Z983⟩,⟨Z1193,(R u37 Z2281 37),(R Z3988 u96 96),Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z1265 121),(R u14 Z2347 14),(R Z4012 u124 124)⟩,⟨Z406,(R u79 Z1591 79),(R u114 Z2689 114),Z4092⟩,⟨(R (R Z802 u12 12) u15 15),Z1831,Z3321,(R (R Z802 u12 12) u15 15)⟩,⟨Z1038,Z2064,Z3690,Z1038⟩⟩,⟨⟨(R u65 Z70 65),Z1341,(R (R Z2429 u112 112) u127 127),(R Z4033 u127 127)⟩,⟨(R u14 Z478 14),(R u101 (R u65 Z1692 65) 101),(R u120 Z2842 120),(R Z4115 u112 112)⟩,⟨(R Z908 u50 50),(R u37 Z1876 37),Z3427,(R Z908 u50 50)⟩,⟨Z1076,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3865,Z1076⟩⟩,⟨⟨Z151,(R u21 Z1452 21),(R (R (R u114 Z2592 114) u118 118) u122 122),Z4052⟩,⟨(R u76 (R Z613 u75 75) 76),(R u114 Z1755 114),(R u121 Z2939 121),(R (R Z4140 u112 112) u127 127)⟩,⟨Z956,(R u37 Z1910 37),Z3506,Z956⟩,⟨(R u85 Z1156 85),Z2217,(R Z3909 u112 112),(R u85 Z1156 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u14 Z1512 14),Z2644,(R Z4072 u96 96)⟩,⟨(R u14 Z690 14),Z1796,(R u126 (R u121 Z3138 121) 126),(R u14 Z690 14)⟩,⟨Z988,(R u101 Z1987 101),Z3632,Z988⟩,⟨(R Z1205 u56 56),(R Z2299 u173 173),Z3992,(R Z1205 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z1221 120),(R u101 Z2317 101),Z3997⟩,⟨(R u79 Z334 79),Z1553,Z2656,Z4079⟩,⟨(R (R u14 Z697 14) u142 142),Z1808,Z3226,(R (R u14 Z697 14) u142 142)⟩,⟨Z995,Z2016,Z3644,Z995⟩⟩,⟨⟨(R u1 Z37 1),Z1288,Z2383,(R Z4019 u96 96)⟩,⟨(R u65 Z437 65),Z1620,(R u37 (R u21 Z2720 21) 37),(R Z4101 u127 127)⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1844 u44 44) u164 164),Z3327,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1046 21),(R u57 Z2080 57),Z3767,(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2457 u44 44) u176 176),Z4038⟩,⟨Z495,Z1723,(R u57 Z2923 57),(R Z4123 u127 127)⟩,⟨(R u114 Z927 114),(R u101 Z1890 101),Z3471,(R u114 Z927 114)⟩,⟨(R u21 Z1082 21),(R Z2164 u122 122),Z3871,(R u21 Z1082 21)⟩⟩,⟨⟨(R u76 Z172 76),(R u85 Z1475 85),Z2607,Z4058⟩,⟨Z618,Z1770,(R u121 Z2944 121),(R Z4156 u124 124)⟩,⟨Z968,(R u101 Z1938 101),Z3524,Z968⟩,⟨(R u85 Z1169 85),(R Z2222 u75 75),Z3981,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1235,Z2329,Z4003⟩,⟨(R Z375 u136 136),Z1560,(R u114 Z2676 114),Z4083⟩,⟨(R u79 (R Z775 u75 75) 79),Z1814,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u79 (R Z775 u75 75) 79)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2029,Z3661,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2390,Z4023⟩,⟨(R Z455 u75 75),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2806,(R Z4105 u112 112)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1866,Z3359,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1057 21),(R u121 Z2102 121),Z3820,(R u21 Z1057 21)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1388 u75 75) u92 92),Z2488,Z4043⟩,⟨(R Z510 u78 78),(R Z1737 u50 50),(R u57 Z2927 57),Z4128⟩,⟨Z941,(R u101 Z1896 101),Z3495,Z941⟩,⟨(R u85 Z1110 85),(R Z2169 u122 122),Z3901,(R u85 Z1110 85)⟩⟩,⟨⟨(R u76 Z178 76),(R u85 Z1488 85),(R (R Z2616 u59 59) u179 179),(R Z4064 u127 127)⟩,⟨(R (R Z669 u69 69) u78 78),Z1774,(R u121 Z3041 121),(R (R Z4166 u124 124) u127 127)⟩,⟨Z979,(R u37 Z1961 37),Z3550,Z979⟩,⟨Z1187,(R u76 Z2264 76),Z3985,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1248 57),Z2340,Z4007⟩,⟨Z403,(R Z1574 u15 15),Z2683,Z4089⟩,⟨(R u14 Z792 14),Z1822,Z3318,(R u14 Z792 14)⟩,⟨Z1022,(R u120 Z2047 120),Z3668,Z1022⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1338 u92 92) u122 122),(R Z2408 u15 15),Z4028⟩,⟨Z469,(R u37 (R u1 Z1672 1) 37),(R Z2830 u56 56),(R Z4111 u124 124)⟩,⟨Z897,(R u37 Z1873 37),Z3417,Z897⟩,⟨(R u85 Z1068 85),Z2117,Z3824,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1392 u75 75) u92 92),(R (R (R u114 Z2588 114) u118 118) u122 122),(R Z4049 u127 127)⟩,⟨(R (R Z534 u12 12) u15 15),(R u114 Z1752 114),(R u121 Z2936 121),(R Z4135 u112 112)⟩,⟨Z945,Z1905,Z3501,Z945⟩,⟨(R u21 Z1133 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3906,(R u21 Z1133 21)⟩⟩,⟨⟨(R u76 Z185 76),(R u14 Z1503 14),Z2641,(R Z4068 u96 96)⟩,⟨(R u14 Z684 14),Z1787,(R u57 Z3124 57),(R u14 Z684 14)⟩,⟨Z984,(R u37 Z1972 37),Z3608,Z984⟩,⟨Z1194,(R u37 Z2284 37),Z3989,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1268 121),(R u126 Z2361 126),(R Z4015 u127 127)⟩,⟨(R u1 Z408 1),(R u79 Z1596 79),(R u120 Z2692 120),Z4093⟩,⟨(R u79 (R u76 Z808 76) 79),(R (R Z1839 u44 44) u164 164),Z3322,(R u79 (R u76 Z808 76) 79)⟩,⟨(R Z1039 u92 92),(R u57 Z2067 57),Z3694,(R Z1039 u92 92)⟩⟩,⟨⟨(R u65 Z71 65),Z1352,Z2437,Z4034⟩,⟨Z479,(R u101 (R u65 Z1698 65) 101),(R Z2858 u127 127),Z4117⟩,⟨Z920,(R u37 Z1878 37),Z3428,Z920⟩,⟨(R u21 Z1077 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3866,(R u21 Z1077 21)⟩⟩,⟨⟨Z157,(R u21 Z1456 21),(R (R (R u114 Z2593 114) u118 118) u122 122),Z4053⟩,⟨(R (R u76 (R Z614 u75 75) 76) u92 92),(R u114 Z1757 114),(R u121 Z2940 121),Z4148⟩,⟨Z957,(R u37 Z1912 37),Z3517,Z957⟩,⟨(R u85 Z1157 85),(R Z2218 u75 75),Z3911,(R u85 Z1157 85)⟩⟩,⟨⟨Z289,(R u14 Z1514 14),Z2645,(R Z4073 u96 96)⟩,⟨(R (R u14 Z692 14) u142 142),Z1797,(R u121 Z3150 121),(R (R u14 Z692 14) u142 142)⟩,⟨Z989,(R u101 Z1995 101),Z3635,Z989⟩,⟨(R Z1206 u56 56),(R u101 Z2304 101),Z3993,(R Z1206 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z1224 120),(R u101 Z2320 101),Z3998⟩,⟨(R u79 Z335 79),Z1554,Z2657,Z4080⟩,⟨(R u79 Z760 79),Z1809,Z3227,(R u79 Z760 79)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2020,Z3645,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z38 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2385,Z4020⟩,⟨(R u65 Z440 65),(R (R Z1627 u28 28) u160 160),(R u101 (R u85 Z2742 85) 101),(R Z4102 u127 127)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1845,Z3328,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1048 21),(R u121 Z2093 121),Z3769,(R u21 Z1048 21)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4039⟩,⟨(R u76 Z499 76),Z1725,(R u57 Z2924 57),(R Z4124 u112 112)⟩,⟨(R u114 Z929 114),(R u101 Z1892 101),Z3488,(R u114 Z929 114)⟩,⟨(R u85 Z1103 85),(R Z2166 u122 122),Z3872,(R u85 Z1103 85)⟩⟩,⟨⟨Z173,(R u85 Z1481 85),Z2610,Z4059⟩,⟨(R (R Z644 u5 5) u15 15),Z1771,(R (R u121 Z2945 121) u122 122),(R Z4157 u124 124)⟩,⟨Z970,Z1958,Z3525,Z970⟩,⟨(R u85 Z1170 85),Z2251,Z3982,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u57 Z1239 57),Z2330,Z4004⟩,⟨(R Z376 u136 136),Z1562,(R u114 Z2677 114),Z4084⟩,⟨(R u79 (R Z776 u75 75) 79),Z1817,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u79 (R Z776 u75 75) 79)⟩,⟨Z1016,(R Z2034 u56 56),Z3663,Z1016⟩⟩,⟨⟨(R u1 Z44 1),Z1319,Z2394,Z4024⟩,⟨Z459,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2823,Z4107⟩,⟨(R u85 (R u65 Z875 65) 85),Z1868,Z3378,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2106 121),Z3821,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1389 u92 92),(R Z2511 u50 50),Z4044⟩,⟨Z528,Z1749,(R u57 Z2928 57),(R Z4130 u124 124)⟩,⟨Z942,(R u101 Z1898 101),Z3496,Z942⟩,⟨Z1129,Z2170,Z3902,Z1129⟩⟩,⟨⟨(R u76 Z181 76),Z1496,(R (R Z2618 u59 59) u179 179),(R Z4065 u96 96)⟩,⟨(R u14 Z672 14),Z1775,Z3105,(R u14 Z672 14)⟩,⟨Z980,(R u37 Z1969 37),Z3551,Z980⟩,⟨Z1188,(R (R Z2270 u112 112) u124 124),Z3986,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1251 57),(R u14 Z2342 14),Z4008⟩,⟨Z404,(R Z1577 u15 15),(R u120 (R u114 Z2685 114) 120),Z4090⟩,⟨(R u14 Z793 14),Z1824,Z3319,(R u14 Z793 14)⟩,⟨(R Z1036 u92 92),(R u120 Z2049 120),Z3670,(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1339 u122 122),(R u79 Z2421 79),Z4029⟩,⟨(R u14 Z476 14),(R u37 (R u1 Z1677 1) 37),(R u120 Z2838 120),(R Z4113 u127 127)⟩,⟨Z900,(R u37 Z1874 37),Z3424,Z900⟩,⟨(R u85 Z1073 85),Z2135,Z3825,(R u85 Z1073 85)⟩⟩,⟨⟨(R Z139 u75 75),(R Z1393 u75 75),(R (R (R u114 Z2589 114) u118 118) u122 122),(R Z4050 u96 96)⟩,⟨(R u76 Z604 76),Z1753,(R u121 Z2937 121),(R Z4136 u112 112)⟩,⟨Z946,(R u37 Z1906 37),Z3503,Z946⟩,⟨(R u21 Z1142 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3907,(R u21 Z1142 21)⟩⟩,⟨⟨(R u76 Z187 76),(R u14 Z1506 14),Z2642,(R Z4069 u96 96)⟩,⟨(R u14 Z687 14),Z1788,(R Z3129 u62 62),(R u14 Z687 14)⟩,⟨Z985,(R u101 Z1985 101),Z3612,Z985⟩,⟨Z1196,(R u37 Z2287 37),Z3990,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1271 121),(R u126 Z2372 126),(R Z4016 u127 127)⟩,⟨(R u1 Z414 1),(R (R Z1601 u96 96) u127 127),Z2700,Z4094⟩,⟨Z830,(R (R Z1840 u44 44) u164 164),Z3323,Z830⟩,⟨(R Z1040 u92 92),(R u57 Z2070 57),Z3752,(R Z1040 u92 92)⟩⟩,⟨⟨Z88,Z1353,Z2439,(R Z4035 u96 96)⟩,⟨(R Z483 u12 12),(R u101 (R u65 Z1703 65) 101),(R u128 (R u120 Z2902 120) 128),Z4118⟩,⟨(R u114 Z922 114),(R u37 Z1879 37),Z3430,(R u114 Z922 114)⟩,⟨(R u21 Z1078 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3867,(R u21 Z1078 21)⟩⟩,⟨⟨Z160,(R u21 Z1458 21),Z2594,Z4054⟩,⟨(R (R u76 (R Z615 u75 75) 76) u92 92),(R u114 Z1758 114),(R u121 Z2941 121),Z4149⟩,⟨Z959,(R u101 Z1932 101),Z3519,Z959⟩,⟨(R u85 Z1166 85),(R Z2219 u75 75),Z3913,(R u85 Z1166 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u14 Z1517 14),Z2646,(R Z4074 u96 96)⟩,⟨(R (R u14 Z693 14) u142 142),Z1799,(R u128 (R u126 Z3200 126) 128),(R (R u14 Z693 14) u142 142)⟩,⟨Z990,(R u101 Z1996 101),Z3639,Z990⟩,⟨Z1214,(R u101 Z2310 101),Z3994,Z1214⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
