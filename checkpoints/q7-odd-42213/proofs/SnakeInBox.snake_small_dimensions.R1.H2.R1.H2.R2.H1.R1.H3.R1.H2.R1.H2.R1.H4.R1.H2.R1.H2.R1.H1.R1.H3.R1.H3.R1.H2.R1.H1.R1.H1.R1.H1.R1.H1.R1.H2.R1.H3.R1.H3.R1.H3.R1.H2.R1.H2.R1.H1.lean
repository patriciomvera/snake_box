import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2580332 : Store4 := (node (node (node (node (node (lf 57349) (lf 32988906012708) (lf 23757373539) (lf 57349)) (node (lf 44533509398537) (lf 1630279) (lf 16712130791) (lf 44533509398537)) (node (lf 119309428072601) (lf 6510223437) (lf 3277089) (lf 119309428072601)) (node (lf 26940786663461) (lf 6376087635) (lf 123156577386536) (lf 26940786663461))) (node (node (lf 13221568645) (lf 409638) (lf 495453140528185382) (lf 13221568645)) (node (lf 46732801122323) (lf 5436383241) (lf 8389615675) (lf 46732801122323)) (node (lf 990895282853150860) (lf 14698602707) (lf 3309873) (lf 990895282853150860)) (node (lf 163831125229612) (lf 12839492374438441861196) (lf 1753174) (lf 163831125229612))) (node (node (lf 13355835527) (lf 1548349) (lf 136904835915945) (lf 13355835527)) (node (lf 99516071190661) (lf 7315529805) (lf 141304224653501) (lf 99516071190661)) (node (lf 15100813457) (lf 990909030104334484) (lf 3293535) (lf 15100813457)) (node (lf 1433647) (lf 16980353237) (lf 1433647) (lf 1433647))) (node (node (lf 92918464454791) (lf 1135011022429913260) (lf 1007667) (lf 92918464454791)) (node (lf 10268893331) (lf 7449731143) (lf 3195139) (lf 10268893331)) (node (lf 810742502202318980) (lf 9076798002144061472918) (lf 92368640737296) (lf 810742502202318980)) (node (lf 3288670225) (lf 1008928926708973774) (lf 3288670225) (lf 3288670225)))) (node (node (node (lf 1204357) (lf 103916265447603) (lf 15906414757) (lf 1204357)) (node (lf 7674638256168252833928) (lf 5839052807) (lf 141303956185305) (lf 7674638256168252833928)) (node (lf 7969822190145161576584) (lf 123709085556881) (lf 3326245) (lf 7969822190145161576584)) (node (lf 468396903785332744) (lf 14967070875) (lf 123157382692916) (lf 468396903785332744))) (node (node (lf 13221666949) (lf 101716973658265) (lf 9076870068535266394278) (lf 13221666949)) (node (lf 46732801122309) (lf 57179973910536) (lf 16980598971) (lf 46732801122309)) (node (lf 999903581619536014) (lf 46734814781461) (lf 3211591) (lf 999903581619536014)) (node (lf 3288703013) (lf 15101305051) (lf 1835104) (lf 3288703013))) (node (node (lf 7305658333200028598407) (lf 4094074925) (lf 200118431744044) (lf 7305658333200028598407)) (node (lf 14295408773) (lf 14027432133) (lf 1139548160517701820) (lf 14295408773)) (node (lf 1351717) (lf 51682885648454) (lf 3342691) (lf 1351717)) (node (lf 7449468967) (lf 6510338135) (lf 7449468967) (lf 7449468967))) (node (node (lf 92919001325701) (lf 491552) (lf 67076786634802) (lf 92919001325701)) (node (lf 118207768879239) (lf 4058707078566841466894) (lf 3293443) (lf 118207768879239)) (node (lf 2751782919) (lf 119311441764505) (lf 1179664) (lf 2751782919)) (node (lf 1466419) (lf 53332622934096) (lf 1466419) (lf 1466419)))) (node (node (node (lf 1409359877) (lf 103916265447589) (lf 129757540286628) (lf 1409359877)) (node (lf 10134659219) (lf 12027736550504854511622) (lf 1153058410315186392) (lf 10134659219)) (node (lf 1794203) (lf 5839167571) (lf 3326247) (lf 1794203)) (node (lf 128105521225897) (lf 53332555817045) (lf 117661971955796) (lf 128105521225897))) (node (node (lf 2617319431) (lf 101716906541208) (lf 9076870067985174806694) (lf 2617319431)) (node (lf 99516071190675) (lf 181425459019852) (lf 68727664902236) (lf 99516071190675)) (node (lf 6509830169) (lf 46734747664404) (lf 3244363) (lf 6509830169)) (node (lf 7315234853) (lf 123709890928845) (lf 2031736) (lf 7315234853))) (node (node (lf 2751537159) (lf 11658900734477227950124) (lf 1957999) (lf 2751537159)) (node (lf 1677910035) (lf 15906480325) (lf 999518) (lf 1677910035)) (node (lf 1315079681447600132) (lf 119311441748167) (lf 3211631) (lf 1315079681447600132)) (node (lf 12819226791) (lf 12913153249393756520526) (lf 12819226791) (lf 12819226791))) (node (node (lf 13758505101) (lf 5704884293) (lf 2023603) (lf 13758505101)) (node (lf 18143619768341) (lf 14966972615) (lf 3178773) (lf 18143619768341)) (node (lf 6912532487) (lf 136904298930389) (lf 123155503644696) (lf 6912532487)) (node (lf 483379) (lf 141302345490649) (lf 483379) (lf 483379)))) (node (node (node (lf 4630683653) (lf 828761849185206420) (lf 61029808136231) (lf 4630683653)) (node (lf 7748434236364146507923) (lf 127008023044231) (lf 1153058409375531192) (lf 7748434236364146507923)) (node (lf 14832377997) (lf 5839151123) (lf 3260715) (lf 14832377997)) (node (lf 8560118005452542083208) (lf 68725987057749) (lf 136353669906516) (lf 8560118005452542083208))) (node (node (lf 4765048839) (lf 12685107355) (lf 7047274537) (lf 4765048839)) (node (lf 117110136283283) (lf 14631420108) (lf 141304224768237) (lf 117110136283283)) (node (lf 1319057) (lf 119311307415701) (lf 3178845) (lf 1319057)) (node (lf 11611185293) (lf 15101305037) (lf 11611185293) (lf 11611185293))) (node (node (lf 22541666230281) (lf 12685058221) (lf 131407143362735) (lf 22541666230281)) (node (lf 5838675991) (lf 1695823) (lf 17249042656) (lf 5838675991)) (node (lf 12148088997) (lf 9076798002144061571270) (lf 3342703) (lf 12148088997)) (node (lf 16040452239) (lf 15101321431) (lf 16040452239) (lf 16040452239))) (node (node (lf 11745239183) (lf 14295867589) (lf 1859795) (lf 11745239183)) (node (lf 17593863946248) (lf 16040714383) (lf 3277079) (lf 17593863946248)) (node (lf 127004935774343) (lf 1008925627905638552) (lf 138548666662936) (lf 127004935774343)) (node (lf 12550824083) (lf 9445746397716005191840) (lf 12550824083) (lf 12550824083))))) (node (node (node (node (lf 155653) (lf 32988906012692) (lf 1892579) (lf 155653)) (node (lf 7674638247921714299016) (lf 5839118407) (lf 16712130775) (lf 7674638247921714299016)) (node (lf 6789122479188201341064) (lf 53331750395921) (lf 3178789) (lf 6789122479188201341064)) (node (lf 22542605918217) (lf 14967087323) (lf 1376296) (lf 22542605918217))) (node (node (lf 11074117765) (lf 409622) (lf 128108608413863) (lf 11074117765)) (node (lf 29138736029701) (lf 57179973926980) (lf 1007707) (lf 29138736029701)) (node (lf 855771900466610318) (lf 14430134419) (lf 3277117) (lf 855771900466610318)) (node (lf 1433773) (lf 12839492372788973043788) (lf 136353804124246) (lf 1433773))) (node (node (lf 11208417415) (lf 4094124085) (lf 16712016041) (lf 11208417415)) (node (lf 117108257235077) (lf 6241755205) (lf 1153060609606910172) (lf 117108257235077)) (node (lf 10805780625) (lf 990910679573102740) (lf 3318163) (lf 10805780625)) (node (lf 3288719399) (lf 16980353229) (lf 3288719399) (lf 3288719399))) (node (node (lf 92919001325703) (lf 12819316910) (lf 811091) (lf 92919001325703)) (node (lf 118207768879251) (lf 5302181903) (lf 3227907) (lf 118207768879251)) (node (lf 1368103) (lf 9076798001593970114710) (lf 116557896908816) (lf 1368103)) (node (lf 11215841098488869093392) (lf 1843297) (lf 11215841098488869093392) (lf 11215841098488869093392)))) (node (node (node (lf 1204359) (lf 101716973740197) (lf 129757943185604) (lf 1204359)) (node (lf 1204243) (lf 6912794631) (lf 141303956185273) (lf 1204243)) (node (lf 7969822190145161560200) (lf 123159329751244) (lf 3211559) (lf 7969822190145161560200)) (node (lf 468400752277372936) (lf 16846119067) (lf 126455917625396) (lf 468400752277372936))) (node (node (lf 13221798021) (lf 136901614280873) (lf 8781695141208057757862) (lf 13221798021)) (node (lf 10182836929063844724740) (lf 647245) (lf 138555311210682) (lf 10182836929063844724740)) (node (lf 999903581216882830) (lf 51132995510293) (lf 3227975) (lf 999903581216882830)) (node (lf 4094042157) (lf 139103053766869) (lf 138553498501216) (lf 4094042157))) (node (node (lf 1122313) (lf 8389107765) (lf 16980484301) (lf 1122313)) (node (lf 14295670933) (lf 14832771277) (lf 1153060608667254972) (lf 14295670933)) (node (lf 29140078370853) (lf 51682885648406) (lf 3178861) (lf 29140078370853)) (node (lf 495422350444249102) (lf 6510338127) (lf 495422350444249102) (lf 495422350444249102))) (node (node (lf 92919001391241) (lf 393248) (lf 2056439) (lf 92919001391241)) (node (lf 14429642899) (lf 14027448519) (lf 3318163) (lf 14429642899)) (node (lf 6912548903) (lf 136904298930391) (lf 92369177608216) (lf 6912548903)) (node (lf 434227) (lf 53332622934048) (lf 434227) (lf 434227)))) (node (node (node (lf 2483101701) (lf 101716973625493) (lf 129757942939812) (lf 2483101701)) (node (lf 10403094675) (lf 127008023109831) (lf 1153058410315186360) (lf 10403094675)) (node (lf 14698111123) (lf 6107603027) (lf 3162411) (lf 14698111123)) (node (lf 128105521160329) (lf 68725987057755) (lf 123159530176596) (lf 128105521160329))) (node (node (lf 4764803079) (lf 136351858458792) (lf 1908841) (lf 4764803079)) (node (lf 117108257235091) (lf 1695949) (lf 68727664902204) (lf 117108257235091)) (node (lf 6509830161) (lf 50583239688212) (lf 3260747) (lf 6509830161)) (node (lf 7315365933) (lf 139103322218709) (lf 2064508) (lf 7315365933))) (node (node (lf 13745036271621) (lf 12685107381) (lf 7449927759) (lf 13745036271621)) (node (lf 47830433718291) (lf 13758931085) (lf 901214) (lf 47830433718291)) (node (lf 99517413531813) (lf 122610110881991) (lf 3244399) (lf 99517413531813)) (node (lf 11745419407) (lf 123710025195735) (lf 11745419407) (lf 11745419407))) (node (node (lf 918828891648401540) (lf 5167947781) (lf 2056419) (lf 918828891648401540)) (node (lf 13745439023113) (lf 16040714439) (lf 3326229) (lf 13745439023113)) (node (lf 10847144907794660253702) (lf 123709622493337) (lf 126454038577176) (lf 10847144907794660253702)) (node (lf 417811) (lf 141302345474209) (lf 417811) (lf 417811)))) (node (node (node (lf 4630814725) (lf 846776247694688404) (lf 495453140528414790) (lf 4630814725)) (node (lf 1220629) (lf 117661570228358) (lf 2056315) (lf 1220629)) (node (lf 990879889287708812) (lf 14430150867) (lf 3309867) (lf 990879889287708812)) (node (lf 8560118009301034123400) (lf 68725987057741) (lf 138552693194836) (lf 8560118009301034123400))) (node (node (lf 10134560903) (lf 12819325083) (lf 8121032745) (lf 10134560903)) (node (lf 10268876933) (lf 1679437) (lf 141304224768189) (lf 10268876933)) (node (lf 1843361) (lf 990910679573217476) (lf 3277149) (lf 1843361)) (node (lf 15906218149) (lf 16980386013) (lf 15906218149) (lf 15906218149))) (node (node (lf 1677860873) (lf 139100905971885) (lf 16040706222) (lf 1677860873)) (node (lf 5838659603) (lf 6376005711) (lf 17249009888) (lf 5838659603)) (node (lf 11342749829) (lf 8191327264458147414166) (lf 3252619) (lf 11342749829)) (node (lf 1450033) (lf 15101321423) (lf 1450033) (lf 1450033))) (node (node (lf 13892722831) (lf 13758931077) (lf 1859763) (lf 13892722831)) (node (lf 17593863929864) (lf 1712209) (lf 3293463) (lf 17593863929864)) (node (lf 127005338427527) (lf 6376104027) (lf 98967321215016) (lf 127005338427527)) (node (lf 102266662445202) (lf 9445746397716005126304) (lf 102266662445202) (lf 102266662445202))))) (node (node (node (node (lf 141838207991812) (lf 29140413874196) (lf 15906709701) (lf 141838207991812)) (node (lf 7674638256168252850316) (lf 6912860231) (lf 16577781975) (lf 7674638256168252850316)) (node (lf 7969714099905612644488) (lf 6510223377) (lf 3227941) (lf 7969714099905612644488)) (node (lf 216195324652584968) (lf 16846135515) (lf 138549740404776) (lf 216195324652584968))) (node (node (lf 13221601413) (lf 3355754518) (lf 127008828350631) (lf 13221601413)) (node (lf 46730922074117) (lf 57179302821896) (lf 1007675) (lf 46730922074117)) (node (lf 999887088542466190) (lf 981902380739747986) (lf 3350935) (lf 999887088542466190)) (node (lf 1532079) (lf 123709890978005) (lf 138552827412566) (lf 1532079))) (node (node (lf 13355901063) (lf 8389107771) (lf 136355080093864) (lf 13355901063)) (node (lf 117110136316053) (lf 7315497029) (lf 1153060609606910140) (lf 117110136316053)) (node (lf 15100813465) (lf 1761367) (lf 3342687) (lf 15100813465)) (node (lf 7449485359) (lf 1826911) (lf 7449485359) (lf 7449485359))) (node (node (lf 84122371432581) (lf 4094042145) (lf 811059) (lf 84122371432581)) (node (lf 10268893319) (lf 7449862223) (lf 3252619) (lf 10268893319)) (node (lf 3154452519) (lf 123709622509781) (lf 117657408552976) (lf 3154452519)) (node (lf 97318524493969) (lf 53332690051105) (lf 97318524493969) (lf 97318524493969)))) (node (node (node (lf 9798992004) (lf 101716973740181) (lf 129757943185572) (lf 9798992004)) (node (lf 1543675923) (lf 56630687948871) (lf 141303956054201) (lf 1543675923)) (node (lf 1269907) (lf 114912791199888) (lf 3227943) (lf 1269907)) (node (lf 468400752277356552) (lf 9224371956933029675162) (lf 1474612) (lf 468400752277356552))) (node (node (lf 1105927) (lf 136901614280857) (lf 9076843046387410583718) (lf 1105927)) (node (lf 10182981044251920580612) (lf 745549) (lf 2072701) (lf 10182981044251920580612)) (node (lf 1318945) (lf 50583239802948) (lf 3162443) (lf 1318945)) (node (lf 7315267629) (lf 14832853205) (lf 1884262) (lf 7315267629))) (node (node (lf 22541666164743) (lf 8389107757) (lf 16980484269) (lf 22541666164743)) (node (lf 117110136283269) (lf 15906513101) (lf 8188182622) (lf 117110136283269)) (node (lf 29139809902597) (lf 47834259308566) (lf 3244397) (lf 29139809902597)) (node (lf 11879702695) (lf 6376087639) (lf 11879702695) (lf 11879702695))) (node (node (lf 756688309476966532) (lf 4026925088) (lf 2023651) (lf 756688309476966532)) (node (lf 14429642887) (lf 14966989007) (lf 3326211) (lf 14429642887)) (node (lf 56627600613383) (lf 123709622509721) (lf 116558433779736) (lf 56627600613383)) (node (lf 3959857203) (lf 53332622835744) (lf 3959857203) (lf 3959857203)))) (node (node (node (lf 4630585349) (lf 846777897163571364) (lf 1892455) (lf 4630585349)) (node (lf 12013707411) (lf 118211393151111) (lf 1153058410315055288) (lf 12013707411)) (node (lf 12684845205) (lf 5704933395) (lf 3195179) (lf 12684845205)) (node (lf 8560118009301034123428) (lf 68725718605909) (lf 126458065109076) (lf 8560118009301034123428))) (node (node (lf 2617434119) (lf 136351858360472) (lf 8121032807) (lf 2617434119)) (node (lf 12147925139) (lf 1794253) (lf 68727664771132) (lf 12147925139)) (node (lf 1297089471455625232) (lf 121510330785989) (lf 3293515) (lf 1297089471455625232)) (node (lf 15906250925) (lf 15101305045) (lf 138555109113976) (lf 15906250925))) (node (node (lf 22541666164741) (lf 139100906021045) (lf 7449927727) (lf 22541666164741)) (node (lf 1677910023) (lf 15906611405) (lf 141304224751841) (lf 1677910023)) (node (lf 11611218085) (lf 119311441649815) (lf 3285391) (lf 11611218085)) (node (lf 16040452263) (lf 15101321435) (lf 16040452263) (lf 16040452263))) (node (node (lf 9731956871) (lf 5704818693) (lf 2056403) (lf 9731956871)) (node (lf 17593863946260) (lf 13893165199) (lf 3211543) (lf 17593863946260)) (node (lf 96218610196615) (lf 136903762026649) (lf 1245208) (lf 96218610196615)) (node (lf 12550840499) (lf 141302345441441) (lf 12550840499) (lf 12550840499)))) (node (node (node (lf 10000343173) (lf 846777897163456660) (lf 495453140528414758) (lf 10000343173)) (node (lf 29138736029715) (lf 126457663250566) (lf 1024123) (lf 29138736029715)) (node (lf 990895282853200020) (lf 14698586323) (lf 3326251) (lf 990895282853200020)) (node (lf 8560118009301034107016) (lf 68725718556749) (lf 123159664394326) (lf 8560118009301034107016))) (node (node (lf 11208302727) (lf 12550824091) (lf 16712016103) (lf 11208302727)) (node (lf 12147957909) (lf 5436448837) (lf 139105067180253) (lf 12147957909)) (node (lf 10805780625) (lf 990910679573217428) (lf 3342685) (lf 10805780625)) (node (lf 15906349229) (lf 139103053717709) (lf 15906349229) (lf 15906349229))) (node (node (lf 2751668233) (lf 16980091061) (lf 1007715) (lf 2751668233)) (node (lf 5838659591) (lf 7449747535) (lf 3162371) (lf 5838659591)) (node (lf 12148121765) (lf 9076798002144061571222) (lf 3187075) (lf 12148121765)) (node (lf 3288719401) (lf 14967070935) (lf 3288719401) (lf 3288719401))) (node (node (lf 11745222791) (lf 14295801989) (lf 1728691) (lf 11745222791)) (node (lf 119309428007063) (lf 6510223439) (lf 3178785) (lf 119309428007063)) (node (lf 95668787273862) (lf 6241869907) (lf 116559507521576) (lf 95668787273862)) (node (lf 1482805) (lf 9445746397715736690848) (lf 1482805) (lf 1482805))))) (node (node (node (node (lf 1106053) (lf 32988905898004) (lf 15906709669) (lf 1106053)) (node (lf 7674638256168252850312) (lf 6912925767) (lf 2039929) (lf 7674638256168252850312)) (node (lf 7969822190145161576596) (lf 123709085573265) (lf 3309861) (lf 7969822190145161576596)) (node (lf 468400752277372964) (lf 16846151899) (lf 117659824472116) (lf 468400752277372964))) (node (node (lf 11074183301) (lf 311318) (lf 9076870068535266394310) (lf 11074183301)) (node (lf 46732801155093) (lf 57179973926920) (lf 16980599003) (lf 46732801155093)) (node (lf 999903581619568790) (lf 1744981) (lf 3178821) (lf 999903581619568790)) (node (lf 12483674284) (lf 139103322218715) (lf 126458870415456) (lf 12483674284))) (node (node (lf 13356032135) (lf 68723570860085) (lf 1941613) (lf 13356032135)) (node (lf 12147925125) (lf 7315628109) (lf 1153060609606779068) (lf 12147925125)) (node (lf 123705863905425) (lf 52232641372183) (lf 3228003) (lf 123705863905425)) (node (lf 3154436111) (lf 6510338139) (lf 3154436111) (lf 3154436111))) (node (node (lf 92918464454789) (lf 491568) (lf 679987) (lf 92918464454789)) (node (lf 14429659287) (lf 7449731087) (lf 3260675) (lf 14429659287)) (node (lf 56628003282983) (lf 136903762043093) (lf 126453501706256) (lf 56628003282983)) (node (lf 97318390276241) (lf 53332555735073) (lf 97318390276241) (lf 97318390276241)))) (node (node (node (lf 1089541) (lf 103915996995749) (lf 127558517031076) (lf 1089541)) (node (lf 3422740499) (lf 56630687883271) (lf 136904835801273) (lf 3422740499)) (node (lf 1532059) (lf 1728595) (lf 3309863) (lf 1532059)) (node (lf 101716168335525) (lf 1810525) (lf 138550545711156) (lf 101716168335525))) (node (node (lf 1543577607) (lf 136901614182553) (lf 9076870068535266164902) (lf 1543577607)) (node (lf 10268876947) (lf 745551) (lf 68727731888189) (lf 10268876947)) (node (lf 2214797329) (lf 50583239802900) (lf 3195211) (lf 2214797329)) (node (lf 4094009381) (lf 16980353243) (lf 138553901154406) (lf 4094009381))) (node (node (lf 1677795335) (lf 68723570810925) (lf 138554371571884) (lf 1677795335)) (node (lf 1237015) (lf 14832738501) (lf 999534) (lf 1237015)) (node (lf 1315075283132653572) (lf 51682885550102) (lf 3342701) (lf 1315075283132653572)) (node (lf 16040468655) (lf 6376054863) (lf 16040468655) (lf 16040468655))) (node (node (lf 11611021453) (lf 1613893) (lf 2023635) (lf 11611021453)) (node (lf 1253401) (lf 16040730831) (lf 3350935) (lf 1253401)) (node (lf 6912598055) (lf 136903762043033) (lf 117657945423896) (lf 6912598055)) (node (lf 3557187603) (lf 53332488618016) (lf 3557187603) (lf 3557187603)))) (node (node (node (lf 2483200005) (lf 846777897163571348) (lf 61029808365607) (lf 2483200005)) (node (lf 12013723795) (lf 127007486173319) (lf 1121531562716496056) (lf 12013723795)) (node (lf 12684894357) (lf 6107619411) (lf 3244331) (lf 12684894357)) (node (lf 8560081976655523119240) (lf 53332555767885) (lf 1736788) (lf 8560081976655523119240))) (node (node (lf 4764917767) (lf 8254890043) (lf 66527500754985) (lf 4764917767)) (node (lf 14295408787) (lf 1794255) (lf 68726725247036) (lf 14295408787)) (node (lf 1319065) (lf 117112149942421) (lf 3342667) (lf 1319065)) (node (lf 12684992677) (lf 139103322218701) (lf 12684992677) (lf 12684992677))) (node (node (lf 1677795333) (lf 16980091067) (lf 1648378493358686254) (lf 1677795333)) (node (lf 47830433718279) (lf 15906480269) (lf 17249042680) (lf 47830433718279)) (node (lf 99517145063557) (lf 118211661586583) (lf 3309935) (lf 99517145063557)) (node (lf 16040583343) (lf 123710025162959) (lf 16040583343) (lf 16040583343))) (node (node (lf 113809185431687) (lf 1459212463857246212) (lf 2056371) (lf 113809185431687)) (node (lf 13745371906056) (lf 16040845519) (lf 3227927) (lf 13745371906056)) (node (lf 127005338443943) (lf 136904298930329) (lf 136349643374616) (lf 127005338443943)) (node (lf 12148170899) (lf 8302034753247350751392) (lf 12148170899) (lf 12148170899)))) (node (node (node (lf 11074084997) (lf 3422871575) (lf 468430992672604198) (lf 11074084997)) (node (lf 46730922074131) (lf 4765294601) (lf 8389615707) (lf 46730922074131)) (node (lf 990895282853200012) (lf 14295916691) (lf 3178801) (lf 990895282853200012)) (node (lf 483373) (lf 12839366271999406669900) (lf 126458199326806) (lf 483373))) (node (node (lf 13355786375) (lf 16845856923) (lf 15638257833) (lf 13355786375)) (node (lf 14295441557) (lf 6241787981) (lf 141304224653533) (lf 14295441557)) (node (lf 15100813465) (lf 972894631594852500) (lf 3211615) (lf 15100813465)) (node (lf 15906218125) (lf 14832804045) (lf 15906218125) (lf 15906218125))) (node (node (lf 84122371432583) (lf 16980091053) (lf 1007699) (lf 84122371432583)) (node (lf 10256777027746147745798) (lf 6375989319) (lf 3187075) (lf 10256777027746147745798)) (node (lf 12148056197) (lf 9076770979996205891734) (lf 3219847) (lf 12148056197)) (node (lf 3288703017) (lf 14967038159) (lf 3288703017) (lf 3288703017))) (node (node (lf 13892968591) (lf 116561924366468) (lf 1126035161941164210) (lf 13892968591)) (node (lf 119307280490633) (lf 53331750412305) (lf 3244321) (lf 119307280490633)) (node (lf 1384489) (lf 8255152219) (lf 117659019165736) (lf 1384489)) (node (lf 33538661720085) (lf 9445746396616225063072) (lf 33538661720085) (lf 33538661720085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13222dbc2870691 0x29c07a45b98782 0x31c0ab821c8b77 0x16fe24e84d08b7b) (w 0xcb22e0c3110695 0x13422e1c4b108be 0x29c10145c588be 0x8822e4c1eb0b8f)) (q (w 0x145c0a781a102ca 0x138c26f84e50a06 0x10a22e5c00509ba 0x88a2e6c47108f6) (w 0xf5415c45cf88c2 0x119c1a545d187b6 0x175605b800c8ba7 0x175e19d833d0052))) (q (q (w 0x130c2ecc4750679 0x17760f582228bb7 0xa722efc311065d 0x17861ad835d090a) (w 0x178e07080e50019 0xd6e1ad846f06c1 0x4221b0c46b0985 0x31419e45e5827e)) (q (w 0x14be2af852e8bcf 0xd242f4c45f0999 0x71e0e382208bd7 0x8122f6c1370249) (w 0x13ac27d45ef83d6 0x1634062859689d7 0x146c2a1853489f7 0x85a2f8c1a10562)))) (q (q (q (w 0x2e400645f383ee 0xb8c17385ea8beb 0x684277851c85c7 0x147618d833c85cf) (w 0x13da2f5c25d098d 0xf0419e44f78ab6 0xeb41df82b88bef 0x17ee18883308bf3)) (q (w 0x124a2fec10d0019 0xf641ad45ff8456 0x180e25184d08c03 0xcc2302c3af0571) (w 0x146c0d0460788ce 0xe0c16782b88a37 0x182e2e2834a8c13 0x17d2306c5f90bad))) (q (q (w 0x2cc00645f5819a 0x111c206460f8186 0x184e13e833e8c23 0x182619f86090679) (w 0x18560d283870955 0x3ac00680cd0c25 0x127425a46138636 0x113a30cc24b0c2f)) (q (w 0xe241f0461b85a2 0x48e094812305e2 0x15421c4c24b0969 0x115c30ec2b10a5e) (w 0x18861e483488c3f 0xa6c306c31b0c19 0x11842684623808e 0x189e1e486258442))))) (q (q (q (q (w 0x189a314c2930c45 0x7ac110462b82c6 0x18be2ad84e28c5b 0x9da318c0050a2e) (w 0xac429684df0a4e 0x103c0dd844e84ef 0x6ec0ce45278816 0x69a0ddc44f036a)) (q (w 0x14c212dc25504b6 0x18be15880050c5e 0x11fc04c823f0955 0x434095463383ee) (w 0x18de12584b28c6b 0x149a31cc1630449 0x7ac100463b84fa 0x4441d7838c8c7b))) (q (q (w 0x1906225840c8c7f 0x190e0fc84a908fd 0x95e12b825f034d 0x98a12fc3c30c09) (w 0x8ee09481250476 0x186a131c4ef09d9 0x10340ce840f036a 0xcca0dac22b02b2)) (q (w 0x184425844ed8136 0x181622384b089df 0x8c2308c04702f9 0x2d42f946458416) (w 0x191e24e84b08be7 0x11fa324c1630c59 0x1184110464b894e 0x193e22582b88c9b)))) (q (q (q (w 0x9a2328c3670921 0x195612586538262 0xd3a32bc24b04d1 0x168232cc3c901b2) (w 0x19442cb462b8c56 0x18ae21184810c56 0x13ba328c4810925 0x120424e8493031e)) (q (w 0x13be1cc84250846 0x122e4c24b0b91 0x262271c4e509c6 0x11fc00684ab0716) (w 0x694105821302be 0x124c256817d0462 0x12742588447081a 0xde41a883550732))) (q (q (w 0x10941f184810922 0x108c31584ef064e 0x33c113438b808e 0x13be06780f489cb) (w 0x142a8855f09c1 0x133c06a83cb08ae 0x12c232dc22709a2 0x152c224465d858a)) (q (w 0x197e158852d09be 0x19861f184ad09b1 0x16f4331c1f70019 0x5dc0d345bd842e) (w 0x1986330838a8ccb 0x198a318c6310341 0x198e10e821702be 0x84333c2d104fd)))))) (q (q (q (q (q (w 0x6d4206840f0cd3 0x7840c2466b82b2 0xfba0c2c05d0ad2 0x1184101466d860a) (w 0xe2412580a70cdf 0x19c60f582028713 0x145c0d046738496 0x19d623282208a2f)) (q (w 0x69a298c5310561 0x16f4129c25904a6 0x117c25a42598456 0x11dc10d4677865a) (w 0x19ee12e86798bd6 0x340d383230c85 0x582321c15b02aa 0xb3c2658211036e))) (q (q (w 0x19f6205802b04fe 0x19f2322c18f0c89 0x11fa33ec18f064e 0x112c15c84a70c8a) (w 0x12441a884930cfa 0xa4c21284230902 0x19fe30382048cfb 0x20a340c0a701f5)) (q (w 0xac16482d300da 0x9ac0f085690816 0x74c0e685830262 0x11fc25382b902fa) (w 0x109421180470902 0x15d40c786450526 0x34015840a8593 0x108c02382c90646)))) (q (q (q (w 0xc8432742c9884a 0x191416484b908fe 0x19f414984250902 0x102c01585fc8593) (w 0x17f623f84b90256 0x17f4322c1e90441 0x58c0be81d303a2 0x1b600f806c8bfb)) (q (w 0xd541a883530bf9 0x19f41648481092e 0xb260238423084a 0x109402384810c85) (w 0x812164c2c902ee 0x19242c645fd814e 0x26c12e85bc8c87 0x12a40fa847e8b7b))) (q (q (w 0x6742b481e7034e 0x16f407d804b00b6 0x8ac24b83510262 0x15d421280470c86) (w 0x120421181770592 0x85425d847e86a3 0xc8432082b88977 0x17402d85608b7b)) (q (w 0x190e226840c8ac3 0x18b42c686450975 0x12ee0b184810926 0x3ec04d825f0cf5) (w 0x160c02e82310262 0xd4425d8293091a 0x108c21285750592 0xf1427285e086a3))))) (q (q (q (q (w 0x11c0b183510c4a 0x108c16485bd0526 0x18ca164c293084a 0x3419181130126) (w 0x74432d812b001e 0x7cc23081c103a6 0x58c11380cf0442 0x24c335817c8127)) (q (w 0x189431683c50b1e 0xc9c0b18481082a 0x137c26e80048127 0x108c02380928227) (w 0x15d433082c9084a 0x4ae06c834c8127 0x3e212cc25902f9 0x44415c42c981aa))) (q (q (w 0xc44140862086a3 0x3ea049c0930b42 0x24c2cb44bb8146 0xef41d582b889bb) (w 0x175c18d85a08757 0x58c31380470782 0x189c2d043bd89ba 0x58c1de836709bf)) (q (w 0xd9c31143bd89ba 0x17d40bb825889cb 0x57c0064259808e 0x16f623f831f0b1f) (w 0x175e1a684670449 0x17862bf80d90502 0x58c240849706ce 0x188e12c85750846)))) (q (q (q (w 0x17822ebc0d90bad 0xe2c311848d0c52 0x9642ba81630b0a 0xef4255438b877a) (w 0x1786023829b056e 0x34311c27d081d 0x178423f831f0c53 0x108c24082090422)) (q (w 0x82602381a5084a 0x8642f0c1f70c51 0x83c2de46338bea 0x108c21282090c66) (w 0xd32104c481008e 0x12ac104420f88ce 0xa6c15b81a5077a 0xd9c3064209808e))) (q (q (w 0x82602382090526 0xc6c304861306b9 0x17d4240829306ce 0x123431543bd808e) (w 0xac00645bd8126 0x11f418f821b0c13 0x18362fa833d0686 0x11f40fb86090681)) (q (w 0x18342de8217043a 0x16f610480470bea 0x20a2f0c20b0bc1 0x1b40c280870232) (w 0x198c2f0821b0292 0x109421181630b7a 0xe2c12c85f50aea 0xbac10481cd03a6))))))) (q (q (q (q (q (q (w 0x5f402383bd0536 0x24c2cb804704b2 0x24e023829a80db 0x12d208cc10d0239) (w 0x24a0c2c20308c2 0xc141f6409389ca 0x96613e83428413 0x58c32485d70b0d)) (q (w 0xa4c03685750502 0x1632036c4dd0126 0xe2e0368093845a 0x137a1dec13d010d) (w 0x120424b816306de 0x1b61c5806d0846 0x1b21c5c375092d 0x4dc083406d8c92))) (q (q (w 0x109609b81288847 0x11fa1c5c22f0715 0x14fa11ec23f047a 0x98211fc2b10a5e) (w 0x8b424b42398472 0x49c17a835084c3 0x1032093c5d10252 0xddc130435185a2)) (q (w 0x137618d833e88c3 0xde226fc367092d 0x101c10a44e58526 0x12542358471098a) (w 0xdc424a44c58932 0x10f4201842c8a5f 0xf5c1ac453f8902 0xc841e983588b0f)))) (q (q (q (w 0x120421e84928b7b 0x1746179845a8927 0x17c22ebc1b90241 0x107a2f0c45308aa) (w 0x127426645f588c6 0xff61ec83fc8c13 0x76084801d020d 0x1836240843d092d)) (q (w 0x1832309c0bd0439 0x17d41a6462b86ee 0x19161dd84c68c67 0x104232dc10f0239) (w 0xfc2164661888e 0x19ae062833e8cc7 0x86233dc47b0429 0xc6c335467d88f6))) (q (q (w 0x98e13180048cd7 0x15a2341c2870699 0xecc19e468583c2 0x1a2624e84ce8d0f) (w 0x19aa26fc48309bd 0x4ec093466b86d2 0xb8e1e782e2824f 0x12274c4e90009)) (q (w 0x139c00244e189c2 0x139e28981a0800b 0x682289c5150341 0x14b415841a18a32) (w 0x146629982b08a2b 0xac2296c5350561 0x151c20042b18a6e 0x10062a484008a67))))) (q (q (q (q (w 0x1452273c55d09cd 0x157c27045158aba 0x144e2af851289c3 0x1432282c55b0a09) (w 0x156c295450d8ab6 0x14ce2ad85328a57 0x682002c5550009 0x155428c41a18aaa)) (q (w 0x14d62a185408a33 0x14b2274c54309d1 0x1494284452d8a86 0x144629285108a13) (w 0x6d2279c52509e5 0x198425b41b58886 0xd0c19f838f08f2 0x7bc0f686308a4b))) (q (q (w 0x14de1038203029a 0xd022a0c31f0019 0x1144267454384de 0x15260f482228a8f) (w 0x155618a83130c5d 0x138a2adc6070405 0xf1c301455d81a2 0xf74190863e8abf)) (q (w 0x3ac04c4603894e 0x4340fb80998646 0x152410d4607816a 0x18fe0f982228a93) (w 0xf1c1f5466181a2 0x119c111468b8722 0x1a3e25484c68d1b 0x94612881a10a45)))) (q (q (q (w 0xf04291c0cb0679 0xf7c1ee82b88d23 0x1a560b482248d27 0x3e22aec0d50ab9) (w 0x7c4234469780ba 0x1a6e1ef835a8d33 0x3234ec4a10969 0x133a34fc0eb01da)) (q (w 0xa0415346a1838a 0x70c32686a08d47 0x1196232841e8d4b 0x12da353c1c3044d) (w 0x91434e46a98356 0x15405280fa8d57 0x106e172841a80ab 0x138c29d809f0745))) (q (q (w 0x1342356c5310a32 0xc6c1a046af894a 0xfb416e84cc8d63 0xbf415346b38796) (w 0x1ade02e80fa8d6b 0x62235cc04d0591 0x6b435446bb802e 0xc6c06583408d53)) (q (w 0x1afe1e2835a8d7b 0x1afa360c47d06b9 0xf2c26846bf8502 0x1b1625284ce8d87) (w 0x170e15e82c10b85 0x115a0d9c1b30cbd 0x127c25a46c78ab2 0x1b2e12282688d93)))))) (q (q (q (q (q (w 0x1b360ee81df0a35 0xd6a367c16b0311 0x14b2368c0cf0502 0x14c2369c3cb078e) (w 0xcf236ac3cb078e 0xc2a36bc31b06ce 0xc0c1f746d985d6 0x33c14083628db7)) (q (w 0xd8c23c842c8dbb 0x1b86126826c8dbf 0x10b421381d502f9 0x1b961c284aa8dc7) (w 0x482373c3230019 0xb7c1f646e980e2 0x106a375c2fd0546 0x5bc110441b850a))) (q (q (w 0x15740b882248ddb 0x1bbe28d851709d2 0x1252378c0dd02e5 0xecc1a1449589aa) (w 0x1bd601f829c8de7 0x198a37bc4470825 0x1940854663807a 0x1bee02f800c8df3)) (q (w 0xd7c1ae82f10539 0x42237ec4830646 0x1bfe02f813d01ca 0x1c06083803b0215) (w 0xd02381c0e7020d 0x11f426487058812 0x10a2383c21708ee 0x16da384c42700da)))) (q (q (q (w 0x194081470b8622 0x100c205470d8176 0x2d4006470f887a 0x10f42018708816b) (w 0xb8c17447118902 0xba61b2851c85c7 0x2d2389c3b30995 0xe0419740b5818e)) (q (w 0x100c23f40c786f6 0xcec014833c8703 0x1c5e09880f48e2b 0x11a238cc13f07f1) (w 0xdcc2f3471b83d6 0x5060a083f68bcf 0x8a438ec1590439 0x1a6611b86988e3f))) (q (q (w 0xd7a390c43b0549 0x9f43794723890a 0x1c9e22184988e4b 0x1ca61ae82f106bd) (w 0x1cae241836706b9 0x40a322c4d50c89 0x1242396c13d00d6 0xdc4343472f8902)) (q (w 0xcf4167833e8e63 0x1cce0f0826a859f 0xd0a39ac43d0e5d 0x1141ae47378762) (w 0xa541ad473986b2 0x1ce239ec0ed0e77 0x1cfe241831b06ce 0x109c0bd82f708b5))))) (q (q (q (q (w 0x151c3884741885a 0x3b41b14743893a 0xdac3a0835a8e8b 0x120c14c842d0086) (w 0x1d2609d83f88e8f 0x1bcc23784050921 0x189a2edc7310bb6 0xf242df462782d6)) (q (w 0x52404d85248e63 0xd8a292c2010406 0x2fc2fb4295852a 0x131a3a5c31b06d2) (w 0x11d439c474d88ea 0xc7c19e474f88d6 0xf5c074873a8ea3 0x1d4e0df844e8e77))) (q (q (w 0xfda3aac403081d 0x3642ee47578276 0x1d6e0de844e8eb3 0x1ce21d4c3a90719) (w 0x12041c0475d8642 0x1d8622084968ebf 0x9fc26080290439 0x137c207840d0c82)) (q (w 0x14723b1c22b02b2 0xd7228ec0c506d2 0xd723b2c32107ba 0x51408347678642) (w 0x1dae1d9833a8ed3 0x1db60ac80b10431 0x103a0dcc1b902c1 0x174c11243398672)))) (q (q (q (w 0xd7414c86e68ba7 0x32373c48506b6 0x1dc6057876f8176 0x8523b9c1cf08b5) (w 0xa6a3bac15903ea 0x1dde214842b090a 0x17023bcc3710921 0xac0b0477b81b2)) (q (w 0x28405482628057 0x1dfe1cc86768efb 0x182a3c0c4350b59 0xf042cb460b81b2) (w 0x6c425b4783814e 0xd323c2c24f0402 0x1e1e06e82250072 0x18123c4c3c90b81))) (q (q (w 0x17a41a54605871e 0x1e2e0ae86428bd3 0xa8a3c6c15f0c81 0x110c24b478f858a) (w 0x12741e484cc8f23 0x1e4e179829a899b 0xddc24c47958852 0xbb617683fe8f2f)) (q (w 0x1a1a1e1c3c30985 0x1d4a3ccc31b06ca 0xc6c39542d785ae 0x1c2624087088e57) (w 0x1bf23a9c2290ed9 0x110c3b146fd8016 0x10ac236842e8ec7 0x10be0fb87528857)))))))) (q (q (q (q (q (q (q (w 0x16da2e1c39d0b85 0xe5c15847538792 0x11d4382476d8722 0xf0426384cb0cf2) (w 0x622382c0cb04ba 0x17aa0b6c16d009a 0x3da1d7c4a7075e 0xd323cdc0d900ba)) (q (w 0x1e76143831901a6 0x10760e286750839 0xd24151830f0a85 0x36c0f982248a87) (w 0xe7432e832c8ceb 0x44c27880aa8cbb 0x5460d481508f3f 0xfe237cc0c10df1))) (q (q (w 0x3743cf42ed85da 0x13223d0c0d901b6 0xd406f47a38776 0xd6a3d2c2230442) (w 0x133a01dc03b007e 0xf3c2f845cf8b9e 0x7b42e347a7879a 0xc2418382b88f53)) (q (w 0x15dc1b485a28613 0xd9c1ba856e8b47 0xdbc2b645a38b46 0x114c2d647ab8b22) (w 0x15d41ba85968f5b 0x13a428781728f5f 0x1ec628c853a8a1f 0x1eae24385a30f55)))) (q (q (q (w 0x1ece0a784e90a0d 0x6523dac3c909a5 0x4820cac19b003e 0xe7a0dfc1bf037a) (w 0xd6a1cfc5150a72 0x1eca3dbc6e7053a 0x1ece1008203002e 0x10b23dcc1c90c59)) (q (w 0x1eee24281790532 0x115a3dec08d0f3d 0xb341fb47bf838a 0x9c431747c185aa) (w 0xfe01f829a8c5f 0x1f0e2148047084d 0x1d123e2c5330a61 0xa6c21847458532))) (q (q (w 0x7ac0b582208f8f 0x1f2e0b5818a8f93 0xae206802b0815 0x10923e6c0db0695) (w 0x182a212c0450082 0x76c135460b8792 0x364346812a8f9f 0x1f4e1b5829a8fa3)) (q (w 0x1f5628581af0a25 0x99a3ebc3c50c49 0x92417347d98496 0x17142db47db8486) (w 0x1f7e098826a8fbb 0x11960b584650441 0x37431947e1850e 0xe542584633851e))))) (q (q (q (q (w 0x4b4135449f893e 0x1f9623882148fc7 0x6323f3c16b044d 0x1bd408247e980ba) (w 0xb9c2ac46f586be 0x1fb61cc86188fd7 0x12ca3f7c1490401 0x192421447f1893a)) (q (w 0x1fd61e484d08fe7 0x1b9a3fbc24b0c79 0x1fe609f80e7003a 0x8823fdc0d101e9) (w 0xd941fb47fd83e2 0x152a3ffc3b507b2 0x174154480189ce 0x145c0b484e29007))) (q (q (w 0x34c06b8262900b 0x128412384b2900f 0x202613785fa8943 0x146628c853b0741) (w 0x146229dc28909c5 0xe5c1f7480b8586 0x5cc289850a901b 0x203e188865c8a17)) (q (w 0x14da408c00904fd 0x96229bc2070296 0x6a410048138192 0xe6e1cd86da902b) (w 0x802319c1710c65 0x7ac133862d0302 0x1e9400284f88db7 0x13e61cc84b4800b)))) (q (q (q (w 0x1cca40bc2750665 0x2a427147338266 0x206e0a485ee9033 0x1ef240ec0390315) (w 0x17041a487bd806e 0xa3c1a6481f8622 0x1f9e06c87e6851f 0x1822410c37f08d1)) (q (w 0xf3c1a4882385c2 0xabe15783a0904b 0x98c1a6804d1039 0x1efc3624807900e) (w 0x145a413c3cf103b 0x1b222a9c553103a 0xe40c446c9872a 0x54406b804d069a))) (q (q (w 0x136284880704c6 0xcac284c2bf1005 0xd3416f82b10f36 0x29404f80d9009a) (w 0xdec18881fd0f36 0x9c415848038ef6 0xc441a682df079a 0x364026877b100f)) (q (w 0x7f43cd80a5013e 0x200e1888803065a 0x5460c481510315 0x3641a6829f01ed) (w 0x160a14fc3110662 0x142419648039006 0x3641e688070562 0x134188812b05be)))))) (q (q (q (q (q (w 0x136188809f014e 0xf3c24e880f0561 0x1343bd412b879a 0x9d4198404d853e) (w 0x1360268311014a 0xa7a284c13107dd 0x200c026857b014e 0xac406d8262853f)) (q (w 0xb0c268837f0506 0xc442e08349006e 0xc44197833104ea 0x15ee00886ba86ff) (w 0x1aee00880170319 0x1aec0ef87eb0f7d 0x189417081c9103e 0xc441a487e109a6))) (q (q (w 0x1dee1bf829f0d5e 0x200e03a805f0091 0x145c366824904cd 0xac240ec4e309d2) (w 0x134c26882e10946 0x18b40b2881c903f 0xc441a480370d5e 0x1dec05080a90b82)) (q (w 0x52c2e5437f86fe 0xa0c28a45cb83d6 0x145616183a10a72 0x11a414182870f89) (w 0x1dee1618515095e 0x20761ce83950a61 0x145a155c2ab055d 0x17ba157c18702ca)))) (q (q (q (w 0xaba414c0a9029a 0x80412482430d9a 0x78413342af83d6 0x92c415c269026a) (w 0x7fc41544ff89fe 0x8e01181b883ff 0x14e41a680db0225 0xf2416183a10a2a)) (q (w 0x20a41978331018e 0x6e618881eb0f0e 0x138c27481ff055d 0x6e4050811309fa) (w 0x20a418881eb0f0e 0xdfc1e4829f06fe 0x59c2f084208373 0x59e29885f10a66))) (q (q (w 0x10042108183054d 0x12dc162844883ff 0x153c1258785055f 0xb9413181fe858b) (w 0xd340b380db05b6 0x91c257877b08d2 0x80c1cc839d0296 0xcbc19885ef018e)) (q (w 0xc440f587871052 0x138c1cc84fe82cf 0x7ac3c381670142 0xcb20ffc8290622) (w 0x59c3be81ff058a 0x1e1c0dc837f053e 0xa9a0b3c31103d6 0xb7c16d834d005e))))) (q (q (q (q (w 0x54401a834c8373 0x14b4283828900a2 0x18fa000c0010372 0x209c366405181b6) (w 0x98c00d8015031a 0x429682b10aae 0x6363f08051079e 0x6e6028827504c5)) (q (w 0xcc416180c70319 0x5820c6c311065e 0x5a413141ff889a 0x1e840288807044e) (w 0x77c28942c58032 0x115c3cf85510d76 0x173c0f8816902ca 0x9a21d0c223044e))) (q (q (w 0x6841288501026a 0x154c2998469094a 0x7740ef81e1043e 0x4400b86bb0312) (w 0x1443f083a10f42 0x59c0c68311079e 0x2aa09ac29f06fe 0x133a055c6750af6)) (q (w 0x1443cf86bb0f7e 0x2ac29681690aae 0x4ac24e839d09e6 0xdfc1bd804d02ce) (w 0x40dc404d82fe 0xf340b383110256 0x61ce817f06fe 0xb143f0804d0659)))) (q (q (q (w 0x59c1bf8311079e 0x4198404d82fe 0x60268311065e 0xdfc00083c90269) (w 0x7ac3c3400182fe 0x26c12e871c809b 0x4d620b86988157 0x99a0b3c43f0ea9)) (q (w 0x63610087b30352 0x68612182490a35 0x1c7a0dcc2890699 0x29c2c641e184ba) (w 0x3740dc421f8aea 0xa7e0ac81668373 0x1bc087c10f034d 0x1be12b8121023a))) (q (q (w 0x69a08ec0cf0b81 0x32162c2570cb6 0x1444363437f8122 0x72401c83a182e6) (w 0xd342e782270832 0x105e00083cf0622 0x9d419880110549 0x4ae188812b04c6)) (q (w 0x1462210c2750c5d 0x108419682a3057e 0xf3c1e683110256 0x105c1a380dd0792) (w 0x7241d0412b80a2 0x134c31282e10832 0xc441a480370002 0x98a000c12b0b82))))))) (q (q (q (q (q (q (w 0x99a095c09f014a 0x6b612684b3035a 0xa8a196c2530435 0x5643aa4347857e) (w 0x133c3df82668743 0x12962f084d2882f 0x80c257c1af029d 0x1e5421644f3840a)) (q (w 0x174421444fd8882 0x1a0a280c42d09ff 0x13541bc45078622 0x144e22086508a23) (w 0x19b228ac1550c85 0xb341fd452d8266 0x14e612e8612859b 0x69a226c44d034d))) (q (q (w 0x96c3ba867b0c86 0x6660cc819d039a 0x67603480630019 0x10320e6c61b0819) (w 0xddc24a45518cce 0x133c2288428892b 0x19f4260840c8aa7 0x5640cc45cf843a)) (q (w 0x1d820cec19d0333 0x19a420646138902 0x110c20183a1036a 0xa433343a182b2) (w 0x32014c40f081a 0xa410c402d805a 0x69a30dc46d08e2 0x85c10e81f502a6)))) (q (q (q (w 0x364283415384a6 0x13541bb8726842f 0x18be06c87888a0f 0x3e2039c30700e5) (w 0x9742a44307825e 0x18fe13f85268a93 0x1d22321c2710a31 0x186c2ff465b8776)) (q (w 0x199e115844302b2 0x18da334c3cf0b7d 0x3da336c24b0cde 0x1144215466f809e) (w 0x19d6117862a8857 0x1d7a34cc26f0efd 0x11443da471d864a 0xe542f8471f8e22))) (q (q (w 0x200422445f1873a 0x4761e4811c8e4f 0x13f23a4c22f0a25 0x5242fe44fd8902) (w 0xa04215475583d6 0x82609982088857 0x190e1988643065d 0x13423b0c3cf079a)) (q (w 0x8242b447758936 0x11409342098e5a 0x10a427e85d103ae 0x103c225818f0a7e) (w 0xd14198826f0e1e 0x144c22084810622 0x1f540b941278806 0x63e0a685ca82e7))))) (q (q (q (q (w 0x169a147c0dd051d 0xbe411d44fd8926 0x14fa2e5c45905ee 0x7540eb81d90246) (w 0x1b8a396c5cb08b6 0x3741a5477b8f26 0x102c0ff840e8697 0x10e021842c83ff)) (q (w 0x10aa322c6450b4d 0xa0c310478582c6 0xd2c101877d0eda 0x1df618883c903d6) (w 0x6823c3c1d10245 0x12a4226479389d2 0xf0e22583c2889b 0x4dc3cac72d0e21))) (q (q (w 0x1e860b2862c8f3f 0x16b23eac1310d6d 0x1c3bd48018b6e 0xddc1188650900f) (w 0x132a413c735087a 0x113612b84c7089a 0x1e52415c3790e69 0x10f432880fd0202)) (q (w 0x13a2328c3450e6a 0xd2c0d080db04ea 0x7043be87890bf6 0xf242ef838f089a) (w 0x1cb43f940db8622 0x13f41bc80fd0202 0x120439a843d0806 0x177e1a28327082a)))) (q (q (q (w 0x177c2d387610b6d 0x36e18884ad01b6 0x36a0ffc27f03fd 0x240ff45df904e) (w 0x13a40d085368ec3 0xa9406b80d304ea 0xa1c02e81c10d06 0x16b42ba844d0872)) (q (w 0x90429b40d38622 0xeec06940d78c8a 0x7043ba80d681a7 0xf141a585b7089a) (w 0x34c1bb814507f2 0x34e1f183110776 0x34a06bc3c50e31 0x20aa069c0db0bbe))) (q (q (w 0x1e1a06dc345064e 0x11c14d817d05ea 0x4043968429084e 0x100c32884fd01fa) (w 0x10541a28735087a 0x16b206dc0db0902 0x40618885a90ea6 0x4020bec7c90b4d)) (q (w 0xbd641380db81b6 0xddc40083bb01ad 0x34c06d82f5043e 0x1e52069c5830622) (w 0x16a41a28137023a 0x16a43ea857501af 0x16a41e483111002 0x35e06b810081b7)))))) (q (q (q (q (q (w 0x34c26a80db043e 0x36e0e8823a81a7 0x1132069c0d30b05 0x34c2c641018776) (w 0x4760a5820081a7 0x1fc03e81d90f8d 0x1fe09d87fe80fb 0x1b7a0e8c4370f95)) (q (w 0xf643fc423b890a 0x1f60e9807c85eb 0x17ca0e9c16f0839 0xf04383434b84ba) (w 0x107612e80cb043a 0x11bc19d84050931 0x11ac1d984c306e2 0xbd2261c4d50a5e))) (q (q (w 0x198c08142f586da 0x57c09b800d01ca 0x8b405e85390696 0x15d4201843d0902) (w 0x189c2d644fd8f36 0x13f429bc5a90a5f 0x41c058800c8bbf 0xa1c1a680cf0dfe)) (q (w 0x1a142d681470df2 0xddc262824104ce 0x135427e8575045a 0x51e3cd83110bbe) (w 0x160a1a6c4390b59 0x3ea0a3c0d3028e 0x162a02dc12f00b6 0x162426a8217024e)))) (q (q (q (w 0x15d2093c7590c5e 0x35c2ba412f845e 0x1e5a06bc147024e 0x35c26a8575045e) (w 0x35e0a38443024e 0x173c24b80ff0a21 0x6640ac86670c36 0x51c22180d70456)) (q (w 0x35e2d88345064e 0x15ca02cc059060d 0x18bc2b586270e3e 0x1e7c29b40ff8b52) (w 0xf241a285c1019e 0x16c407f85a90b06 0x48403983fa81ff 0x112c15c813b07b6))) (q (q (w 0x19e4265815d02be 0x13541dd825d075e 0x34c07f80d70136 0x87c06b40738b62) (w 0x1e24067820881a7 0x1cc11785a90792 0x141c06980d70136 0x34e03980d3045e)) (q (w 0x34c11580ab01ad 0x18b2039c5b100e6 0x10ec2c140ab8a1e 0x18943c284d281a7) (w 0x10cc06bc3c90c42 0x207fc3110002 0x2aa093c07301a6 0x1a3c0d340ab8382))))) (q (q (q (q (w 0x11cc263414784b6 0x49c40d81668333 0x1eca0b3c5fb04de 0x16a2104c19f0486) (w 0x1cc000878101fe 0x51405582c481ff 0xc4410f804d0776 0x145420a80ff02fe)) (q (w 0x100c0008433024e 0x59c05480a10136 0x1cc00087810b1a 0x134404829e809b) (w 0x3642a440ab824e 0x13404d81590aea 0x672055c0ab024e 0x10cc055842f0452))) (q (q (w 0x1e0402681270002 0x812026c0730002 0x13543bc407383de 0x2dc18f85f68157) (w 0x188c013834281ff 0x774135402784fa 0x59e03d8128824f 0x676201815b0c45)) (q (w 0x16320f6c1ed0405 0x1e142f441ef8eb2 0x462162c6590ba6 0x6a41364119816e) (w 0xb12136c249040e 0x1cd2162c3c901b2 0x126c3fa430786e2 0x10be124867087b7)))) (q (q (q (w 0xd3a0f7c1ef0ae9 0xe606e82250072 0x18b2183c4d5060d 0x154a1a7c5dd0de2) (w 0x131623584730936 0x10b421482f30571 0x129c1a0866504f2 0x100c23584750952)) (q (w 0x9e415c4341887e 0x141e09880f889fb 0xd3e28b850d069d 0x2b608984f10159) (w 0x13c605680170401 0x1ba18cc3190f99 0x234056406f8272 0x143605f81ee8273))) (q (q (w 0xa5c21882f90091 0x30e06187248093 0x5e4031804909f9 0x11bc379827d001a) (w 0x1a1c18e831f08f2 0x8cc28681ef06e6 0x12405f87688093 0x32024c1ef06e6)) (q (w 0xdcc07080e50186 0x1a52024c1ef0092 0x1242d440c381ba 0x143617386c68093) (w 0x13c60f584f10ce1 0x16a2287c22f0c25 0x1260248307860e 0x124288c04d0b2d))))))))) (q (q (q (q (q (q (q (q (w 0xddc26a87348a6f 0x5ec14b84308a93 0x11d43b5455388b2 0x2ae23580aa8ad7) (w 0x16261b883b30bb5 0x1c4c26384050ad5 0xecc26380ab0766 0x36407c40ab86e2)) (q (w 0x30c357818e880b 0x63e0f583190402 0x1632182c3050ad1 0x160c1e48705031e) (w 0xf6c263418f8482 0x63e2d4818f0782 0xe8a032c0650df5 0x17c08143a38f62))) (q (q (w 0x63c24384da80bf 0x5ac2fa418f87c6 0xd3a1edc2870d06 0x18b412484d30392) (w 0xc643ee86af09e2 0x132a01cc1eb0072 0x13401c431989b6 0xe60c780ef02fe)) (q (w 0xe427d81e10b19 0x205201cc18f009a 0x33c31c41e183d6 0xe61e48038869f) (w 0x13c6051809d04c5 0x10642b9843f01ad 0x18942e284d30692 0x182c01c818f0792)))) (q (q (q (w 0x35e14387d08073 0x16b406987e10b05 0x15ae3468682831f 0x13a22c5c0390b51) (w 0x6843d382a304e6 0x1f741e283f705f6 0x18cc0f586ed050e 0x634104824900a2)) (q (w 0x7ac3198051027e 0x162c1b983b302fe 0x1da2028c575031e 0x33c2c684fb0452) (w 0x14402683730ad6 0x15d40c7858b0f02 0x122028c5ad01ae 0x86a01cc0510072))) (q (q (w 0x63626480498812 0x63e24382350839 0x634006855304b5 0xc7c18e827d09fa) (w 0x1bcc237847508fa 0x100c1b980c50bce 0xe4028818f0766 0x73c0cb418f8b16)) (q (w 0x69c33185cd0413 0x9740c6425b8cca 0x7d412d800c831b 0x6320fac47103ee) (w 0x7d42c583b30682 0x145401c8159053e 0x100c0c7843f033a 0xe601c80cb00a2))))) (q (q (q (q (w 0x1460f184e70a3d 0xcea0c6c43d084d 0x4c0c3418f89fa 0x96e0b2880483eb) (w 0x2b6271881d0159 0x28c12d855d0449 0x109a139c1eb013a 0xae21a0c4290c22)) (q (w 0x39c08444fb85d6 0x154e1ec865a8a3f 0xd26304842b0691 0x10ae07c801101e9) (w 0x65a2b5c1df0dc1 0x162e0ad840f0042 0x63624084030319 0x155208ec24f0239))) (q (q (w 0xccc197802f002a 0xba2017c0f501f6 0x1a9c13540f58196 0x7c4018863085d3) (w 0x88c113842b01f2 0xe7a018c66105d2 0x103a174c3cd079e 0x1144266439f887a)) (q (w 0xf342db442b8e12 0x840dd4317862e 0x10f427f853e8377 0x114434444cd8902) (w 0xb0e161834689ff 0x104211fc23f07a1 0x2a400243478896 0x2062002c1eb0142)))) (q (q (q (w 0xc5419744118142 0xd0a2e0c0a10b6f 0xb2c1fc45cd876a 0x3d61da80f48597) (w 0x173e1b680e70c01 0x27e04f80a509d1 0x116a2e9c3b50675 0x756216842703aa)) (q (w 0x174a2ebc1b70bad 0xdcc2e645d386e2 0x176e1e987388b9b 0x10122efc09d09c1) (w 0xf7c27e440580ba 0xe0c17884fc8bd3 0x121418d86e706be 0x109c17b835885e3))) (q (q (w 0xbdc1ad45f5890a 0x17436745f785e6 0xbae17583628bf7 0x161a021c0430dc5) (w 0xb222c3c4850526 0x10ec3f442c9809e 0x46c11c81208c03 0x8e61e987668237)) (q (w 0x9821cfc403073d 0xf7427e43d386de 0xeb61d6833c8c23 0xcf22e6c0bf0b99) (w 0x1502311c31f0172 0x1c04085833d0042 0x5142a0c3b50b9a 0xe642e183ee8c5f)))))) (q (q (q (q (q (w 0x18c613c87368b87 0x143a319c0bb0209 0x1a7c373463986de 0x103c16881ba8c8b) (w 0x96a0ddc15b081a 0xf7c308425b83e2 0xd741c3847e8c23 0x11fa048c091012a)) (q (w 0xcfc1c282f1012e 0x121418d8091067a 0x13c27140918806 0xc6c1ac409580ae) (w 0x12da04bc48306ce 0xcc14842f18dee 0xfa21c2c2a30552 0x1eea1c3c3cb05fa))) (q (q (w 0x1c8a1f4c403087e 0x12141ae447f8532 0x175606485d4896f 0xdfe39f837f0e55) (w 0x212328c1ab04d5 0x9f4358407580ea 0xc60d58030810b 0xd9c38a837f0dad)) (q (w 0x3b414a437f8636 0x19660eb845a852b 0x1456201843f0a29 0x9601282d304fd) (w 0xb4e2c2822f0af1 0x17ba2c2c0a30bbd 0x12ee25d80a30026 0x57420681bd0435)))) (q (q (q (w 0x6f62c7862882bb 0x192a2c7c05d0e41 0x9ec1a345df8642 0x15ba1a3c15f0572) (w 0x15fa314c56d009a 0x102a2bec57d009a 0x34c2d8440b89fa 0x17440d284aa81a7)) (q (w 0xb941bd861e8aff 0x99c26884cf038a 0x185c24e8637058e 0xb1c30e41c58496) (w 0x127430b84b3082e 0xb9424e84b506f6 0x17a20bc6890b7e 0x119c0dc405f81ca))) (q (q (w 0x1efc35287ea81cb 0x191c160878e8373 0x10fc0ce42c18586 0xf4e24183d2833b) (w 0x2aa259c4d50b11 0xc842ed40ab89aa 0x176e14985f48b13 0x17ea266c4030999)) (q (w 0x27403945f58872 0x17ee39486f480e7 0x8c08d81b70241 0xb5c0df811a8047) (w 0x56405a832c836f 0x34c0f481eb0b1a 0x5dc11081bf890e 0x1e0424380d302c6))))) (q (q (q (q (w 0x1f1423442d78002 0xa7c0ac81cc865b 0x7ac0df858d0346 0xb5c1a483cd065a) (w 0x105420180d30866 0x127440784870f02 0x402685b3104a 0x5642a841bf8622)) (q (w 0xcb20e6c403053e 0xf340e6858d03d6 0x6fc00381790692 0x105424e880f104a) (w 0xc9c06987810b66 0x10cc1888487009a 0x35409540d38002 0x2540dfc0fb01f2))) (q (q (w 0xb5e1e586d50562 0x1c5a196c3011019 0x15c027855d0d5a 0x4c429882b1037e) (w 0xd261cb83910732 0x13c131812b0ff5 0x48202bc1bf00ae 0x32090c3bb04ba)) (q (w 0x1f9c2d343cd81d2 0x2de05b875088d3 0xff22a8c22b0c25 0x1652165c3d90596) (w 0x8fa2aec04d0072 0xb7c41140c7818e 0xb7416d860885bf 0xb5616a870e85b7)))) (q (q (q (w 0xb2e16584fb07f9 0xea216ec0430b95 0x11409141118222 0xbcc03e81d70536) (w 0x1c31f407d8ba2 0x100c0ea86e30566 0x75e14d86e28247 0x103401281550235)) (q (w 0x46e20181b70e1e 0x55618e83a50bcd 0x108202fc13d00bd 0xccc1978313062a) (w 0xea61e086bc827b 0x88a1fec2830d69 0x181408d420f841e 0x19140ad8029081a))) (q (q (w 0xdac22184ad0276 0x198c37144218806 0x112424f44fb807e 0xb9c24fc54f0562) (w 0x89436e841e8bcf 0xc3e233830f08c6 0x89a087c10f023d 0x5ac21b84650da2)) (q (w 0x107e06a866e823f 0x18ca0a0c3b50281 0x39c322823300d2 0x4ac2a242f585ea) (w 0x106e20d83d10c86 0x133a231c5550661 0x1bba2a2c16b0c9a 0x394061455581a2))))))) (q (q (q (q (q (q (w 0x19ec19c821c8187 0xce6074847e81cb 0x44212dc1f304b5 0x74c0e5411187aa) (w 0x71e0e3845502de 0x1a720e5c0390a21 0x17c419743d5848e 0x167c069859488ff)) (q (w 0x1fc40d882068be3 0x15742cf424f849e 0x103413c844e8abb 0x181621e8403073e) (w 0xaa304c1fb0bbd 0xaa30ec45b0346 0x113c13f840d02be 0x5ec14d82b30a4e))) (q (q (w 0xd0421484270346 0x11409442b38806 0x174432c87d303b2 0x10f40e6404585e6) (w 0x10f4201842a8253 0x187e12187a88857 0x18ce02e81310d01 0x190e09381a104d1)) (q (w 0x9c31d827d05a9 0xc2a013c43d0806 0x9ec15c430b85de 0x7bc26a859c84f7) (w 0xd6c23c80428c77 0xf5e14983d70b0e 0x1c52325c24d05cd 0x24304464d8bf2)))) (q (q (q (w 0x182626a872e8013 0x6d232dc4d90e69 0x73414f87630042 0x10f420184810bfe) (w 0x7dc05c821a836b 0xc6c1b3833a8173 0x100c0dd8128839b 0x56407241298882)) (q (w 0x1034260875a8677 0xa7c0ac833b04f2 0x184c28984410806 0x137c2b781ef0ada) (w 0x183214fc56d0882 0x12b426c8377025e 0x4bc249812f053e 0x12041c5829e8677))) (q (q (w 0x1eaa14fc12f0882 0x125428785930e3e 0xcec14f856d0b36 0x15c2097c12f0902) (w 0xa7e25684d90e92 0x185c1c7813b0235 0x92c25683270882 0x19c4097858d0136)) (q (w 0xe8414f858d0496 0xa7e256812f064e 0x13431486750b39 0x4bc193829f0b66) (w 0x6ea19dc731053f 0xb520ddc4ad0806 0x100c31f811b0d32 0x12b419384410376))))) (q (q (q (q (w 0x163412581850136 0x14b42b281430732 0x4a20c2c399045e 0x614256822f064e) (w 0x61614f812f0676 0x814002c0350009 0x6ee0f585dd0c5a 0x1342d042d58292)) (q (w 0x4bc0c2833b8b66 0x18a42158578830b 0x15bc14f812f064e 0xc9c0da4185830a) (w 0xae20dac185025e 0x1fbc320429f8c06 0x95c22c86030572 0x13221c5c4030482))) (q (q (w 0x5dc14f844b098a 0xa7e0f5838b08b6 0xa4c1c5c6490a7d 0xe642bc8711053e) (w 0x16340c2812f0882 0x9a214fc38f036a 0xdac304811b025a 0xc9c338809b0882)) (q (w 0x92c0c2838f025e 0xdac30485b30b1a 0xa7c2b88441030a 0x18642c6411b836a) (w 0x88208dc11b036a 0x160f58223000a 0x7e625481f90ebd 0xd1422082d50c81)))) (q (q (q (w 0x100c09781b50b1a 0xa7e08d8579030a 0x16341a282d5025d 0x82421442d5830a) (w 0x1402104c665034e 0x8410481a50c92 0xb541cf8811001a 0x100c1f48515053e)) (q (w 0x61419384410902 0x15e40da858d025e 0x58c11d411b8236 0x4be2ee862d019e) (w 0x46e0c286390235 0x616111825b044d 0x68c0dac45b0681 0x96e12586da8413))) (q (q (w 0x16a214fc3cd0dcd 0x8a16ac5750c56 0x100c21e840d028a 0x18dc25a8447071e) (w 0x8b42c6824b093a 0x92c338809b0b66 0x16cc16a822d0b1a 0x46c2ba85a90a92)) (q (w 0x2cc19c800c8047 0x2ce18d86d70e2a 0x8b614f80e30dcd 0x25a14fc0e70d35) (w 0xeb204bc29307be 0xd441cf42d5863a 0xe863a1802286a3 0x1a121d6c7e30b95)))))) (q (q (q (q (q (w 0xeb41dec1db077a 0x14fc02186e3007a 0xbbc2c18403087a 0x46c24082f905e6) (w 0xf601187110aea 0x1872179c7330ac5 0x10f4201848104c2 0x196421281d485f3)) (q (w 0xf8c24083e103ae 0x100c01e85750236 0xeb60118711087a 0x46c26c844b05f1) (w 0x1cd4011871107c6 0xeb415c857506de 0x7ec3af403d807a 0x7fc22d831d034a))) (q (q (w 0x100c15a82b7094e 0x1ed42d243ad887a 0x15d41d08261075a 0x2c011871108a2) (w 0x100c21e81d7000e 0x120408d803d056e 0x9ac096807c84c3 0x7541858041077a)) (q (w 0x9841ba85b30afa 0xf8c24081d709f6 0xadc2ba83a10236 0x10f4201803d056a) (w 0x7ea03ec0230e22 0x12fc0d280b30ec2 0x120417c85df08b6 0x100c01e82b5056e)))) (q (q (q (w 0xf4c08d80230e22 0x1f41b78735087a 0xdbc39a84d90aea 0x8c1f1857500fa) (w 0x3406682588047 0x12e426c403d8c46 0x834109875f081a 0x120424b872f067a)) (q (w 0xcdc024407d8806 0x84c1cf404988fa 0x12426440b38686 0x5740d384d904aa) (w 0x11d423e80b3066e 0x100c29f817b00fa 0x120421e84970e5e 0x13f405940cd807a))) (q (q (w 0x33414b831d0c1a 0x10f403e403d807a 0x84c302403d807a 0x133418e81a3067a) (w 0x6f414b804709fa 0x183405986230806 0x1d5a023c43d0c12 0x7540c6874105de)) (q (w 0x100c21e81bd008e 0x163401e86230902 0x1d7c0d286e4807b 0x343bd81f70682) (w 0x11e21e84030902 0x11c3e1829705b9 0x149c19a84fd0b0e 0xfcc201843d004e))))) (q (q (q (q (w 0xec41d285510902 0x196a013c7350766 0x163401e80270782 0xacc403863e804f) (w 0x14442d0403d8806 0x1f6013865b008f 0x127424085470565 0x18242a880270b66)) (q (w 0x1f621e858d00fa 0xe7a021c04306b5 0x16a2059c15f04f6 0xd02066c5610a0e) (w 0xc8c3af86150afe 0x2cc00687b703ee 0x12042a883d70472 0xd0208dc4030e8e))) (q (q (w 0x1d7c2bf84ab034a 0x3431f81f7056a 0x4b624081230806 0x103415a8209089d) (w 0xd5c096815f0166 0x48c1eb87470236 0x1544240840309b2 0x163421e80270e5e)) (q (w 0xb5c26940b380fa 0x4c434b80d10abe 0x46e2288597065a 0x9c01187110262) (w 0x2cc39784d50b52 0x33c066412d887a 0x9401087670106 0x1b641a3877303b2)))) (q (q (q (w 0x1e3414985d1073e 0xf14322804302be 0x1604388845109a6 0x1f40118481025a) (w 0x1cbc05984d50806 0x16342a88027087a 0x9e08680988043 0x10e21e840306a1)) (q (w 0x82c3af857f0245 0xf415a83250086 0x100c115877b0016 0x132a01ec481087a) (w 0x190422583b70422 0x116425382b880fb 0x1c72041c147098e 0x84404183a7097a))) (q (q (w 0x9fc1cf870f0416 0x1c01e878b00fa 0x1204201877b0016 0xaca003c22b087a) (w 0x8ac2468007008e 0xde421e858d0902 0x1e010802301de 0x4a409180450565)) (q (w 0x124c26a83f507e2 0x3bc2408379000e 0x10f4010858d0046 0x1c1b585a8800f) (w 0xdc42d440078042 0xb12003c021000e 0x840118493091e 0x1224162403d800e)))))))) (q (q (q (q (q (q (q (w 0x1c0108023007a 0x1c441b3811a807b 0x1c09880210b42 0xf601e85830046) (w 0x32c05a87bb06f1 0xa641a5800c808b 0x10b40cd803f09b2 0x5dc0e78459032a)) (q (w 0x100c388804502a6 0xf8c010802301de 0x16342ff822b000e 0x1e01e84410902) (w 0xe02004c00903fd 0x102a010c31d094e 0x860fd80210c9e 0x168201ec31f03f1))) (q (q (w 0x3bc00381fd03de 0x18d4006403f8046 0x7642c5835506a6 0x1ddc3b9865903aa) (w 0x14541f48665034e 0xfc21e84030902 0x2600482b8808b 0x2422582090055)) (q (w 0x1c0fe8481008a 0x10f4201803f06ce 0x100c24081b48013 0xe32015c1a5087a) (w 0x8f40ea835304be 0x10f420184810642 0x11601f80090952 0x56c006832303f1)))) (q (q (q (w 0xfa402282b90086 0x2601f80090056 0x3bc1b584e50715 0x2400383670046) (w 0xae39a8009807e 0x734006809109f9 0x6940058020807f 0x100c0ea845b0536)) (q (w 0x5e401e800c8017 0x2c22c8501034e 0x100c00381fd0902 0x2e0ce8515087a) (w 0x176c1f483ab007d 0x8c40ce800b0636 0x100c21e860d0e22 0x7f401180ef060e))) (q (q (w 0x1912005c009000e 0x1b42c584d3078a 0x164424081d50ee6 0x7f4118840303de) (w 0x8c077860d000e 0x18242c9871108a2 0x860058009087a 0x8414982f7025d)) (q (w 0x10f430485930e22 0x7f40f7800b0b22 0x2401180ef000e 0x17dc1a7853e8017) (w 0x2400381eb0526 0x142c0e085008043 0x18b401ec41502c6 0x171c2dd824301aa))))) (q (q (q (q (w 0x8c40bf8131085e 0x1204201843d0c1a 0x2407781fd03d6 0x8c0058007014e) (w 0xa4c010818c8013 0x180c3aa80430572 0x2c0fe80ef0c76 0xac0048023000e)) (q (w 0xd9c04b864c8013 0x242d9400b8636 0xfa400640218e86 0x2c26f80b70462) (w 0xe3c2e4859306ce 0x7f4077824b0c2e 0x1c00485b30046 0x2dc006400b887a))) (q (q (w 0xf64210402b833a 0x7f41b5860d0462 0x127401180ef000e 0xfc1da802a807f) (w 0xdac3a3860d0462 0x16cc201843d0016 0x7f401180ef0042 0x1692005c009000e)) (q (w 0x164400380090b92 0x1f0a010c00b0046 0x10f4409800d09fe 0xed41b880b70806) (w 0x2c2d284810042 0x1d0c2d240218012 0x2c010859d0012 0x145c139879a8013)))) (q (q (q (w 0x7ac06c822502ca 0x3642ee80068017 0x2a003c0090046 0x1632004c1eb023a) (w 0xed405b400b8456 0xc8c075835c8043 0xae26a84908047 0xbb201fc4830b79)) (q (w 0xefc0e64043876a 0x11e308837e808b 0x41a036c27d09b9 0x191a03ec0bf06d2) (w 0xe6416084f90366 0x20e1e583c7093a 0x1632048c0f50b19 0x2f42c640978196))) (q (q (w 0x2ce0fb858c8133 0x25205bc39307d5 0x8542c640bd8f3a 0x33610c858c8197) (w 0x1632062c0c50b19 0x8742c640eb8436 0x2c6058858c81eb 0x1632060c0c10b19)) (q (w 0x55c2c6411b8452 0x48e0ac858c823b 0x8c2094c15f0b19 0x7f4119412d83fa) (w 0x51e0fe8160825f 0x16320a9c25d0b19 0x94c2c641578bd6 0x56e230858c82b3)))))) (q (q (q (q (q (w 0x16320aec66b0b19 0x19f42c6415f8cf6 0x5de348858c82c3 0x16320bcc6070b19) (w 0x2d42c6417b8cf2 0x63628e858c816b 0x16320cac3af0b19 0x1c142c6419b8df2)) (q (w 0x68e3f2858c833b 0x16320d2c1fd043d 0x14e42c641a78c36 0x6d62f9858c8367) (w 0x16320dec41d0b19 0x7f429b41cf8696 0x75e0fe81ee83ab 0x16320ecc3d30b19))) (q (q (w 0x7f40db41ef868e 0x5560aa858c836f 0x1632090c1210b19 0x7f417a41f78752) (w 0x396072858c83f3 0x163205cc0b90b19 0x148c2c640498092 0xcc423385fc83f7)) (q (w 0x1652009c0150026 0x8fa00ac599000e 0x127426785bf05ca 0xb6c16f82a683fb) (w 0x54026859e83ff 0x8260b0840e802b 0x192a105c3730c5d 0x1342d9420d848a)))) (q (q (q (w 0x1c1ec81f8809b 0x11c406641f986da 0xd7c1f883628423 0x10e40b684e88427) (w 0x3ec051809d0c86 0xb1c224416d80ba 0x92c25a8637042b 0x1b2c173854f0433)) (q (w 0x4c40b6814b024e 0x7cc06f414b893a 0x11941108227006e 0x143427b816b086e) (w 0x854250416d8a2e 0xed42d5419f833e 0xcc13141f38496 0x2de1e380b68067))) (q (q (w 0x1210ac24303d9 0x162414e421b814e 0xfe241836b007e 0x1b1210ec65104d1) (w 0x87e32f872705ca 0xfe00382b7007d 0x1772112c4550d11 0xba114c62d006a)) (q (w 0x132017c333057a 0x13b4075422b8e62 0xedc16684ca8463 0xd6407e83628467) (w 0x114c1e782e281fb 0x136c0ce423d85b6 0x8fe04b8799033b 0xaa415180110065))))) (q (q (q (q (w 0x34406a81128023 0x2b414785328067 0x1c6c30b86c90a62 0xc44125849d101e) (w 0x19c433480a10152 0x48c2c140a98496 0x834350826a815b 0xe6c05b82b104d2)) (q (w 0x179a05bc49d0266 0x10d423241138cba 0x2c405980cc8247 0x9563c8858284a7) (w 0x1c04085801f0019 0xf3c16d8542803f 0x18e031858284b3 0xdbc00380e30df9))) (q (q (w 0x82e05f820a81c7 0x9a212ec4430b05 0x1432093c1270fb6 0x5c09c426185ca) (w 0x4e62ee8229002f 0x7f61ca839d03f9 0x962131c2ad07a1 0x8a409e42598506)) (q (w 0xf7c39e4005800a 0x562ae801484e7 0x8f213dc1430e19 0x294009423d851a) (w 0x29611785828027 0x79c2c1422f8932 0x9fe21f858283cf 0x160a0f2c1e50b05)))) (q (q (q (w 0x1ac2c141918322 0x1a6034858280d7 0x160a033c0670b05 0x4742c1406180c2) (w 0x64e0c98582823b 0x160a0bac1750b05 0x2c2c1411b8236 0x65e0cb85828017)) (q (w 0x8d20a3c17f028d 0x5fc222423582fe 0x4b60bf812c8507 0x9a2097c17f025d) (w 0x103a018c26b0062 0x29424b417f815a 0x142146c48306de 0xc0a740518d42))) (q (q (w 0x13ac27380df0a06 0x8140d082430492 0x86c11181710406 0xa32102c1eb0442) (w 0x9f40ae428d84ba 0x1a4c13c804482bb 0xa3e0e4850a808b 0x332117c25d045d)) (q (w 0x2ce08d80b3015a 0x5f2054c0a90099 0x642f740cd800e 0x91c0f640198036) (w 0x5f63fe86cc8037 0x18e03180690019 0x1a608d80ad0365 0x7b60f586ed0409))))))) (q (q (q (q (q (q (w 0x46050832b0021 0x340f4811d01d5 0x33c0768223016a 0x14142a640a182f2) (w 0x9b42aa40ed829e 0x53e1be8820823b 0x21c03880770571 0x86203ac30900ea)) (q (w 0x11ec118407781da 0x111c209840d04de 0x19dc13782f0810f 0x21e120808681db) (w 0x41c08580e100c5 0xb443ad80f481c3 0x2b4206840f0052 0x9aa10cc40304fe))) (q (q (w 0xbfc15881bf0102 0x1ba2040c3030262 0x17242ba42318286 0x57e0af8028848f) (w 0x542136c6bb102d 0x15ec01980f30a06 0x5460fa818a8067 0x7d61cc82af0efd)) (q (w 0x170c1f782fd093d 0xb9c2a581f504ca 0x7d61cc86ab09ce 0x13a404f80d10e2d) (w 0x1aa40ee81f484cb 0x4e43fb41f58732 0x1bb408e87168273 0x19ca08ec13103d6)))) (q (q (q (w 0x19c00641398272 0x90c08e406180c2 0x19e09884bb0ce2 0x6f208ec3690459) (w 0x3141674297846a 0x16aa14dc31b06d2 0x16ca14ec24b0e96 0x1f6a151c6570c06)) (q (w 0xab6134826b03a6 0xb64345832d0562 0x9d425742af8b5a 0x441c285ef0ce2) (w 0x9fc11d401187de 0x18b4067816307be 0x165c15782930bba 0x1ca11dc2a30572))) (q (q (w 0x1b542828095095e 0xa8423140738026 0x13c03983ed05fa 0x4e07d86710026) (w 0xab4008404f865a 0x1a2c1e582b1068a 0xaec36a852b0a0a 0x1c43e780888023)) (q (w 0x4417d830500d6 0x43a008c575026e 0x16cc0f281e704ae 0x1ac03881430112) (w 0xbec182838f0732 0x15d400883ed07d6 0x4a008c23b0b2e 0x440778597034a))))) (q (q (q (q (w 0x142008c23b0576 0x13ca009c6cb016e 0x37a028c4e3011a 0x19c2001c0510006) (w 0x86c0f687b902e6 0x6ec316803509a6 0xf9435781eb0446 0xe1c0024035868a)) (q (w 0x160088345006a 0x13d4199801909c1 0x7ac11487a50436 0x4c400240358b82) (w 0xf2002c5970022 0x1e042d98199090a 0x90c219848709b6 0xe3c33881af0482))) (q (q (w 0x8a401a821b0376 0xf8c1a287ed0c5a 0x4c40274005800a 0x162cb8005014e) (w 0x1db2008c0db0861 0x13e1e583e5024e 0x9ac40f83e7054d 0x1b6c0c181810fb6)) (q (w 0x1e84316804f0376 0x143198397068a 0x18cc1a28034809f 0x1e4a01ac005009e) (w 0x13e3d086db0452 0x85413482490949 0x4dc28f40518262 0x294035c0e300c6)))) (q (q (q (w 0x1ce02b876c80e3 0x29c09880510796 0x15d2028c3970722 0x1c2d68051051a) (w 0x114c26940518b62 0x11dc26440898796 0xa442c28528811b 0x1460288596816f)) (q (w 0x7341bf86030bd1 0x1461c785b100a2 0x15dc2d180bf0679 0xe3c32a831b068a) (w 0x1442da83990b32 0x3ee13f840c81b7 0x1aa023c0470399 0x1ae169857906de))) (q (q (w 0x19542b687ab00e1 0x36c1c78345008e 0xaec15c40718732 0x157c1d183df07ba) (w 0xe3c193837f0112 0x1ca087c0070b5e 0x4c4087859b0112 0x1c403580070b5e)) (q (w 0x32028c05101b6 0x16b202fc05f04f6 0x142035c5b1000e 0x165a028c06b0f92) (w 0x9740154047808e 0x11e1c780468057 0x1ae00387c90b59 0x154a038c0510b51)))))) (q (q (q (q (q (w 0x1c4039c36b09aa 0x16cc2e4857080e3 0x1de13a807681b7 0x144023807101b5) (w 0x36c066828c81b7 0x1a143ec405180a2 0xdac1fb803f0612 0x16cc1c7813b07b2)) (q (w 0x1dba066c05100e2 0x18c084810b01d2 0x91c0a280a501c6 0x16cc028836b019a) (w 0x11e2d8804700e2 0xc8411c846b0221 0x16cc1cc859680a3 0x336242874480e3))) (q (q (w 0xa4c21382f701f9 0x9c432f40db890a 0xcbc19984b10626 0x1d941d5818e81fb) (w 0x1cea084c31b0e52 0xd9c2cb410b86da 0x157c158410f8b62 0xc0417e813100ae)) (q (w 0x43c2ba80578a12 0x187c377410f808e 0x10bc0b781eb0cc2 0x164c2b880a70c5a) (w 0xdac00385a706ce 0x164c2b880a7102e 0x11c087836b06ce 0x13bc084410f8b62)))) (q (q (q (w 0x44609885b10906 0x44404d87830dad 0x15c2cb41118b62 0x446023810f0222) (w 0x1364093c25d0921 0x43c2d884830222 0x1b2088c57507c6 0x120c08440c98192)) (q (w 0x5be139800c8213 0x1b5c1d586110046 0x3dc04d806d067e 0x1742418109019e) (w 0x18cc2cb41098636 0x52c2d641098212 0x42608485b3000e 0x1c0a5c7c90ae5))) (q (q (w 0x43c2d881110212 0x120c01585a88213 0xae084810f0b62 0x13641ec83b506fd) (w 0x43c0158483024e 0xe242cb41118b62 0x16cc023857502e7 0x1b2015c1110056)) (q (w 0x1cfc011800d0baa 0x16c40878483008a 0x16a403985b08047 0x5cc2d940458212) (w 0x52c0118047008a 0x8e2d880070056 0x8e011828d0b61 0xae00680e90e51))))) (q (q (q (q (w 0x135409f82cb0b9d 0x16c201fc03f06de 0x3ea011c02300d6 0x52422380458806) (w 0x81c0d88076808f 0x1ae125866d0ab6 0x18a036c3c100dd 0x7940cb406f8042)) (q (w 0x382039c25d089a 0x182c2d44077826e 0x1da070c0230b42 0x189c05f8077814a) (w 0x165c07085750f5e 0x13400385ad0b52 0x3ee01185b10b42 0xc34204806100e5))) (q (q (w 0xbb41ff83c30ba6 0x5d4235846f06c2 0x2ac0808127022e 0xdc407f84d50776) (w 0x4b2030c4b30baa 0x16cc03084c301de 0x1342cb85b101f6 0x4b2039c0230b42)) (q (w 0x130c2598061017e 0x135411740618b66 0x18431487c906ee 0x3ec2d985ad00e6) (w 0x1862d880070046 0x2fc19387af00ed 0x189c07085b10aea 0x16a42d080070b5a)))) (q (q (q (w 0x82a039c5b10046 0x175c0a34077814a 0x13f4176848b081a 0xcf423c82d51026) (w 0x82c0db8371076a 0x29605f81450b9a 0x8c2d0807703ad 0x16b203bc5b100e6)) (q (w 0x15d2055c0070fce 0x12b403b80ab014a 0x16c403983b500c2 0x182039c0230b42) (w 0x2a403985970b92 0x8c03985a10b2e 0x186053806a8047 0x1a94035c2290a15))) (q (q (w 0x90c098862d04d6 0x16a409882690492 0x68432940738aea 0x28c04e82c909d2) (w 0x7ac03386ed0262 0x19e2ba80730b52 0x1ce01180350b2d 0x163c3758037016d)) (q (w 0x26c3c186b104de 0x168403986b70d2e 0xde011843b0396 0x4c401b86550b65) (w 0x16a403387c900ce 0x15742d740378aea 0x1774068804e80cf 0xd6c17d86a280e7)))))))))) (q (q (q (q (w 0x1de1ec836500fe 0x9dc298853b0549 0x19b40238206813b 0x924121803c808f) (w 0x7ac1108671083e 0x16b4242827f0806 0x29c3cc8596807b 0x16cc01e80a58136)) (q (w 0x19fa01ec1c5006e 0x165c0398275029a 0x10ec07b80cf00ee 0x1ca03bc02300ba) (w 0xdc01e80770146 0x92c02385ac807b 0x11e01181cb0b66 0x52409d81b70089))) (q (q (w 0x72c2d985ad0fee 0x11c04d8597076a 0xf42d0802301a6 0x153c0cf4045806e) (w 0x30c00484f107aa 0x72c2d980450f36 0x26011803d0b42 0xa1415f80c70b89)) (q (w 0xa9415483310666 0x1fc04a80190b2e 0x198418485170dde 0x19c430182490486) (w 0x10d41f181eb0dda 0x1684052805b0ad2 0x660118009006e 0xfe41b280610b2d)))) (w 0x185c1c783d90276 0x16cc26b849d0496 0xdc24385a10032 0x378046)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(1,65968862442751372183988439121381220358),(2,7933054781343073214504),(3,2040039),(4,83569729249305),(5,136901613223976),(8,40878588655868442839253066568552333454),(9,309521885637862972926185504800),(10,1139537163924963430),(11,3099219650765100589062),(12,1139494274380242969),(13,68723436593172),(14,7969822190145161576581),(15,65288783404191010264350866),(16,123709555384467),(17,983093),(18,14228693133),(19,118209446576275),(20,1044959372592316565),(21,609131789255712106652380577924),(22,9798975495),(23,27808430162463454560198676),(24,2147688470),(25,31433989956032501456756757),(26,64987584768766307017072693),(27,684594425917407257),(28,139102516093015),(29,999917878961578119),(31,1139547610023649433),(33,9445746394417000472736),(36,8744716073670656098356),(38,8322211925),(39,29139809746948),(40,1013430327178879126),(42,382828510462550021),(43,53332488658969),(44,22541666271249),(45,1677885457),(47,6789090952341408071825),(49,84122438541352),(50,84122438606985),(51,1035945570361876582),(52,139098488995880),(53,30829748461201666234187815),(54,1139527815391248529),(55,8302007727797067391016),(56,138552692973661),(58,68010120926460533521055879),(62,7933059319581545537686),(64,3579073721000796561425),(65,4612154446121324421190),(66,990910129816895621),(67,70123748560647611488903220),(68,6913007695),(70,1139540462862303411),(72,123709488275508),(73,136901614051380),(75,14295408692),(76,10268876852),(78,2109593454284081073485117315416068),(79,1824004580007124998),(80,968377284111532072),(85,136895036465177),(86,11073388584),(88,84122639949876),(89,689132116713570344),(90,10000318516),(92,959370085729984564),(94,1787985682753593353),(96,84122639835188),(98,117108257234996),(99,29017724939481407440912404),(100,118761685950597),(101,846777896962129972),(102,1040453574143393927),(105,8120885333),(107,6912925721),(109,574474002033395903087248875673),(113,136903627317395),(114,70125704383946569150660660),(117,846774597487591476),(118,8560027909265772159036),(122,846777896022474804),(126,37783433282889047037280276),(133,1013428127551135879),(137,309521885195159145499523924012),(140,990909028627644563),(141,101715093651496),(142,8523395679382884524164),(143,8191327264452173946921),(144,9335065899184054960180),(145,66527366266921),(148,11074052148),(149,1842018978516606982),(151,136351857418281),(154,4095641100209210482727),(156,68725114314776),(158,414377900196921350),(160,8302034751048126169233),(167,53882311630898),(168,468400752277372933),(169,16980090932),(170,1013430326977044532),(171,1153060609606778932),(172,12685000756),(173,9187586561774139416628),(174,968391028141760564),(175,70125519803913641005326388),(176,1022418281489924148),(179,8191286718314249896081),(182,2454446410725356550742741065474072),(183,972895730904744068),(187,1139529467276443700),(188,14429610036),(189,77380587498732847335899188),(190,222104637480998),(191,1044959371517657128),(194,24192007454724),(198,990910129816936500),(200,128105521225768),(201,128105520898088),(202,140754468692020),(205,65288783381669163299807284),(206,1139547060200710196),(208,222105442885678),(209,1112492474402897972),(211,9113736524086650372148),(214,8389607469),(217,1139511871801598004),(218,103366442246196),(220,4095636594410358448172),(222,139102516609076),(223,1842018978986401800),(226,8389443637),(227,57181517266991),(229,16979533911),(231,139100570148916),(232,544992182982221832),(233,57181517258799),(234,1139537705760907317),(236,1121523864993734708),(240,32988906004525),(247,9335070434673411792948),(249,9298154425771694202933),(250,563003285439914025),(251,1139528917520515124),(252,8523409190178209865781),(253,990910679573217332),(254,563002736221274197),(255,68726456705032),(258,31133013077892487763525656),(260,8560172056894273388596),(261,123709353820313),(262,224858516987950),(263,5839044630),(264,1112490274037334068),(265,77682560721752317327098006),(267,56630687997977),(268,9298199461224117600296),(269,47284704682005),(270,368672),(271,4021818099516406349868),(274,8389451823),(276,434183),(277,6510272597),(278,8523395679932774555780),(280,8117490733720175542417),(281,77380587521269539922215072),(282,136351858229289),(284,9076811514592278274198),(286,68726389661775),(287,1139547059596730420),(295,68723033874452),(296,4575067281746565644332),(297,828752501658509364),(298,1121531561642491944),(300,66498779058381476185432143),(301,8389042217),(302,16712015912),(303,16980353230),(304,4095636603756207259692),(305,12913153249393488019533),(306,14942299595599513698308),(310,3837337145229770563589),(317,828746454143213701),(319,15638257704),(321,136355080093737),(326,136903627317288),(327,33551454891329966674599942),(330,9076798001593970188423),(331,9335169511112810332201),(333,968391031631585332),(334,67707778957721768603131957),(335,972895730905170073),(341,1567320846489067599),(352,68726456688710),(353,57180846399558),(362,120411020501140),(367,8389255239),(372,3542202755249963958348),(373,74357129229057803918368918),(377,954842292349993001),(388,123709689569425),(391,74357129228999522687541286),(395,6912958551),(396,9335169523762027266236),(412,8523368657784918974599),(413,14362312789),(420,436900296850522137),(422,15435898921),(493,468430991934169110),(510,468427693399597064),(512,27381252195),(514,47831507533849),(520,1787975784867209222),(523,8389443644),(525,1382787776889336104761167875889102554633805830),(529,972878684850667668),(562,57181517430825),(564,8486511133005321674777),(575,309510702520629220342969499668),(591,15053106160834894725164),(603,8523395679932775022742),(624,216055242866692),(625,218254266122244),(629,3318039),(638,119861063303365),(642,3252517),(646,4095636594410358423596),(651,217707194990636),(652,4575224926977527496780),(653,222105241501740),(658,65289853454939626171441202),(662,6510313489),(663,126450347466793),(664,217709342736460),(666,3318111),(672,68010047306130620041863316),(674,7382818857),(693,68722496970784),(731,50583239294995),(732,1139548160517644476),(735,1024094),(738,770131),(741,1076487318427402390),(743,123709488152729),(748,1130524467246309524),(750,434198),(752,4095641104608263618604),(753,10268893316),(754,8302007711854148894856),(758,999883789940473998),(760,1035945576267456614),(762,56627600588825),(764,14832804046),(765,4990042280206309504203040901742740),(768,544961945942655001),(769,16980336855),(775,117108257235078),(776,122609976647877),(779,8389361724),(784,53332153090118),(786,770086),(790,434214),(792,1013428677710028948),(798,4026966052),(803,8389492828),(807,139104127500494),(814,563017029335531597),(816,204819),(817,9076843046387410083975),(825,8389042196),(834,9664077865),(835,9335065929974743187604),(836,1024110),(837,53332421550112),(850,401455),(853,8389361723),(855,770107),(857,67076719501344),(859,22542136057876),(860,22542136057863),(863,972895727079120967),(864,9076798002144061317270),(865,8188076111),(866,901179),(868,68725584339004),(869,8389091360),(870,222105241526313),(873,222657614962764),(874,217709812637772),(877,4026966057),(886,6912622639),(889,9335065929974743072916),(895,972878684850626695),(896,7969822190145161560199),(897,7969961814928219381908),(901,56631157776469),(915,490934144717930540),(920,8389402711),(921,6509895697),(933,139102651064473),(934,1153060607593439420),(935,1130525566757953671),(941,138554371571901),(942,9076798003793396162695),(950,1837521980522930254),(952,10268876934),(960,15436030057),(973,47831507476500),(974,56630687506451),(976,3557154857),(977,1139548160517742780),(978,1252047978764632082),(982,15435948111),(986,7382769751),(990,2619671858843062804484),(991,1648378493358686257),(992,8744770122914773704864),(996,6912647209),(1003,1826854),(1005,224854221955118),(1006,6912983127),(1007,6509953049),(1008,57181517570089),(1011,56630687637529),(1016,8389492796),(1025,7305658334849832984711),(1029,4575224926977527496773),(1033,120960776315013),(1044,46732801286149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2580332,get4 s2580332 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2580332 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xb0412785e10d11 0x6c1438435062e 0x2f404e401b8046 0xb0400d85310146) (w 0xa1c21a823d062e 0x34c2d980230f3a 0x8c00480370396 0x8c0e580188013)) (q (w 0x6412d85b28033 0x1652004c5750012 0x99a00cc023006a 0x5a00dc24903c2) (w 0x19cc31e82290436 0x18b201bc24b0bba 0xf7c0b3403d80d6 0x184414a800c808b))) (q (q (w 0x11e18d84fd010a 0x186004814503f1 0x1682035c0e70011 0x1862d485ad00c2) (w 0x16ca039c0bf0011 0x1bc0824077838a 0x1840ea807680df 0x4fc2f1806e80ef)) (q (w 0x19cc292809b04fa 0xdcc033824b03d6 0xd1401180770be2 0x1be00480610b52) (w 0x3bc10080170405 0x2fc03640778012 0x12da036c0090aca 0x169203fc3690636)))) (q (q (q (w 0x4cc1e2807f00da 0x70c0e4826b09a6 0x1dc121803d0382 0x33c00d82210452) (w 0x105403780090bba 0x10540e281eb064e 0xe439885b2807b 0x8c20a806f007a)) (q (w 0x7ac06e8076807b 0x1fe20a81c480db 0x16cc2d081cb0045 0x1054037800500fe) (w 0x88a01ec023007a 0x80c00480ef002e 0xba200bc63d03d6 0x1fc430b85bf058e))) (q (q (w 0x178c082406f8496 0xed4010881300c6 0x8609f8373017e 0x1fe39885a90012) (w 0x9040f9811900c5 0xdcc09f8017020a 0xf240b880cf0b52 0xa1c3ee862d041e)) (q (w 0x2403f806700e6 0x8c01c8327007a 0x7ac0778002802f 0x5c00482290bba) (w 0x68428b84eb0a0a 0x177411480770486 0x7ac37683270036 0xe01e80170b3e))))) (q (q (q (q (w 0x34c2ee824b00d9 0x72c2d940178046 0x5e00b802300cf 0x164400480ef0409) (w 0x5c2cf81eb0dda 0xda001c03d0006 0x9a00bc00901de 0x4142fd806308e2)) (q (w 0x241b48073026e 0xc2ee80cf0636 0x140014027807a 0x165a002c0270046) (w 0x3bc0f581c7040a 0x1403080270012 0x1e02001c003068a 0xe0118003007a))) (q (q (w 0x1600187c90031 0x4bc004813700f9 0x8c001806b090e 0x183c2114019800a) (w 0x39c004831b0672 0xc243812f0012 0x1dc200cc0190046 0x39c0a181070dfe)) (q (w 0x2400c803505e6 0x8c0018487025e 0xaac0a7880a8033 0xc542db84010662) (w 0x14f44148411009e 0xa743ed85170b26 0xdc0b486db0486 0x6c31687a10f92)))) (q (q (q (w 0xd1400480ef03d6 0xa6440140278006 0x13ac3d2808b001a 0x9ec0b186db0342) (w 0x7ac31687a101ce 0xda401a800505e6 0x121c09780270032 0xd14001800901de)) (q (w 0x4bc38140058046 0xdb40118003090e 0x660048005028a 0x8c24384d707f1) (w 0x1e8c1ec800906da 0x4941dc87c1022a 0x144020874f0572 0x42c07485cf07b2))) (q (q (w 0x6405780bb001a 0x24002836d028a 0xec057800c800b 0xf642f28107003a) (w 0x1200cc0e706da 0x1601180030876 0x31a00ec293053d 0xff4286402785ca)) (q (w 0xd600285a50f6a 0xf042b2811900c9 0x1400480230072 0x90c081804b006a) (w 0x1dc09b80bf0482 0x17743998169019e 0x1e843e4801b0c5a 0x7ac19380030012)))))) (q (q (q (q (q (w 0x8c0018487025e 0xdcc0398540806b 0xd400485a9027e 0x8c0018487025e) (w 0x240778138806b 0x1682004c035064e 0xb843104035800a 0x1abc26985c50a1a)) (q (w 0xd41e4801b0f92 0x6e2d480030f42 0x1f2400a81d50069 0x6c1f180030b66) (w 0x5c002c0050012 0x24000806e8013 0x10ec00d83e3000a 0x16ca000c0230006))) (q (q (w 0x84401540038e96 0x314056811b0166 0x40ae831b06d2 0x77c0a884e0800b) (w 0x23c06f816d09ea 0x884113828b03e2 0x114c0b5846508aa 0x672004c43b0a8a)) (q (w 0x16e200ac00107c6 0x12200bc00102a6 0x5e000801702a6 0x14ba00dc00100d1) (w 0x168400d8015000e 0x1a1c2ec8016802b 0x16a41b983b30de6 0xc00080c5002a)))) (q (q (q (w 0x562ba80038b66 0x16cc0008487047d 0x16cc01c85a0802f 0x11c40234017802e) (w 0xf0404b81f701d6 0x6e00080b90c06 0x8e000800b04a9 0x16cc00080ad0035)) (q (w 0x6e00085b302a6 0x6c2d98003052d 0xd9c0bb40038002 0x42d9831b0006) (w 0x5e00b85b08007 0x16cc00b800b0379 0x168400a80ab0002 0x1d72001c0170006))) (q (q (w 0x94c15c800d0706 0x63414d815d0422 0x31408d800506d2 0x168400080ad0aea) (w 0x563988002800b 0x842ba4005800a 0x16b2002c0050b52 0x16fc1e2811d023e)) (q (w 0x4001836902ba 0x1600285a10b62 0x61c0f4814901d5 0x6e428681650442) (w 0x105c0d68241048a 0x424e86890fc2 0xdcc0a28042802f 0xae400184ad09ae))))) (q (q (q (q (w 0xdcc062863102aa 0x1400080150b52 0xc240a040058aea 0x1b0c00987de8037) (w 0xc24e8131035a 0x1682009c0050b52 0x4e00980010122 0x89c0f88289051d)) (q (w 0x133c111820f035a 0xc06c849d01ae 0x1432009c0050026 0x59434486cb03fe) (w 0x1adc07c803302d6 0x421d856b00ba 0x2442d440218006 0x401081310b42))) (q (q (w 0x5a010c0050026 0x4c42d483b504b2 0x1e6c04d843b080a 0x4c00280210006) (w 0x5bc2fc40058b62 0x418d81fb02f2 0x4e00283670192 0x2c01180970421)) (q (w 0x5e0008005015a 0x1032009c0130b41 0x8240b082790eb6 0x25c0008003095a) (w 0x97400b80ad01ca 0x2e00080050016 0x16a42ba80930415 0x40098005002a)))) (q (q (q (w 0x25c16a801a802b 0x16fc02c83c50ace 0x1400387e70b4e 0x4001873101b2) (w 0x5c1b88468802f 0x1c00180150e62 0xe0058013000a 0x1607680870c8d)) (q (w 0x2e000811b0ae9 0x2c05681b30b65 0x400240138002 0x12b40388616800b) (w 0xc04c80f50482 0x2c05680130002 0x612005c5750002 0x1f5c08f40138f7a))) (q (q (w 0x40d9401582d6 0x2640e7805e802f 0x4c07e401b8002 0x1c40fa826d0106) (w 0x16fc36181ad0b2e 0xc21d85b3093a 0xc2cb40138002 0x101c06d82b88043)) (q (w 0xc640bd82310e9a 0x100c0ca81530132 0x44022402b8002 0x1ec1ef82930b96) (w 0x100c242802b04be 0x242b485ad0036 0x4dc00983e309b6 0x15d4073800b0e66))))))) (q (q (q (q (q (q (w 0x4f2004c5b10b42 0x26c06080b1005a 0x1cc403340118002 0x8ac2cc40138012) (w 0x2600480030026 0x1b140b586b30f7d 0x9a4366817d046e 0x4e2ab813104d6)) (q (w 0x14840df805303c5 0x1b54369876d09c6 0x94411b86af0d66 0x40d58399072e) (w 0x27c29081e28037 0xfbc1e5802f0102 0x6ac06a801b07d6 0xc413486610d4a))) (q (q (w 0x84098826b0d16 0x15413280128037 0x4c4010801b0d72 0x4ac09e40098012) (w 0x165c0ec833a8027 0x4001825d0aea 0x2640a1801e8037 0x1ccc2b480010366)) (q (w 0x15d404980e306de 0x1342d0801b0b66 0x6e00080090042 0x1c2c03c83c50bd9) (w 0x17c0da810d02b2 0xf6c06780010132 0x7e21c852d0ad2 0x50c380819b0019)))) (q (q (q (w 0x38c1b780010132 0x14b42b4801f0b42 0x16b403880930016 0x6c25685750b2e) (w 0x400480070006 0x6e0af80f48017 0x16b4044834900ad 0x2c0018597000e)) (q (w 0xc00d40098012 0x40bc400b8002 0x7e00080ca8037 0x3d2015c00101d5) (w 0x4060402d8002 0xc60008128805f 0x55a01ac00102a5 0x40ad40378002))) (q (q (w 0xee00082508073 0x69a01ec0010345 0x40f740418002 0x11600081208087) (w 0x2d2023c0010125 0x410840498002 0x13e000817e8097 0x46a028c0010159)) (q (w 0x405040538002 0x15e000821880ab 0x5a000c0010065 0x16cc028857500a6) (w 0x5401f85b0802f 0x16a42ba85a106da 0x1342d98009002e 0x7c408940158042))))) (q (q (q (q (w 0x89416f81ad08ce 0x12740b584650442 0x10e43f04017886e 0x1fc4364821e8067) (w 0xc3a01fc49f041a 0x197400884190096 0x6b401f839d0582 0x1a241e284550f5a)) (q (w 0x16c43c0849d0b7e 0x14c0288415051a 0x97402080388023 0xe602980510006) (w 0x16c406980110b41 0x16a400a80210072 0x62008c5750012 0x2402385a9028a))) (q (q (w 0x6401985a08033 0x15d400880170b62 0x16a2008c021002a 0x93413040158012) (w 0x105c2df8689048a 0x61c0a4802a802f 0x105c0ee81650482 0x10c1164017802e)) (q (w 0x100c07383d90472 0xdb400e848506da 0x15d400a80d30b42 0x16b400385b10042) (w 0x14c02b40198022 0x33c360401d8006 0x7421d8185002e 0xf14116800f005e)))) (q (q (q (w 0x16cc24e85bf035a 0x16841b684850032 0x15d400385b101a6 0x8400880150b5a) (w 0x7c4000847e801f 0x6110822708ce 0x33c31286bf08c9 0x1342008c16b044e)) (q (w 0x146200bc4a306f6 0x6622984190586 0x134c22e845f0835 0x5e00b8019099e) (w 0xc2cb81fd0009 0x14d413140058012 0x6b4258851b0e4e 0x4ac1ce80c68033))) (q (q (w 0x59422b85590026 0x6a4000401382d2 0x4c0c581890d4a 0x1740ff86890b7e) (w 0x48c14280008027 0x6a421d81d302d6 0x62fa805d03a2 0x11b423880290055)) (q (w 0x11ec027401d8006 0xc022802b004a 0x193a010c03500a2 0x11cc23c87a3052a) (w 0x7401080490052 0x142d980350c06 0x4ec1ec8051068a 0xae2002c0150006)))))) (q (q (q (q (w 0xfec3a6846b05d6 0xd41dd80370466 0x1d402d8568803b 0x64c0c8809b0092) (w 0x11c401e802b0043 0x133c04d8026804b 0x23424d802b09a2 0x2415d844b0f46)) (q (w 0x1b12013c0350776 0xa9401d8329026a 0x3c40798269043a 0x5c400b8281027a) (w 0x8840e382230426 0x10d41a281e908fa 0xac010801e802f 0x9c15c82d9002e))) (q (q (w 0x180c02a801d004a 0xd1400485b3006a 0x165c09d83d900a2 0x3c00280150006) (w 0xe743558018802f 0x8940d687ad007e 0x5c24e86890b7e 0x165c20a83450012)) (q (w 0xdac01140178006 0x5400b85b10906 0x17d40a4800a802f 0x8d414185b3006a) (w 0x165c07784870002 0x620a800f0006 0x42d8836b0021 0x5420a8017069a)))) (q (q (q (w 0x16b413f80048003 0x198c03a40058002 0x180400681db0d0a 0x100c00581490062) (w 0x12423e80cc8017 0x332008c02d003e 0x101c00687a308ea 0x4ec00580110062)) (q (w 0x16cc30180350036 0x1411a843b0026 0x1c24285b107b2 0x3bc00480010b5a) (w 0xc2cb8015001e 0x85c2d64001868a 0x165c06985b1000e 0x3c00085a10006))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h27 h28 h32 h44 h56 h58 h59 h63 h64 h78 h79 h91 h96 h100 h114 h120 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u36 := (R (R (R Z4110 u56 56) u100 100) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2580332 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R u1 Z3 1)⟩,⟨Z372,Z1765,(R u121 Z3027 121),Z372⟩,⟨Z610,(R u36 Z2022 36),Z3472,Z610⟩,⟨Z990,(R u37 Z2287 37),Z4025,Z990⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R (R Z2619 u59 59) u179 179),(R u65 Z65 65)⟩,⟨Z469,(R u36 Z1831 36),(R u57 Z3112 57),Z469⟩,⟨(R u78 Z723 78),(R u121 Z2102 121),Z3550,(R u78 Z723 78)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2353 u14 14),(R (R Z4129 u56 56) u120 120),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z127 65),Z1500,Z2682,(R u65 Z127 65)⟩,⟨Z499,(R u37 Z1908 37),Z3199,Z499⟩,⟨(R u79 Z812 79),(R Z2168 u122 122),Z3755,(R u79 Z812 79)⟩,⟨Z1129,(R u78 Z2374 78),Z1129,Z1129⟩⟩,⟨⟨Z173,(R Z1548 u96 96),(R u57 Z2925 57),Z173⟩,⟨(R u79 Z539 79),(R u37 Z1970 37),Z3319,(R u79 Z539 79)⟩,⟨(R Z930 u81 81),Z2221,Z3900,(R Z930 u81 81)⟩,⟨(R u32 Z1199 32),(R Z2429 u127 127),(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1315,(R u114 Z2586 114),(R u65 Z21 65)⟩,⟨Z405,(R u36 Z1774 36),Z3095,Z405⟩,⟨Z616,Z2052,Z3496,Z616⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z2317 101),Z4041,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z70 65),Z1434,Z2642,(R u65 Z70 65)⟩,⟨Z479,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u121 Z3138 121),Z479⟩,⟨(R u79 Z775 79),Z2126,Z3644,(R u79 Z775 79)⟩,⟨(R u21 Z1077 21),(R u78 Z2359 78),(R (R Z4137 u56 56) u120 120),(R u21 Z1077 21)⟩⟩,⟨⟨Z139,(R u32 Z1511 32),(R (R (R Z2776 u50 50) u53 53) u56 56),Z139⟩,⟨(R u78 Z503 78),(R u101 Z1932 101),(R Z3209 u122 122),(R u78 Z503 78)⟩,⟨Z883,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3774,Z883⟩,⟨(R u21 Z1142 21),(R u63 Z2388 63),(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨Z181,(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z181⟩,⟨Z547,(R Z1983 u167 167),Z3325,Z547⟩,⟨(R u27 Z944 27),Z2253,(R (R Z3914 u56 56) u120 120),(R u27 Z944 27)⟩,⟨Z1235,(R (R (R Z2456 u44 44) u64 64) u176 176),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1325,(R (R u114 Z2592 114) u122 122),(R u1 Z37 1)⟩,⟨(R u65 Z434 65),(R Z1791 u33 33),(R Z3099 u122 122),(R u65 Z434 65)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u57 Z2067 57),Z3506,(R u79 (R u78 Z648 78) 79)⟩,⟨Z1033,Z2330,Z4114,Z1033⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1441 u91 91) u96 96),Z2646,(R u1 Z91 1)⟩,⟨Z488,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R Z3179 u58 58) u64 64) u190 190),Z488⟩,⟨(R u32 Z796 32),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3665,(R u32 Z796 32)⟩,⟨(R u21 Z1083 21),Z2366,(R (R Z4162 u56 56) u120 120),(R u21 Z1083 21)⟩⟩,⟨⟨(R u36 Z151 36),(R Z1525 u14 14),Z2806,(R u36 Z151 36)⟩,⟨(R u27 Z515 27),(R u101 Z1937 101),(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191),(R u27 Z515 27)⟩,⟨(R (R Z908 u17 17) u50 50),Z2198,Z3820,(R (R Z908 u17 17) u50 50)⟩,⟨(R u85 Z1166 85),(R Z2404 u15 15),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨(R u78 Z288 78),(R u36 Z1723 36),(R u121 Z2938 121),(R u78 Z288 78)⟩,⟨Z566,(R u101 Z1995 101),Z3412,Z566⟩,⟨(R u27 Z956 27),Z2261,Z3931,(R u27 Z956 27)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2467,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1338 u122 122),Z2613,(R u1 Z44 1)⟩,⟨Z455,Z1811,(R Z3104 u122 122),Z455⟩,⟨(R u78 Z712 78),(R u57 Z2080 57),Z3522,(R u78 Z712 78)⟩,⟨Z1039,Z2341,Z4121,Z1039⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1481 85),(R u36 Z2657 36),(R u1 Z104 1)⟩,⟨Z495,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3186,Z495⟩,⟨(R u79 (R u78 Z805 78) 79),Z2158,Z3742,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 Z1108 85),(R u78 Z2370 78),(R u85 Z1108 85),(R u85 Z1108 85)⟩⟩,⟨⟨Z158,(R u78 Z1543 78),Z2851,Z158⟩,⟨(R u27 Z522 27),Z1958,(R (R (R Z3314 u96 96) u120 120) u127 127),(R u27 Z522 27)⟩,⟨(R u114 Z924 114),Z2217,Z3825,(R u114 Z924 114)⟩,⟨(R u85 Z1171 85),(R u79 Z2415 79),(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨(R u79 Z334 79),(R u114 Z1755 114),(R u121 Z2942 121),(R u79 Z334 79)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 Z2000 101),Z3427,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z972,(R Z2271 u100 100),Z3938,Z972⟩,⟨(R u121 Z1280 121),Z2484,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 (R u114 Z2516 114) 121),(R u1 Z5 1)⟩,⟨Z402,(R u36 Z1770 36),(R u121 Z3028 121),Z402⟩,⟨Z612,Z2026,Z3488,Z612⟩,⟨Z992,(R u101 Z2304 101),(R (R Z4030 u56 56) u120 120),Z992⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),Z2630,(R u65 Z67 65)⟩,⟨Z473,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u63 (R u57 Z3117 57) 63),Z473⟩,⟨(R u79 Z771 79),(R u121 Z2106 121),Z3602,(R u79 Z771 79)⟩,⟨(R u85 Z1060 85),(R Z2354 u14 14),Z4130,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1501 32),(R u114 Z2688 114),(R u65 Z128 65)⟩,⟨Z500,(R u37 Z1910 37),(R Z3205 u122 122),Z500⟩,⟨(R u78 Z814 78),(R Z2169 u122 122),Z3756,(R u78 Z814 78)⟩,⟨(R u21 Z1130 21),(R u78 Z2375 78),(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨Z175,(R (R (R Z1601 u91 91) u96 96) u127 127),(R u57 Z2926 57),Z175⟩,⟨Z542,(R u37 Z1971 37),Z3321,Z542⟩,⟨Z936,Z2222,Z3907,Z936⟩,⟨(R Z1205 u56 56),Z2435,(R Z1205 u56 56),(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1316,(R (R u114 Z2588 114) u122 122),(R u65 Z25 65)⟩,⟨Z406,(R u36 Z1775 36),Z3096,Z406⟩,⟨Z617,(R (R Z2058 u100 100) u120 120),Z3500,Z617⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z2322 101),Z4043,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z71 65),Z1435,Z2643,(R u65 Z71 65)⟩,⟨(R Z480 u14 14),(R u37 Z1873 37),(R (R Z3155 u117 117) u127 127),(R Z480 u14 14)⟩,⟨(R u79 Z776 79),Z2135,Z3645,(R u79 Z776 79)⟩,⟨(R u21 Z1078 21),Z2361,Z4139,(R u21 Z1078 21)⟩⟩,⟨⟨Z141,(R u32 Z1513 32),(R u114 Z2796 114),Z141⟩,⟨(R u78 Z504 78),(R u101 Z1933 101),(R Z3210 u122 122),(R u78 Z504 78)⟩,⟨Z894,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3810,Z894⟩,⟨(R (R Z1154 u31 31) u151 151),(R u63 Z2390 63),(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨Z184,(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),(R u121 Z2935 121),Z184⟩,⟨(R u79 Z551 79),(R u101 Z1985 101),Z3326,(R u79 Z551 79)⟩,⟨(R u27 Z945 27),Z2255,Z3922,(R u27 Z945 27)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1328,(R (R u114 Z2593 114) u122 122),(R u1 Z38 1)⟩,⟨(R u65 Z437 65),Z1808,(R Z3100 u122 122),(R u65 Z437 65)⟩,⟨(R u79 Z657 79),(R u57 Z2070 57),Z3517,(R u79 Z657 79)⟩,⟨Z1035,Z2332,Z4115,Z1035⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1442 u91 91) u96 96),Z2647,(R u1 Z92 1)⟩,⟨Z489,(R u101 Z1889 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z489⟩,⟨(R u32 Z797 32),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3666,(R u32 Z797 32)⟩,⟨(R u21 Z1085 21),Z2367,(R (R Z4163 u56 56) u120 120),(R u21 Z1085 21)⟩⟩,⟨⟨Z152,(R u78 Z1532 78),(R u63 Z2823 63),Z152⟩,⟨Z516,(R u101 Z1938 101),(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191),Z516⟩,⟨Z920,Z2201,Z3821,Z920⟩,⟨(R u85 Z1167 85),Z2409,(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u36 Z1725 36),(R u121 Z2939 121),(R Z296 u69 69)⟩,⟨Z567,(R u101 Z1996 101),Z3420,Z567⟩,⟨(R Z959 u17 17),Z2262,Z3933,(R Z959 u17 17)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2477,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1339 u122 122),(R (R Z2615 u59 59) u179 179),(R u1 Z45 1)⟩,⟨Z459,(R (R Z1813 u97 97) u100 100),Z3105,Z459⟩,⟨(R u78 Z719 78),(R u121 Z2093 121),Z3524,(R u78 Z719 78)⟩,⟨Z1040,Z2343,Z4122,Z1040⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1487 85),(R u36 Z2667 36),(R u65 Z116 65)⟩,⟨(R u78 Z496 78),Z1905,Z3188,(R u78 Z496 78)⟩,⟨(R u79 (R u78 Z807 78) 79),(R Z2164 u122 122),Z3746,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 Z1109 85),(R u78 Z2371 78),(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨(R u36 Z159 36),Z1544,(R (R (R Z2856 u117 117) u120 120) u127 127),(R u36 Z159 36)⟩,⟨(R u27 Z528 27),(R u37 Z1960 37),(R (R (R Z3315 u96 96) u120 120) u127 127),(R u27 Z528 27)⟩,⟨(R u114 Z925 114),Z2218,Z3854,(R u114 Z925 114)⟩,⟨Z1182,(R u79 Z2417 79),Z1182,Z1182⟩⟩,⟨⟨(R u79 Z335 79),(R u114 Z1757 114),(R u121 Z2943 121),(R u79 Z335 79)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z2011,Z3428,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z981,(R u37 Z2278 37),Z4017,Z981⟩,⟨(R (R Z1282 u81 81) u91 91),Z2485,(R (R Z1282 u81 81) u91 91),(R (R Z1282 u81 81) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u114 Z2579 114),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z403,(R u36 Z1771 36),(R u121 Z3039 121),Z403⟩,⟨Z613,(R u36 Z2029 36),Z3491,Z613⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z2310 101),Z4032,(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2636,(R u65 Z68 65)⟩,⟨Z474,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u63 (R u57 Z3118 57) 63),Z474⟩,⟨(R u79 Z772 79),(R Z2112 u97 97),Z3613,(R u79 Z772 79)⟩,⟨(R u85 Z1066 85),Z2356,Z4131,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1504 32),(R (R Z2698 u100 100) u120 120),(R u65 Z129 65)⟩,⟨Z501,(R u37 Z1911 37),(R Z3206 u122 122),Z501⟩,⟨(R u78 Z816 78),Z2170,Z3757,(R u78 Z816 78)⟩,⟨(R u21 Z1133 21),Z2382,(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨Z178,(R u32 Z1620 32),(R u57 Z2927 57),Z178⟩,⟨(R u79 Z543 79),(R u37 Z1972 37),Z3322,(R u79 Z543 79)⟩,⟨(R u27 Z941 27),Z2250,Z3908,(R u27 Z941 27)⟩,⟨Z1214,Z2439,Z1214,Z1214⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1317,(R (R u114 Z2589 114) u122 122),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u1 Z408 1),Z1782,Z3097,(R u1 Z408 1)⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R Z2060 u100 100) u120 120),Z3501,(R u79 (R u78 Z645 78) 79)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2325,(R (R Z4046 u56 56) u120 120),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z88,Z1436,Z2644,Z88⟩,⟨(R Z481 u14 14),(R u37 Z1875 37),Z3158,(R Z481 u14 14)⟩,⟨Z777,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3661,Z777⟩,⟨(R u21 Z1080 21),(R u78 Z2362 78),(R (R Z4150 u56 56) u120 120),(R u21 Z1080 21)⟩⟩,⟨⟨Z149,(R u32 Z1515 32),(R u114 Z2797 114),Z149⟩,⟨Z505,(R u101 Z1934 101),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z505⟩,⟨Z897,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3813,Z897⟩,⟨(R u85 Z1156 85),(R u63 Z2394 63),(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨(R Z191 u100 100),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u121 Z2936 121),(R Z191 u100 100)⟩,⟨(R u79 Z556 79),(R u101 Z1986 101),Z3327,(R u79 Z556 79)⟩,⟨Z946,Z2256,Z3929,Z946⟩,⟨(R u57 Z1242 57),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1336 u122 122),Z2594,(R u1 Z39 1)⟩,⟨(R u65 Z440 65),Z1809,(R Z3101 u122 122),(R u65 Z440 65)⟩,⟨(R u78 Z703 78),(R u57 Z2074 57),Z3519,(R u78 Z703 78)⟩,⟨Z1037,Z2335,Z4117,Z1037⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1445 u91 91) u96 96),(R u36 Z2655 36),(R u1 Z102 1)⟩,⟨(R u78 Z491 78),(R u101 Z1891 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u78 Z491 78)⟩,⟨(R (R Z799 u14 14) u15 15),Z2148,Z3668,(R (R Z799 u14 14) u15 15)⟩,⟨(R u85 Z1106 85),(R u78 Z2368 78),Z4165,(R u85 Z1106 85)⟩⟩,⟨⟨Z155,Z1533,(R u63 Z2824 63),Z155⟩,⟨(R u27 Z520 27),(R u101 Z1939 101),Z3302,(R u27 Z520 27)⟩,⟨(R u114 Z922 114),Z2205,Z3823,(R u114 Z922 114)⟩,⟨(R u85 Z1168 85),(R u79 Z2412 79),(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u36 Z1727 36),(R u121 Z2940 121),(R u79 Z331 79)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 Z1997 101),Z3424,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z968,Z2265,(R (R Z3936 u56 56) u120 120),Z968⟩,⟨(R u121 Z1268 121),Z2480,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1340 u122 122),(R (R Z2616 u59 59) u179 179),(R u65 Z63 65)⟩,⟨Z462,(R (R Z1814 u97 97) u100 100),(R u63 (R u57 Z3106 57) 63),Z462⟩,⟨(R u78 Z720 78),(R u121 Z2096 121),Z3525,(R u78 Z720 78)⟩,⟨Z1041,Z2346,Z4124,Z1041⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1490 85),(R u114 Z2675 114),(R u65 Z117 65)⟩,⟨(R u78 Z497 78),(R u37 Z1906 37),Z3192,(R u78 Z497 78)⟩,⟨(R u79 Z808 79),(R Z2166 u122 122),Z3749,(R u79 Z808 79)⟩,⟨(R u85 Z1111 85),Z2372,(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨(R u36 Z161 36),(R u78 Z1545 78),(R u57 Z2923 57),(R u36 Z161 36)⟩,⟨(R u27 Z532 27),(R u37 Z1961 37),Z3317,(R u27 Z532 27)⟩,⟨(R u114 Z927 114),Z2219,Z3866,(R u114 Z927 114)⟩,⟨(R u32 Z1187 32),(R u79 Z2421 79),(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨(R u79 Z343 79),(R u114 Z1758 114),(R u121 Z2944 121),(R u79 Z343 79)⟩,⟨Z601,(R u36 Z2016 36),Z3469,Z601⟩,⟨(R (R Z983 u81 81) u91 91),(R u37 Z2281 37),Z4023,(R (R Z983 u81 81) u91 91)⟩,⟨Z1288,Z2486,Z1288,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u114 Z2580 114),(R u65 Z19 65)⟩,⟨Z404,(R u36 Z1773 36),Z3052,Z404⟩,⟨Z614,Z2046,Z3495,Z614⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z2316 101),Z4040,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),Z2641,(R u65 Z69 65)⟩,⟨Z475,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u121 Z3137 121),Z475⟩,⟨(R u79 Z773 79),Z2117,Z3632,(R u79 Z773 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2358,Z4134,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z130 65),Z1507,Z2753,(R u65 Z130 65)⟩,⟨(R u78 Z502 78),(R u37 Z1913 37),(R Z3207 u122 122),(R u78 Z502 78)⟩,⟨Z821,Z2188,Z3769,Z821⟩,⟨(R u21 Z1141 21),(R u63 Z2385 63),(R u21 Z1141 21),(R u21 Z1141 21)⟩⟩,⟨⟨Z179,(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),(R u57 Z2928 57),Z179⟩,⟨(R u79 Z545 79),(R u37 Z1974 37),Z3323,(R u79 Z545 79)⟩,⟨Z943,Z2252,Z3911,Z943⟩,⟨Z1220,Z2450,Z1220,Z1220⟩⟩⟩,⟨⟨⟨Z35,Z1319,(R (R u114 Z2591 114) u122 122),Z35⟩,⟨(R u1 Z420 1),Z1785,Z3098,(R u1 Z420 1)⟩,⟨(R u79 (R u78 Z647 78) 79),Z2064,Z3505,(R u79 (R u78 Z647 78) 79)⟩,⟨Z1017,Z2329,Z4048,Z1017⟩⟩,⟨⟨(R u1 Z90 1),Z1440,Z2645,(R u1 Z90 1)⟩,⟨(R u78 Z486 78),(R u37 Z1879 37),Z3168,(R u78 Z486 78)⟩,⟨(R u32 Z794 32),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3663,(R u32 Z794 32)⟩,⟨(R u21 Z1081 21),(R u78 Z2365 78),Z4152,(R u21 Z1081 21)⟩⟩,⟨⟨(R u36 Z150 36),Z1518,(R (R Z2803 u117 117) u120 120),(R u36 Z150 36)⟩,⟨Z512,(R u101 Z1936 101),(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191),Z512⟩,⟨(R (R Z906 u17 17) u50 50),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3817,(R (R Z906 u17 17) u50 50)⟩,⟨(R u85 Z1159 85),(R u63 Z2399 63),(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨(R u78 Z287 78),Z1712,(R u121 Z2937 121),(R u78 Z287 78)⟩,⟨Z565,(R u101 Z1987 101),Z3328,Z565⟩,⟨(R u27 Z954 27),Z2259,Z3930,(R u27 Z954 27)⟩,⟨(R u57 Z1245 57),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1337 u122 122),Z2607,(R u1 Z43 1)⟩,⟨(R u65 Z446 65),Z1810,(R Z3102 u122 122),(R u65 Z446 65)⟩,⟨(R u78 Z709 78),(R u57 Z2076 57),Z3521,(R u78 Z709 78)⟩,⟨Z1038,Z2340,(R (R Z4120 u56 56) u120 120),Z1038⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1456 21),Z2656,(R u1 Z103 1)⟩,⟨(R u78 Z492 78),(R u101 Z1895 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u78 Z492 78)⟩,⟨(R u79 (R u78 Z804 78) 79),Z2152,Z3670,(R u79 (R u78 Z804 78) 79)⟩,⟨(R u85 Z1107 85),Z2369,(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨(R u36 Z156 36),(R u78 Z1536 78),(R (R Z2829 u53 53) u56 56),(R u36 Z156 36)⟩,⟨Z521,(R u101 Z1941 101),(R (R (R Z3312 u96 96) u120 120) u127 127),Z521⟩,⟨Z923,Z2211,Z3824,Z923⟩,⟨(R u85 Z1170 85),Z2413,(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨Z333,(R (R Z1737 u33 33) u50 50),(R u121 Z2941 121),Z333⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1998 101),Z3425,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z969,Z2268,Z3937,Z969⟩,⟨(R u121 Z1271 121),Z2483,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u27 Z1355 27),(R (R Z2618 u59 59) u179 179),(R u65 Z64 65)⟩,⟨Z463,(R u36 Z1822 36),(R u57 Z3111 57),Z463⟩,⟨(R u78 Z721 78),(R u121 Z2100 121),Z3545,(R u78 Z721 78)⟩,⟨(R u21 Z1046 21),(R Z2351 u14 14),Z4126,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1493 85),(R u114 Z2677 114),(R u65 Z118 65)⟩,⟨(R u78 Z498 78),(R u37 Z1907 37),Z3198,(R u78 Z498 78)⟩,⟨(R u79 Z810 79),(R Z2167 u122 122),Z3752,(R u79 Z810 79)⟩,⟨(R u85 Z1112 85),(R u78 Z2373 78),(R u85 Z1112 85),(R u85 Z1112 85)⟩⟩,⟨⟨Z172,(R u78 Z1546 78),(R u57 Z2924 57),Z172⟩,⟨(R Z534 u15 15),(R u37 Z1969 37),Z3318,(R Z534 u15 15)⟩,⟨(R u114 Z929 114),Z2220,Z3868,(R u114 Z929 114)⟩,⟨(R u32 Z1193 32),(R u79 Z2426 79),(R u32 Z1193 32),(R u32 Z1193 32)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1760 u97 97) u100 100),(R (R u121 Z2945 121) u122 122),(R u79 Z346 79)⟩,⟨Z606,Z2020,Z3471,Z606⟩,⟨Z989,(R u37 Z2284 37),Z4024,Z989⟩,⟨Z1305,Z2487,Z1305,Z1305⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
